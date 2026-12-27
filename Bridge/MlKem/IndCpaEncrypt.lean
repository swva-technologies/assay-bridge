module

public import Bridge.MlKem.IndCpaKeygen
import all LatticeCrypto.MLKEM.Concrete.NTT
import all LatticeCrypto.MLKEM.Concrete.Encoding
import all LatticeCrypto.Ring.NTTSplitCert
import all LatticeCrypto.Ring.Kernel

/-!
# IND-CPA encryption in `libcrux-ml-kem`

`encrypt` decodes `t̂` and `ρ` from the public key, samples the matrix, the ephemeral secret `y`
and the errors `e₁`, `e₂` from the coins, computes `u = NTT⁻¹(Âᵀ ∘ ŷ) + e₁` and
`v = NTT⁻¹(t̂ᵀ ∘ ŷ) + e₂ + Decompress₁(m)`, and writes `ByteEncode_du (Compress_du u)` followed by
`ByteEncode_dv (Compress_dv v)`.

* `CompressedBits`, `compress_then_serialize_u_spec`, `compress_then_serialize_ring_element_v_spec`:
  the bits the crate writes;
* `compressed_eq_byteEncodeVec`, `compressed_eq_byteEncode`: those bytes are the model's;
* `sample_ring_element_cbd_spec`, `PRF_spec`: the errors `e₁`, `e₂`;
* `invNTT_dot_eq`: the crate's sums of products under its inverse NTT are the model's `NTT⁻¹` of a
  dot product;
* `encrypt_c1_spec` (`u`, against `uOf`), `encrypt_c2_spec` (`v`);
* `decompressed_coeffQ`, `deserialize_ring_elements_reduced_spec`, `build_unpacked_public_key_spec`:
  decoding the message and the public key;
* `encrypt_spec`: the ciphertext is `cipherOf`, that of the model's `K-PKE.Encrypt` (FIPS 203,
  Algorithm 14).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLKEM MLKEM.Concrete
namespace Bridge.MlKem
open libcrux_ml_kem Bridge.Keccak VCVio.Algorithms Bridge.Refine

/-! ## Compressing and serializing -/

/-- The bits of the `d`-bit compression of `re`, written from byte `o` of `out` on. -/
def CompressedBits (d : ℕ) (re : Poly) (out : List Std.U8) (o : ℕ) : Prop :=
  ∀ k < 32 * d, ∀ j < 8, out[o + k]!.bv.getLsbD j = (compressedZ d re ((8 * k + j) / d)).testBit ((8 * k + j) % d)

/-- `compress_then_serialize_ring_element_u` for `d_u = 10, 11`. -/
theorem compress_then_serialize_ring_element_u_spec (du OUT_LEN : Usize) (hdu : du.val = 10 ∨ du.val = 11)
    (hOUT : OUT_LEN.val = 32 * du.val) (re : Poly) (hre : VBound re 3328) :
    serialize.compress_then_serialize_ring_element_u du OUT_LEN portableOps re ⦃ r =>
      CompressedBits du.val re r.val 0 ⦄ := by
  unfold serialize.compress_then_serialize_ring_element_u
  rcases hdu with h | h
  · have hc : UScalar.cast .U32 du = 10#u32 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h]
    simp only [lift, hc, bind_ok]
    show WP.spec (serialize.compress_then_serialize_10 OUT_LEN portableOps re) _
    apply WP.spec_mono (compress_then_serialize_10_spec OUT_LEN (by omega) re hre)
    intro r hr k hk j hj
    rw [h, Nat.zero_add]
    exact hr k (by omega) j hj
  · have hc : UScalar.cast .U32 du = 11#u32 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h]
    simp only [lift, hc, bind_ok]
    show WP.spec (serialize.compress_then_serialize_11 OUT_LEN portableOps re) _
    apply WP.spec_mono (compress_then_serialize_11_spec OUT_LEN (by omega) re hre)
    intro r hr k hk j hj
    rw [h, Nat.zero_add]
    exact hr k (by omega) j hj

/-- `compress_then_serialize_ring_element_v` for `d_v = 4, 5`. -/
theorem compress_then_serialize_ring_element_v_spec (K dv OUT_LEN : Usize) (hdv : dv.val = 4 ∨ dv.val = 5)
    (re : Poly) (hre : VBound re 3328) (out : Slice Std.U8) (hout : out.length = 32 * dv.val) :
    serialize.compress_then_serialize_ring_element_v K dv OUT_LEN portableOps re out ⦃ r =>
      r.length = 32 * dv.val ∧ CompressedBits dv.val re r.val 0 ⦄ := by
  unfold serialize.compress_then_serialize_ring_element_v
  rcases hdv with h | h
  · have hc : UScalar.cast .U32 dv = 4#u32 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h]
    simp only [lift, hc, bind_ok]
    show WP.spec (serialize.compress_then_serialize_4 portableOps re out) _
    apply WP.spec_mono (compress_then_serialize_4_spec re hre out (by omega))
    rintro r ⟨hl, hr⟩
    refine ⟨by omega, fun k hk j hj => ?_⟩
    rw [h, Nat.zero_add]
    exact hr k (by omega) j hj
  · have hc : UScalar.cast .U32 dv = 5#u32 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h]
    simp only [lift, hc, bind_ok]
    show WP.spec (serialize.compress_then_serialize_5 portableOps re out) _
    apply WP.spec_mono (compress_then_serialize_5_spec re hre out (by omega))
    rintro r ⟨hl, hr⟩
    refine ⟨by omega, fun k hk j hj => ?_⟩
    rw [h, Nat.zero_add]
    exact hr k (by omega) j hj

/-- **`compress_then_serialize_u`** writes the `d_u`-bit compressions of the `K` polynomials, one after
another. -/
theorem compress_then_serialize_u_spec {K : Usize}
    (OUT_LEN du BLOCK_LEN : Usize) (hdu : du.val = 10 ∨ du.val = 11) (hB : BLOCK_LEN.val = 32 * du.val)
    (hOUT : OUT_LEN.val = K.val * (32 * du.val)) (input : Std.Array Poly K)
    (hin : ∀ p < K.val, VBound (input[p]!) 3328) (out : Slice Std.U8) (hout : out.length = OUT_LEN.val) :
    ind_cpa.compress_then_serialize_u OUT_LEN du BLOCK_LEN portableOps input out ⦃ r =>
      r.length = OUT_LEN.val ∧ ∀ p < K.val, CompressedBits du.val (input[p]!) r.val (p * (32 * du.val)) ⦄ := by
  unfold ind_cpa.compress_then_serialize_u ind_cpa.compress_then_serialize_u_loop
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  erw [bind_ok]
  rw [show ({ iter := input.val, count := 0#usize } : core.iter.adapters.enumerate.Enumerate
      (core.array.iter.IntoIter Poly K)) = enumIntoAt input.val 0#usize by simp [enumIntoAt]]
  refine enumInto_loop_spec _ input.val (fun j o => o.length = OUT_LEN.val ∧
    ∀ p < j, CompressedBits du.val (input[p]!) o.val (p * (32 * du.val))) _ ?_ ?_ out
    ⟨hout, fun p hp => absurd hp (by omega)⟩
  · intro j o hj ⟨hlen, hinv⟩
    have hjK : j.val < K.val := by simpa using hj
    obtain hn := enumInto_next_lt (N := K) input.val (by simp) j hj
    simp only [ind_cpa.compress_then_serialize_u_loop.body]
    apply WP.spec_bind hn
    rintro ⟨o1, it⟩ ⟨j', hj', rfl, rfl⟩
    have hdiv : OUT_LEN.val / K.val = 32 * du.val := by rw [hOUT]; apply Nat.mul_div_cancel_left; omega
    have hol : o.val.length = OUT_LEN.val := hlen
    have hOm : OUT_LEN.val ≤ Usize.max := by scalar_tac
    step as ⟨i1, hi1⟩
    have hi1' : i1.val = 32 * du.val := by rw [hi1, hdiv]
    have hm1 : j.val * i1.val ≤ Usize.max := by rw [hi1']; nlinarith
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hm2 : i3.val * i1.val ≤ Usize.max := by rw [hi1', hi3]; nlinarith
    step as ⟨i4, hi4⟩
    have hi2' : i2.val = j.val * (32 * du.val) := by rw [hi2, hi1, hdiv]
    have hi4' : i4.val = j.val * (32 * du.val) + 32 * du.val := by rw [hi4, hi3, hi1, hdiv]; ring
    have hmut := index_mut_range o i2 i4 (by omega) (by rw [hi4', hol, hOUT]; nlinarith)
    simp only [core.slice.index.Slice.index_mut] at hmut
    rw [hmut]
    simp only [bind_ok]
    have hre : VBound (input.val[j.val]!) 3328 := by simpa [Array.getElem!_Nat_eq] using hin j.val hjK
    step with compress_then_serialize_ring_element_u_spec du BLOCK_LEN hdu hB _ hre as ⟨a, ha⟩
    simp only [lift, bind_ok]
    have hjc : (j.val + 1) * (32 * du.val) ≤ K.val * (32 * du.val) := Nat.mul_le_mul_right _ hjK
    rw [Nat.succ_mul] at hjc
    rw [copy_from_slice_eq _ _ _ (by simp [List.slice, hi2', hi4', hol, hB, hOUT]; omega)]
    simp only [bind_ok, WP.spec_ok]
    refine ⟨j', _, hj', by simp [Slice.length, hol], fun p hp k hk b hb => ?_, rfl⟩
    have hpos : p * (32 * du.val) + k < o.val.length := by rw [hol, hOUT]; nlinarith
    simp only [Slice.from_val, setSlice!_getElem! _ _ _ _ hpos, Array.val_to_slice, hi2']
    have hal : a.val.length = 32 * du.val := by simp [hB]
    by_cases hpj : p = j.val
    · subst hpj
      rw [ite_eq_left ⟨by omega, by omega⟩, show j.val * (32 * du.val) + k - j.val * (32 * du.val) = k by omega]
      have := ha k hk b hb
      rw [Nat.zero_add] at this
      rw [this, Array.getElem!_Nat_eq]
    · rw [ite_eq_right (by
        rintro ⟨h1, h2⟩
        rcases Nat.lt_or_gt_of_ne hpj with h | h
        · have : (p + 1) * (32 * du.val) ≤ j.val * (32 * du.val) := Nat.mul_le_mul_right _ h
          rw [Nat.succ_mul] at this; rw [hal] at h2; omega
        · have : (j.val + 1) * (32 * du.val) ≤ p * (32 * du.val) := Nat.mul_le_mul_right _ h
          rw [Nat.succ_mul] at this; rw [hal] at h2; omega)]
      exact hinv p (by omega) k hk b hb
  · intro j o hj ⟨hlen, hinv⟩
    have hb : ind_cpa.compress_then_serialize_u_loop.body (K := K) OUT_LEN du BLOCK_LEN portableOps
        (enumIntoAt (N := K) input.val j) o = ok (done o) := by
      simp only [ind_cpa.compress_then_serialize_u_loop.body, enumInto_next_ge (N := K) input.val j (by omega),
        bind_ok]
      rfl
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, hlen, fun p hp => hinv p (by simpa using hp)⟩

/-! ## The model's encodings of compressed polynomials -/

/-- `Compress_d` of the model is `compressNat d` on the representative in `[0, q)`. -/
theorem compress_val (d : ℕ) (hd : d ≤ 11) (x : Coeff) : (compress d x).val = compressNat d x.val := by
  unfold compress compressNat
  simp only [Nat.shiftLeft_eq, one_mul]
  have hlt : (x.val * 2 ^ d + modulus / 2) / modulus % 2 ^ d < 3329 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (le_trans (Nat.pow_le_pow_right (by norm_num) hd) (by norm_num))
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt hlt

/-- The compressed coefficient of the crate is the model's. -/
theorem compressedZ_eq (d : ℕ) (hd : d ≤ 11) (re : Poly) (n : ℕ) :
    compressedZ d re n = (compress d (coeffQ re n)).val := by
  rw [compress_val d hd, compressedZ, unsignedZ_eq]

/-- **The bytes of a compressed polynomial** are the model's `ByteEncode_d (Compress_d f)`. -/
theorem compressed_eq_byteEncode (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 11) (re : Poly) (f : Rq)
    (hf : ∀ n (hn : n < 256), coeffQ re n = f.get ⟨n, hn⟩) (out : List Std.U8) (o : ℕ)
    (hlen : o + 32 * d ≤ out.length) (hbits : CompressedBits d re out o) :
    toByteArray ((out.drop o).take (32 * d)) = byteEncode d (compressPoly d f) := by
  apply byteArray_ext_testBit _ _ (by rw [size_toByteArray, byteEncode_size]; simp; omega)
  intro i hi j hj
  simp only [size_toByteArray, List.length_take, List.length_drop] at hi
  have hi' : i < 32 * d := by omega
  rw [byteEncode_testBit d _ i hi' j hj, getElem!_toByteArray _ _ (by simp; omega), toNat_testBit_toUInt8,
    getElem!_pos _ i (by simp; omega), List.getElem_take, List.getElem_drop, ← getElem!_pos out _ (by omega),
    hbits i hi' j hj]
  have hm : (8 * i + j) / d < 256 := by
    apply Nat.div_lt_of_lt_mul; nlinarith
  rw [getElem!_pos (compressPoly d f) _ hm]
  congr 1
  have hc : (compressPoly d f)[(8 * i + j) / d] = compress d (f.get ⟨_, hm⟩) := by
    show (Vector.map (compress d) (f : Vector Coeff 256)).get ⟨_, hm⟩ = _
    exact Vector.get_map ..
  rw [hc, compressedZ_eq d hd, hf _ hm, Nat.mod_eq_of_lt (by rw [compress_val d hd]; exact Nat.mod_lt _ (by positivity))]

/-- **The bytes of a compressed vector** are the model's `ByteEncode_d (Compress_d u)`. -/
theorem compressed_eq_byteEncodeVec {K : Usize} {k : ℕ} (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 11)
    (key : Std.Array Poly K) (u : RqVec k)
    (hu : ∀ p (hp : p < k), ∀ n (hn : n < 256), coeffQ (key[p]!) n = (u.get ⟨p, hp⟩).get ⟨n, hn⟩)
    (out : List Std.U8) (hlen : out.length = k * (32 * d))
    (hbits : ∀ p < k, CompressedBits d (key[p]!) out (p * (32 * d))) :
    toByteArray out = byteEncodeVec d (compressVec d u) := by
  have hpos : 0 < 32 * d := by omega
  apply byteArray_ext_testBit _ _ (by rw [size_toByteArray, byteEncodeVec_size, hlen]; ring)
  intro i hi j hj
  rw [size_toByteArray, hlen] at hi
  obtain ⟨p, r, hr, rfl⟩ : ∃ p r, r < 32 * d ∧ i = p * (32 * d) + r :=
    ⟨i / (32 * d), i % (32 * d), Nat.mod_lt _ hpos, by rw [Nat.div_add_mod']⟩
  have hp : p < k := by
    by_contra hc
    have : k * (32 * d) ≤ p * (32 * d) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hb := compressed_eq_byteEncode d hd1 hd (key[p]!) (u.get ⟨_, hp⟩) (hu _ hp) out
    (p * (32 * d)) (by have := Nat.mul_le_mul_right (32 * d) hp; rw [Nat.succ_mul] at this; omega) (hbits _ hp)
  have hb' := congrArg (fun b : ByteArray => b[r]!) hb
  have hpr : p * (32 * d) + r < out.length := by omega
  rw [getElem!_toByteArray _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega),
    List.getElem_take, List.getElem_drop, ← getElem!_pos out _ hpr] at hb'
  rw [byteEncodeVec_getElem! (by omega) _ hp hr, getElem!_toByteArray _ _ hpr, hb']
  simp [compressVec, Vector.get_eq_getElem]

/-! ## The error vectors and polynomial -/

/-- Polynomial `re` is the model's `SamplePolyCBD_η bytes`, with coefficients in `[-3, 3]`. -/
def CbdAs (eta : ℕ) (bytes : ByteArray) (re : Poly) : Prop :=
  VBound re 3 ∧ ∀ n (hn : n < 256), coeffQ re n = (samplePolyCBD eta bytes).get ⟨n, hn⟩

/-- The loop of `sample_ring_element_cbd`: polynomial `k` is the CBD sample of output `k`. -/
theorem sample_ring_element_cbd_loop_spec {K : Usize} (ETA ETA_RANDOMNESS_SIZE : Usize)
    (heta : ETA.val = 2 ∨ ETA.val = 3) (hR : ETA_RANDOMNESS_SIZE.val = 64 * ETA.val)
    (outs : Std.Array (Std.Array Std.U8 ETA_RANDOMNESS_SIZE) K) (re0 : Std.Array Poly K) :
    ind_cpa.sample_ring_element_cbd_loop ETA portableOps ⟨0#usize, K⟩ re0 outs ⦃ re =>
      ∀ k < K.val, CbdAs ETA.val (toByteArray (outs[k]!).val) (re[k]!) ⦄ := by
  unfold ind_cpa.sample_ring_element_cbd_loop
  refine range_loop_spec _ K (fun j re => ∀ k < j, CbdAs ETA.val (toByteArray (outs[k]!).val) (re[k]!))
    _ ?_ ?_ 0#usize re0 (by simp) (fun k hk => absurd hk (by simp))
  · intro j re hj hinv
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j K hj
    simp only [ind_cpa.sample_ring_element_cbd_loop.body, hn, bind_ok]
    step as ⟨a, ha⟩
    simp only [lift, bind_ok]
    step with sample_from_binomial_distribution_spec ETA heta a.to_slice (by simp [Slice.length, hR]) as
      ⟨pre, hpb, hpc⟩
    step as ⟨re1, hre1⟩
    refine ⟨j', _, hj', fun k hk => ?_, rfl⟩
    by_cases hkj : k = j.val
    · subst hkj
      rw [hre1, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj⟩]
      have ha' : a = outs[j.val]! := by rw [ha, Array.getElem!_Nat_eq, getElem!_pos outs.val j.val (by simpa using hj)]
      rw [← ha']
      exact ⟨hpb, by simpa using hpc⟩
    · rw [hre1, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hkj)]
      exact hinv k (by omega)
  · intro j re hj hinv
    have hb : ind_cpa.sample_ring_element_cbd_loop.body ETA portableOps outs ⟨j, K⟩ re = ok (done re) := by
      simp [ind_cpa.sample_ring_element_cbd_loop.body, Bridge.Refine.next_of_not_lt j K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, hinv⟩

/-- **`sample_ring_element_cbd`**: entry `k` is the model's `SamplePolyCBD_η (PRF_η (σ, N + k))`. -/
theorem sample_ring_element_cbd_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (ETA ETA_RANDOMNESS_SIZE : Usize) (heta : ETA.val = 2 ∨ ETA.val = 3)
    (hR : ETA_RANDOMNESS_SIZE.val = 64 * ETA.val) (re0 : Std.Array Poly K)
    (prf_input : Std.Array Std.U8 33#usize) (ds : Std.U8) (hds : ds.val + K.val ≤ 255) :
    ind_cpa.sample_ring_element_cbd ETA_RANDOMNESS_SIZE ETA portableOps
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) prf_input ds re0
      ⦃ p => p.1.val = ds.val + K.val ∧ ∀ k < K.val, CbdAs ETA.val
        (Keccak.shake256 (toByteArray (prf_input.val.set 32 (byteOf (ds.val + k)))) (64 * ETA.val)) (p.2[k]!) ⦄ := by
  unfold ind_cpa.sample_ring_element_cbd
  simp only [clone_bytes, bind_ok,
    hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.PRFxN]
  step with prf_input_inc_spec prf_input ds hds as ⟨ds1, ins, hds1, hins⟩
  step with PRFxN_spec hK ETA_RANDOMNESS_SIZE ins as ⟨outs, houts⟩
  step with sample_ring_element_cbd_loop_spec ETA ETA_RANDOMNESS_SIZE heta hR outs re0 as ⟨re, hre⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ (fun x => array_zeroize_ok _ u8_zeroize_ok x) _),
    bind_zeroize_ok (array_zeroize_ok _ (fun x => array_zeroize_ok _ u8_zeroize_ok x) _), WP.spec_ok]
  refine ⟨hds1, fun k hk => ?_⟩
  have := hre k hk
  rwa [houts k hk, hins k hk, hR] at this

/-- The portable `PRF` is SHAKE-256. -/
theorem PRF_spec (K LEN : Usize) (input : Slice Std.U8) :
    hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.PRF K LEN input
      ⦃ out => toByteArray out.val = Keccak.shake256 (toByteArray input.val) LEN.val ⦄ := by
  simp only [hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.PRF,
    hash_functions.portable.PRF, lift, bind_ok, Std.Array.to_slice_mut]
  obtain ⟨o, ho, hov⟩ := shake256_eq (Std.Array.repeat LEN 0#u8).to_slice input
  show WP.spec (do
    let s1 ← libcrux_sha3.portable.shake256 (Std.Array.repeat LEN 0#u8).to_slice input
    ok ((Std.Array.repeat LEN 0#u8).from_slice s1)) _
  rw [ho, bind_ok, WP.spec_ok]
  have hol : o.val.length = LEN.val := by
    have := congrArg ByteArray.size hov
    simp only [size_toByteArray] at this
    rw [this]; simp
  rw [Array.from_slice_val _ _ (by simpa using hol), hov]
  simp

/-! ## Sums of products under the inverse NTT -/

/-- A layer of the inverse NTT commutes with scaling. -/
theorem invLayer_smul (s : ℕ) (c : Coeff) (a : ℕ → Coeff) :
    invLayer s (fun m => c * a m) = fun m => c * invLayer s a m := by
  funext m; unfold invLayer; split <;> ring

/-- The inverse NTT commutes with scaling. -/
theorem invZ_smul (c : Coeff) (a : ℕ → Coeff) (n : ℕ) : invZ (fun m => c * a m) n = c * invZ a n := by
  unfold invZ
  simp only [invLayer_smul]

/-- **The model's dot product in the NTT domain**, coefficient by coefficient. -/
theorem dot_coeff {k : ℕ} (a b : TqVec k) (n : Fin polyBackend.degree) :
    polyBackend.coeff (concreteNTTRingOps.dot a b).coeffs n =
      ∑ j : Fin k, mulZ (LatticeCrypto.NTTCert.coeffAt (polyBackend.coeff (a.get j).coeffs))
        (LatticeCrypto.NTTCert.coeffAt (polyBackend.coeff (b.get j).coeffs)) n := by
  rw [LatticeCrypto.TransformOps.dot_eq_sum, coeff_tq_sum]
  exact Finset.sum_congr rfl fun j _ => multiplyNTTs_coeff (a.get j) (b.get j) n

/-- **`512 · invZ` of a sum of the crate's products is the model's `NTT⁻¹` of the dot product.** -/
theorem invNTT_dot_eq {k : ℕ} (row s : ℕ → Poly) (a b : TqVec k)
    (hrow : ∀ j < k, VBound (row j) 4096) (hs : ∀ j < k, VBound (s j) 4096)
    (ha : ∀ j (hj : j < k), ∀ m (hm : m < 256), coeffQ (row j) m = ((a.get ⟨j, hj⟩).coeffs).get ⟨m, hm⟩)
    (hb : ∀ j (hj : j < k), ∀ m (hm : m < 256), coeffQ (s j) m = ((b.get ⟨j, hj⟩).coeffs).get ⟨m, hm⟩)
    (n : ℕ) (hn : n < 256) :
    512 * invZ (rowSumQ row s k) n = (invNTT (concreteNTTRingOps.dot a b)).get ⟨n, hn⟩ := by
  have h1 : invZ (rowSumQ row s k) n =
      invZ (fun m => 169 * ∑ j ∈ Finset.range k, mulZ (coeffQ (row j)) (coeffQ (s j)) m) n :=
    invZ_congr (fun m hm => rowSumQ_eq hrow hs m hm) n hn
  have h2 : invZ (fun m => ∑ j ∈ Finset.range k, mulZ (coeffQ (row j)) (coeffQ (s j)) m) n =
      invZ (LatticeCrypto.NTTCert.coeffAt (polyBackend.coeff (concreteNTTRingOps.dot a b).coeffs)) n := by
    refine invZ_congr (fun m hm => ?_) n hn
    rw [LatticeCrypto.NTTCert.coeffAt, dite_eq_left (show m < polyBackend.degree from hm)]
    refine Eq.trans ?_ (dot_coeff a b ⟨m, hm⟩).symm
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => mulZ_congr (fun t ht => ?_) (fun t ht => ?_) hm
    · rw [ha j j.isLt t ht, LatticeCrypto.NTTCert.coeffAt, dite_eq_left (show t < polyBackend.degree from ht)]
      rfl
    · rw [hb j j.isLt t ht, LatticeCrypto.NTTCert.coeffAt, dite_eq_left (show t < polyBackend.degree from ht)]
      rfl
  rw [h1, invZ_smul, h2, ← mul_assoc, show (512 : Coeff) * 169 = 3303 by decide]
  exact (invNTT_coeff _ ⟨n, hn⟩).symm

/-! ## `encrypt_c1`: the vector `u` -/

/-- The model's `u = NTT⁻¹(Âᵀ ∘ NTT(y)) + e₁` for the coins `r`. -/
def uOf (k eta1 eta2 limit : ℕ) (rho coins : Seed32) : RqVec k :=
  concreteNTTRingOps.invNTTVec (concreteNTTRingOps.matTransposeVecMul (aHatOf k limit rho)
    (concreteNTTRingOps.nttVec (noiseOf k eta1 coins 0))) + noiseOf k eta2 coins k

/-- A coefficient of a sum of vectors of polynomials. -/
theorem rqVec_add_get {k : ℕ} (v w : RqVec k) (i : Fin k) (n : Fin 256) :
    ((v + w).get i).get n = (v.get i).get n + (w.get i).get n := by
  rw [show (v + w).get i = v.get i + w.get i from by simp [Vector.get_eq_getElem]]
  exact LatticeCrypto.NegacyclicRing.coeff_add coeffRing _ _ n

/-- Row `i` of the model's `u`, coefficient by coefficient. -/
theorem uOf_get (k eta1 eta2 limit : ℕ) (rho coins : Seed32) (i : Fin k) (n : Fin 256) :
    ((uOf k eta1 eta2 limit rho coins).get i).get n =
      (invNTT (concreteNTTRingOps.dot ((LatticeCrypto.TransformOps.transpose (aHatOf k limit rho)).get i)
        (concreteNTTRingOps.nttVec (noiseOf k eta1 coins 0)))).get n +
      (samplePolyCBD eta2 (Keccak.shake256 ((ofVector coins).push (k + i.val).toUInt8) (64 * eta2))).get n := by
  unfold uOf
  refine (rqVec_add_get _ _ i n).trans ?_
  simp only [LatticeCrypto.TransformOps.invNTTVec, LatticeCrypto.TransformOps.unhatVec_get,
    LatticeCrypto.TransformOps.matTransposeVecMul, Vector.get_map]
  congr 1
  simp only [noiseOf, Vector.get_ofFn, samplePRF]

/-- **`encrypt_c1`**: `NTT(y)`, `e₂` and the bytes `ByteEncode_du (Compress_du u)` of the model's
`K-PKE.Encrypt` for the coins `r`, given the matrix sampled untransposed. -/
theorem encrypt_c1_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (C1_LEN du BLOCK_LEN ETA1 ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE : Usize)
    (hdu : du.val = 10 ∨ du.val = 11) (hB : BLOCK_LEN.val = 32 * du.val) (hC1 : C1_LEN.val = K.val * (32 * du.val))
    (heta1 : ETA1.val = 2 ∨ ETA1.val = 3) (hR1 : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val)
    (heta2 : ETA2.val = 2 ∨ ETA2.val = 3) (hR2 : ETA2_RANDOMNESS_SIZE.val = 64 * ETA2.val)
    (randomness : Slice Std.U8) (hr : randomness.length = 32) (coins : Seed32)
    (hcoins : ∀ t (ht : t < 32), toUInt8 (randomness.val[t]!) = coins.get ⟨t, ht⟩)
    (limit : ℕ) (rho : Seed32) (matrix : Std.Array (Std.Array Poly K) K)
    (hA : ∀ r < K.val, ∀ c < K.val, SampledAs limit (entrySeed rho r c) ((matrix[r]!)[c]!))
    (ct : Slice Std.U8) (hct : ct.length = C1_LEN.val) :
    ind_cpa.encrypt_c1 C1_LEN du BLOCK_LEN ETA1 ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE portableOps
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) randomness matrix ct
      ⦃ p => (∀ k < K.val, NoiseNtt ETA1.val (Keccak.shake256 ((ofVector coins).push k.toUInt8) (64 * ETA1.val))
          (p.1.1[k]!)) ∧
        CbdAs ETA2.val (Keccak.shake256 ((ofVector coins).push (2 * K.val).toUInt8) (64 * ETA2.val)) p.1.2 ∧
        p.2.length = C1_LEN.val ∧
        toByteArray p.2.val = byteEncodeVec du.val (compressVec du.val (uOf K.val ETA1.val ETA2.val limit rho coins)) ⦄ := by
  unfold ind_cpa.encrypt_c1
  step with into_padded_array_spec 33#usize randomness (by simp [hr]) as ⟨prf, hprf⟩
  have hprfl : prf.val.length = 33 := by simp
  have hsigP : ∀ t (ht : t < 32), toUInt8 (prf.val[t]!) = coins.get ⟨t, ht⟩ := by
    intro t ht
    have hrl : randomness.val.length = 32 := hr
    rw [hprf, getElem!_append_left'' _ _ _ (by omega), hcoins t ht]
  step with core.array.from_fn.spec_stateless_getElem! K
      (ind_cpa.encrypt_c1.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement C1_LEN du BLOCK_LEN
        ETA1 ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE portableOps
        (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)) ()
      (fun _ _ => True) (fun i _ => by
        simp only [ind_cpa.encrypt_c1.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement.call_mut]
        step with poly_zero_spec as ⟨z, _⟩) as ⟨r0, hr0⟩
  step with sample_vector_cbd_then_ntt_spec hK ETA1 ETA1_RANDOMNESS_SIZE heta1 hR1 r0 prf 0#u8
    (by simp; omega) as ⟨ds, rv, hds, hrv⟩
  step with core.array.from_fn.spec_stateless_getElem! K
      (ind_cpa.encrypt_c1.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement C1_LEN du BLOCK_LEN
        ETA1 ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE portableOps
        (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)) ()
      (fun _ _ => True) (fun i _ => by
        simp only [ind_cpa.encrypt_c1.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement.call_mut]
        step with poly_zero_spec as ⟨z, _⟩) as ⟨e0, he0⟩
  have hdsK : ds.val = K.val := by simpa using hds
  step with sample_ring_element_cbd_spec hK ETA2 ETA2_RANDOMNESS_SIZE heta2 hR2 e0 prf ds
    (by rw [hdsK]; omega) as ⟨ds1, e1, hds1, he1⟩
  step with Std.Array.update_spec prf 32#usize ds1 (by simp) as ⟨prf1, hprf1⟩
  simp only [lift, bind_ok]
  step with PRF_spec K ETA2_RANDOMNESS_SIZE prf1.to_slice as ⟨out2, hout2⟩
  step with sample_from_binomial_distribution_spec ETA2 heta2 out2.to_slice (by simp [hR2]) as ⟨e2, he2b, he2⟩
  have hAb : ∀ i < K.val, ∀ j < K.val, VBound ((matrix[i]!)[j]!) 4096 := fun i hi j hj => by
    obtain ⟨_, _, hp⟩ := hA i hi j hj
    exact vBound_of_coeffZ _ _ fun n hn => ⟨by linarith [(hp n hn).2.1], by linarith [(hp n hn).2.2]⟩
  step with compute_vector_u_spec K (by omega) matrix rv e1 hAb (fun j hj => (hrv j hj).1.mono (by norm_num))
    (fun i hi => (he1 i hi).1.mono (by norm_num)) as ⟨u, hu⟩
  step with compress_then_serialize_u_spec C1_LEN du BLOCK_LEN hdu hB hC1 u
    (fun p hp => (hu p hp).1.mono (by norm_num)) ct hct as ⟨c1, hc1l, hc1⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ poly_zeroize_ok _),
    bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ poly_zeroize_ok _),
    WP.spec_ok]
  have hrv' : ∀ j < K.val, NoiseNtt ETA1.val (Keccak.shake256 ((ofVector coins).push j.toUInt8) (64 * ETA1.val))
      (rv[j]!) := fun j hj => by
    have := hrv j hj
    rwa [prfBytes_eq prf.val hprfl coins hsigP, Nat.zero_add] at this
  have he1' : ∀ j < K.val, CbdAs ETA2.val
      (Keccak.shake256 ((ofVector coins).push (K.val + j).toUInt8) (64 * ETA2.val)) (e1[j]!) := fun j hj => by
    have := he1 j hj
    rwa [prfBytes_eq prf.val hprfl coins hsigP, hdsK] at this
  refine ⟨hrv', ⟨he2b, fun n hn => ?_⟩, hc1l, ?_⟩
  · rw [he2 n hn, show out2.to_slice.val = out2.val by simp [Std.Array.to_slice], hout2, hprf1, hR2,
      show (prf.set 32#usize ds1).to_slice.val = prf.val.set 32 ds1 by simp [Std.Array.to_slice, Std.Array.set],
      u8_eq_byteOf ds1, hds1, hdsK, prfBytes_eq prf.val hprfl coins hsigP, two_mul]
  · refine compressed_eq_byteEncodeVec du.val (by omega) (by omega) u _ (fun p hp n hn => ?_) c1.val
      (by rw [show c1.val.length = c1.length from rfl, hc1l, hC1]) hc1
    rw [(hu p hp).2 n hn]
    refine Eq.trans ?_ (uOf_get _ _ _ _ _ _ ⟨p, hp⟩ ⟨n, hn⟩).symm
    refine congrArg₂ (· + ·) ?_ ?_
    · refine invNTT_dot_eq _ _ _ _ (fun j hj => hAb p hp j hj) (fun j hj => (hrv j hj).1.mono (by norm_num))
        (fun j hj m hm => ?_) (fun j hj m hm => ?_) n hn
      · obtain ⟨q, hq1, hq2⟩ := hA p hp j hj
        simp only [LatticeCrypto.TransformOps.transpose, aHatOf, Vector.get_ofFn, hq1, Option.getD_some]
        exact (hq2 m hm).1
      · simp only [LatticeCrypto.TransformOps.nttVec, LatticeCrypto.TransformOps.hatVec_get, noiseOf,
          Vector.get_ofFn, samplePRF, Nat.zero_add]
        exact (hrv' j hj).2 m hm
    · exact (he1' p hp).2 n hn

/-! ## Decoding and decompression -/

/-- Coefficient `n` the crate decoded from `d`-bit bytes is the model's `ByteDecode_d`. -/
theorem decodedAt_byteDecode (d : ℕ) (b : List Std.U8) (hb : 32 * d ≤ b.length) (n : ℕ) (hn : n < 256)
    (N : ℤ) (h : DecodedAt d b n N) : (byteDecode d (toByteArray b)).get ⟨n, hn⟩ = (N.toNat : Coeff) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hN : N.toNat < 2 ^ d := by
    have h3 : ((N.toNat : ℕ) : ℤ) < ((2 ^ d : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast h3
  refine byteDecode_get d _ (by rw [size_toByteArray]; omega) n hn N.toNat hN fun k hk => ?_
  have hlt : (d * n + k) / 8 < b.length := by
    have : d * n + k < d * 256 := by nlinarith
    omega
  rw [getElem!_toByteArray _ _ hlt, toNat_testBit_toUInt8]
  exact h2 k hk

/-- The model's `Decompress_d` of a small number is `decompressNat`. -/
theorem decompress_natCast (d N : ℕ) (hN : N < 3329) : decompress d (N : Coeff) = (decompressNat d N : Coeff) := by
  show ((((N : Coeff).val * 3329 + (1 <<< (d - 1))) / (1 <<< d) : ℕ) : Coeff) = _
  rw [ZMod.val_natCast]
  show (((N % 3329 * 3329 + (1 <<< (d - 1))) / (1 <<< d) : ℕ) : Coeff) = _
  rw [Nat.mod_eq_of_lt hN, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
  rfl

/-- **A decoded and decompressed coefficient** is the model's `Decompress_d (ByteDecode_d b)`. -/
theorem decompressed_coeffQ (d : ℕ) (hd : d ≤ 11) (b : List Std.U8) (hb : 32 * d ≤ b.length) (re : Poly)
    (n : ℕ) (hn : n < 256)
    (h : ∃ N, DecodedAt d b n N ∧ coeffZ re n = (decompressNat d N.toNat : ℤ)) :
    coeffQ re n = (decompressPoly d (byteDecode d (toByteArray b))).get ⟨n, hn⟩ := by
  obtain ⟨N, hN, hc⟩ := h
  have hlt : N.toNat < 3329 := by
    have := hN.2.1
    have : (2 : ℤ) ^ d ≤ 2 ^ 11 := pow_le_pow_right₀ (by norm_num) hd
    omega
  refine Eq.trans ?_ (Vector.get_map (f := decompress d) (byteDecode d (toByteArray b) : Vector Coeff ringDegree)
    ⟨n, hn⟩).symm
  rw [decodedAt_byteDecode d b hb n hn N hN, decompress_natCast d _ hlt, coeffQ, hc]
  push_cast
  rfl

/-! ## `encrypt_c2`: the polynomial `v` -/

/-- A coefficient of a sum of polynomials. -/
theorem rq_add_get (f g : Rq) (n : Fin 256) : (f + g).get n = f.get n + g.get n :=
  LatticeCrypto.NegacyclicRing.coeff_add coeffRing f g n

/-- **`encrypt_c2`**: the bytes `ByteEncode_dv (Compress_dv (NTT⁻¹(t̂ᵀ ∘ ŷ) + e₂ + μ))` of the model,
with `μ = Decompress₁ (ByteDecode₁ m)`. -/
theorem encrypt_c2_spec {K : Usize} (hK : K.val ≤ 4) (dv C2_LEN : Usize) (hdv : dv.val = 4 ∨ dv.val = 5)
    (t r : Std.Array Poly K) (e2 : Poly) (msg : Std.Array Std.U8 32#usize)
    (tHat yHat : TqVec K.val) (e2m : Rq)
    (ht : ∀ j < K.val, VBound (t[j]!) 4096) (hr : ∀ j < K.val, VBound (r[j]!) 4096)
    (htq : ∀ j (hj : j < K.val), ∀ m (hm : m < 256), coeffQ (t[j]!) m = ((tHat.get ⟨j, hj⟩).coeffs).get ⟨m, hm⟩)
    (hrq : ∀ j (hj : j < K.val), ∀ m (hm : m < 256), coeffQ (r[j]!) m = ((yHat.get ⟨j, hj⟩).coeffs).get ⟨m, hm⟩)
    (he2 : VBound e2 3) (he2q : ∀ n (hn : n < 256), coeffQ e2 n = e2m.get ⟨n, hn⟩)
    (ct : Slice Std.U8) (hct : ct.length = 32 * dv.val) :
    ind_cpa.encrypt_c2 dv C2_LEN portableOps t r e2 msg ct ⦃ c => c.length = 32 * dv.val ∧
      toByteArray c.val = byteEncode dv.val (compressPoly dv.val
        (invNTT (concreteNTTRingOps.dot tHat yHat) + e2m + decompressPoly 1 (byteDecode 1 (toByteArray msg.val)))) ⦄ := by
  unfold ind_cpa.encrypt_c2
  step with deserialize_then_decompress_message_spec msg as ⟨m, hm⟩
  have hmb : ∀ n < 256, 0 ≤ coeffZ m n ∧ coeffZ m n ≤ 3329 := fun n hn => by
    obtain ⟨N, hN, hc⟩ := hm n hn
    have := decompressNat_le N.toNat 1 le_rfl (by have := hN.2.1; omega)
    omega
  have hem : ∀ r < 16, ∀ l < 16, -29128 ≤ vecZ e2 r l + vecZ m r l ∧ vecZ e2 r l + vecZ m r l ≤ 29128 := by
    intro r' hr' l hl
    have h1 := hmb (16 * r' + l) (by omega)
    have e1 : (16 * r' + l) / 16 = r' := by omega
    have e2' : (16 * r' + l) % 16 = l := by omega
    simp only [coeffZ, e1, e2'] at h1
    have h2 := he2 r' hr' l hl
    simp only [vecZ] at h2 ⊢
    omega
  step with compute_ring_element_v_spec K hK t r e2 m ht hr hem as ⟨v, hvb, hv⟩
  step with compress_then_serialize_ring_element_v_spec K dv C2_LEN hdv v (hvb.mono (by norm_num)) ct hct
    as ⟨c, hcl, hc⟩
  rw [bind_zeroize_ok (poly_zeroize_ok _), bind_zeroize_ok (poly_zeroize_ok _), WP.spec_ok]
  refine ⟨hcl, ?_⟩
  have hlen : c.val.length = 32 * dv.val := hcl
  have := compressed_eq_byteEncode dv.val (by omega) (by omega) v
    (invNTT (concreteNTTRingOps.dot tHat yHat) + e2m + decompressPoly 1 (byteDecode 1 (toByteArray msg.val)))
    (fun n hn => ?_) c.val 0 (by omega) hc
  · rwa [List.drop_zero, List.take_of_length_le (by omega)] at this
  · refine (hv n hn).trans (Eq.trans ?_ (rq_add_get _ _ ⟨n, hn⟩).symm)
    refine Eq.trans ?_ (congrArg (· + _) (rq_add_get _ _ ⟨n, hn⟩).symm)
    rw [add_assoc, invNTT_dot_eq _ _ tHat yHat ht hr htq hrq n hn, he2q n hn,
      decompressed_coeffQ 1 (by norm_num) msg.val (by simp) m n hn (hm n hn)]
    rfl

/-! ## Unpacking the public key -/

/-- Polynomial `p` of the crate's vector is polynomial `p` of the model's `ByteDecode₁₂` of `bytes`,
with its numbers in `[0, q)`. -/
def DecodedVecAt (bytes : ByteArray) (k p : ℕ) (hp : p < k) (re : Poly) : Prop :=
  ∀ n (hn : n < 256), coeffQ re n = ((byteDecode12Vec k bytes)[p]'hp).coeffs.get ⟨n, hn⟩ ∧
    0 ≤ coeffZ re n ∧ coeffZ re n < 3329

/-- A coefficient read by `deserialize_to_reduced_ring_element` from chunk `p` of a key. -/
theorem decodedVecAt_of {k p : ℕ} (hp : p < k) (pk : List Std.U8) (hpk : 384 * k ≤ pk.length) (re : Poly)
    (h : ∀ n < 256, ∃ N, DecodedAt 12 ((pk.drop (384 * p)).take 384) n N ∧
      coeffZ re n = if 3329 ≤ N then N - 3329 else N) :
    DecodedVecAt (toByteArray (pk.take (384 * k))) k p hp re := by
  intro n hn
  obtain ⟨N, ⟨h0, h1, h2⟩, hc⟩ := h n hn
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M := ⟨N.toNat, by omega⟩
  have hN : (M : ℤ).toNat < 4096 := by omega
  have hval : (byteDecode12Vec k (toByteArray (pk.take (384 * k))))[p].coeffs.get ⟨n, hn⟩ = ((M : ℤ).toNat : Coeff) := by
    refine byteDecode12Vec_get k _ p hp n hn (M : ℤ).toNat hN fun t ht => ?_
    have hlt : (12 * n + t) / 8 < 384 := by omega
    have hlt' : 384 * p + (12 * n + t) / 8 < 384 * k := by omega
    rw [getElem!_toByteArray _ _ (by simp; omega), toNat_testBit_toUInt8, h2 t ht,
      getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
    simp only [List.getElem_take, List.getElem_drop]
  refine ⟨?_, by split at hc <;> omega, by split at hc <;> omega⟩
  rw [hval, coeffQ, hc, Int.toNat_natCast]
  split
  · rw [Int.cast_sub]
    push_cast
    rw [show (3329 : Coeff) = 0 from rfl, sub_zero]
  · push_cast
    rfl

/-- **`deserialize_ring_elements_reduced`** of `384 k` bytes: the model's `ByteDecode₁₂`. -/
theorem deserialize_ring_elements_reduced_spec {K : Usize} (hK : K.val ≤ 4) (pk : Slice Std.U8)
    (hpk : pk.length = 384 * K.val) (re0 : Std.Array Poly K) :
    serialize.deserialize_ring_elements_reduced portableOps pk re0 ⦃ r =>
      ∀ p (hp : p < K.val), DecodedVecAt (toByteArray pk.val) K.val p hp (r[p]!) ⦄ := by
  unfold serialize.deserialize_ring_elements_reduced serialize.deserialize_ring_elements_reduced_loop
  step with bytes_per_ring_element_spec as ⟨c, hc384⟩
  step with chunks_exact_spec pk c (by omega) as ⟨ce, hlen, hce⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have hlenK : ce.chunks.length = K.val := by rw [hlen, hpk, hc384]; simp
  have hpk' : pk.val.length = 384 * K.val := hpk
  have htake : pk.val.take (384 * K.val) = pk.val := List.take_of_length_le (by omega)
  refine chunk_loop_spec _ ce.chunks ce.remainder
    (fun j re => ∀ p (hp : p < K.val), p < j → DecodedVecAt (toByteArray pk.val) K.val p hp (re[p]!)) _ ?_ ?_ re0
    (fun _ _ h => absurd h (Nat.not_lt_zero _))
  · intro j re hj hinv
    rw [hlenK] at hj
    simp only [serialize.deserialize_ring_elements_reduced_loop.body]
    step with chunk_next_lt as ⟨o, it, j', hj', ho, hit⟩
    subst ho hit
    have hc := hce j.val (by omega)
    rw [hc384] at hc
    step with deserialize_to_reduced_ring_element_spec (ce.chunks[j.val]!) (by
      simp only [Slice.length, hc, List.length_take, List.length_drop]; omega) as ⟨pre, hpre⟩
    step with Std.Array.update_spec re j pre (by simpa using hj) as ⟨a, ha⟩
    refine ⟨j', a, hj', fun p hp hpj => ?_, rfl⟩
    subst ha
    by_cases hpj' : p = j.val
    · subst hpj'
      rw [Std.Array.getElem!_Nat_set_eq _ _ _ _ (by simpa using hj)]
      have := decodedVecAt_of hp pk.val (by omega) pre (fun n hn => by rw [← hc]; exact hpre n hn)
      rwa [htake] at this
    · rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hpj')]
      exact hinv p hp (by omega)
  · intro j re hj hinv
    have hb : serialize.deserialize_ring_elements_reduced_loop.body portableOps
        (chunkAt ce.chunks ce.remainder j) re = ok (done re) := by
      simp only [serialize.deserialize_ring_elements_reduced_loop.body]
      rw [chunk_next_ge _ _ _ (by omega)]
      simp
    rw [hb, WP.spec_ok]
    exact ⟨re, rfl, fun p hp => hinv p hp (by omega)⟩

/-- **`build_unpacked_public_key`**: `t̂` is the model's `ByteDecode₁₂` of the first `384 k` bytes, and
entry `(r, c)` of the matrix is `SampleNTT (ρ ‖ r ‖ c)`, with `ρ` the last 32 bytes. -/
theorem build_unpacked_public_key_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (T_AS_NTT_ENCODED_SIZE : Usize) (hT : T_AS_NTT_ENCODED_SIZE.val = 384 * K.val) (pk : Slice Std.U8)
    (hpk : pk.length = 384 * K.val + 32) (rho : Seed32)
    (hrho : ∀ t (ht : t < 32), toUInt8 (pk.val[384 * K.val + t]!) = rho.get ⟨t, ht⟩) (limit : ℕ)
    (hlim : ∀ a < K.val, ∀ b < K.val, (sampleNTTWithin limit (entrySeed rho a b)).isSome) :
    ind_cpa.build_unpacked_public_key T_AS_NTT_ENCODED_SIZE portableOps
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) pk ⦃ u =>
      (∀ p (hp : p < K.val), DecodedVecAt (toByteArray (pk.val.take (384 * K.val))) K.val p hp (u.t_as_ntt[p]!)) ∧
      ∀ r < K.val, ∀ c < K.val, SampledAs limit (entrySeed rho r c) ((u.A[r]!)[c]!) ⦄ := by
  unfold ind_cpa.build_unpacked_public_key ind_cpa.build_unpacked_public_key_mut
    ind_cpa.unpacked.IndCpaPublicKeyUnpacked.Insts.CoreDefaultDefault.default
  step with poly_zero_spec as ⟨z, _⟩
  have hpkl : pk.val.length = 384 * K.val + 32 := hpk
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ pk (by show T_AS_NTT_ENCODED_SIZE.val ≤ pk.length; omega) as ⟨s, hs, hsl⟩
  step with deserialize_ring_elements_reduced_spec (K := K) (by omega) s (by rw [hsl]; exact hT) _ as ⟨t, ht⟩
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ pk (by show T_AS_NTT_ENCODED_SIZE.val ≤ pk.length; omega) as ⟨sd, hsd, hsdl⟩
  step with into_padded_array_spec 34#usize sd (by rw [hsdl]; simp; omega) as ⟨seed, hseed⟩
  have hrho' : ∀ t (ht : t < 32), toUInt8 (seed.val[t]!) = rho.get ⟨t, ht⟩ := by
    intro t ht
    have hsdl' : sd.val.length = 32 := by rw [show sd.val.length = sd.length from rfl, hsdl]; simp; omega
    rw [hseed, getElem!_append_left'' _ _ _ (by omega), hsd, List.getElem!_drop, hT]
    exact hrho t ht
  step with sample_matrix_A_eq hK _ seed rho hrho' false limit hlim as ⟨A, hA⟩
  refine ⟨fun p hp => ?_, fun r hr c hc => by simpa [rowIndex, sampleIndex] using hA r hr c hc⟩
  have := ht p hp
  rwa [hs, List.slice, Nat.sub_zero, List.drop_zero, hT] at this

/-! ## The whole encryption -/

/-- Writing `a` at the start of a longer list. -/
theorem setSlice!_zero (l a : List Std.U8) (h : a.length ≤ l.length) : l.setSlice! 0 a = a ++ l.drop a.length := by
  simp [List.setSlice!, Nat.min_eq_left h]

/-- Writing `b` over the rest of `a ++ r`, of the same length. -/
theorem setSlice!_append_same (a r b : List Std.U8) (h : b.length = r.length) : (a ++ r).setSlice! a.length b = a ++ b := by
  simp [List.setSlice!, h]

/-- The model's ciphertext bytes `ByteEncode_du (Compress_du u) ‖ ByteEncode_dv (Compress_dv v)` of
`K-PKE.Encrypt`, for the key's `t̂` decoded from `tBytes`, its matrix from `ρ`, the message and coins. -/
def cipherOf (k du dv eta1 eta2 limit : ℕ) (tBytes : ByteArray) (rho coins : Seed32) (msg : ByteArray) :
    ByteArray :=
  byteEncodeVec du (compressVec du (uOf k eta1 eta2 limit rho coins)) ++
    byteEncode dv (compressPoly dv (invNTT (concreteNTTRingOps.dot (byteDecode12Vec k tBytes)
      (concreteNTTRingOps.nttVec (noiseOf k eta1 coins 0))) +
      samplePolyCBD eta2 (Keccak.shake256 ((ofVector coins).push (2 * k).toUInt8) (64 * eta2)) +
      decompressPoly 1 (byteDecode 1 msg)))

/-- **`encrypt_unpacked`**: the ciphertext bytes of the model, `cipherOf`, given the unpacked key. -/
theorem encrypt_unpacked_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (CIPHERTEXT_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1 ETA1_RANDOMNESS_SIZE ETA2
      ETA2_RANDOMNESS_SIZE : Usize)
    (hdu : du.val = 10 ∨ du.val = 11) (hdv : dv.val = 4 ∨ dv.val = 5) (hB : BLOCK_LEN.val = 32 * du.val)
    (hC1 : C1_LEN.val = K.val * (32 * du.val)) (hC2 : C2_LEN.val = 32 * dv.val)
    (hCT : CIPHERTEXT_SIZE.val = C1_LEN.val + C2_LEN.val)
    (heta1 : ETA1.val = 2 ∨ ETA1.val = 3) (hR1 : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val)
    (heta2 : ETA2.val = 2 ∨ ETA2.val = 3) (hR2 : ETA2_RANDOMNESS_SIZE.val = 64 * ETA2.val)
    (pk : ind_cpa.unpacked.IndCpaPublicKeyUnpacked PV K) (tBytes : ByteArray) (rho : Seed32) (limit : ℕ)
    (ht : ∀ p (hp : p < K.val), DecodedVecAt tBytes K.val p hp (pk.t_as_ntt[p]!))
    (hA : ∀ r < K.val, ∀ c < K.val, SampledAs limit (entrySeed rho r c) ((pk.A[r]!)[c]!))
    (msg : Std.Array Std.U8 32#usize) (randomness : Slice Std.U8) (hr : randomness.length = 32) (coins : Seed32)
    (hcoins : ∀ t (ht : t < 32), toUInt8 (randomness.val[t]!) = coins.get ⟨t, ht⟩) :
    ind_cpa.encrypt_unpacked CIPHERTEXT_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1
      ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE portableOps
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) pk msg randomness
      ⦃ c => toByteArray c.val = cipherOf K.val du.val dv.val ETA1.val ETA2.val limit tBytes rho coins
        (toByteArray msg.val) ⦄ := by
  unfold ind_cpa.encrypt_unpacked
  step with Std.Array.index_mut_SliceIndexRangeUsizeSlice.step (Std.Array.repeat CIPHERTEXT_SIZE 0#u8) ⟨0#usize, C1_LEN⟩ (by simp)
    (by show C1_LEN.val ≤ CIPHERTEXT_SIZE.val; omega) as ⟨s, back, hs, hsl, hback⟩
  step with encrypt_c1_spec hK C1_LEN du BLOCK_LEN ETA1 ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE hdu hB hC1
    heta1 hR1 heta2 hR2 randomness hr coins hcoins limit rho pk.A hA s (by rw [hsl]; simp) as ⟨rv, e2, c1, hrv, he2, hc1l, hc1⟩
  have hrep : (Std.Array.repeat CIPHERTEXT_SIZE 0#u8).val.length = C1_LEN.val + C2_LEN.val := by simp [hCT]
  have hb1 : (back c1).val = c1.val ++ (Std.Array.repeat CIPHERTEXT_SIZE 0#u8).val.drop C1_LEN.val := by
    rw [hback, setSlice!_zero _ _ (by rw [show c1.val.length = c1.length from rfl, hc1l, hrep]; omega),
      show c1.val.length = C1_LEN.val from hc1l]
  step with Std.Array.index_mut_SliceIndexRangeFromUsizeSlice (back c1) ⟨C1_LEN⟩
    (by show C1_LEN.val ≤ CIPHERTEXT_SIZE.val; omega) as ⟨s2, back2, hs2, hs2l, hback2⟩
  have htb : ∀ j < K.val, VBound (pk.t_as_ntt[j]!) 4096 := fun j hj =>
    vBound_of_coeffZ _ _ fun n hn => ⟨by linarith [(ht j hj n hn).2.1], by linarith [(ht j hj n hn).2.2]⟩
  step with encrypt_c2_spec (K := K) (by omega) dv C2_LEN hdv pk.t_as_ntt rv e2 msg
    (byteDecode12Vec K.val tBytes) (concreteNTTRingOps.nttVec (noiseOf K.val ETA1.val coins 0))
    (samplePolyCBD ETA2.val (Keccak.shake256 ((ofVector coins).push (2 * K.val).toUInt8) (64 * ETA2.val)))
    htb (fun j hj => (hrv j hj).1.mono (by norm_num))
    (fun j hj m hm => (ht j hj m hm).1)
    (fun j hj m hm => by
      simp only [LatticeCrypto.TransformOps.nttVec, LatticeCrypto.TransformOps.hatVec_get, noiseOf,
        Vector.get_ofFn, samplePRF, Nat.zero_add]
      exact (hrv j hj).2 m hm)
    he2.1 he2.2 s2 (by rw [hs2l, hCT, hC2]; simp) as ⟨c2, hc2l, hc2⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ poly_zeroize_ok _), bind_zeroize_ok (poly_zeroize_ok _), WP.spec_ok]
  have hc1l' : c1.val.length = C1_LEN.val := hc1l
  rw [hback2, hb1, ← hc1l', setSlice!_append_same _ _ _ (by
    rw [show c2.val.length = c2.length from rfl, hc2l, List.length_drop, hrep, hc1l']; omega)]
  unfold cipherOf
  rw [← hc1, ← hc2]
  apply ByteArray.ext
  simp [toByteArray]

/-- **`encrypt`**: from the public key's bytes `ByteEncode₁₂ (t̂) ‖ ρ`, the message and the coins, the
crate writes the model's ciphertext bytes `cipherOf`. -/
theorem encrypt_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (CIPHERTEXT_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1 ETA1_RANDOMNESS_SIZE ETA2
      ETA2_RANDOMNESS_SIZE : Usize)
    (hT : T_AS_NTT_ENCODED_SIZE.val = 384 * K.val)
    (hdu : du.val = 10 ∨ du.val = 11) (hdv : dv.val = 4 ∨ dv.val = 5) (hB : BLOCK_LEN.val = 32 * du.val)
    (hC1 : C1_LEN.val = K.val * (32 * du.val)) (hC2 : C2_LEN.val = 32 * dv.val)
    (hCT : CIPHERTEXT_SIZE.val = C1_LEN.val + C2_LEN.val)
    (heta1 : ETA1.val = 2 ∨ ETA1.val = 3) (hR1 : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val)
    (heta2 : ETA2.val = 2 ∨ ETA2.val = 3) (hR2 : ETA2_RANDOMNESS_SIZE.val = 64 * ETA2.val)
    (pk : Slice Std.U8) (hpk : pk.length = 384 * K.val + 32) (rho : Seed32)
    (hrho : ∀ t (ht : t < 32), toUInt8 (pk.val[384 * K.val + t]!) = rho.get ⟨t, ht⟩) (limit : ℕ)
    (hlim : ∀ a < K.val, ∀ b < K.val, (sampleNTTWithin limit (entrySeed rho a b)).isSome)
    (msg : Std.Array Std.U8 32#usize) (randomness : Slice Std.U8) (hr : randomness.length = 32) (coins : Seed32)
    (hcoins : ∀ t (ht : t < 32), toUInt8 (randomness.val[t]!) = coins.get ⟨t, ht⟩) :
    ind_cpa.encrypt CIPHERTEXT_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1
      ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE portableOps
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) pk msg randomness
      ⦃ c => toByteArray c.val = cipherOf K.val du.val dv.val ETA1.val ETA2.val limit
        (toByteArray (pk.val.take (384 * K.val))) rho coins (toByteArray msg.val) ⦄ := by
  unfold ind_cpa.encrypt
  step with build_unpacked_public_key_spec hK T_AS_NTT_ENCODED_SIZE hT pk hpk rho hrho limit hlim as ⟨u, hut, huA⟩
  exact encrypt_unpacked_spec hK CIPHERTEXT_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1
    ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE hdu hdv hB hC1 hC2 hCT heta1 hR1 heta2 hR2 u _ rho limit hut huA
    msg randomness hr coins hcoins

end Bridge.MlKem
