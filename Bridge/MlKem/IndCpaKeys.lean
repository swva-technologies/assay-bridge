module

public import Bridge.MlKem.SampleMatrix
public import Bridge.MlKem.Encode
public import Bridge.MlKem.EncodingBits
import all LatticeCrypto.MLKEM.Concrete.Encoding

/-!
# Serializing IND-CPA keys in `libcrux-ml-kem`

* `serialize_vector_spec`: the bits of the `K` polynomials' 12-bit encodings (`EncodedVec`);
* `encodedVec_eq`: those bytes are the model's `ByteEncode₁₂` of the vector;
* `serialize_public_key_spec`, `serialize_unpacked_secret_key_spec`: the encoded public key
  `t̂ ‖ ρ` and secret key `ŝ`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
namespace Bridge.MlKem
open libcrux_ml_kem Bridge.Keccak VCVio.Algorithms Bridge.Refine

/-- A ring element takes 384 bytes. -/
theorem bytes_per_ring_element_spec : constants.BYTES_PER_RING_ELEMENT ⦃ n => n.val = 384 ⦄ := by
  unfold constants.BYTES_PER_RING_ELEMENT constants.BITS_PER_RING_ELEMENT constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

/-- A vector of `K ≤ 4` ring elements takes `384 K` bytes. -/
theorem ranked_bytes_spec (K : Usize) (hK : K.val ≤ 4) :
    constants.ranked_bytes_per_ring_element K ⦃ n => n.val = 384 * K.val ⦄ := by
  -- `384 K` does not overflow because `K ≤ 4`, which `step*` finds in the context.
  have _ := hK
  unfold constants.ranked_bytes_per_ring_element constants.BITS_PER_RING_ELEMENT
    constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

/-- The bits of the 12-bit encoding of polynomial `p` of a vector, at byte `384 p + k`. -/
def EncodedVec {K : Usize} (key : Std.Array Poly K) (out : List Std.U8) : Prop :=
  ∀ p < K.val, ∀ k < 384, ∀ j < 8,
    out[384 * p + k]!.bv.getLsbD j = (unsignedZ (key[p]!) ((8 * k + j) / 12)).testBit ((8 * k + j) % 12)

/-- `serialize_vector` writes the 12-bit encodings of the `K` polynomials, one after another. -/
theorem serialize_vector_spec {K : Usize} (hK : K.val ≤ 4) (key : Std.Array Poly K)
    (hkey : ∀ p < K.val, VBound (key[p]!) 3328) (out : Slice Std.U8) (hout : out.length = 384 * K.val) :
    ind_cpa.serialize_vector portableOps key out ⦃ r => r.length = 384 * K.val ∧ EncodedVec key r.val ⦄ := by
  unfold ind_cpa.serialize_vector ind_cpa.serialize_vector_loop
  simp only [SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  rw [show (⟨⟨Slice.from key.val (by scalar_tac), 0⟩, 0#usize⟩ : core.iter.adapters.enumerate.Enumerate _) =
    enumAt key.to_slice 0#usize from rfl]
  refine enum_loop_spec _ key.to_slice (fun j o => o.length = 384 * K.val ∧ ∀ p < j, ∀ k < 384, ∀ b < 8,
    o.val[384 * p + k]!.bv.getLsbD b = (unsignedZ (key[p]!) ((8 * k + b) / 12)).testBit ((8 * k + b) % 12))
    _ ?_ ?_ out ⟨hout, fun p hp => absurd hp (by omega)⟩
  · intro j o hj ⟨hlen, hinv⟩
    have hjK : j.val < K.val := by simpa using hj
    simp only [ind_cpa.serialize_vector_loop.body]
    step with enum_next_lt key.to_slice j hj as ⟨o1, it, j', hj', ho, hit⟩
    subst ho hit
    simp only
    step with bytes_per_ring_element_spec as ⟨c, hc⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hmut := index_mut_range o i2 i4 (by rw [hi2, hi4, hi3, hc]; omega)
      (by rw [hi4, hi3, hc]; simp only [Slice.length] at hlen; rw [hlen]; nlinarith)
    simp only [core.slice.index.Slice.index_mut] at hmut
    rw [hmut]
    simp only [bind_ok]
    have hre : VBound (key.to_slice.val[j.val]!) 3328 := by
      simpa [Array.getElem!_Nat_eq] using hkey j.val hjK
    step with serialize_uncompressed_ring_element_spec _ hre as ⟨a, ha⟩
    have hol : o.val.length = 384 * K.val := hlen
    have hi2' : i2.val = 384 * j.val := by rw [hi2, hc]; ring
    have hi4' : i4.val = 384 * j.val + 384 := by rw [hi4, hi3, hc]; ring
    simp only [lift, bind_ok]
    rw [copy_from_slice_eq _ _ _ (by simp [List.slice, hi2', hi4', hol]; omega)]
    simp only [bind_ok, WP.spec_ok]
    refine ⟨j', _, hj', by simp [Slice.length, hol], fun p hp k hk b hb => ?_, rfl⟩
    have hpos : 384 * p + k < o.val.length := by rw [hol]; nlinarith
    simp only [Slice.from_val, setSlice!_getElem! _ _ _ _ hpos, Array.val_to_slice, hi2']
    have hal : a.val.length = 384 := by simp
    by_cases hpj : p = j.val
    · subst hpj
      rw [ite_eq_left ⟨by omega, by omega⟩, show 384 * j.val + k - 384 * j.val = k by omega, ha k hk b hb]
      congr 2
      simp [Array.getElem!_Nat_eq]
    · rw [ite_eq_right (by omega)]
      exact hinv p (by omega) k hk b hb
  · intro j o hj ⟨hlen, hinv⟩
    have hb : ind_cpa.serialize_vector_loop.body portableOps (enumAt key.to_slice j) o = ok (done o) := by
      simp [ind_cpa.serialize_vector_loop.body, enum_next_ge key.to_slice j (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    refine ⟨_, rfl, hlen, fun p hp k hk b hb => hinv p (by simpa using hp) k hk b hb⟩
/-- The unsigned representative of a lane is the value of its coefficient in `ZMod q`. -/
theorem unsignedZ_eq (re : Poly) (n : ℕ) : unsignedZ re n = (coeffQ re n).val := by
  simp only [unsignedZ, coeffQ]
  have h := ZMod.val_intCast (n := 3329) (coeffZ re n)
  show _ = ZMod.val ((coeffZ re n : ℤ) : ZMod 3329)
  have h2 : (coeffZ re n % 3329) = ((ZMod.val ((coeffZ re n : ℤ) : ZMod 3329) : ℕ) : ℤ) := by
    rw [h]; rfl
  rw [h2, Int.toNat_natCast]

/-- The bits of a byte are those of its machine value. -/
theorem toNat_testBit_toUInt8 (x : Std.U8) (j : ℕ) : (toUInt8 x).toNat.testBit j = x.bv.getLsbD j := by
  rw [toNat_toUInt8, BitVec.getLsbD, UScalar.val]

/-- Bytes of a list read through `toByteArray`. -/
theorem getElem!_toByteArray (l : List Std.U8) (m : ℕ) (hm : m < l.length) :
    (toByteArray l)[m]! = toUInt8 l[m]! := by
  have hm' : m < (toByteArray l).size := by simpa using hm
  rw [getElem!_pos (toByteArray l) m hm', getElem!_pos l m hm]
  simp [toByteArray, ByteArray.getElem_eq_getElem_data]

/-- Bytes with the bits of the 12-bit encoding of a vector are the model's `ByteEncode₁₂`. -/
theorem encodedVec_eq {K : Usize} {k : ℕ} (hk : K.val = k) (key : Std.Array Poly K) (v : MLKEM.TqVec k)
    (hrel : ∀ p (hp : p < k), ∀ n < 256, coeffQ (key[p]!) n = (v[p]'hp).coeffs[n]!)
    (out : List Std.U8) (hlen : out.length = 384 * k) (hout : EncodedVec key out) :
    toByteArray out = MLKEM.Concrete.byteEncode12Vec v := by
  apply byteArray_ext_testBit _ _ (by rw [size_toByteArray, hlen]; simp only [MLKEM.Concrete.byteEncode12Vec, ByteArray.size, Array.size_ofFn])
  intro i hi j hj
  simp only [size_toByteArray] at hi
  have hp : i / 384 < k := by rw [hlen] at hi; omega
  have hi' : i = 384 * (i / 384) + i % 384 := by omega
  rw [hi', byteEncode12Vec_testBit v _ hp _ (by omega) j hj, getElem!_toByteArray _ _ (by omega),
    toNat_testBit_toUInt8, hout _ (by omega) _ (by omega) _ hj, unsignedZ_eq,
    hrel _ hp _ (by omega)]
/-- `serialize_public_key`: the encoding of `t̂` followed by the 32 bytes of `ρ`. -/
theorem serialize_public_key_spec {K : Usize} (hK : K.val ≤ 4) (PUBLIC_KEY_SIZE : Usize)
    (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32) (t : Std.Array Poly K)
    (ht : ∀ p < K.val, VBound (t[p]!) 3328) (seed : Slice Std.U8) (hseed : seed.length = 32) :
    ind_cpa.serialize_public_key PUBLIC_KEY_SIZE portableOps t seed ⦃ pk =>
      EncodedVec t pk.val ∧ ∀ k < 32, pk.val[384 * K.val + k]! = seed.val[k]! ⦄ := by
  unfold ind_cpa.serialize_public_key ind_cpa.serialize_public_key_mut
  step with ranked_bytes_spec K hK as ⟨n, hn⟩
  rw [array_index_mut_range _ 0#usize n (by simp) (by rw [hn, hP]; omega)]
  simp only [bind_ok]
  apply WP.spec_bind (serialize_vector_spec hK t ht _ (by simp [Slice.length, hn, hP]))
  rintro o ⟨hol, ho⟩
  simp only
  have hol' : o.val.length = 384 * K.val := hol
  obtain ⟨s2, hs2, hmut⟩ := array_index_mut_from (Array.from ((Std.Array.repeat PUBLIC_KEY_SIZE 0#u8).val.setSlice!
    (0#usize).val o.val) (by simp) : Std.Array Std.U8 PUBLIC_KEY_SIZE) n (by rw [hn, hP]; omega)
  rw [hmut]
  simp only [bind_ok]
  show WP.spec (do
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 seed
    ok (Array.from ((Array.from ((Std.Array.repeat PUBLIC_KEY_SIZE 0#u8).val.setSlice! (0#usize).val o.val) (by simp)
      : Std.Array Std.U8 PUBLIC_KEY_SIZE).val.setSlice! n.val s3.val) (by simp) : Std.Array Std.U8 PUBLIC_KEY_SIZE)) _
  rw [copy_from_slice_eq _ _ _ (by rw [hs2]; simp [hn, hP]; exact hseed)]
  simp only [bind_ok, WP.spec_ok]
  have hlen0 : ((Std.Array.repeat PUBLIC_KEY_SIZE 0#u8).val).length = 384 * K.val + 32 := by simp [hP]
  have hpre : ∀ m < 384 * K.val,
      ((Std.Array.repeat PUBLIC_KEY_SIZE 0#u8).val.setSlice! (0#usize).val o.val)[m]! = o.val[m]! := by
    intro m hm
    have h0 : (0#usize).val = 0 := rfl
    rw [setSlice!_getElem! _ _ _ _ (by omega), ite_eq_left ⟨by omega, by omega⟩, h0, Nat.sub_zero]
  refine ⟨fun p hp k hk b hb => ?_, fun k hk => ?_⟩
  · have hm : 384 * p + k < 384 * K.val := by nlinarith
    simp only [Array.from_val]
    rw [setSlice!_getElem! _ _ _ _ (by simp; omega), ite_eq_right (by rw [hn]; omega)]
    rw [hpre _ hm]
    exact ho p hp k hk b hb
  · simp only [Array.from_val]
    rw [setSlice!_getElem! _ _ _ _ (by simp; omega), ite_eq_left ⟨by rw [hn]; omega, by rw [hn]; simp only [Slice.length] at hseed; omega⟩, hn]
    congr 1; omega
/-- `serialize_unpacked_secret_key`: the encoding of `ŝ` and the public key `t̂ ‖ ρ`. -/
theorem serialize_unpacked_secret_key_spec {K : Usize} (hK : K.val ≤ 4) (PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE : Usize)
    (hS : PRIVATE_KEY_SIZE.val = 384 * K.val) (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32)
    (pk : ind_cpa.unpacked.IndCpaPublicKeyUnpacked PV K) (sk : ind_cpa.unpacked.IndCpaPrivateKeyUnpacked PV K)
    (ht : ∀ p < K.val, VBound (pk.t_as_ntt[p]!) 3328) (hs : ∀ p < K.val, VBound (sk.secret_as_ntt[p]!) 3328) :
    ind_cpa.serialize_unpacked_secret_key PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE portableOps pk sk ⦃ r =>
      EncodedVec sk.secret_as_ntt r.1.val ∧ EncodedVec pk.t_as_ntt r.2.val ∧
      ∀ k < 32, r.2.val[384 * K.val + k]! = pk.seed_for_A.val[k]! ⦄ := by
  unfold ind_cpa.serialize_unpacked_secret_key
  simp only [lift, bind_ok]
  step with serialize_public_key_spec hK PUBLIC_KEY_SIZE hP pk.t_as_ntt ht pk.seed_for_A.to_slice
      (by simp [Slice.length]) as
    ⟨pkb, hpk1, hpk2⟩
  simp only [Std.Array.to_slice_mut]
  step with serialize_vector_spec hK _ hs (Std.Array.repeat PRIVATE_KEY_SIZE 0#u8).to_slice
    (by simp [Slice.length, hS]) as ⟨o, hol, ho⟩
  refine ⟨?_, hpk1, fun k hk => by rw [hpk2 k hk]; simp⟩
  rw [Array.from_slice_val _ _ (by simp [Slice.length] at hol ⊢; omega)]
  exact ho
end Bridge.MlKem
