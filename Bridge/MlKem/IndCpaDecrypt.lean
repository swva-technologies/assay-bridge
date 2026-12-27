module

public import Bridge.MlKem.IndCpaEncrypt
import all LatticeCrypto.MLKEM.Concrete.NTT
import all LatticeCrypto.MLKEM.Concrete.Encoding
import all LatticeCrypto.Ring.NTTSplitCert
import all LatticeCrypto.Ring.Kernel

/-!
# IND-CPA decryption in `libcrux-ml-kem`

`decrypt` decodes `ŝ` from the secret key and `u'`, `v'` from the ciphertext (decoding and
decompressing them), computes `w = v' - NTT⁻¹(ŝᵀ ∘ NTT(u'))` and writes
`ByteEncode₁ (Compress₁ w)`.

* `deserialize_then_decompress_ring_element_u_spec`, `…_v_spec`: decoding one compressed polynomial;
* `deserialize_then_decompress_u_spec`: `NTT(u')`, polynomial by polynomial;
* `deserialize_vector_spec`: `ŝ`, the model's `ByteDecode₁₂`;
* `decrypt_spec`: the message is that of the model's `K-PKE.Decrypt` (FIPS 203, Algorithm 15).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLKEM MLKEM.Concrete
namespace Bridge.MlKem
open libcrux_ml_kem Bridge.Keccak VCVio.Algorithms Bridge.Refine

/-! ## Decoding compressed polynomials -/

/-- A decompressed `d`-bit number is at most `q - 1`. -/
theorem decompressNat_le_3328 (x d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 11) (hx : x < 2 ^ d) :
    decompressNat d x ≤ 3328 := by
  unfold decompressNat
  have hE : 2 ^ (d - 1) < 3329 := by
    have : 2 ^ (d - 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h1 : x * 3329 + 2 ^ (d - 1) < 2 ^ d * 3329 := by
    have : (x + 1) * 3329 ≤ 2 ^ d * 3329 := Nat.mul_le_mul_right _ hx
    rw [Nat.succ_mul] at this
    omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h1)

/-- `deserialize_then_decompress_ring_element_u` for `d_u = 10, 11`. -/
theorem deserialize_then_decompress_ring_element_u_spec (du : Usize) (hdu : du.val = 10 ∨ du.val = 11)
    (b : Slice Std.U8) (hb : b.length = 32 * du.val) :
    serialize.deserialize_then_decompress_ring_element_u du portableOps b ⦃ re =>
      ∀ n < 256, ∃ N, DecodedAt du.val b.val n N ∧ coeffZ re n = (decompressNat du.val N.toNat : ℤ) ⦄ := by
  unfold serialize.deserialize_then_decompress_ring_element_u
  rcases hdu with h | h
  · have hc : UScalar.cast .U32 du = 10#u32 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h]
    simp only [lift, hc, bind_ok]
    rw [h]
    exact deserialize_then_decompress_10_spec b (by rw [hb, h])
  · have hc : UScalar.cast .U32 du = 11#u32 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h]
    simp only [lift, hc, bind_ok]
    rw [h]
    exact deserialize_then_decompress_11_spec b (by rw [hb, h])

/-- `deserialize_then_decompress_ring_element_v` for `d_v = 4, 5`. -/
theorem deserialize_then_decompress_ring_element_v_spec (K dv : Usize) (hdv : dv.val = 4 ∨ dv.val = 5)
    (b : Slice Std.U8) (hb : b.length = 32 * dv.val) :
    serialize.deserialize_then_decompress_ring_element_v K dv portableOps b ⦃ re =>
      ∀ n < 256, ∃ N, DecodedAt dv.val b.val n N ∧ coeffZ re n = (decompressNat dv.val N.toNat : ℤ) ⦄ := by
  unfold serialize.deserialize_then_decompress_ring_element_v
  rcases hdv with h | h
  · have hc : UScalar.cast .U32 dv = 4#u32 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h]
    simp only [lift, hc, bind_ok]
    rw [h]
    exact deserialize_then_decompress_4_spec b (by rw [hb, h])
  · have hc : UScalar.cast .U32 dv = 5#u32 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h]
    simp only [lift, hc, bind_ok]
    rw [h]
    exact deserialize_then_decompress_5_spec b (by rw [hb, h])

/-! ## `u'` in the NTT domain -/

/-- The chunk the model's `ByteDecodeVec` reads for polynomial `p` is the crate's chunk `p`. -/
theorem chunk_eq (d : ℕ) (l : List Std.U8) (p : ℕ) (hl : (p + 1) * (32 * d) ≤ l.length) :
    ByteArray.mk (Array.ofFn fun j : Fin (32 * d) => (toByteArray l)[p * (32 * d) + j.val]!) =
      toByteArray ((l.drop (32 * d * p)).take (32 * d)) := by
  rw [Nat.mul_comm (32 * d) p]
  rw [Nat.succ_mul] at hl
  apply ByteArray.ext
  apply Array.ext (by simp; omega)
  intro t h1 h2
  have ht : t < 32 * d := by simpa using h1
  rw [Array.getElem_ofFn]
  have hlt : p * (32 * d) + t < l.length := by omega
  rw [getElem!_toByteArray _ _ hlt]
  simp only [toByteArray, List.getElem_toArray, List.getElem_map, List.getElem_take, List.getElem_drop]
  rw [getElem!_pos l _ hlt]

/-- A chunk of `B` entries from `B j` on, when the list is long enough. -/
theorem length_take_drop_mul {α : Type} (l : List α) (B j : ℕ) (h : (j + 1) * B ≤ l.length) :
    ((l.drop (B * j)).take B).length = B := by
  rw [Nat.succ_mul, Nat.mul_comm] at h
  simp only [List.length_take, List.length_drop]
  omega

/-- The NTT of a polynomial `f` of the model, from the crate's polynomial and its NTT. -/
theorem ntt_of_coeffQ {re res : Poly} (f : Rq) (hc : ∀ i (hi : i < 256), coeffQ re i = f.get ⟨i, hi⟩)
    (hn : ∀ n < 256, coeffQ res n = nttZ (coeffQ re) n) (n : ℕ) (hn' : n < 256) :
    coeffQ res n = (ntt f).coeffs.get ⟨n, hn'⟩ := by
  rw [hn n hn']
  refine Eq.trans ?_ (ntt_coeff f ⟨n, hn'⟩).symm
  refine nttZ_congr (fun m hm => ?_) n hn'
  rw [hc m hm, LatticeCrypto.NTTCert.coeffAt, dite_eq_left (show m < polyBackend.degree from hm)]
  rfl

/-- Polynomial `p` of `NTT(u')`, for `u' = Decompress_d (ByteDecode_d bytes)`, with numbers in
`[-1664, 1664]`. -/
def NttDecodedAt (d k : ℕ) (bytes : ByteArray) (p : ℕ) (hp : p < k) (re : Poly) : Prop :=
  VBound re 1664 ∧ ∀ n (hn : n < 256), coeffQ re n =
    (ntt ((decompressVec d (byteDecodeVec d k bytes)).get ⟨p, hp⟩)).coeffs.get ⟨n, hn⟩

/-- **`deserialize_then_decompress_u`**: polynomial `p` is `NTT(u')ₚ` of the model. -/
theorem deserialize_then_decompress_u_spec {K CIPHERTEXT_SIZE : Usize} (du : Usize) (hdu : du.val = 10 ∨ du.val = 11) (ct : Std.Array Std.U8 CIPHERTEXT_SIZE)
    (hct1 : K.val * (32 * du.val) ≤ CIPHERTEXT_SIZE.val)
    (hct2 : CIPHERTEXT_SIZE.val < (K.val + 1) * (32 * du.val)) :
    ind_cpa.deserialize_then_decompress_u K du portableOps ct ⦃ u =>
      ∀ p (hp : p < K.val), NttDecodedAt du.val K.val (toByteArray (ct.val.take (K.val * (32 * du.val)))) p hp (u[p]!) ⦄ := by
  unfold ind_cpa.deserialize_then_decompress_u ind_cpa.deserialize_then_decompress_u_loop
  step with core.array.from_fn.spec_stateless_getElem! K
      (ind_cpa.deserialize_then_decompress_u.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
        K CIPHERTEXT_SIZE du portableOps) ()
      (fun _ _ => True) (fun i _ => by
        simp only [ind_cpa.deserialize_then_decompress_u.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement.call_mut]
        step with poly_zero_spec as ⟨z, _⟩) as ⟨u0, _⟩
  simp only [lift, bind_ok, constants.COEFFICIENTS_IN_RING_ELEMENT]
  have hm : (256#usize).val * du.val ≤ Usize.max := by simp only [Usize.max]; scalar_tac
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = 32 * du.val := by rw [hi1, hi]; omega
  step with chunks_exact_spec ct.to_slice i1 (by omega) as ⟨ce, hlen, hce⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have hctl : ct.val.length = CIPHERTEXT_SIZE.val := by simp
  have hlenK : ce.chunks.length = K.val := by
    rw [hlen, hi1', show ct.to_slice.length = CIPHERTEXT_SIZE.val by simp [Slice.length]]
    exact Nat.div_eq_of_lt_le (by linarith) hct2
  refine chunk_loop_spec _ ce.chunks ce.remainder
    (fun j re => ∀ p (hp : p < K.val), p < j →
      NttDecodedAt du.val K.val (toByteArray (ct.val.take (K.val * (32 * du.val)))) p hp (re[p]!)) _ ?_ ?_ u0
    (fun _ _ h => absurd h (Nat.not_lt_zero _))
  · intro j re hj hinv
    rw [hlenK] at hj
    simp only [ind_cpa.deserialize_then_decompress_u_loop.body]
    step with chunk_next_lt as ⟨o, it, j', hj', ho, hit⟩
    subst ho hit
    have hc := hce j.val (by omega)
    rw [hi1'] at hc
    have hchl : (ce.chunks[j.val]!).length = 32 * du.val := by
      have : (j.val + 1) * (32 * du.val) ≤ ct.to_slice.val.length := by
        rw [show ct.to_slice.val.length = CIPHERTEXT_SIZE.val by simp]
        exact le_trans (Nat.mul_le_mul_right _ (by omega)) hct1
      show (ce.chunks[j.val]!).val.length = _
      rw [hc]
      exact length_take_drop_mul _ _ _ this
    step with deserialize_then_decompress_ring_element_u_spec du hdu (ce.chunks[j.val]!) hchl as ⟨pre, hpre⟩
    step with Std.Array.update_spec re j pre (by simpa using hj) as ⟨u1, hu1⟩
    step with Std.Array.index_mut_usize_spec u1 j (by simpa using hj) as ⟨pre1, back, hpre1, hback⟩
    have hpre1' : pre1 = pre := by
      rw [hpre1, hu1]
      simp [Std.Array.set]
    subst hpre1'
    have hpb : VBound pre1 3328 := vBound_of_coeffZ _ _ fun n hn => by
      obtain ⟨N, hN, hcz⟩ := hpre n hn
      have := decompressNat_le_3328 N.toNat du.val (by omega) (by omega) (by
        have h3 : ((N.toNat : ℕ) : ℤ) < ((2 ^ du.val : ℕ) : ℤ) := by push_cast; have := hN.2.1; have := hN.1; omega
        exact_mod_cast h3)
      omega
    step with ntt_vector_u_spec du pre1 hpb as ⟨pre2, hb2, hn2⟩
    refine ⟨j', _, hj', fun p hp hpj => ?_, rfl⟩
    rw [hback, hu1]
    by_cases hpj' : p = j.val
    · subst hpj'
      rw [Std.Array.getElem!_Nat_set_eq _ _ _ _ (by simpa using hj)]
      refine ⟨hb2, fun n hn => ntt_of_coeffQ _ (fun i hi => ?_) hn2 n hn⟩
      rw [decompressed_coeffQ du.val (by omega) _ (le_of_eq hchl.symm) pre1 i hi (hpre i hi)]
      simp only [decompressVec, Vector.get_map]
      have hlt : (j.val + 1) * (32 * du.val) ≤ (ct.val.take (K.val * (32 * du.val))).length := by
        rw [List.length_take, hctl, Nat.min_eq_left hct1]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [Vector.get_eq_getElem (byteDecodeVec _ _ _), byteDecodeVec_getElem, chunk_eq _ _ _ hlt, hc,
        List.drop_take, List.take_take]
      have hmin : min (32 * du.val) (K.val * (32 * du.val) - 32 * du.val * j.val) = 32 * du.val := by
        have h1 : 32 * du.val * j.val + 32 * du.val ≤ K.val * (32 * du.val) := by
          have := Nat.mul_le_mul_right (32 * du.val) (show j.val + 1 ≤ K.val by omega)
          rw [Nat.succ_mul, Nat.mul_comm (j.val)] at this
          exact this
        omega
      rw [hmin, show ct.to_slice.val = ct.val by simp [Std.Array.to_slice]]
    · rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hpj'), Std.Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hpj')]
      exact hinv p hp (by omega)
  · intro j re hj hinv
    have hb : ind_cpa.deserialize_then_decompress_u_loop.body du portableOps
        (chunkAt ce.chunks ce.remainder j) re = ok (done re) := by
      simp only [ind_cpa.deserialize_then_decompress_u_loop.body]
      rw [chunk_next_ge _ _ _ (by omega)]
      simp
    rw [hb, WP.spec_ok]
    exact ⟨re, rfl, fun p hp => hinv p hp (by omega)⟩

/-! ## The secret key -/

/-- Polynomial `p` of the crate's vector is polynomial `p` of the model's `ByteDecode₁₂` of `bytes`,
with its numbers in `[0, 2¹²)`. -/
def SecretAt (bytes : ByteArray) (k p : ℕ) (hp : p < k) (re : Poly) : Prop :=
  ∀ n (hn : n < 256), coeffQ re n = ((byteDecode12Vec k bytes)[p]'hp).coeffs.get ⟨n, hn⟩ ∧
    0 ≤ coeffZ re n ∧ coeffZ re n < 4096

/-- **`deserialize_vector`** of `384 k` bytes: the model's `ByteDecode₁₂`. -/
theorem deserialize_vector_spec {K : Usize} (hK : K.val ≤ 4) (sk : Slice Std.U8) (hsk : sk.length = 384 * K.val)
    (re0 : Std.Array Poly K) :
    ind_cpa.deserialize_vector portableOps sk re0 ⦃ r =>
      ∀ p (hp : p < K.val), SecretAt (toByteArray sk.val) K.val p hp (r[p]!) ⦄ := by
  unfold ind_cpa.deserialize_vector ind_cpa.deserialize_vector_loop
  have hskl : sk.val.length = 384 * K.val := hsk
  refine range_loop_spec _ K (fun j re => ∀ p (hp : p < K.val), p < j → SecretAt (toByteArray sk.val) K.val p hp (re[p]!))
    _ ?_ ?_ 0#usize re0 (by simp) (fun _ _ h => absurd h (by simp))
  · intro j re hj hinv
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j K hj
    simp only [ind_cpa.deserialize_vector_loop.body, hn, bind_ok]
    step with bytes_per_ring_element_spec as ⟨c, hc⟩
    have hm1 : j.val * c.val ≤ Usize.max := by rw [hc]; scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hm2 : i3.val * c.val ≤ Usize.max := by rw [hc, hi3]; scalar_tac
    step as ⟨i4, hi4⟩
    have hjk : j.val + 1 ≤ K.val := hj
    have h384 : 384 * (j.val + 1) ≤ 384 * K.val := Nat.mul_le_mul_left _ hjk
    step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i2, i4⟩ sk
      (by show i2.val ≤ i4.val; rw [hi2, hi4, hi3, hc]; omega)
      (by show i4.val ≤ sk.length; rw [hi4, hi3, hc, hsk]; omega) as ⟨s, hs, hsl⟩
    step with deserialize_to_uncompressed_ring_element_spec s (by rw [hsl, hi4, hi2, hi3, hc]; omega) as ⟨pre, hpre⟩
    step with Std.Array.update_spec re j pre (by simpa using hj) as ⟨a, ha⟩
    refine ⟨j', a, hj', fun p hp hpj => ?_, rfl⟩
    subst ha
    by_cases hpj' : p = j.val
    · subst hpj'
      rw [Std.Array.getElem!_Nat_set_eq _ _ _ _ (by simpa using hj)]
      intro n hn
      obtain ⟨h0, h1, h2⟩ := hpre n hn
      have hN : (coeffZ pre n).toNat < 4096 := by omega
      refine ⟨?_, h0, h1⟩
      rw [byteDecode12Vec_get _ _ _ hp n hn _ hN fun t ht => ?_, coeffQ]
      · have e : ((coeffZ pre n : ℤ) : Coeff) = (((coeffZ pre n).toNat : ℤ) : Coeff) := by
          rw [Int.toNat_of_nonneg h0]
        rw [e, Int.cast_natCast]
      · have hlt : (12 * n + t) / 8 < 384 := by omega
        rw [getElem!_toByteArray _ _ (by omega), toNat_testBit_toUInt8, h2 t ht, hs,
          List.getElem!_slice _ _ _ _ ⟨by rw [hi4, hi3, hc]; omega, by rw [hi2, hi4, hi3, hc]; omega⟩, hi2, hc,
          Nat.mul_comm j.val 384]
    · rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hpj')]
      exact hinv p hp (by omega)
  · intro j re hj hinv
    have hb : ind_cpa.deserialize_vector_loop.body portableOps sk ⟨j, K⟩ re = ok (done re) := by
      simp [ind_cpa.deserialize_vector_loop.body, Bridge.Refine.next_of_not_lt j K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, fun p hp => hinv p hp hp⟩

/-! ## The whole decryption -/

/-- The model's message bytes `ByteEncode₁ (Compress₁ (v' - NTT⁻¹(ŝᵀ ∘ NTT(u'))))` of `K-PKE.Decrypt`,
for the secret key's bytes and the two parts of the ciphertext. -/
def messageOf (k du dv : ℕ) (skBytes uBytes vBytes : ByteArray) : ByteArray :=
  byteEncode 1 (compressPoly 1 (decompressPoly dv (byteDecode dv vBytes) -
    invNTT (concreteNTTRingOps.dot (byteDecode12Vec k skBytes)
      (concreteNTTRingOps.nttVec (decompressVec du (byteDecodeVec du k uBytes))))))

/-- A coefficient of a difference of polynomials. -/
theorem rq_sub_get (f g : Rq) (n : Fin 256) : (f - g).get n = f.get n - g.get n :=
  LatticeCrypto.NegacyclicRing.coeff_sub coeffRing f g n

/-- **`decrypt`**: the crate's message is the model's, `messageOf`. -/
theorem decrypt_spec {K CIPHERTEXT_SIZE : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (VECTOR_U_ENCODED_SIZE du dv : Usize) (hdu : du.val = 10 ∨ du.val = 11) (hdv : dv.val = 4 ∨ dv.val = 5)
    (hU : VECTOR_U_ENCODED_SIZE.val = K.val * (32 * du.val))
    (hCT : CIPHERTEXT_SIZE.val = K.val * (32 * du.val) + 32 * dv.val)
    (sk : Slice Std.U8) (hsk : sk.length = 384 * K.val) (ct : Std.Array Std.U8 CIPHERTEXT_SIZE) :
    ind_cpa.decrypt K VECTOR_U_ENCODED_SIZE du dv portableOps sk ct ⦃ m =>
      toByteArray m.val = messageOf K.val du.val dv.val (toByteArray sk.val)
        (toByteArray (ct.val.take (K.val * (32 * du.val)))) (toByteArray (ct.val.drop (K.val * (32 * du.val)))) ⦄ := by
  unfold ind_cpa.decrypt ind_cpa.decrypt_unpacked
  step with core.array.from_fn.spec_stateless_getElem! K
      (ind_cpa.decrypt.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
        K CIPHERTEXT_SIZE VECTOR_U_ENCODED_SIZE du dv portableOps) ()
      (fun _ _ => True) (fun i _ => by
        simp only [ind_cpa.decrypt.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement.call_mut]
        step with poly_zero_spec as ⟨z, _⟩) as ⟨s0, _⟩
  step with deserialize_vector_spec (K := K) (by omega) sk hsk s0 as ⟨s, hs⟩
  have hct2 : CIPHERTEXT_SIZE.val < (K.val + 1) * (32 * du.val) := by
    rw [hCT, Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left (by omega) _
  step with deserialize_then_decompress_u_spec (K := K) du hdu ct (by omega) hct2 as ⟨u, hu⟩
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ ct.to_slice
    (by show VECTOR_U_ENCODED_SIZE.val ≤ ct.to_slice.length
        rw [show ct.to_slice.length = CIPHERTEXT_SIZE.val by simp [Slice.length]]; omega) as ⟨sv, hsv, hsvl⟩
  step with deserialize_then_decompress_ring_element_v_spec K dv hdv sv
    (by rw [hsvl, show ct.to_slice.length = CIPHERTEXT_SIZE.val by simp [Slice.length]]; omega) as ⟨v, hv⟩
  have hvb : VBound v 29128 := vBound_of_coeffZ _ _ fun n hn => by
    obtain ⟨N, hN, hcz⟩ := hv n hn
    have := decompressNat_le_3328 N.toNat dv.val (by omega) (by omega) (by
      have h3 : ((N.toNat : ℕ) : ℤ) < ((2 ^ dv.val : ℕ) : ℤ) := by push_cast; have := hN.2.1; have := hN.1; omega
      exact_mod_cast h3)
    omega
  step with compute_message_spec K (by omega) v s u hvb
    (fun j hj => vBound_of_coeffZ _ _ fun n hn => ⟨by linarith [(hs j hj n hn).2.1], by linarith [(hs j hj n hn).2.2]⟩)
    (fun j hj => (hu j hj).1.mono (by norm_num)) as ⟨w, hwb, hw⟩
  step with compress_then_serialize_message_spec w (hwb.mono (by norm_num)) as ⟨out, hout⟩
  rw [bind_zeroize_ok (poly_zeroize_ok _), WP.spec_ok]
  have hbits : CompressedBits 1 w out.val 0 := fun k hk j hj => by
    rw [Nat.zero_add]; exact hout k (by omega) j hj
  have := compressed_eq_byteEncode 1 le_rfl (by norm_num) w
    (decompressPoly dv.val (byteDecode dv.val (toByteArray (ct.val.drop (K.val * (32 * du.val))))) -
      invNTT (concreteNTTRingOps.dot (byteDecode12Vec K.val (toByteArray sk.val))
        (concreteNTTRingOps.nttVec (decompressVec du.val (byteDecodeVec du.val K.val
          (toByteArray (ct.val.take (K.val * (32 * du.val)))))))))
    (fun n hn => ?_) out.val 0 (by simp) hbits
  · unfold messageOf
    rwa [List.drop_zero, List.take_of_length_le (by simp)] at this
  · refine (hw n hn).trans (Eq.trans ?_ (rq_sub_get _ _ ⟨n, hn⟩).symm)
    rw [invNTT_dot_eq _ _ (byteDecode12Vec K.val (toByteArray sk.val))
      (concreteNTTRingOps.nttVec (decompressVec du.val (byteDecodeVec du.val K.val
        (toByteArray (ct.val.take (K.val * (32 * du.val)))))))
      (fun j hj => vBound_of_coeffZ _ _ fun n hn => ⟨by linarith [(hs j hj n hn).2.1], by linarith [(hs j hj n hn).2.2]⟩)
      (fun j hj => (hu j hj).1.mono (by norm_num)) (fun j hj m hm => (hs j hj m hm).1) (fun j hj m hm => ?_) n hn]
    · rw [decompressed_coeffQ dv.val (by omega) sv.val (by rw [show sv.val.length = sv.length from rfl, hsvl,
        show ct.to_slice.length = CIPHERTEXT_SIZE.val by simp [Slice.length]]; omega) v n hn (hv n hn), hsv, hU,
        show ct.to_slice.val = ct.val by simp [Std.Array.to_slice]]
      exact rfl
    · rw [(hu j hj).2 m hm]
      simp only [LatticeCrypto.TransformOps.nttVec, LatticeCrypto.TransformOps.hatVec_get]
      rfl

end Bridge.MlKem
