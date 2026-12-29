module

public import Bridge.MlDsa.Keygen
import all LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# FIPS 204 key generation: `libcrux-ml-dsa` against the model

For each parameter set, `generate_key_pair_44_eq`, `generate_key_pair_65_eq` and
`generate_key_pair_87_eq` state that the crate's public key generation
(`ml_dsa_xx::portable::generate_key_pair`) returns `keygen exact mldsaxx` of the model on the seed
`seedOf randomness`, under `keygenLanes`: every SHAKE lane the crate samples, four at a time,
finishes within `L` three-byte groups for the matrix and `3 L` bytes for the secrets. The crate's
rejection samplers loop until they have 256 values, so a hypothesis of this kind is needed, as for
ML-KEM; `L` is free, and the model's statement does not depend on it.

`generate_key_pair_xx_spec` is the step through the generic function: the hash of the seed, the
samplers, the NTT of `s₁`, `t = NTT⁻¹(Â ŝ₁) + s₂`, Power2Round and the two serializers, then
`keygen_bytes`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa

open libcrux_ml_dsa MLDSA MLDSA.Concrete LatticeCrypto.NTTCert Bridge.Refine Bridge.Keccak VCVio.Algorithms

/-- `toUInt8` of a `usize` cast to `u8`. -/
theorem toUInt8_cast_u8 (x : Usize) : toUInt8 (UScalar.cast .U8 x) = x.val.toUInt8 := by
  apply UInt8.toNat_inj.mp
  have := UScalar.cast_val_eq .U8 x
  simp only [toUInt8, UInt8.toNat] at this ⊢
  rw [show (UScalar.cast UScalarTy.U8 x).bv.toNat = (UScalar.cast UScalarTy.U8 x).val from rfl, this]
  simp

/-- Putting back a slice of the array's length and taking the slice again gives the slice. -/
theorem from_slice_to_slice {α : Type} {n : Usize} (a : Std.Array α n) (s : Slice α)
    (h : s.val.length = n.val) : (a.from_slice s).to_slice = s := by
  apply Slice.ext
  simp [Std.Array.from_slice_val _ _ h]

/-- The seed of key generation as the model's byte vector. -/
def seedOf (randomness : Std.Array Std.U8 32#usize) : Bytes 32 :=
  ⟨(randomness.val.map toUInt8).toArray, by simp⟩

/-- The model's bytes of `seedOf randomness` are the crate's. -/
theorem vectorToByteArray_seedOf (randomness : Std.Array Std.U8 32#usize) :
    vectorToByteArray (seedOf randomness) = toByteArray randomness.val := by
  unfold vectorToByteArray seedOf toByteArray; rfl

/-- The packed size of an `η` polynomial. -/
@[step] theorem err44_spec : ml_dsa_generic.ml_dsa_44.ERROR_RING_ELEMENT_SIZE ⦃ r => r.val = 96 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_44.ERROR_RING_ELEMENT_SIZE constants.error_ring_element_size
    constants.ml_dsa_44.BITS_PER_ERROR_COEFFICIENT constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

/-- The size of a secret key. -/
@[step] theorem sk44_spec : ml_dsa_generic.ml_dsa_44.SIGNING_KEY_SIZE ⦃ r => r.val = 2560 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_44.SIGNING_KEY_SIZE constants.signing_key_size constants.SEED_FOR_A_SIZE
    constants.SEED_FOR_SIGNING_SIZE constants.BYTES_FOR_VERIFICATION_KEY_HASH constants.ml_dsa_44.ROWS_IN_A
    constants.ml_dsa_44.COLUMNS_IN_A
  step*

/-- The size of a public key. -/
@[step] theorem vk44_spec : ml_dsa_generic.ml_dsa_44.VERIFICATION_KEY_SIZE ⦃ r => r.val = 1312 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_44.VERIFICATION_KEY_SIZE constants.verification_key_size
    constants.COEFFICIENTS_IN_RING_ELEMENT constants.ml_dsa_44.ROWS_IN_A constants.FIELD_MODULUS_MINUS_ONE_BIT_LENGTH
    constants.BITS_IN_LOWER_PART_OF_T constants.SEED_FOR_A_SIZE
  step*

/-- The loop of `generate_key_pair` that takes the NTT of each polynomial of `s₁`. -/
theorem kp44_loop_spec (e : Usize) (he : e.val = 4) (a : Std.Array Poly 4#usize)
    (hb : ∀ j < 4, Bounded (a[j]!).simd_units 4) :
    ml_dsa_generic.ml_dsa_44.generate_key_pair_loop portableOps ⟨0#usize, e⟩ a ⦃ r =>
      ∀ j < 4, (∀ n < 256, coeffQ (r[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (r[j]!).simd_units (4 + 8 * 6285312) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_44.generate_key_pair_loop
  apply Bridge.Refine.range_loop_spec _ e
    (fun i (s : Std.Array Poly 4#usize) =>
      (∀ j < i, (∀ n < 256, coeffQ (s[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (s[j]!).simd_units (4 + 8 * 6285312)) ∧ ∀ j, i ≤ j → s[j]! = a[j]!)
  · rintro i s hi ⟨h1, h2⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ e hi
    simp only [ml_dsa_generic.ml_dsa_44.generate_key_pair_loop.body, hn]
    step with Std.Array.index_mut_usize_spec s i (by simp; omega) as ⟨x, back, hx, hback⟩
    have ex : x = a[i.val]! := by
      rw [← h2 _ le_rfl, hx, Std.Array.getElem!_Nat_eq, getElem!_pos s.val i.val (by simp; omega)]
    step with poly_ntt_spec 4 x (by rw [ex]; exact hb i.val (by omega)) (by norm_num) as ⟨y, hy1, hy2⟩
    refine ⟨i', back y, hi', fun j hj => ?_, fun j hj => ?_, rfl⟩
    · by_cases hji : j = i.val
      · subst hji
        rw [hback, Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp; omega⟩, ← ex]
        exact ⟨hy1, hy2⟩
      · rw [hback, Std.Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hji)]
        exact h1 j (by omega)
    · rw [hback, Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
      exact h2 j (by omega)
  · rintro i s hi ⟨h1, -⟩
    simp only [ml_dsa_generic.ml_dsa_44.generate_key_pair_loop.body,
      Bridge.Refine.next_of_not_lt i e (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done s)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by omega)⟩
  · simp
  · exact ⟨fun j hj => absurd hj (by simp), fun j _ => rfl⟩


/-- **`generate_key_pair` of ML-DSA-44** writes the model's keys, `keygen (within (3 L))`, with
the lengths of the buffers it was given. -/
theorem generate_key_pair_44_spec (randomness : Std.Array Std.U8 32#usize) (sk vk : Slice Std.U8) (hsk : sk.length = 2560)
    (hvk : vk.length = 1312) (L : ℕ) (hL : keygenLanes mldsa44 L (seedOf randomness)) :
    ml_dsa_generic.ml_dsa_44.generate_key_pair portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      randomness sk vk ⦃ r => r.1.length = sk.length ∧ r.2.length = vk.length ∧
        (toByteArray r.2.val, toByteArray r.1.val) = keygen (within (3 * L)) mldsa44 (seedOf randomness) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_44.generate_key_pair
  simp only [libcrux_secrets.mem_requests.ct_classify, libcrux_secrets.mem_requests.ct_declassify, bind_ok]
  step as ⟨i1, hi1⟩
  step
  step as ⟨i3, hi3⟩
  step
  step with xof_init_spec as ⟨x0, hx0⟩
  simp only [lift, bind_ok]
  step with xof_absorb_spec x0 [] hx0 as ⟨x1, hx1⟩
  simp only [constants.ml_dsa_44.ROWS_IN_A, constants.ml_dsa_44.COLUMNS_IN_A]
  step with xof_absorb_final_spec x1 _ hx1 as ⟨x2, hx2⟩
  simp only [Std.Array.to_slice_mut]
  step with xof_squeeze_spec x2 _ hx2 as ⟨_, s3, hs3⟩
  have hs3l : s3.val.length = 128 := by
    have := congrArg ByteArray.size hs3; simp at this; exact this
  rw [from_slice_to_slice _ _ (by simpa using hs3l)]
  step with core.slice.Slice.split_at.spec s3 constants.SEED_FOR_A_SIZE (by simp [constants.SEED_FOR_A_SIZE, Slice.length]; omega) as ⟨sA, sR, hsA1, hsR1, hsA2, hsR2⟩
  step with core.slice.Slice.split_at.spec sR constants.SEED_FOR_ERROR_VECTORS_SIZE (by simp [constants.SEED_FOR_ERROR_VECTORS_SIZE, hsR1, constants.SEED_FOR_A_SIZE, Slice.length]; omega) as ⟨sE, sS, hsE1, hsE2, hsE3, hsE4⟩
  step with poly_zero_coeff_spec as ⟨z, hz⟩
  have hk : mldsa44.k = 4 := rfl
  have hl : mldsa44.l = 4 := rfl
  have hpe : mldsa44.eta = 2 := rfl
  have hout : toByteArray s3.val = keygenSeedBytes mldsa44 (seedOf randomness) := by
    rw [hs3]
    unfold keygenSeedBytes
    refine congrArg₂ Keccak.shake256 ?_ (by simp)
    apply ByteArray.ext
    rw [vectorToByteArray_seedOf, hk, hl]
    simp [toByteArray, toUInt8_cast_u8]
  have e32 : constants.SEED_FOR_A_SIZE.val = 32 := by simp [constants.SEED_FOR_A_SIZE]
  have e64 : constants.SEED_FOR_ERROR_VECTORS_SIZE.val = 64 := by simp [constants.SEED_FOR_ERROR_VECTORS_SIZE]
  have hAv : sA.val = window s3.val 0 32 := by rw [hsA2, e32]; simp [window]
  have hEv : sE.val = window s3.val 32 64 := by rw [hsE3, hsR2, e32, e64]; rfl
  have hSv : sS.val = window s3.val 96 32 := by
    rw [hsE4, hsR2, e32, e64, List.drop_drop]
    simp only [window]
    rw [List.take_of_length_le (by simp; omega)]
  have hm := lanes_matrix hL s3.val hs3l hout
  have hs := lanes_secret hL (by rw [hpe]; simp) s3.val hs3l hout
  rw [hk, hl] at hm
  rw [hk, hl, hpe] at hs
  simp only [constants.ml_dsa_44.ETA]
  step with sample_s1_and_s2_spec constants.Eta.Two sE (by simp [hEv, window]; omega)
    (Std.Array.repeat 8#usize z).to_slice (by simp) (3 * L)
    (fun r hr => by rw [hEv]; exact hs r (by simpa using hr)) as ⟨s6, hs6l, hs6⟩
  simp only [samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler.matrix_flat]
  step with matrix_flat_spec 4#usize (by decide) sA (by simp [hAv, window]; omega)
    (Std.Array.repeat 16#usize z).to_slice (by simp) L
    (fun idx hidx => by rw [hAv]; exact hm idx (by simpa using hidx)) as ⟨s8, hs8l, hs8⟩
  have hs6l' : s6.val.length = 8 := by simpa using hs6l
  have hs8l' : s8.val.length = 16 := by simpa using hs8l
  rw [from_slice_to_slice _ s6 (by simpa using hs6l'), from_slice_to_slice _ s8 (by simpa using hs8l')]
  step with slice_index_range_spec s6 0#usize 4#usize (by simp) (by rw [hs6l']; decide) as ⟨s10, hs10⟩
  step with copy_from_slice_spec _ (Std.Array.repeat 4#usize z).to_slice s10 (by simp [hs10, List.slice]; omega) as ⟨s11, hs11⟩
  subst hs11
  have hs10l : s11.val.length = 4 := by simp [hs10, List.slice]; omega
  have hfs : ((Std.Array.repeat 4#usize z).from_slice s11).val = s11.val :=
    Std.Array.from_slice_val _ _ (by simpa using hs10l)
  have hb : ∀ j < 4, Bounded (((Std.Array.repeat 4#usize z).from_slice s11)[j]!).simd_units 4 := by
    intro j hj n hn
    rw [Std.Array.getElem!_Nat_eq, hfs, hs10, show s6.val.slice 0 4 = s6.val.take 4 by simp [List.slice],
      getElem!_pos _ j (by simp; omega), List.getElem_take, ← getElem!_pos s6.val j (by omega)]
    have h := hs6 j (by simp; omega) n hn
    have hb := etaAcc_getElem!_bound 2 (by simp) (etaStream sE.val (3 * L) j) (3 * L) n
      (by have := hs j (by omega); rw [hEv]; omega)
    rw [h]; simp only [etaNat]; push_cast at hb ⊢; omega
  step with kp44_loop_spec ((Std.Array.repeat 4#usize z).from_slice s11).to_slice.len (by simp) _ hb as ⟨s1n, hs1n⟩
  have hs6b : ∀ r < 8, ∀ n < 256, -2 ≤ coeffZ (s6.val[r]!).simd_units n ∧ coeffZ (s6.val[r]!).simd_units n ≤ 2 := by
    intro r hr n hn
    have h := hs6 r (by simp; omega) n hn
    have hb := etaAcc_getElem!_bound 2 (by simp) (etaStream sE.val (3 * L) r) (3 * L) n
      (by have := hs r (by omega); rw [hEv]; omega)
    rw [h]; simp only [etaNat]; push_cast at hb ⊢; omega
  have hs8v : ∀ idx < 16, ∀ n < 256, coeffZ (s8.val[idx]!).simd_units n =
      (((accD (dsaStream sA.val 4 L idx) L)[n]! : ℕ) : ℤ) := fun idx hidx n hn =>
    hs8 idx (by simp; omega) n hn
  have hs8b : ∀ idx < 16, ∀ n < 256, 0 ≤ coeffZ (s8.val[idx]!).simd_units n ∧
      coeffZ (s8.val[idx]!).simd_units n < 8380417 := by
    intro idx hidx n hn
    rw [hs8v idx hidx n hn]
    have := accD_getElem!_lt (dsaStream sA.val 4 L idx) L n (by have := hm idx (by omega); rw [hAv]; omega)
    omega
  have hs1nv : ∀ j < 4, s1n.to_slice.val[j]! = s1n[j]! := fun j _ => by
    simp [Std.Array.getElem!_Nat_eq]
  step with compute_as1_plus_s2_spec 4#usize 4#usize (by simp) (by simp) s8 s1n.to_slice s6
    (Std.Array.repeat 4#usize z).to_slice (by simp; omega) (by simp) (by simp) (by simp; omega)
    (fun r hr j hj n hn => by
      rw [Slice.getElem!_Nat_eq]; exact hs8b _ (by simp at hr hj ⊢; omega) n hn)
    (fun j hj n hn => by
      rw [Slice.getElem!_Nat_eq, hs1nv j (by simpa using hj)]
      have := (hs1n j (by simpa using hj)).2 n hn
      constructor <;> omega)
    (fun r hr n hn => by
      rw [Slice.getElem!_Nat_eq]; have := hs6b (4 + r) (by simp at hr ⊢; omega) n hn
      simp only [show (4#usize).val = 4 from rfl]; constructor <;> omega)
    (fun r hr n hn => by
      rw [Slice.getElem!_Nat_eq]; simp at hr; interval_cases r <;> simp [hz n hn]) as ⟨junk, s17, hs17l, hs17⟩
  have hs17l' : s17.val.length = 4 := by simpa using hs17l
  rw [from_slice_to_slice _ s17 (by simpa using hs17l')]
  have hs17b : ∀ r < 4, ∀ n < 256, -4211202 ≤ coeffZ (s17.val[r]!).simd_units n ∧
      coeffZ (s17.val[r]!).simd_units n ≤ 4211202 := fun r hr n hn => by
    have := (hs17 r (by simpa using hr)).2 n hn
    rwa [Slice.getElem!_Nat_eq] at this
  step with power2round_vector_spec s17 (Std.Array.repeat 4#usize z).to_slice (by simp; omega)
    (fun r hr n hn => by
      rw [Slice.getElem!_Nat_eq]; have := hs17b r (by simp at hr; omega) n hn; constructor <;> omega)
    as ⟨s20, s21, hs20l, hs21l, hp⟩
  have hs21l' : s21.val.length = 4 := by have := hs21l; simp at this; omega
  rw [from_slice_to_slice _ s21 (by simpa using hs21l')]
  step with verification_key_serialize_spec sA (by simp [hAv, window]; omega) s21
    (fun i hi n hn => by
      have := (hp i (by simp at hi ⊢; omega) n hn).1
      rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
      rw [this]; exact (p2High_bounds _).1) vk
    (by have h1 : vk.val.length = 1312 := hvk; show vk.val.length = 32 + 320 * s21.val.length; omega) as ⟨vk1, hvk1l, hvk10, hvk11⟩
  step as ⟨i7, hi7⟩
  have hs20l' : s20.val.length = 4 := by have := hs20l; simp at this; omega
  rw [from_slice_to_slice _ s20 (by simpa using hs20l')]
  step with signing_key_serialize_spec constants.Eta.Two i7 (by rw [hi7]; rfl) sA sS vk1
    (by simp [hAv, window]; omega) (by simp [hSv, window]; omega) s6 s20
    (fun i hi n hn => by
      have := hs6b i (by simp at hi; omega) n hn; simp only [etaInt]; constructor <;> omega)
    (fun i hi n hn => by
      have := (hp i (by simp at hi ⊢; omega) n hn).2
      rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
      rw [this]
      have := p2Low_bounds (coeffZ (s17.val[i]!).simd_units n); constructor <;> omega)
    sk (by
      have h1 : sk.val.length = 2560 := hsk
      show sk.val.length = 128 + i7.val * s6.val.length + 416 * s20.val.length
      rw [hi7]; omega) as ⟨sk1, hsk1l, hsk10, hsk11, hsk12, hsk13, hsk14⟩
  have hi7' : i7.val = 96 := hi7
  have hs6l8 : s6.length = 8 := hs6l'
  have hs20l4 : s20.length = 4 := hs20l'
  have hs21l4 : s21.length = 4 := hs21l'
  have hs17l4 : s17.length = 4 := hs17l'
  have ha0 : ∀ j < 4, ((Std.Array.repeat 4#usize z).from_slice s11)[j]! = s6.val[j]! := by
    intro j hj
    rw [Std.Array.getElem!_Nat_eq, hfs, hs10, show s6.val.slice 0 4 = s6.val.take 4 by simp [List.slice],
      getElem!_pos _ j (by simp; omega), List.getElem_take, ← getElem!_pos s6.val j (by omega)]
  refine ⟨hsk1l, hvk1l, ?_⟩
  refine keygen_bytes mldsa44 constants.Eta.Two rfl L (seedOf randomness) s3.val hs3l hout
    (fun idx m => coeffZ (s8.val[idx]!).simd_units m) (fun r m => coeffZ (s6.val[r]!).simd_units m)
    (fun j m => coeffZ (s1n[j]!).simd_units m) (fun r m => coeffZ (s17.val[r]!).simd_units m)
    ?_ ?_ ?_ ?_ ?_ ?_ vk1.val ?_ ?_ ?_ sk1.val ?_ ?_ ?_ ?_ ?_ ?_
  · intro idx hidx m hm
    rw [hk, hl] at hidx; rw [hl, hs8v idx hidx m hm, hAv]
  · intro idx hidx; rw [hk, hl] at hidx; rw [hl]; exact hm idx (by omega)
  · intro r hr m hm
    rw [hl, hk] at hr; rw [hs6 r (by simp; omega) m hm, hEv]
  · intro r hr; rw [hl, hk] at hr; exact hs r (by omega)
  · intro j hj m hm
    rw [hl] at hj
    have h1 := (hs1n j hj).1 m hm
    rw [ha0 j hj] at h1
    exact h1
  · intro r hr m hm
    rw [hk] at hr
    have h1 := (hs17 r hr).1 m hm
    have hrd : rowDot s8 s1n.to_slice 4 r = fun m' => ∑ j ∈ Finset.range 4,
        ((coeffZ (s8.val[r * 4 + j]!).simd_units m' : ℤ) : Coeff) * ((coeffZ (s1n[j]!).simd_units m' : ℤ) : Coeff) := by
      funext m'; unfold rowDot
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [coeffQ, Slice.getElem!_Nat_eq, hs1nv j (by simpa using hj)]
    rw [hl]
    simp only [coeffQ, Slice.getElem!_Nat_eq] at h1
    rw [h1, hrd]
  · rw [hk]; have : vk1.length = 1312 := by rw [hvk1l]; exact hvk
    exact this
  · rw [hvk10, hAv]
  · intro i hi
    rw [hk] at hi
    refine PackedBits.congr (N := 256) (by norm_num) (by simp [window]; omega) (fun n hn => ?_)
      (hvk11 i (by omega))
    have := (hp i (by omega) n hn).1
    rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
    simp only [this]
  · rw [hk, hl]; have : sk1.length = 2560 := by rw [hsk1l]; exact hsk
    simp only [etaWidth]; exact this
  · rw [hsk10, hAv]
  · rw [hsk11, hSv]
  · exact hsk12
  · intro i hi
    rw [hl, hk] at hi
    have := hsk13 i (by omega)
    rw [hi7'] at this
    exact this
  · intro i hi
    rw [hk] at hi
    rw [hl, hk]
    refine PackedBits.congr (N := 256) (by norm_num) (by simp [window]; omega) (fun n hn => ?_)
      (by have := hsk14 i (by omega); rw [hi7', hs6l8] at this; exact this)
    have := (hp i (by omega) n hn).2
    rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
    simp only [this]
/-- **ML-DSA-44 key generation** (`ml_dsa_44::portable::generate_key_pair`) gives the model's
keys, `keygen exact mldsa44`, when `L` groups suffice for every lane the crate samples. -/
theorem generate_key_pair_44_eq (randomness : Std.Array Std.U8 32#usize) (L : ℕ)
    (hL : keygenLanes mldsa44 L (seedOf randomness)) :
    ml_dsa_44.portable.generate_key_pair randomness ⦃ kp =>
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa44 (seedOf randomness) ⦄ := by
  unfold ml_dsa_44.portable.generate_key_pair
    ml_dsa_generic.instantiations.portable.ml_dsa_44.generate_key_pair
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  step with generate_key_pair_44_spec randomness (Std.Array.repeat 2560#usize 0#u8).to_slice
    (Std.Array.repeat 1312#usize 0#u8).to_slice (by rw [Slice.length, Std.Array.val_to_slice]; exact Std.Array.length_eq _)
    (by rw [Slice.length, Std.Array.val_to_slice]; exact Std.Array.length_eq _) L hL as ⟨res, h1, h2, h⟩
  obtain ⟨s2, s3⟩ := res
  have h1' : s2.val.length = (2560#usize).val := by
    rw [show s2.val.length = s2.length from rfl, h1, Slice.length, Std.Array.val_to_slice]
    exact Std.Array.length_eq _
  have h2' : s3.val.length = (1312#usize).val := by
    rw [show s3.val.length = s3.length from rfl, h2, Slice.length, Std.Array.val_to_slice]
    exact Std.Array.length_eq _
  simp only [types.MLDSASigningKey.new, types.MLDSAVerificationKey.new, bind_ok]
  erw [bind_ok, WP.spec_ok]
  rw [Std.Array.from_slice_val _ _ h2', Std.Array.from_slice_val _ _ h1',
    keygen_within (keygenWithin_of_lanes (by decide) hL), ← h]

/-- The packed size of an `η` polynomial. -/
@[step] theorem err65_spec : ml_dsa_generic.ml_dsa_65.ERROR_RING_ELEMENT_SIZE ⦃ r => r.val = 128 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.ERROR_RING_ELEMENT_SIZE constants.error_ring_element_size
    constants.ml_dsa_65.BITS_PER_ERROR_COEFFICIENT constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

/-- The size of a secret key. -/
@[step] theorem sk65_spec : ml_dsa_generic.ml_dsa_65.SIGNING_KEY_SIZE ⦃ r => r.val = 4032 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.SIGNING_KEY_SIZE constants.signing_key_size constants.SEED_FOR_A_SIZE
    constants.SEED_FOR_SIGNING_SIZE constants.BYTES_FOR_VERIFICATION_KEY_HASH constants.ml_dsa_65.ROWS_IN_A
    constants.ml_dsa_65.COLUMNS_IN_A
  step*

/-- The size of a public key. -/
@[step] theorem vk65_spec : ml_dsa_generic.ml_dsa_65.VERIFICATION_KEY_SIZE ⦃ r => r.val = 1952 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.VERIFICATION_KEY_SIZE constants.verification_key_size
    constants.COEFFICIENTS_IN_RING_ELEMENT constants.ml_dsa_65.ROWS_IN_A constants.FIELD_MODULUS_MINUS_ONE_BIT_LENGTH
    constants.BITS_IN_LOWER_PART_OF_T constants.SEED_FOR_A_SIZE
  step*

/-- The loop of `generate_key_pair` that takes the NTT of each polynomial of `s₁`. -/
theorem kp65_loop_spec (e : Usize) (he : e.val = 5) (a : Std.Array Poly 5#usize)
    (hb : ∀ j < 5, Bounded (a[j]!).simd_units 4) :
    ml_dsa_generic.ml_dsa_65.generate_key_pair_loop portableOps ⟨0#usize, e⟩ a ⦃ r =>
      ∀ j < 5, (∀ n < 256, coeffQ (r[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (r[j]!).simd_units (4 + 8 * 6285312) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.generate_key_pair_loop
  apply Bridge.Refine.range_loop_spec _ e
    (fun i (s : Std.Array Poly 5#usize) =>
      (∀ j < i, (∀ n < 256, coeffQ (s[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (s[j]!).simd_units (4 + 8 * 6285312)) ∧ ∀ j, i ≤ j → s[j]! = a[j]!)
  · rintro i s hi ⟨h1, h2⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ e hi
    simp only [ml_dsa_generic.ml_dsa_65.generate_key_pair_loop.body, hn]
    step with Std.Array.index_mut_usize_spec s i (by simp; omega) as ⟨x, back, hx, hback⟩
    have ex : x = a[i.val]! := by
      rw [← h2 _ le_rfl, hx, Std.Array.getElem!_Nat_eq, getElem!_pos s.val i.val (by simp; omega)]
    step with poly_ntt_spec 4 x (by rw [ex]; exact hb i.val (by omega)) (by norm_num) as ⟨y, hy1, hy2⟩
    refine ⟨i', back y, hi', fun j hj => ?_, fun j hj => ?_, rfl⟩
    · by_cases hji : j = i.val
      · subst hji
        rw [hback, Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp; omega⟩, ← ex]
        exact ⟨hy1, hy2⟩
      · rw [hback, Std.Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hji)]
        exact h1 j (by omega)
    · rw [hback, Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
      exact h2 j (by omega)
  · rintro i s hi ⟨h1, -⟩
    simp only [ml_dsa_generic.ml_dsa_65.generate_key_pair_loop.body,
      Bridge.Refine.next_of_not_lt i e (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done s)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by omega)⟩
  · simp
  · exact ⟨fun j hj => absurd hj (by simp), fun j _ => rfl⟩


/-- **`generate_key_pair` of ML-DSA-65** writes the model's keys, `keygen (within (3 L))`, with
the lengths of the buffers it was given. -/
theorem generate_key_pair_65_spec (randomness : Std.Array Std.U8 32#usize) (sk vk : Slice Std.U8) (hsk : sk.length = 4032)
    (hvk : vk.length = 1952) (L : ℕ) (hL : keygenLanes mldsa65 L (seedOf randomness)) :
    ml_dsa_generic.ml_dsa_65.generate_key_pair portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      randomness sk vk ⦃ r => r.1.length = sk.length ∧ r.2.length = vk.length ∧
        (toByteArray r.2.val, toByteArray r.1.val) = keygen (within (3 * L)) mldsa65 (seedOf randomness) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.generate_key_pair
  simp only [libcrux_secrets.mem_requests.ct_classify, libcrux_secrets.mem_requests.ct_declassify, bind_ok]
  step as ⟨i1, hi1⟩
  step
  step as ⟨i3, hi3⟩
  step
  step with xof_init_spec as ⟨x0, hx0⟩
  simp only [lift, bind_ok]
  step with xof_absorb_spec x0 [] hx0 as ⟨x1, hx1⟩
  simp only [constants.ml_dsa_65.ROWS_IN_A, constants.ml_dsa_65.COLUMNS_IN_A]
  step with xof_absorb_final_spec x1 _ hx1 as ⟨x2, hx2⟩
  simp only [Std.Array.to_slice_mut]
  step with xof_squeeze_spec x2 _ hx2 as ⟨_, s3, hs3⟩
  have hs3l : s3.val.length = 128 := by
    have := congrArg ByteArray.size hs3; simp at this; exact this
  rw [from_slice_to_slice _ _ (by simpa using hs3l)]
  step with core.slice.Slice.split_at.spec s3 constants.SEED_FOR_A_SIZE (by simp [constants.SEED_FOR_A_SIZE, Slice.length]; omega) as ⟨sA, sR, hsA1, hsR1, hsA2, hsR2⟩
  step with core.slice.Slice.split_at.spec sR constants.SEED_FOR_ERROR_VECTORS_SIZE (by simp [constants.SEED_FOR_ERROR_VECTORS_SIZE, hsR1, constants.SEED_FOR_A_SIZE, Slice.length]; omega) as ⟨sE, sS, hsE1, hsE2, hsE3, hsE4⟩
  step with poly_zero_coeff_spec as ⟨z, hz⟩
  have hk : mldsa65.k = 6 := rfl
  have hl : mldsa65.l = 5 := rfl
  have hpe : mldsa65.eta = 4 := rfl
  have hout : toByteArray s3.val = keygenSeedBytes mldsa65 (seedOf randomness) := by
    rw [hs3]
    unfold keygenSeedBytes
    refine congrArg₂ Keccak.shake256 ?_ (by simp)
    apply ByteArray.ext
    rw [vectorToByteArray_seedOf, hk, hl]
    simp [toByteArray, toUInt8_cast_u8]
  have e32 : constants.SEED_FOR_A_SIZE.val = 32 := by simp [constants.SEED_FOR_A_SIZE]
  have e64 : constants.SEED_FOR_ERROR_VECTORS_SIZE.val = 64 := by simp [constants.SEED_FOR_ERROR_VECTORS_SIZE]
  have hAv : sA.val = window s3.val 0 32 := by rw [hsA2, e32]; simp [window]
  have hEv : sE.val = window s3.val 32 64 := by rw [hsE3, hsR2, e32, e64]; rfl
  have hSv : sS.val = window s3.val 96 32 := by
    rw [hsE4, hsR2, e32, e64, List.drop_drop]
    simp only [window]
    rw [List.take_of_length_le (by simp; omega)]
  have hm := lanes_matrix hL s3.val hs3l hout
  have hs := lanes_secret hL (by rw [hpe]; simp) s3.val hs3l hout
  rw [hk, hl] at hm
  rw [hk, hl, hpe] at hs
  simp only [constants.ml_dsa_65.ETA]
  step with sample_s1_and_s2_spec constants.Eta.Four sE (by simp [hEv, window]; omega)
    (Std.Array.repeat 11#usize z).to_slice (by simp) (3 * L)
    (fun r hr => by rw [hEv]; exact hs r (by simpa using hr)) as ⟨s6, hs6l, hs6⟩
  simp only [samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler.matrix_flat]
  step with matrix_flat_spec 5#usize (by decide) sA (by simp [hAv, window]; omega)
    (Std.Array.repeat 30#usize z).to_slice (by simp) L
    (fun idx hidx => by rw [hAv]; exact hm idx (by simpa using hidx)) as ⟨s8, hs8l, hs8⟩
  have hs6l' : s6.val.length = 11 := by simpa using hs6l
  have hs8l' : s8.val.length = 30 := by simpa using hs8l
  rw [from_slice_to_slice _ s6 (by simpa using hs6l'), from_slice_to_slice _ s8 (by simpa using hs8l')]
  step with slice_index_range_spec s6 0#usize 5#usize (by simp) (by rw [hs6l']; decide) as ⟨s10, hs10⟩
  step with copy_from_slice_spec _ (Std.Array.repeat 5#usize z).to_slice s10 (by simp [hs10, List.slice]; omega) as ⟨s11, hs11⟩
  subst hs11
  have hs10l : s11.val.length = 5 := by simp [hs10, List.slice]; omega
  have hfs : ((Std.Array.repeat 5#usize z).from_slice s11).val = s11.val :=
    Std.Array.from_slice_val _ _ (by simpa using hs10l)
  have hb : ∀ j < 5, Bounded (((Std.Array.repeat 5#usize z).from_slice s11)[j]!).simd_units 4 := by
    intro j hj n hn
    rw [Std.Array.getElem!_Nat_eq, hfs, hs10, show s6.val.slice 0 5 = s6.val.take 5 by simp [List.slice],
      getElem!_pos _ j (by simp; omega), List.getElem_take, ← getElem!_pos s6.val j (by omega)]
    have h := hs6 j (by simp; omega) n hn
    have hb := etaAcc_getElem!_bound 4 (by simp) (etaStream sE.val (3 * L) j) (3 * L) n
      (by have := hs j (by omega); rw [hEv]; omega)
    rw [h]; simp only [etaNat]; push_cast at hb ⊢; omega
  step with kp65_loop_spec ((Std.Array.repeat 5#usize z).from_slice s11).to_slice.len (by simp) _ hb as ⟨s1n, hs1n⟩
  have hs6b : ∀ r < 11, ∀ n < 256, -4 ≤ coeffZ (s6.val[r]!).simd_units n ∧ coeffZ (s6.val[r]!).simd_units n ≤ 4 := by
    intro r hr n hn
    have h := hs6 r (by simp; omega) n hn
    have hb := etaAcc_getElem!_bound 4 (by simp) (etaStream sE.val (3 * L) r) (3 * L) n
      (by have := hs r (by omega); rw [hEv]; omega)
    rw [h]; simp only [etaNat]; push_cast at hb ⊢; omega
  have hs8v : ∀ idx < 30, ∀ n < 256, coeffZ (s8.val[idx]!).simd_units n =
      (((accD (dsaStream sA.val 5 L idx) L)[n]! : ℕ) : ℤ) := fun idx hidx n hn =>
    hs8 idx (by simp; omega) n hn
  have hs8b : ∀ idx < 30, ∀ n < 256, 0 ≤ coeffZ (s8.val[idx]!).simd_units n ∧
      coeffZ (s8.val[idx]!).simd_units n < 8380417 := by
    intro idx hidx n hn
    rw [hs8v idx hidx n hn]
    have := accD_getElem!_lt (dsaStream sA.val 5 L idx) L n (by have := hm idx (by omega); rw [hAv]; omega)
    omega
  have hs1nv : ∀ j < 5, s1n.to_slice.val[j]! = s1n[j]! := fun j _ => by
    simp [Std.Array.getElem!_Nat_eq]
  step with compute_as1_plus_s2_spec 6#usize 5#usize (by simp) (by simp) s8 s1n.to_slice s6
    (Std.Array.repeat 6#usize z).to_slice (by simp; omega) (by simp) (by simp) (by simp; omega)
    (fun r hr j hj n hn => by
      rw [Slice.getElem!_Nat_eq]; exact hs8b _ (by simp at hr hj ⊢; omega) n hn)
    (fun j hj n hn => by
      rw [Slice.getElem!_Nat_eq, hs1nv j (by simpa using hj)]
      have := (hs1n j (by simpa using hj)).2 n hn
      constructor <;> omega)
    (fun r hr n hn => by
      rw [Slice.getElem!_Nat_eq]; have := hs6b (5 + r) (by simp at hr ⊢; omega) n hn
      simp only [show (5#usize).val = 5 from rfl]; constructor <;> omega)
    (fun r hr n hn => by
      rw [Slice.getElem!_Nat_eq]; simp at hr; interval_cases r <;> simp [hz n hn]) as ⟨junk, s17, hs17l, hs17⟩
  have hs17l' : s17.val.length = 6 := by simpa using hs17l
  rw [from_slice_to_slice _ s17 (by simpa using hs17l')]
  have hs17b : ∀ r < 6, ∀ n < 256, -4211202 ≤ coeffZ (s17.val[r]!).simd_units n ∧
      coeffZ (s17.val[r]!).simd_units n ≤ 4211202 := fun r hr n hn => by
    have := (hs17 r (by simpa using hr)).2 n hn
    rwa [Slice.getElem!_Nat_eq] at this
  step with power2round_vector_spec s17 (Std.Array.repeat 6#usize z).to_slice (by simp; omega)
    (fun r hr n hn => by
      rw [Slice.getElem!_Nat_eq]; have := hs17b r (by simp at hr; omega) n hn; constructor <;> omega)
    as ⟨s20, s21, hs20l, hs21l, hp⟩
  have hs21l' : s21.val.length = 6 := by have := hs21l; simp at this; omega
  rw [from_slice_to_slice _ s21 (by simpa using hs21l')]
  step with verification_key_serialize_spec sA (by simp [hAv, window]; omega) s21
    (fun i hi n hn => by
      have := (hp i (by simp at hi ⊢; omega) n hn).1
      rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
      rw [this]; exact (p2High_bounds _).1) vk
    (by have h1 : vk.val.length = 1952 := hvk; show vk.val.length = 32 + 320 * s21.val.length; omega) as ⟨vk1, hvk1l, hvk10, hvk11⟩
  step as ⟨i7, hi7⟩
  have hs20l' : s20.val.length = 6 := by have := hs20l; simp at this; omega
  rw [from_slice_to_slice _ s20 (by simpa using hs20l')]
  step with signing_key_serialize_spec constants.Eta.Four i7 (by rw [hi7]; rfl) sA sS vk1
    (by simp [hAv, window]; omega) (by simp [hSv, window]; omega) s6 s20
    (fun i hi n hn => by
      have := hs6b i (by simp at hi; omega) n hn; simp only [etaInt]; constructor <;> omega)
    (fun i hi n hn => by
      have := (hp i (by simp at hi ⊢; omega) n hn).2
      rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
      rw [this]
      have := p2Low_bounds (coeffZ (s17.val[i]!).simd_units n); constructor <;> omega)
    sk (by
      have h1 : sk.val.length = 4032 := hsk
      show sk.val.length = 128 + i7.val * s6.val.length + 416 * s20.val.length
      rw [hi7]; omega) as ⟨sk1, hsk1l, hsk10, hsk11, hsk12, hsk13, hsk14⟩
  have hi7' : i7.val = 128 := hi7
  have hs6l8 : s6.length = 11 := hs6l'
  have hs20l4 : s20.length = 6 := hs20l'
  have hs21l4 : s21.length = 6 := hs21l'
  have hs17l4 : s17.length = 6 := hs17l'
  have ha0 : ∀ j < 5, ((Std.Array.repeat 5#usize z).from_slice s11)[j]! = s6.val[j]! := by
    intro j hj
    rw [Std.Array.getElem!_Nat_eq, hfs, hs10, show s6.val.slice 0 5 = s6.val.take 5 by simp [List.slice],
      getElem!_pos _ j (by simp; omega), List.getElem_take, ← getElem!_pos s6.val j (by omega)]
  refine ⟨hsk1l, hvk1l, ?_⟩
  refine keygen_bytes mldsa65 constants.Eta.Four rfl L (seedOf randomness) s3.val hs3l hout
    (fun idx m => coeffZ (s8.val[idx]!).simd_units m) (fun r m => coeffZ (s6.val[r]!).simd_units m)
    (fun j m => coeffZ (s1n[j]!).simd_units m) (fun r m => coeffZ (s17.val[r]!).simd_units m)
    ?_ ?_ ?_ ?_ ?_ ?_ vk1.val ?_ ?_ ?_ sk1.val ?_ ?_ ?_ ?_ ?_ ?_
  · intro idx hidx m hm
    rw [hk, hl] at hidx; rw [hl, hs8v idx hidx m hm, hAv]
  · intro idx hidx; rw [hk, hl] at hidx; rw [hl]; exact hm idx (by omega)
  · intro r hr m hm
    rw [hl, hk] at hr; rw [hs6 r (by simp; omega) m hm, hEv]
  · intro r hr; rw [hl, hk] at hr; exact hs r (by omega)
  · intro j hj m hm
    rw [hl] at hj
    have h1 := (hs1n j hj).1 m hm
    rw [ha0 j hj] at h1
    exact h1
  · intro r hr m hm
    rw [hk] at hr
    have h1 := (hs17 r hr).1 m hm
    have hrd : rowDot s8 s1n.to_slice 5 r = fun m' => ∑ j ∈ Finset.range 5,
        ((coeffZ (s8.val[r * 5 + j]!).simd_units m' : ℤ) : Coeff) * ((coeffZ (s1n[j]!).simd_units m' : ℤ) : Coeff) := by
      funext m'; unfold rowDot
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [coeffQ, Slice.getElem!_Nat_eq, hs1nv j (by simpa using hj)]
    rw [hl]
    simp only [coeffQ, Slice.getElem!_Nat_eq] at h1
    rw [h1, hrd]
  · rw [hk]; have : vk1.length = 1952 := by rw [hvk1l]; exact hvk
    exact this
  · rw [hvk10, hAv]
  · intro i hi
    rw [hk] at hi
    refine PackedBits.congr (N := 256) (by norm_num) (by simp [window]; omega) (fun n hn => ?_)
      (hvk11 i (by omega))
    have := (hp i (by omega) n hn).1
    rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
    simp only [this]
  · rw [hk, hl]; have : sk1.length = 4032 := by rw [hsk1l]; exact hsk
    simp only [etaWidth]; exact this
  · rw [hsk10, hAv]
  · rw [hsk11, hSv]
  · exact hsk12
  · intro i hi
    rw [hl, hk] at hi
    have := hsk13 i (by omega)
    rw [hi7'] at this
    exact this
  · intro i hi
    rw [hk] at hi
    rw [hl, hk]
    refine PackedBits.congr (N := 256) (by norm_num) (by simp [window]; omega) (fun n hn => ?_)
      (by have := hsk14 i (by omega); rw [hi7', hs6l8] at this; exact this)
    have := (hp i (by omega) n hn).2
    rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
    simp only [this]
/-- **ML-DSA-65 key generation** (`ml_dsa_65::portable::generate_key_pair`) gives the model's
keys, `keygen exact mldsa65`, when `L` groups suffice for every lane the crate samples. -/
theorem generate_key_pair_65_eq (randomness : Std.Array Std.U8 32#usize) (L : ℕ)
    (hL : keygenLanes mldsa65 L (seedOf randomness)) :
    ml_dsa_65.portable.generate_key_pair randomness ⦃ kp =>
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa65 (seedOf randomness) ⦄ := by
  unfold ml_dsa_65.portable.generate_key_pair
    ml_dsa_generic.instantiations.portable.ml_dsa_65.generate_key_pair
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  step with generate_key_pair_65_spec randomness (Std.Array.repeat 4032#usize 0#u8).to_slice
    (Std.Array.repeat 1952#usize 0#u8).to_slice (by rw [Slice.length, Std.Array.val_to_slice]; exact Std.Array.length_eq _)
    (by rw [Slice.length, Std.Array.val_to_slice]; exact Std.Array.length_eq _) L hL as ⟨res, h1, h2, h⟩
  obtain ⟨s2, s3⟩ := res
  have h1' : s2.val.length = (4032#usize).val := by
    rw [show s2.val.length = s2.length from rfl, h1, Slice.length, Std.Array.val_to_slice]
    exact Std.Array.length_eq _
  have h2' : s3.val.length = (1952#usize).val := by
    rw [show s3.val.length = s3.length from rfl, h2, Slice.length, Std.Array.val_to_slice]
    exact Std.Array.length_eq _
  simp only [types.MLDSASigningKey.new, types.MLDSAVerificationKey.new, bind_ok]
  erw [bind_ok, WP.spec_ok]
  rw [Std.Array.from_slice_val _ _ h2', Std.Array.from_slice_val _ _ h1',
    keygen_within (keygenWithin_of_lanes (by decide) hL), ← h]

/-- The packed size of an `η` polynomial. -/
@[step] theorem err87_spec : ml_dsa_generic.ml_dsa_87.ERROR_RING_ELEMENT_SIZE ⦃ r => r.val = 96 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_87.ERROR_RING_ELEMENT_SIZE constants.error_ring_element_size
    constants.ml_dsa_87.BITS_PER_ERROR_COEFFICIENT constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

/-- The size of a secret key. -/
@[step] theorem sk87_spec : ml_dsa_generic.ml_dsa_87.SIGNING_KEY_SIZE ⦃ r => r.val = 4896 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_87.SIGNING_KEY_SIZE constants.signing_key_size constants.SEED_FOR_A_SIZE
    constants.SEED_FOR_SIGNING_SIZE constants.BYTES_FOR_VERIFICATION_KEY_HASH constants.ml_dsa_87.ROWS_IN_A
    constants.ml_dsa_87.COLUMNS_IN_A
  step*

/-- The size of a public key. -/
@[step] theorem vk87_spec : ml_dsa_generic.ml_dsa_87.VERIFICATION_KEY_SIZE ⦃ r => r.val = 2592 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_87.VERIFICATION_KEY_SIZE constants.verification_key_size
    constants.COEFFICIENTS_IN_RING_ELEMENT constants.ml_dsa_87.ROWS_IN_A constants.FIELD_MODULUS_MINUS_ONE_BIT_LENGTH
    constants.BITS_IN_LOWER_PART_OF_T constants.SEED_FOR_A_SIZE
  step*

/-- The loop of `generate_key_pair` that takes the NTT of each polynomial of `s₁`. -/
theorem kp87_loop_spec (e : Usize) (he : e.val = 7) (a : Std.Array Poly 7#usize)
    (hb : ∀ j < 7, Bounded (a[j]!).simd_units 4) :
    ml_dsa_generic.ml_dsa_87.generate_key_pair_loop portableOps ⟨0#usize, e⟩ a ⦃ r =>
      ∀ j < 7, (∀ n < 256, coeffQ (r[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (r[j]!).simd_units (4 + 8 * 6285312) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_87.generate_key_pair_loop
  apply Bridge.Refine.range_loop_spec _ e
    (fun i (s : Std.Array Poly 7#usize) =>
      (∀ j < i, (∀ n < 256, coeffQ (s[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (s[j]!).simd_units (4 + 8 * 6285312)) ∧ ∀ j, i ≤ j → s[j]! = a[j]!)
  · rintro i s hi ⟨h1, h2⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ e hi
    simp only [ml_dsa_generic.ml_dsa_87.generate_key_pair_loop.body, hn]
    step with Std.Array.index_mut_usize_spec s i (by simp; omega) as ⟨x, back, hx, hback⟩
    have ex : x = a[i.val]! := by
      rw [← h2 _ le_rfl, hx, Std.Array.getElem!_Nat_eq, getElem!_pos s.val i.val (by simp; omega)]
    step with poly_ntt_spec 4 x (by rw [ex]; exact hb i.val (by omega)) (by norm_num) as ⟨y, hy1, hy2⟩
    refine ⟨i', back y, hi', fun j hj => ?_, fun j hj => ?_, rfl⟩
    · by_cases hji : j = i.val
      · subst hji
        rw [hback, Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp; omega⟩, ← ex]
        exact ⟨hy1, hy2⟩
      · rw [hback, Std.Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hji)]
        exact h1 j (by omega)
    · rw [hback, Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
      exact h2 j (by omega)
  · rintro i s hi ⟨h1, -⟩
    simp only [ml_dsa_generic.ml_dsa_87.generate_key_pair_loop.body,
      Bridge.Refine.next_of_not_lt i e (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done s)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by omega)⟩
  · simp
  · exact ⟨fun j hj => absurd hj (by simp), fun j _ => rfl⟩


/-- **`generate_key_pair` of ML-DSA-87** writes the model's keys, `keygen (within (3 L))`, with
the lengths of the buffers it was given. -/
theorem generate_key_pair_87_spec (randomness : Std.Array Std.U8 32#usize) (sk vk : Slice Std.U8) (hsk : sk.length = 4896)
    (hvk : vk.length = 2592) (L : ℕ) (hL : keygenLanes mldsa87 L (seedOf randomness)) :
    ml_dsa_generic.ml_dsa_87.generate_key_pair portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      randomness sk vk ⦃ r => r.1.length = sk.length ∧ r.2.length = vk.length ∧
        (toByteArray r.2.val, toByteArray r.1.val) = keygen (within (3 * L)) mldsa87 (seedOf randomness) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_87.generate_key_pair
  simp only [libcrux_secrets.mem_requests.ct_classify, libcrux_secrets.mem_requests.ct_declassify, bind_ok]
  step as ⟨i1, hi1⟩
  step
  step as ⟨i3, hi3⟩
  step
  step with xof_init_spec as ⟨x0, hx0⟩
  simp only [lift, bind_ok]
  step with xof_absorb_spec x0 [] hx0 as ⟨x1, hx1⟩
  simp only [constants.ml_dsa_87.ROWS_IN_A, constants.ml_dsa_87.COLUMNS_IN_A]
  step with xof_absorb_final_spec x1 _ hx1 as ⟨x2, hx2⟩
  simp only [Std.Array.to_slice_mut]
  step with xof_squeeze_spec x2 _ hx2 as ⟨_, s3, hs3⟩
  have hs3l : s3.val.length = 128 := by
    have := congrArg ByteArray.size hs3; simp at this; exact this
  rw [from_slice_to_slice _ _ (by simpa using hs3l)]
  step with core.slice.Slice.split_at.spec s3 constants.SEED_FOR_A_SIZE (by simp [constants.SEED_FOR_A_SIZE, Slice.length]; omega) as ⟨sA, sR, hsA1, hsR1, hsA2, hsR2⟩
  step with core.slice.Slice.split_at.spec sR constants.SEED_FOR_ERROR_VECTORS_SIZE (by simp [constants.SEED_FOR_ERROR_VECTORS_SIZE, hsR1, constants.SEED_FOR_A_SIZE, Slice.length]; omega) as ⟨sE, sS, hsE1, hsE2, hsE3, hsE4⟩
  step with poly_zero_coeff_spec as ⟨z, hz⟩
  have hk : mldsa87.k = 8 := rfl
  have hl : mldsa87.l = 7 := rfl
  have hpe : mldsa87.eta = 2 := rfl
  have hout : toByteArray s3.val = keygenSeedBytes mldsa87 (seedOf randomness) := by
    rw [hs3]
    unfold keygenSeedBytes
    refine congrArg₂ Keccak.shake256 ?_ (by simp)
    apply ByteArray.ext
    rw [vectorToByteArray_seedOf, hk, hl]
    simp [toByteArray, toUInt8_cast_u8]
  have e32 : constants.SEED_FOR_A_SIZE.val = 32 := by simp [constants.SEED_FOR_A_SIZE]
  have e64 : constants.SEED_FOR_ERROR_VECTORS_SIZE.val = 64 := by simp [constants.SEED_FOR_ERROR_VECTORS_SIZE]
  have hAv : sA.val = window s3.val 0 32 := by rw [hsA2, e32]; simp [window]
  have hEv : sE.val = window s3.val 32 64 := by rw [hsE3, hsR2, e32, e64]; rfl
  have hSv : sS.val = window s3.val 96 32 := by
    rw [hsE4, hsR2, e32, e64, List.drop_drop]
    simp only [window]
    rw [List.take_of_length_le (by simp; omega)]
  have hm := lanes_matrix hL s3.val hs3l hout
  have hs := lanes_secret hL (by rw [hpe]; simp) s3.val hs3l hout
  rw [hk, hl] at hm
  rw [hk, hl, hpe] at hs
  simp only [constants.ml_dsa_87.ETA]
  step with sample_s1_and_s2_spec constants.Eta.Two sE (by simp [hEv, window]; omega)
    (Std.Array.repeat 15#usize z).to_slice (by simp) (3 * L)
    (fun r hr => by rw [hEv]; exact hs r (by simpa using hr)) as ⟨s6, hs6l, hs6⟩
  simp only [samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler.matrix_flat]
  step with matrix_flat_spec 7#usize (by decide) sA (by simp [hAv, window]; omega)
    (Std.Array.repeat 56#usize z).to_slice (by simp) L
    (fun idx hidx => by rw [hAv]; exact hm idx (by simpa using hidx)) as ⟨s8, hs8l, hs8⟩
  have hs6l' : s6.val.length = 15 := by simpa using hs6l
  have hs8l' : s8.val.length = 56 := by simpa using hs8l
  rw [from_slice_to_slice _ s6 (by simpa using hs6l'), from_slice_to_slice _ s8 (by simpa using hs8l')]
  step with slice_index_range_spec s6 0#usize 7#usize (by simp) (by rw [hs6l']; decide) as ⟨s10, hs10⟩
  step with copy_from_slice_spec _ (Std.Array.repeat 7#usize z).to_slice s10 (by simp [hs10, List.slice]; omega) as ⟨s11, hs11⟩
  subst hs11
  have hs10l : s11.val.length = 7 := by simp [hs10, List.slice]; omega
  have hfs : ((Std.Array.repeat 7#usize z).from_slice s11).val = s11.val :=
    Std.Array.from_slice_val _ _ (by simpa using hs10l)
  have hb : ∀ j < 7, Bounded (((Std.Array.repeat 7#usize z).from_slice s11)[j]!).simd_units 4 := by
    intro j hj n hn
    rw [Std.Array.getElem!_Nat_eq, hfs, hs10, show s6.val.slice 0 7 = s6.val.take 7 by simp [List.slice],
      getElem!_pos _ j (by simp; omega), List.getElem_take, ← getElem!_pos s6.val j (by omega)]
    have h := hs6 j (by simp; omega) n hn
    have hb := etaAcc_getElem!_bound 2 (by simp) (etaStream sE.val (3 * L) j) (3 * L) n
      (by have := hs j (by omega); rw [hEv]; omega)
    rw [h]; simp only [etaNat]; push_cast at hb ⊢; omega
  step with kp87_loop_spec ((Std.Array.repeat 7#usize z).from_slice s11).to_slice.len (by simp) _ hb as ⟨s1n, hs1n⟩
  have hs6b : ∀ r < 15, ∀ n < 256, -2 ≤ coeffZ (s6.val[r]!).simd_units n ∧ coeffZ (s6.val[r]!).simd_units n ≤ 2 := by
    intro r hr n hn
    have h := hs6 r (by simp; omega) n hn
    have hb := etaAcc_getElem!_bound 2 (by simp) (etaStream sE.val (3 * L) r) (3 * L) n
      (by have := hs r (by omega); rw [hEv]; omega)
    rw [h]; simp only [etaNat]; push_cast at hb ⊢; omega
  have hs8v : ∀ idx < 56, ∀ n < 256, coeffZ (s8.val[idx]!).simd_units n =
      (((accD (dsaStream sA.val 7 L idx) L)[n]! : ℕ) : ℤ) := fun idx hidx n hn =>
    hs8 idx (by simp; omega) n hn
  have hs8b : ∀ idx < 56, ∀ n < 256, 0 ≤ coeffZ (s8.val[idx]!).simd_units n ∧
      coeffZ (s8.val[idx]!).simd_units n < 8380417 := by
    intro idx hidx n hn
    rw [hs8v idx hidx n hn]
    have := accD_getElem!_lt (dsaStream sA.val 7 L idx) L n (by have := hm idx (by omega); rw [hAv]; omega)
    omega
  have hs1nv : ∀ j < 7, s1n.to_slice.val[j]! = s1n[j]! := fun j _ => by
    simp [Std.Array.getElem!_Nat_eq]
  step with compute_as1_plus_s2_spec 8#usize 7#usize (by simp) (by simp) s8 s1n.to_slice s6
    (Std.Array.repeat 8#usize z).to_slice (by simp; omega) (by simp) (by simp) (by simp; omega)
    (fun r hr j hj n hn => by
      rw [Slice.getElem!_Nat_eq]; exact hs8b _ (by simp at hr hj ⊢; omega) n hn)
    (fun j hj n hn => by
      rw [Slice.getElem!_Nat_eq, hs1nv j (by simpa using hj)]
      have := (hs1n j (by simpa using hj)).2 n hn
      constructor <;> omega)
    (fun r hr n hn => by
      rw [Slice.getElem!_Nat_eq]; have := hs6b (7 + r) (by simp at hr ⊢; omega) n hn
      simp only [show (7#usize).val = 7 from rfl]; constructor <;> omega)
    (fun r hr n hn => by
      rw [Slice.getElem!_Nat_eq]; simp at hr; interval_cases r <;> simp [hz n hn]) as ⟨junk, s17, hs17l, hs17⟩
  have hs17l' : s17.val.length = 8 := by simpa using hs17l
  rw [from_slice_to_slice _ s17 (by simpa using hs17l')]
  have hs17b : ∀ r < 8, ∀ n < 256, -4211202 ≤ coeffZ (s17.val[r]!).simd_units n ∧
      coeffZ (s17.val[r]!).simd_units n ≤ 4211202 := fun r hr n hn => by
    have := (hs17 r (by simpa using hr)).2 n hn
    rwa [Slice.getElem!_Nat_eq] at this
  step with power2round_vector_spec s17 (Std.Array.repeat 8#usize z).to_slice (by simp; omega)
    (fun r hr n hn => by
      rw [Slice.getElem!_Nat_eq]; have := hs17b r (by simp at hr; omega) n hn; constructor <;> omega)
    as ⟨s20, s21, hs20l, hs21l, hp⟩
  have hs21l' : s21.val.length = 8 := by have := hs21l; simp at this; omega
  rw [from_slice_to_slice _ s21 (by simpa using hs21l')]
  step with verification_key_serialize_spec sA (by simp [hAv, window]; omega) s21
    (fun i hi n hn => by
      have := (hp i (by simp at hi ⊢; omega) n hn).1
      rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
      rw [this]; exact (p2High_bounds _).1) vk
    (by have h1 : vk.val.length = 2592 := hvk; show vk.val.length = 32 + 320 * s21.val.length; omega) as ⟨vk1, hvk1l, hvk10, hvk11⟩
  step as ⟨i7, hi7⟩
  have hs20l' : s20.val.length = 8 := by have := hs20l; simp at this; omega
  rw [from_slice_to_slice _ s20 (by simpa using hs20l')]
  step with signing_key_serialize_spec constants.Eta.Two i7 (by rw [hi7]; rfl) sA sS vk1
    (by simp [hAv, window]; omega) (by simp [hSv, window]; omega) s6 s20
    (fun i hi n hn => by
      have := hs6b i (by simp at hi; omega) n hn; simp only [etaInt]; constructor <;> omega)
    (fun i hi n hn => by
      have := (hp i (by simp at hi ⊢; omega) n hn).2
      rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
      rw [this]
      have := p2Low_bounds (coeffZ (s17.val[i]!).simd_units n); constructor <;> omega)
    sk (by
      have h1 : sk.val.length = 4896 := hsk
      show sk.val.length = 128 + i7.val * s6.val.length + 416 * s20.val.length
      rw [hi7]; omega) as ⟨sk1, hsk1l, hsk10, hsk11, hsk12, hsk13, hsk14⟩
  have hi7' : i7.val = 96 := hi7
  have hs6l8 : s6.length = 15 := hs6l'
  have hs20l4 : s20.length = 8 := hs20l'
  have hs21l4 : s21.length = 8 := hs21l'
  have hs17l4 : s17.length = 8 := hs17l'
  have ha0 : ∀ j < 7, ((Std.Array.repeat 7#usize z).from_slice s11)[j]! = s6.val[j]! := by
    intro j hj
    rw [Std.Array.getElem!_Nat_eq, hfs, hs10, show s6.val.slice 0 7 = s6.val.take 7 by simp [List.slice],
      getElem!_pos _ j (by simp; omega), List.getElem_take, ← getElem!_pos s6.val j (by omega)]
  refine ⟨hsk1l, hvk1l, ?_⟩
  refine keygen_bytes mldsa87 constants.Eta.Two rfl L (seedOf randomness) s3.val hs3l hout
    (fun idx m => coeffZ (s8.val[idx]!).simd_units m) (fun r m => coeffZ (s6.val[r]!).simd_units m)
    (fun j m => coeffZ (s1n[j]!).simd_units m) (fun r m => coeffZ (s17.val[r]!).simd_units m)
    ?_ ?_ ?_ ?_ ?_ ?_ vk1.val ?_ ?_ ?_ sk1.val ?_ ?_ ?_ ?_ ?_ ?_
  · intro idx hidx m hm
    rw [hk, hl] at hidx; rw [hl, hs8v idx hidx m hm, hAv]
  · intro idx hidx; rw [hk, hl] at hidx; rw [hl]; exact hm idx (by omega)
  · intro r hr m hm
    rw [hl, hk] at hr; rw [hs6 r (by simp; omega) m hm, hEv]
  · intro r hr; rw [hl, hk] at hr; exact hs r (by omega)
  · intro j hj m hm
    rw [hl] at hj
    have h1 := (hs1n j hj).1 m hm
    rw [ha0 j hj] at h1
    exact h1
  · intro r hr m hm
    rw [hk] at hr
    have h1 := (hs17 r hr).1 m hm
    have hrd : rowDot s8 s1n.to_slice 7 r = fun m' => ∑ j ∈ Finset.range 7,
        ((coeffZ (s8.val[r * 7 + j]!).simd_units m' : ℤ) : Coeff) * ((coeffZ (s1n[j]!).simd_units m' : ℤ) : Coeff) := by
      funext m'; unfold rowDot
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [coeffQ, Slice.getElem!_Nat_eq, hs1nv j (by simpa using hj)]
    rw [hl]
    simp only [coeffQ, Slice.getElem!_Nat_eq] at h1
    rw [h1, hrd]
  · rw [hk]; have : vk1.length = 2592 := by rw [hvk1l]; exact hvk
    exact this
  · rw [hvk10, hAv]
  · intro i hi
    rw [hk] at hi
    refine PackedBits.congr (N := 256) (by norm_num) (by simp [window]; omega) (fun n hn => ?_)
      (hvk11 i (by omega))
    have := (hp i (by omega) n hn).1
    rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
    simp only [this]
  · rw [hk, hl]; have : sk1.length = 4896 := by rw [hsk1l]; exact hsk
    simp only [etaWidth]; exact this
  · rw [hsk10, hAv]
  · rw [hsk11, hSv]
  · exact hsk12
  · intro i hi
    rw [hl, hk] at hi
    have := hsk13 i (by omega)
    rw [hi7'] at this
    exact this
  · intro i hi
    rw [hk] at hi
    rw [hl, hk]
    refine PackedBits.congr (N := 256) (by norm_num) (by simp [window]; omega) (fun n hn => ?_)
      (by have := hsk14 i (by omega); rw [hi7', hs6l8] at this; exact this)
    have := (hp i (by omega) n hn).2
    rw [Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at this
    simp only [this]
/-- **ML-DSA-87 key generation** (`ml_dsa_87::portable::generate_key_pair`) gives the model's
keys, `keygen exact mldsa87`, when `L` groups suffice for every lane the crate samples. -/
theorem generate_key_pair_87_eq (randomness : Std.Array Std.U8 32#usize) (L : ℕ)
    (hL : keygenLanes mldsa87 L (seedOf randomness)) :
    ml_dsa_87.portable.generate_key_pair randomness ⦃ kp =>
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa87 (seedOf randomness) ⦄ := by
  unfold ml_dsa_87.portable.generate_key_pair
    ml_dsa_generic.instantiations.portable.ml_dsa_87.generate_key_pair
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  step with generate_key_pair_87_spec randomness (Std.Array.repeat 4896#usize 0#u8).to_slice
    (Std.Array.repeat 2592#usize 0#u8).to_slice (by rw [Slice.length, Std.Array.val_to_slice]; exact Std.Array.length_eq _)
    (by rw [Slice.length, Std.Array.val_to_slice]; exact Std.Array.length_eq _) L hL as ⟨res, h1, h2, h⟩
  obtain ⟨s2, s3⟩ := res
  have h1' : s2.val.length = (4896#usize).val := by
    rw [show s2.val.length = s2.length from rfl, h1, Slice.length, Std.Array.val_to_slice]
    exact Std.Array.length_eq _
  have h2' : s3.val.length = (2592#usize).val := by
    rw [show s3.val.length = s3.length from rfl, h2, Slice.length, Std.Array.val_to_slice]
    exact Std.Array.length_eq _
  simp only [types.MLDSASigningKey.new, types.MLDSAVerificationKey.new, bind_ok]
  erw [bind_ok, WP.spec_ok]
  rw [Std.Array.from_slice_val _ _ h2', Std.Array.from_slice_val _ _ h1',
    keygen_within (keygenWithin_of_lanes (by decide) hL), ← h]

end Bridge.MlDsa
