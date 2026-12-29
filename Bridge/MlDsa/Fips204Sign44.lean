module

public import Bridge.MlDsa.SignLoop
import all LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# Signing of `libcrux-ml-dsa` for ML-DSA-44 against FIPS 204

One iteration of the crate's attempt loop is the model's attempt (`sign44_body_spec`): it samples
the mask, computes `w = A y` and its decomposition, hashes the commitment, samples the challenge,
and makes the four checks of FIPS 204 and the hint, in the crate's order. The loop of attempts is
the model's (`sign44_loop_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result MLDSA MLDSA.Concrete LatticeCrypto.NTTCert Bridge.Refine libcrux_ml_dsa
  VCVio.Algorithms

namespace Bridge.MlDsa

/-- The NTT loop over the mask of ML-DSA-44. -/
theorem sign44_ntt_loop_spec (e : Usize) (he : e.val = 4) (a : Std.Array Poly 4#usize) (B : ℤ)
    (hB : B + 8 * 6285312 < 2 ^ 31) (hb : ∀ j < 4, Bounded (a[j]!).simd_units B) :
    ml_dsa_generic.ml_dsa_44.sign_internal_loop0_loop0 portableOps ⟨0#usize, e⟩ a ⦃ r =>
      ∀ j < 4, (∀ n < 256, coeffQ (r[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (r[j]!).simd_units (B + 8 * 6285312) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_44.sign_internal_loop0_loop0
  apply Bridge.Refine.range_loop_spec _ e
    (fun i (s : Std.Array Poly 4#usize) =>
      (∀ j < i, (∀ n < 256, coeffQ (s[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (s[j]!).simd_units (B + 8 * 6285312)) ∧ ∀ j, i ≤ j → s[j]! = a[j]!)
  · rintro i s hi ⟨h1, h2⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ e hi
    simp only [ml_dsa_generic.ml_dsa_44.sign_internal_loop0_loop0.body, hn]
    step with Std.Array.index_mut_usize_spec s i (by simp; omega) as ⟨x, back, hx, hback⟩
    have ex : x = a[i.val]! := by
      rw [← h2 _ le_rfl, hx, Std.Array.getElem!_Nat_eq, getElem!_pos s.val i.val (by simp; omega)]
    step with poly_ntt_spec B x (by rw [ex]; exact hb i.val (by omega)) hB as ⟨y, hy1, hy2⟩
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
    simp only [ml_dsa_generic.ml_dsa_44.sign_internal_loop0_loop0.body,
      Bridge.Refine.next_of_not_lt i e (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (ControlFlow.done s)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by omega)⟩
  · simp
  · exact ⟨fun j hj => absurd hj (by simp), fun j _ => rfl⟩

/-- `γ₂` of ML-DSA-44. -/
@[step] theorem gamma2_44_spec : constants.ml_dsa_44.GAMMA2 ⦃ r => r.val = 95232 ⦄ := by
  unfold constants.ml_dsa_44.GAMMA2 constants.FIELD_MODULUS
  step*

/-- `β` of ML-DSA-44. -/
@[step] theorem beta44_spec : ml_dsa_generic.ml_dsa_44.BETA ⦃ r => r.val = 78 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_44.BETA constants.beta constants.ml_dsa_44.ONES_IN_VERIFIER_CHALLENGE
    constants.ml_dsa_44.ETA
  step*
  rw [UScalar.hcast_val_eq, i_post]
  decide

/-- The packed size of a commitment polynomial of ML-DSA-44. -/
@[step] theorem commit44_spec : ml_dsa_generic.ml_dsa_44.COMMITMENT_RING_ELEMENT_SIZE ⦃ r => r.val = 192 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_44.COMMITMENT_RING_ELEMENT_SIZE constants.commitment_ring_element_size
    constants.ml_dsa_44.BITS_PER_COMMITMENT_COEFFICIENT constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

/-- One attempt of the model, for ML-DSA-44. -/
abbrev attempt44 (N : ℕ) (sk : SecretKey mldsa44) (aHat : TqMatrix mldsa44.k mldsa44.l) (mu rhoP : Bytes 64)
    (i : ℕ) : Option ByteArray :=
  encAttempt (within N) mldsa44 sk aHat mu rhoP (i * mldsa44.l)

/-- **One attempt of the crate's loop, for ML-DSA-44**: with the key's vectors in the NTT domain,
the matrix, `μ` and `ρ'` linked to the model's, the crate's iteration rejects exactly when the
model's attempt does, and otherwise stops the loop with the signature that the model encodes. -/
theorem sign44_body_spec (N : ℕ) (hN : 8 ≤ N) (sk : SecretKey mldsa44)
    (aHat : TqMatrix mldsa44.k mldsa44.l) (mu rhoP : Bytes 64)
    (E1 E2 E0 : ℕ → ℕ → ℤ)
    (hE1 : ∀ (j : Fin mldsa44.l) (n : Fin ringDegree), (sk.s1.get j).get n = (E1 j.val n.val : Coeff))
    (hE1b : ∀ j < 4, ∀ n < 256, -2 ≤ E1 j n ∧ E1 j n ≤ 2)
    (hE2 : ∀ (j : Fin mldsa44.k) (n : Fin ringDegree), (sk.s2.get j).get n = (E2 j.val n.val : Coeff))
    (hE2b : ∀ j < 4, ∀ n < 256, -2 ≤ E2 j n ∧ E2 j n ≤ 2)
    (hE0 : ∀ (j : Fin mldsa44.k) (n : Fin ringDegree), (sk.t0.get j).get n = (E0 j.val n.val : Coeff))
    (hE0b : ∀ j < 4, ∀ n < 256, -4096 ≤ E0 j n ∧ E0 j n ≤ 4096)
    (hWN : attemptsWithin mldsa44 N sk aHat mu rhoP 0)
    (pre : Poly) (hpre : ∀ n < 256, coeffZ pre.simd_units n = 0)
    (shake : hash_functions.portable.Shake256Xof) (hsh : Bridge.Keccak.ShakeAbsorbed shake.state [])
    (s1n s2n t0n : Std.Array Poly 4#usize)
    (hs1n : ∀ j (hj : j < 4), (∀ m < 256, coeffQ (s1n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.s1.get ⟨j, hj⟩))) m) ∧ Bounded (s1n.val[j]!).simd_units (2 ^ 26))
    (hs2n : ∀ j (hj : j < 4), (∀ m < 256, coeffQ (s2n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.s2.get ⟨j, hj⟩))) m) ∧ Bounded (s2n.val[j]!).simd_units (2 ^ 26))
    (ht0n : ∀ j (hj : j < 4), (∀ m < 256, coeffQ (t0n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.t0.get ⟨j, hj⟩))) m) ∧ Bounded (t0n.val[j]!).simd_units (2 ^ 26))
    (matrix : Std.Array Poly 16#usize)
    (hA : ∀ (r : Fin mldsa44.k) (s : Fin mldsa44.l) (m : Fin polyBackend.degree),
      polyBackend.coeff ((aHat.get r).get s).coeffs m = coeffQ (matrix.val[r.val * 4 + s.val]!).simd_units m.val)
    (hAb : ∀ idx < 16, ∀ n < 256, 0 ≤ coeffZ (matrix.val[idx]!).simd_units n ∧
      coeffZ (matrix.val[idx]!).simd_units n < 8380417)
    (mr ms : Std.Array Std.U8 64#usize) (hmr : toByteArray mr.val = vectorToByteArray mu)
    (hms : toByteArray ms.val = vectorToByteArray rhoP)
    (ds : Std.U16) (att : Usize)
    (o : Option (Std.Array Std.U8 32#usize) × Option (Std.Array Poly 4#usize) ×
      Option (Std.Array (Std.Array Std.I32 256#usize) 4#usize))
    (hatt : att.val ≤ signingAttempts)
    (hpc : att.val < signingAttempts → ds.val = att.val * 4 ∧ o = (none, none, none) ∧
      (List.range' 0 att.val).findSome? (attempt44 N sk aHat mu rhoP) = none) :
    ml_dsa_generic.ml_dsa_44.sign_internal_loop0.body portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      pre shake s1n s2n t0n matrix mr ms ds att o.1 o.2.1 o.2.2 ⦃ r => match r with
        | .done y => att.val = signingAttempts ∧ y = o
        | .cont st => att.val < signingAttempts ∧
          ((attempt44 N sk aHat mu rhoP att.val = none ∧ st.1.val = (att.val + 1) * 4 ∧
              st.2.1.val = att.val + 1 ∧ st.2.2 = o) ∨
           (∃ b c rs h, attempt44 N sk aHat mu rhoP att.val = some b ∧ st.2.1.val = signingAttempts ∧
             st.2.2 = (some c, some rs, some h) ∧ SigRel mldsa44 b c.val rs.val h.to_slice)) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_44.sign_internal_loop0.body
  by_cases hlt : att.val < signingAttempts
  swap
  · have h814 : att.val = signingAttempts := by omega
    have : ¬ (att < constants.REJECTION_SAMPLE_BOUND_SIGN) := by
      simp only [constants.REJECTION_SAMPLE_BOUND_SIGN, UScalar.lt_equiv]; rw [h814]; decide
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨h814, trivial⟩
  obtain ⟨hds, ho, hF⟩ := hpc hlt
  have hball := ball_of_attempts sk aHat mu rhoP hWN att.val hlt hF
  have hlt' : att < constants.REJECTION_SAMPLE_BOUND_SIGN := by
    simp only [constants.REJECTION_SAMPLE_BOUND_SIGN, UScalar.lt_equiv]; exact hlt
  simp only [hlt', ↓reduceIte, lift, bind_ok, libcrux_secrets.mem_requests.ct_declassify]
  step as ⟨att1, hatt1⟩
  simp only [Std.Array.to_slice_mut, constants.ml_dsa_44.COLUMNS_IN_A, constants.ml_dsa_44.GAMMA1_EXPONENT,
    constants.ml_dsa_44.ROWS_IN_A]
  step with sample_mask_vector_spec 4#usize 17#usize (by simp) (by simp) ms ds
    (by simp only [hds]; simp [U16.max, U16.numBits]; unfold signingAttempts at hlt; omega)
    (Std.Array.repeat 4#usize pre).to_slice (by simp) as ⟨ds1, maskS, hds1, hml, hmask⟩
  have hml' : maskS.val.length = 4 := by simpa using hml
  set MA := (Std.Array.repeat 4#usize pre).from_slice maskS with hMA
  have hMAv : MA.val = maskS.val := Std.Array.from_slice_val _ _ (by simpa using hml')
  have hmaskb : ∀ j < 4, ∀ n < 256, -(2 ^ 17 : ℤ) < coeffZ (MA.val[j]!).simd_units n ∧
      coeffZ (MA.val[j]!).simd_units n ≤ 2 ^ 17 := by
    intro j hj n hn
    rw [hMAv, hmask j (by simpa using hj) n hn]
    have := bitsNat_lt 18 (fun t => byteBit (maskBytes ms.val ds.val j 576) (18 * n + t))
    constructor <;> push_cast <;> omega
  rw [poly_array_clone, bind_ok]
  step with sign44_ntt_loop_spec MA.to_slice.len (by simp) MA (2 ^ 17) (by norm_num)
    (fun j hj n hn => by
      have := hmaskb j hj n hn; rw [Std.Array.getElem!_Nat_eq]; constructor <;> omega) as ⟨Yn, hYn⟩
  have tsl : ∀ {n : Usize} (a : Std.Array Poly n) (j : ℕ), a.to_slice[j]! = a.val[j]! := by
    intro n a j; rw [Slice.getElem!_Nat_eq, Std.Array.val_to_slice]
  step with compute_matrix_x_mask_spec 4#usize 4#usize (by simp) matrix.to_slice Yn.to_slice
    (Std.Array.repeat 4#usize pre).to_slice (by simp) (by simp) (by simp)
    (fun r hr j hj n hn => by rw [tsl]; exact hAb _ (by simp at hr hj ⊢; omega) n hn)
    (fun j hj n hn => by
      rw [tsl, ← Std.Array.getElem!_Nat_eq]; have := (hYn j (by simpa using hj)).2 n hn; constructor <;> omega)
    (fun r hr n hn => by rw [tsl]; simp at hr; interval_cases r <;> simp [hpre n hn]) as ⟨Wres, hWl, hW⟩
  have hWl' : Wres.val.length = 4 := by simpa using hWl
  set WA := (Std.Array.repeat 4#usize pre).from_slice Wres with hWA
  have hWAv : WA.val = Wres.val := Std.Array.from_slice_val _ _ (by simpa using hWl')
  step as ⟨g2, hg2⟩
  step with decompose_vector_spec 4#usize g2 WA.to_slice (Std.Array.repeat 4#usize pre).to_slice
    (Std.Array.repeat 4#usize pre).to_slice (Or.inl hg2) (by simp) (by simp) (by simp)
    (fun r hr n hn => by
      rw [tsl, hWAv, ← Slice.getElem!_Nat_eq]; have := (hW r (by simpa using hr)).2 n hn
      constructor <;> omega) as ⟨w0S, w1S, hw0l, hw1l, hdec⟩
  have hWr : ∀ r < 4, ∀ n < 256, coeffZ (WA.to_slice[r]!).simd_units n = coeffZ (Wres.val[r]!).simd_units n := by
    intro r hr n hn; rw [tsl, hWAv]
  step as ⟨i2, hi2⟩
  have hw1l' : w1S.val.length = 4 := by simpa using hw1l
  set CA := (Std.Array.repeat 4#usize pre).from_slice w1S with hCA
  have hCAv : CA.val = w1S.val := Std.Array.from_slice_val _ _ (by simpa using hw1l')
  have hhigh : ∀ r < 4, ∀ n < 256, 0 ≤ coeffZ (CA.val[r]!).simd_units n ∧
      coeffZ (CA.val[r]!).simd_units n < 2 ^ 6 := by
    intro r hr n hn
    rw [hCAv, ← Slice.getElem!_Nat_eq, (hdec r (by simpa using hr) n hn).1, hg2]
    suffices H : ∀ x : ℤ, 0 ≤ decomposeHigh 95232 (x % 8380417) ∧
        decomposeHigh 95232 (x % 8380417) < 2 ^ 6 from H _
    intro x
    have := decomposeHigh_bounds (g := 95232) (Or.inl rfl)
      (Int.emod_nonneg x (b := 8380417) (by norm_num)) (Int.emod_lt_of_pos x (b := 8380417) (by norm_num))
    have h64 : (2 : ℤ) ^ 6 = 64 := by norm_num
    rw [h64]; omega
  step with commitment_serialize_vector_spec 6 (Or.inr rfl) i2 (by rw [hi2]) CA.to_slice
    (fun i hi n hn => by rw [Std.Array.val_to_slice]; exact hhigh i (by simpa using hi) n hn)
    (Std.Array.repeat 768#usize 0#u8).to_slice (by
      rw [Slice.length, Std.Array.val_to_slice, Std.Array.length_eq, Slice.length, Std.Array.val_to_slice,
        Std.Array.length_eq, hi2]; rfl) as ⟨ser, hserl, hser⟩
  step with xof_absorb_spec shake [] hsh mr.to_slice as ⟨x1, hx1⟩
  have hserl' : ser.val.length = 768 := by
    change ser.length = 768
    rw [hserl, Slice.length, Std.Array.val_to_slice, Std.Array.length_eq]; rfl
  rw [from_slice_to_slice _ ser (by rw [hserl']; rfl)]
  step with xof_absorb_final_spec x1 _ hx1 ser as ⟨x2, hx2⟩
  step with xof_squeeze_spec x2 _ hx2 (Std.Array.repeat 32#usize 0#u8).to_slice as ⟨junk, s18, hs18⟩
  have hs18l : s18.val.length = 32 := by
    have := congrArg ByteArray.size hs18
    rw [VCVio.Algorithms.Keccak.shake256_size, size_toByteArray] at this
    rw [this]; rfl
  rw [from_slice_to_slice _ s18 (by rw [hs18l]; rfl)]
  -- The model's mask, `A y` and commitment hash, from the crate's.
  set y := ((within N).prims mldsa44).expandMask rhoP (att.val * mldsa44.l) with hy
  have hY : ∀ (j : Fin mldsa44.l) (n : Fin ringDegree),
      (y.get j).get n = (coeffZ (MA.val[j.val]!).simd_units n.val : Coeff) := by
    intro j n
    have hds' : att.val * mldsa44.l = ds.val := by rw [hds]; rfl
    rw [hy, hds', mask_coeff (within N) mldsa44 17 (Or.inl rfl) rfl rfl rhoP ms.val hms ds.val j.val
      (MA.val[j.val]!) (by rw [hMAv]; exact hmask j.val (by exact j.isLt)) j.isLt n.val n.isLt]
  have hYl : ∀ j (hj : j < mldsa44.l), ∀ m < 256, coeffQ (Yn.to_slice[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (y.get ⟨j, hj⟩))) m := by
    intro j hj m hm
    have h1 := (hYn j hj).1 m hm
    rw [tsl, ← Std.Array.getElem!_Nat_eq]
    refine h1.trans ?_
    refine nttZ_congr (fun m' hm' => ?_) m hm
    rw [coeffAt_of_lt _ (show m' < polyBackend.degree from hm'), Std.Array.getElem!_Nat_eq]
    have h2 := hY ⟨j, hj⟩ ⟨m', hm'⟩
    show ((coeffZ (MA.val[j]!).simd_units m' : ℤ) : Coeff) = (y.get ⟨j, hj⟩).get ⟨m', hm'⟩
    exact h2.symm
  have hWlink := w_link mldsa44 aHat y matrix.to_slice Yn.to_slice Wres
    (fun r s m => by rw [tsl]; exact hA r s m) hYl (fun r hr n hn => (hW r (by exact hr)).1 n hn)
  have hWv : ∀ (r : Fin mldsa44.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffMatVecMul aHat y).get r).get n =
        (coeffZ (Wres.val[r.val]!).simd_units n.val : Coeff) := fun r n =>
    (hWlink r n).trans (by rw [Slice.getElem!_Nat_eq])
  have hout : toByteArray s18.val = Keccak.shake256
      ⟨(mr.val.map toUInt8 ++ ser.val.map toUInt8).toArray⟩ (mldsa44.lambda / 4) := by
    rw [hs18]; simp only [List.nil_append, Std.Array.val_to_slice, Std.Array.length_eq]; rfl
  have hser' : ∀ i < mldsa44.k, PackedBits 6
      (fun n => (decomposeHigh mldsa44.gamma2 (coeffZ (Wres.val[i]!).simd_units n % 8380417)).toNat)
      ((window ser.val (32 * 6 * i) (32 * 6)).map toUInt8) := by
    intro i hi
    have hi4 : i < 4 := hi
    have h := hser i (by simpa using hi4)
    rw [hi2] at h
    rw [show 32 * 6 * i = 192 * i by ring, show 32 * 6 = 192 from rfl]
    refine PackedBits.congr (by norm_num) (N := 256) ?_ (fun n hn => ?_) h
    · simp only [List.length_map, window, List.length_take]; omega
    · rw [Std.Array.val_to_slice, hCAv, ← Slice.getElem!_Nat_eq, (hdec i (by simpa using hi4) n hn).1, hg2,
        hWr i hi4 n hn]; rfl
  have hch : toByteArray s18.val =
      vectorToByteArray (attemptHash mldsa44 ((within N).prims mldsa44) aHat mu rhoP (att.val * mldsa44.l)) :=
    commit_hash_link mldsa44 (within N) 6 (by unfold simpleWidth; rfl) (Or.inl rfl)
      (concreteNTTRingOps.coeffMatVecMul aHat y) (fun r n => coeffZ (Wres.val[r]!).simd_units n) hWv
      mu mr.val ser.val s18.val hmr (by rw [hserl']; rfl) hser' hout
  -- The challenge.
  have hball' : (sampleInBallWithin 39 N (toByteArray s18.val)).isSome := by rw [hch]; exact hball
  obtain ⟨hlim, hcl⟩ := challenge_link 39 N (by norm_num) hN s18.val hball'
  simp only [constants.ml_dsa_44.ONES_IN_VERIFIER_CHALLENGE]
  step with sample_challenge_spec s18 (by rw [hs18l]; norm_num) 39#usize (by decide) pre (N - 8) hlim
    as ⟨C, hC⟩
  have hCb : ∀ n < 256, -1 ≤ coeffZ C.simd_units n ∧ coeffZ C.simd_units n ≤ 1 := by
    intro n hn; rw [hC n hn]; exact ⟨(hcl n hn).2.1, (hcl n hn).2.2⟩
  step with poly_ntt_spec 1 C hCb (by norm_num) as ⟨Cn, hCn, hCnb⟩
  have hCn26 : Bounded Cn.simd_units (2 ^ 26) := fun n hn => by
    have := hCnb n hn; constructor <;> omega
  rw [poly_array_clone, bind_ok, poly_array_clone, bind_ok]
  step with vector_times_ring_element_spec s1n.to_slice Cn
    (fun i hi n hn => by rw [tsl]; exact (hs1n i (by simpa using hi)).2 n hn) hCn26 as ⟨cs1, hcs1l, hcs1⟩
  step with vector_times_ring_element_spec s2n.to_slice Cn
    (fun i hi n hn => by rw [tsl]; exact (hs2n i (by simpa using hi)).2 n hn) hCn26 as ⟨cs2, hcs2l, hcs2⟩
  have hcs1l' : cs1.val.length = 4 := by simpa using hcs1l
  have hcs2l' : cs2.val.length = 4 := by simpa using hcs2l
  set CS1 := s1n.from_slice cs1 with hCS1
  set CS2 := s2n.from_slice cs2 with hCS2
  have hCS1v : CS1.val = cs1.val := Std.Array.from_slice_val _ _ (by simpa using hcs1l')
  have hCS2v : CS2.val = cs2.val := Std.Array.from_slice_val _ _ (by simpa using hcs2l')
  have hX1v : ∀ j < 4, ∀ n < 256, -4211198 ≤ coeffZ (CS1.val[j]!).simd_units n ∧
      coeffZ (CS1.val[j]!).simd_units n ≤ 4211198 := by
    intro j hj n hn; rw [hCS1v, ← Slice.getElem!_Nat_eq]; exact (hcs1 j (by simpa using hj)).2 n hn
  have hX2v : ∀ j < 4, ∀ n < 256, -4211198 ≤ coeffZ (CS2.val[j]!).simd_units n ∧
      coeffZ (CS2.val[j]!).simd_units n ≤ 4211198 := by
    intro j hj n hn; rw [hCS2v, ← Slice.getElem!_Nat_eq]; exact (hcs2 j (by simpa using hj)).2 n hn
  have hw1l2 : w0S.val.length = 4 := by simpa using hw0l
  set W0 := (Std.Array.repeat 4#usize pre).from_slice w0S with hW0
  have hW0v : W0.val = w0S.val := Std.Array.from_slice_val _ _ (by simpa using hw1l2)
  have hlow : ∀ r < 4, ∀ n < 256, coeffZ (W0.val[r]!).simd_units n =
      decomposeLow 95232 (coeffZ (Wres.val[r]!).simd_units n % 8380417) := by
    intro r hr n hn
    rw [hW0v, ← Slice.getElem!_Nat_eq, (hdec r (by simpa using hr) n hn).2, hg2, hWr r hr n hn]
  have hlowb : ∀ r < 4, ∀ n < 256, -95232 ≤ coeffZ (W0.val[r]!).simd_units n ∧
      coeffZ (W0.val[r]!).simd_units n ≤ 95232 := by
    intro r hr n hn; rw [hlow r hr n hn]
    exact decomposeLow_bounds 95232 _ (Or.inl rfl) (Int.emod_nonneg _ (by norm_num))
      (Int.emod_lt_of_pos _ (by norm_num))
  step with add_vectors_spec 4#usize MA.to_slice CS1.to_slice (by simp) (by simp)
    (fun i hi n hn => by
      rw [tsl, tsl]; have := hmaskb i hi n hn; have := hX1v i hi n hn; constructor <;> omega) as ⟨zS, hzl, hz⟩
  step with subtract_vectors_spec 4#usize W0.to_slice CS2.to_slice (by simp) (by simp)
    (fun i hi n hn => by
      rw [tsl, tsl]; have := hlowb i hi n hn; have := hX2v i hi n hn; constructor <;> omega) as ⟨rS, hrl, hr⟩
  -- The model's challenge and products, from the crate's.
  set c := ((within N).prims mldsa44).sampleInBall
    (attemptHash mldsa44 ((within N).prims mldsa44) aHat mu rhoP (att.val * mldsa44.l)) with hc
  have hcget : ∀ m (hm : m < 256), c.get ⟨m, hm⟩ = (coeffZ C.simd_units m : Coeff) := by
    intro m hm
    have h1 : c = (sampleInBallWithin 39 N (toByteArray s18.val)).getD 0 := by rw [hch]; rfl
    rw [h1, (hcl m hm).1, hC m hm]
  have hCl : ∀ m < 256, coeffQ Cn.simd_units m = nttZ (coeffAt (polyBackend.coeff c)) m := by
    intro m hm; rw [hCn m hm]; refine nttZ_congr (fun m' hm' => ?_) m hm
    rw [coeffAt_of_lt _ (show m' < polyBackend.degree from hm')]
    show ((coeffZ C.simd_units m' : ℤ) : Coeff) = c.get ⟨m', hm'⟩
    exact (hcget m' hm').symm
  have hX1 : ∀ (j : Fin mldsa44.l) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul c sk.s1).get j).get n =
        (coeffZ (CS1.val[j.val]!).simd_units n.val : Coeff) := fun j n => by
    rw [smul_link c sk.s1 s1n.to_slice cs1 Cn hCl (fun j hj m hm => by rw [tsl]; exact (hs1n j hj).1 m hm)
      (fun j hj n hn => (hcs1 j (by have : j < 4 := hj; simpa using this)).1 n hn) j n,
      hCS1v, Slice.getElem!_Nat_eq]
  have hX2 : ∀ (j : Fin mldsa44.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul c sk.s2).get j).get n =
        (coeffZ (CS2.val[j.val]!).simd_units n.val : Coeff) := fun j n => by
    rw [smul_link c sk.s2 s2n.to_slice cs2 Cn hCl (fun j hj m hm => by rw [tsl]; exact (hs2n j hj).1 m hm)
      (fun j hj n hn => (hcs2 j (by have : j < 4 := hj; simpa using this)).1 n hn) j n,
      hCS2v, Slice.getElem!_Nat_eq]
  have key := fun (X0 : ℕ → ℕ → ℤ)
      (hX0 : ∀ (j : Fin mldsa44.k) (n : Fin ringDegree),
        ((concreteNTTRingOps.coeffScalarVecMul c sk.t0).get j).get n = (X0 j.val n.val : Coeff))
      (hX0b : ∀ j < mldsa44.k, ∀ n < 256, -4211198 ≤ X0 j n ∧ X0 j n ≤ 4211198) =>
    crate_attempt mldsa44 N (Or.inl rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hN sk aHat mu rhoP (att.val * mldsa44.l) E1 E2 E0 hE1 hE1b hE2 hE2b hE0 hE0b s18.val hch
      (fun j n => coeffZ (MA.val[j]!).simd_units n) (fun r n => coeffZ (Wres.val[r]!).simd_units n)
      (fun j n => coeffZ (CS1.val[j]!).simd_units n) (fun j n => coeffZ (CS2.val[j]!).simd_units n) X0
      hY hmaskb hWv hX1 hX1v hX2 hX2v hX0 hX0b
  -- The response `z = y + c s₁`.
  have hzl' : zS.val.length = 4 := by simpa using hzl
  set ZA := MA.from_slice zS with hZA
  have hZAv : ZA.val = zS.val := Std.Array.from_slice_val _ _ (by simpa using hzl')
  have hZ : ∀ j < 4, ∀ n < 256, coeffZ (ZA.val[j]!).simd_units n =
      coeffZ (MA.val[j]!).simd_units n + coeffZ (CS1.val[j]!).simd_units n := by
    intro j hj n hn; rw [hZAv, ← Slice.getElem!_Nat_eq, hz j hj n hn, tsl, tsl]
  have hrl' : rS.val.length = 4 := by simpa using hrl
  set RA := W0.from_slice rS with hRA
  have hRAv : RA.val = rS.val := Std.Array.from_slice_val _ _ (by simpa using hrl')
  have hR : ∀ j < 4, ∀ n < 256, coeffZ (RA.val[j]!).simd_units n =
      decomposeLow 95232 (coeffZ (Wres.val[j]!).simd_units n % 8380417) - coeffZ (CS2.val[j]!).simd_units n := by
    intro j hj n hn; rw [hRAv, ← Slice.getElem!_Nat_eq, hr j hj n hn, tsl, tsl, hlow j hj n hn]
  -- A stand-in for `c t₀` in the branches that reject before the crate computes it.
  set X0c : ℕ → ℕ → ℤ := fun j n => if h : j < 4 ∧ n < 256 then
    LatticeCrypto.centeredRepr (((concreteNTTRingOps.coeffScalarVecMul c sk.t0).get ⟨j, h.1⟩).get ⟨n, h.2⟩)
    else 0 with hX0c
  have hX0cl : ∀ (j : Fin mldsa44.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul c sk.t0).get j).get n = (X0c j.val n.val : Coeff) := by
    intro j n
    rw [hX0c]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ⟨j.isLt, n.isLt⟩)]
    exact LatticeCrypto.centeredRepr_intCast _
  have hX0cb : ∀ j < mldsa44.k, ∀ n < 256, -4211198 ≤ X0c j n ∧ X0c j n ≤ 4211198 := by
    intro j hj n hn
    rw [hX0c]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ⟨hj, hn⟩)]
    have := LatticeCrypto.centeredRepr_abs_le
      (((concreteNTTRingOps.coeffScalarVecMul c sk.t0).get ⟨j, hj⟩).get ⟨n, hn⟩)
    have hq : modulus / 2 = 4190208 := rfl
    omega
  have keyc := key X0c hX0cl hX0cb
  have e17 : (1#i32 <<< (17#usize) : Result Std.I32) = ok 131072#i32 := by rfl
  rw [e17, bind_ok]
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step with vector_infinity_norm_exceeds_spec ZA.to_slice i5 (fun r hr n hn => by
    rw [tsl, hZ r (by simpa using hr) n hn]
    have := hmaskb r (by simpa using hr) n hn; have := hX1v r (by simpa using hr) n hn
    constructor <;> omega) as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte, WP.spec_ok]
    refine ⟨hlt, Or.inl ⟨?_, by rw [hds1, hds]; ring, by rw [hatt1], trivial⟩⟩
    obtain ⟨r, hr, n, hn, hge⟩ := hb.1 hbt
    refine keyc.1 ⟨r, by exact (by simpa using hr : r < 4), n, hn, ?_⟩
    rw [tsl, hZ r (by simpa using hr) n hn] at hge
    have : ((mldsa44.gamma1 - mldsa44.beta : ℕ) : ℤ) = 130994 := rfl
    rw [this]; omega
  have hbf : ¬ ∃ j < mldsa44.l, ∃ n < 256, ((mldsa44.gamma1 - mldsa44.beta : ℕ) : ℤ) ≤
      |coeffZ (MA.val[j]!).simd_units n + coeffZ (CS1.val[j]!).simd_units n| := by
    rintro ⟨r, hr, n, hn, hge⟩
    have hr4 : r < 4 := hr
    apply hbt; apply hb.2
    refine ⟨r, by simpa using hr4, n, hn, ?_⟩
    rw [tsl, hZ r hr4 n hn]
    have : ((mldsa44.gamma1 - mldsa44.beta : ℕ) : ℤ) = 130994 := rfl
    rw [this] at hge; omega
  simp only [hbt, Bool.false_eq_true, ↓reduceIte]
  have hg2c : ((mldsa44.gamma2 : ℕ) : ℤ) = 95232 := rfl
  have hgb2 : ((mldsa44.gamma2 - mldsa44.beta : ℕ) : ℤ) = 95154 := rfl
  -- The second check, on `LowBits(w) - c s₂`.
  step as ⟨i6, hi6⟩
  step with vector_infinity_norm_exceeds_spec RA.to_slice i6 (fun r hr n hn => by
    rw [tsl, hR r (by simpa using hr) n hn]
    have h1 := hlowb r (by simpa using hr) n hn; have := hX2v r (by simpa using hr) n hn
    rw [hlow r (by simpa using hr) n hn] at h1
    constructor <;> omega) as ⟨b1, hb1⟩
  by_cases hb1t : b1 = true
  · simp only [hb1t, ↓reduceIte, WP.spec_ok]
    refine ⟨hlt, Or.inl ⟨?_, by rw [hds1, hds]; ring, by rw [hatt1], trivial⟩⟩
    obtain ⟨r, hr, n, hn, hge⟩ := hb1.1 hb1t
    have hr4 : r < 4 := by simpa using hr
    refine keyc.2.1 ⟨r, hr4, n, hn, ?_⟩
    rw [tsl, hR r hr4 n hn] at hge
    rw [hgb2, hg2c]; omega
  have hb1f : ¬ ∃ r < mldsa44.k, ∃ n < 256, ((mldsa44.gamma2 - mldsa44.beta : ℕ) : ℤ) ≤
      |decomposeLow mldsa44.gamma2 (coeffZ (Wres.val[r]!).simd_units n % 8380417) -
        coeffZ (CS2.val[r]!).simd_units n| := by
    rintro ⟨r, hr, n, hn, hge⟩
    have hr4 : r < 4 := hr
    apply hb1t; apply hb1.2
    refine ⟨r, by simpa using hr4, n, hn, ?_⟩
    rw [tsl, hR r hr4 n hn]
    rw [hgb2, hg2c] at hge; omega
  simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
  -- The third check, on `c t₀`.
  rw [poly_array_clone, bind_ok]
  step with vector_times_ring_element_spec t0n.to_slice Cn
    (fun i hi n hn => by rw [tsl]; exact (ht0n i (by simpa using hi)).2 n hn) hCn26 as ⟨ct0, hct0l, hct0⟩
  have hct0l' : ct0.val.length = 4 := by simpa using hct0l
  set CT0 := t0n.from_slice ct0 with hCT0
  have hCT0v : CT0.val = ct0.val := Std.Array.from_slice_val _ _ (by simpa using hct0l')
  have hX0v : ∀ j < 4, ∀ n < 256, -4211198 ≤ coeffZ (CT0.val[j]!).simd_units n ∧
      coeffZ (CT0.val[j]!).simd_units n ≤ 4211198 := by
    intro j hj n hn; rw [hCT0v, ← Slice.getElem!_Nat_eq]; exact (hct0 j (by simpa using hj)).2 n hn
  have hX0 : ∀ (j : Fin mldsa44.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul c sk.t0).get j).get n =
        (coeffZ (CT0.val[j.val]!).simd_units n.val : Coeff) := fun j n => by
    rw [smul_link c sk.t0 t0n.to_slice ct0 Cn hCl (fun j hj m hm => by rw [tsl]; exact (ht0n j hj).1 m hm)
      (fun j hj n hn => (hct0 j (by have : j < 4 := hj; simpa using this)).1 n hn) j n,
      hCT0v, Slice.getElem!_Nat_eq]
  have keyt := key (fun j n => coeffZ (CT0.val[j]!).simd_units n) hX0 hX0v
  step with vector_infinity_norm_exceeds_spec CT0.to_slice g2 (fun r hr n hn => by
    rw [tsl]; have := hX0v r (by simpa using hr) n hn; constructor <;> omega) as ⟨b2, hb2⟩
  by_cases hb2t : b2 = true
  · simp only [hb2t, ↓reduceIte, WP.spec_ok]
    refine ⟨hlt, Or.inl ⟨?_, by rw [hds1, hds]; ring, by rw [hatt1], trivial⟩⟩
    obtain ⟨r, hr, n, hn, hge⟩ := hb2.1 hb2t
    have hr4 : r < 4 := by simpa using hr
    refine keyt.2.2.1 ⟨r, hr4, n, hn, ?_⟩
    rw [tsl, hg2] at hge
    rw [hg2c]; exact hge
  have hb2f : ¬ ∃ r < mldsa44.k, ∃ n < 256, (mldsa44.gamma2 : ℤ) ≤ |coeffZ (CT0.val[r]!).simd_units n| := by
    rintro ⟨r, hr, n, hn, hge⟩
    have hr4 : r < 4 := hr
    apply hb2t; apply hb2.2
    refine ⟨r, by simpa using hr4, n, hn, ?_⟩
    rw [tsl, hg2]; rw [hg2c] at hge; exact hge
  simp only [hb2t, Bool.false_eq_true, ↓reduceIte]
  -- The hint and its weight.
  step with add_vectors_spec 4#usize RA.to_slice CT0.to_slice (by simp) (by simp)
    (fun i hi n hn => by
      rw [tsl, tsl, hR i hi n hn]; have h1 := hlowb i hi n hn; have := hX2v i hi n hn
      have := hX0v i hi n hn
      rw [hlow i hi n hn] at h1
      constructor <;> omega) as ⟨hS, hhSl, hhS⟩
  have hhSl' : hS.val.length = 4 := by simpa using hhSl
  set HA := RA.from_slice hS with hHA
  have hHAv : HA.val = hS.val := Std.Array.from_slice_val _ _ (by simpa using hhSl')
  have hH : ∀ j < 4, ∀ n < 256, coeffZ (HA.val[j]!).simd_units n =
      decomposeLow 95232 (coeffZ (Wres.val[j]!).simd_units n % 8380417) - coeffZ (CS2.val[j]!).simd_units n +
        coeffZ (CT0.val[j]!).simd_units n := by
    intro j hj n hn; rw [hHAv, ← Slice.getElem!_Nat_eq, hhS j hj n hn, tsl, tsl, hR j hj n hn]
  have hhigh' : ∀ r < 4, ∀ n < 256, coeffZ (CA.val[r]!).simd_units n =
      decomposeHigh 95232 (coeffZ (Wres.val[r]!).simd_units n % 8380417) := by
    intro r hr n hn
    rw [hCAv, ← Slice.getElem!_Nat_eq, (hdec r (by simpa using hr) n hn).1, hg2, hWr r hr n hn]
  step with make_hint_spec HA.to_slice CA.to_slice g2
    (Std.Array.repeat 4#usize (Std.Array.repeat 256#usize 0#i32)).to_slice (by rw [hg2]; norm_num)
    (by simp) (by simp) (by simp) as ⟨ones, hint, hones, hhl, hhint⟩
  have hrows : ∀ i < 4, ∀ j < 256, decide (oneHint (coeffZ (HA.to_slice[i]!).simd_units j)
      (coeffZ (CA.to_slice[i]!).simd_units j) g2.val = 1) =
      crateHintRows mldsa44.gamma2 (fun r n => coeffZ (Wres.val[r]!).simd_units n)
        (fun j n => coeffZ (CS2.val[j]!).simd_units n) (fun j n => coeffZ (CT0.val[j]!).simd_units n) i j := by
    intro i hi j hj
    rw [tsl, tsl, hH i hi j hj, hhigh' i hi j hj, hg2]
    unfold crateHintRows; rw [hg2c]
  have hones' : ones.val = hintTotal (crateHintRows mldsa44.gamma2 (fun r n => coeffZ (Wres.val[r]!).simd_units n)
      (fun j n => coeffZ (CS2.val[j]!).simd_units n) (fun j n => coeffZ (CT0.val[j]!).simd_units n)) mldsa44.k := by
    rw [hones, vecHintCount_eq, show HA.to_slice.length = 4 by simp]
    exact hintTotal_congr _ _ 4 hrows
  simp only [constants.ml_dsa_44.MAX_ONES_IN_HINT]
  by_cases hot : ones > 80#usize
  · simp only [hot, ↓reduceIte, WP.spec_ok]
    refine ⟨hlt, Or.inl ⟨?_, by rw [hds1, hds]; ring, by rw [hatt1], trivial⟩⟩
    refine keyt.2.2.2.1 ?_
    rw [← hones']
    have : (80#usize).val < ones.val := hot
    exact this
  simp only [hot, ↓reduceIte, WP.spec_ok]
  have hhl' : hint.val.length = 4 := by simpa using hhl
  set HS := (Std.Array.repeat 4#usize (Std.Array.repeat 256#usize 0#i32)).from_slice hint with hHS
  have hHSv : HS.val = hint.val := Std.Array.from_slice_val _ _ (by simpa using hhl')
  obtain ⟨b, hbe, hrel⟩ := keyt.2.2.2.2 ZA.val HS.to_slice
    (fun j hj n hn => hZ j hj n hn)
    (fun i hi j hj => by
      have hi4 : i < 4 := hi
      rw [← hrows i hi4 j hj, ← hhint i (by simpa using hi4) j hj]
      unfold hintRows hintAt
      rw [Std.Array.val_to_slice, hHSv, Std.Array.getElem!_Nat_eq]
      simp only [IScalar.eq_equiv, decide_eq_decide]
      rfl)
    hbf hb1f hb2f (by
      rw [← hones']
      have : ¬ (80#usize).val < ones.val := hot
      have h80 : mldsa44.omega = 80 := rfl
      have h80' : (80#usize).val = 80 := rfl
      omega)
  have hs18v : ((Std.Array.repeat 32#usize 0#u8).from_slice s18).val = s18.val :=
    Std.Array.from_slice_val _ _ (by rw [hs18l]; rfl)
  refine ⟨hlt, Or.inr ⟨b, (Std.Array.repeat 32#usize 0#u8).from_slice s18, ZA, HS, hbe,
    (by simp only [constants.REJECTION_SAMPLE_BOUND_SIGN]; rfl), rfl, ?_⟩⟩
  rw [hs18v]; exact hrel


set_option maxRecDepth 4000 in
/-- **The attempt loop of ML-DSA-44**: the crate's loop finds the model's first accepted attempt
among the 814, with its signature in relation `SigRel`, or none. -/
theorem sign44_loop_spec (N : ℕ) (hN : 8 ≤ N) (sk : SecretKey mldsa44)
    (aHat : TqMatrix mldsa44.k mldsa44.l) (mu rhoP : Bytes 64)
    (E1 E2 E0 : ℕ → ℕ → ℤ)
    (hE1 : ∀ (j : Fin mldsa44.l) (n : Fin ringDegree), (sk.s1.get j).get n = (E1 j.val n.val : Coeff))
    (hE1b : ∀ j < 4, ∀ n < 256, -2 ≤ E1 j n ∧ E1 j n ≤ 2)
    (hE2 : ∀ (j : Fin mldsa44.k) (n : Fin ringDegree), (sk.s2.get j).get n = (E2 j.val n.val : Coeff))
    (hE2b : ∀ j < 4, ∀ n < 256, -2 ≤ E2 j n ∧ E2 j n ≤ 2)
    (hE0 : ∀ (j : Fin mldsa44.k) (n : Fin ringDegree), (sk.t0.get j).get n = (E0 j.val n.val : Coeff))
    (hE0b : ∀ j < 4, ∀ n < 256, -4096 ≤ E0 j n ∧ E0 j n ≤ 4096)
    (hWN : attemptsWithin mldsa44 N sk aHat mu rhoP 0)
    (pre : Poly) (hpre : ∀ n < 256, coeffZ pre.simd_units n = 0)
    (shake : hash_functions.portable.Shake256Xof) (hsh : Bridge.Keccak.ShakeAbsorbed shake.state [])
    (s1n s2n t0n : Std.Array Poly 4#usize)
    (hs1n : ∀ j (hj : j < 4), (∀ m < 256, coeffQ (s1n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.s1.get ⟨j, hj⟩))) m) ∧ Bounded (s1n.val[j]!).simd_units (2 ^ 26))
    (hs2n : ∀ j (hj : j < 4), (∀ m < 256, coeffQ (s2n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.s2.get ⟨j, hj⟩))) m) ∧ Bounded (s2n.val[j]!).simd_units (2 ^ 26))
    (ht0n : ∀ j (hj : j < 4), (∀ m < 256, coeffQ (t0n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.t0.get ⟨j, hj⟩))) m) ∧ Bounded (t0n.val[j]!).simd_units (2 ^ 26))
    (matrix : Std.Array Poly 16#usize)
    (hA : ∀ (r : Fin mldsa44.k) (s : Fin mldsa44.l) (m : Fin polyBackend.degree),
      polyBackend.coeff ((aHat.get r).get s).coeffs m = coeffQ (matrix.val[r.val * 4 + s.val]!).simd_units m.val)
    (hAb : ∀ idx < 16, ∀ n < 256, 0 ≤ coeffZ (matrix.val[idx]!).simd_units n ∧
      coeffZ (matrix.val[idx]!).simd_units n < 8380417)
    (mr ms : Std.Array Std.U8 64#usize) (hmr : toByteArray mr.val = vectorToByteArray mu)
    (hms : toByteArray ms.val = vectorToByteArray rhoP) :
    ml_dsa_generic.ml_dsa_44.sign_internal_loop0 portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      pre shake s1n s2n t0n matrix mr ms 0#u16 0#usize none none none ⦃ y =>
        match (List.range signingAttempts).findSome? (attempt44 N sk aHat mu rhoP) with
        | none => y = (none, none, none)
        | some b => ∃ c rs h, y = (some c, some rs, some h) ∧ SigRel mldsa44 b c.val rs.val h.to_slice ⦄ := by
  unfold ml_dsa_generic.ml_dsa_44.sign_internal_loop0
  refine sign_loop_spec 4 (fun (a, b, c, d, e) => ml_dsa_generic.ml_dsa_44.sign_internal_loop0.body portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      pre shake s1n s2n t0n matrix mr ms a b c d e) (attempt44 N sk aHat mu rhoP)
    (fun b c rs h => SigRel mldsa44 b c.val rs.val h.to_slice) ?_
  rintro ds att ⟨c, r, h⟩ hatt hpc
  dsimp only
  apply WP.spec_mono (sign44_body_spec N hN sk aHat mu rhoP E1 E2 E0 hE1 hE1b hE2 hE2b hE0 hE0b hWN pre hpre
    shake hsh s1n s2n t0n hs1n hs2n ht0n matrix hA hAb mr ms hmr hms ds att (c, r, h) hatt hpc)
  rintro (_ | _) hr <;> exact hr

end Bridge.MlDsa
