module

public import Bridge.MlDsa.SignLoop
import all LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# Signing of `libcrux-ml-dsa` for ML-DSA-65 against FIPS 204

One iteration of the crate's attempt loop is the model's attempt (`sign65_body_spec`): it samples
the mask, computes `w = A y` and its decomposition, hashes the commitment, samples the challenge,
and makes the four checks of FIPS 204 and the hint, in the crate's order. The loop of attempts is
the model's (`sign65_loop_spec`), `sign_internal` is the model's `ML-DSA.Sign_internal`
(`sign65_internal_spec`), and the public `sign` is FIPS 204's `ML-DSA.Sign` (`sign65_eq`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result MLDSA MLDSA.Concrete LatticeCrypto.NTTCert Bridge.Refine libcrux_ml_dsa
  VCVio.Algorithms

namespace Bridge.MlDsa

/-- The NTT loop over the mask of ML-DSA-65. -/
theorem sign65_ntt_loop_spec (e : Usize) (he : e.val = 5) (a : Std.Array Poly 5#usize) (B : ℤ)
    (hB : B + 8 * 6285312 < 2 ^ 31) (hb : ∀ j < 5, Bounded (a[j]!).simd_units B) :
    ml_dsa_generic.ml_dsa_65.sign_internal_loop0_loop0 portableOps ⟨0#usize, e⟩ a ⦃ r =>
      ∀ j < 5, (∀ n < 256, coeffQ (r[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (r[j]!).simd_units (B + 8 * 6285312) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.sign_internal_loop0_loop0
  apply Bridge.Refine.range_loop_spec _ e
    (fun i (s : Std.Array Poly 5#usize) =>
      (∀ j < i, (∀ n < 256, coeffQ (s[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (s[j]!).simd_units (B + 8 * 6285312)) ∧ ∀ j, i ≤ j → s[j]! = a[j]!)
  · rintro i s hi ⟨h1, h2⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ e hi
    simp only [ml_dsa_generic.ml_dsa_65.sign_internal_loop0_loop0.body, hn]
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
    simp only [ml_dsa_generic.ml_dsa_65.sign_internal_loop0_loop0.body,
      Bridge.Refine.next_of_not_lt i e (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (ControlFlow.done s)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by omega)⟩
  · simp
  · exact ⟨fun j hj => absurd hj (by simp), fun j _ => rfl⟩

/-- `γ₂` of ML-DSA-65. -/
@[step] theorem gamma2_65_spec : constants.ml_dsa_65.GAMMA2 ⦃ r => r.val = 261888 ⦄ := by
  unfold constants.ml_dsa_65.GAMMA2 constants.FIELD_MODULUS
  step*

/-- `β` of ML-DSA-65. -/
@[step] theorem beta65_spec : ml_dsa_generic.ml_dsa_65.BETA ⦃ r => r.val = 196 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.BETA constants.beta constants.ml_dsa_65.ONES_IN_VERIFIER_CHALLENGE
    constants.ml_dsa_65.ETA
  step*
  rw [UScalar.hcast_val_eq, i_post]
  decide

/-- The packed size of a commitment polynomial of ML-DSA-65. -/
@[step] theorem commit65_spec : ml_dsa_generic.ml_dsa_65.COMMITMENT_RING_ELEMENT_SIZE ⦃ r => r.val = 128 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.COMMITMENT_RING_ELEMENT_SIZE constants.commitment_ring_element_size
    constants.ml_dsa_65.BITS_PER_COMMITMENT_COEFFICIENT constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

/-- One attempt of the model, for ML-DSA-65. -/
abbrev attempt65 (N : ℕ) (sk : SecretKey mldsa65) (aHat : TqMatrix mldsa65.k mldsa65.l) (mu rhoP : Bytes 64)
    (i : ℕ) : Option ByteArray :=
  encAttempt (within N) mldsa65 sk aHat mu rhoP (i * mldsa65.l)

/-- **One attempt of the crate's loop, for ML-DSA-65**: with the key's vectors in the NTT domain,
the matrix, `μ` and `ρ'` linked to the model's, the crate's iteration rejects exactly when the
model's attempt does, and otherwise stops the loop with the signature that the model encodes. -/
theorem sign65_body_spec (N : ℕ) (hN : 8 ≤ N) (sk : SecretKey mldsa65)
    (aHat : TqMatrix mldsa65.k mldsa65.l) (mu rhoP : Bytes 64)
    (E1 E2 E0 : ℕ → ℕ → ℤ)
    (hE1 : ∀ (j : Fin mldsa65.l) (n : Fin ringDegree), (sk.s1.get j).get n = (E1 j.val n.val : Coeff))
    (hE1b : ∀ j < 5, ∀ n < 256, -4 ≤ E1 j n ∧ E1 j n ≤ 4)
    (hE2 : ∀ (j : Fin mldsa65.k) (n : Fin ringDegree), (sk.s2.get j).get n = (E2 j.val n.val : Coeff))
    (hE2b : ∀ j < 6, ∀ n < 256, -4 ≤ E2 j n ∧ E2 j n ≤ 4)
    (hE0 : ∀ (j : Fin mldsa65.k) (n : Fin ringDegree), (sk.t0.get j).get n = (E0 j.val n.val : Coeff))
    (hE0b : ∀ j < 6, ∀ n < 256, -4096 ≤ E0 j n ∧ E0 j n ≤ 4096)
    (hWN : attemptsWithin mldsa65 N sk aHat mu rhoP 0)
    (pre : Poly) (hpre : ∀ n < 256, coeffZ pre.simd_units n = 0)
    (shake : hash_functions.portable.Shake256Xof) (hsh : Bridge.Keccak.ShakeAbsorbed shake.state [])
    (s1n : Std.Array Poly 5#usize) (s2n t0n : Std.Array Poly 6#usize)
    (hs1n : ∀ j (hj : j < 5), (∀ m < 256, coeffQ (s1n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.s1.get ⟨j, hj⟩))) m) ∧ Bounded (s1n.val[j]!).simd_units (2 ^ 26))
    (hs2n : ∀ j (hj : j < 6), (∀ m < 256, coeffQ (s2n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.s2.get ⟨j, hj⟩))) m) ∧ Bounded (s2n.val[j]!).simd_units (2 ^ 26))
    (ht0n : ∀ j (hj : j < 6), (∀ m < 256, coeffQ (t0n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.t0.get ⟨j, hj⟩))) m) ∧ Bounded (t0n.val[j]!).simd_units (2 ^ 26))
    (matrix : Std.Array Poly 30#usize)
    (hA : ∀ (r : Fin mldsa65.k) (s : Fin mldsa65.l) (m : Fin polyBackend.degree),
      polyBackend.coeff ((aHat.get r).get s).coeffs m = coeffQ (matrix.val[r.val * 5 + s.val]!).simd_units m.val)
    (hAb : ∀ idx < 30, ∀ n < 256, 0 ≤ coeffZ (matrix.val[idx]!).simd_units n ∧
      coeffZ (matrix.val[idx]!).simd_units n < 8380417)
    (mr ms : Std.Array Std.U8 64#usize) (hmr : toByteArray mr.val = vectorToByteArray mu)
    (hms : toByteArray ms.val = vectorToByteArray rhoP)
    (ds : Std.U16) (att : Usize)
    (o : Option (Std.Array Std.U8 48#usize) × Option (Std.Array Poly 5#usize) ×
      Option (Std.Array (Std.Array Std.I32 256#usize) 6#usize))
    (hatt : att.val ≤ signingAttempts)
    (hpc : att.val < signingAttempts → ds.val = att.val * 5 ∧ o = (none, none, none) ∧
      (List.range' 0 att.val).findSome? (attempt65 N sk aHat mu rhoP) = none) :
    ml_dsa_generic.ml_dsa_65.sign_internal_loop0.body portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      pre shake s1n s2n t0n matrix mr ms ds att o.1 o.2.1 o.2.2 ⦃ r => match r with
        | .done y => att.val = signingAttempts ∧ y = o
        | .cont st => att.val < signingAttempts ∧
          ((attempt65 N sk aHat mu rhoP att.val = none ∧ st.1.val = (att.val + 1) * 5 ∧
              st.2.1.val = att.val + 1 ∧ st.2.2 = o) ∨
           (∃ b c rs h, attempt65 N sk aHat mu rhoP att.val = some b ∧ st.2.1.val = signingAttempts ∧
             st.2.2 = (some c, some rs, some h) ∧ SigRel mldsa65 b c.val rs.val h.to_slice)) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.sign_internal_loop0.body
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
  simp only [Std.Array.to_slice_mut, constants.ml_dsa_65.COLUMNS_IN_A, constants.ml_dsa_65.GAMMA1_EXPONENT,
    constants.ml_dsa_65.ROWS_IN_A]
  step with sample_mask_vector_spec 5#usize 19#usize (by simp) (by simp) ms ds
    (by simp only [hds]; simp [U16.max, U16.numBits]; unfold signingAttempts at hlt; omega)
    (Std.Array.repeat 5#usize pre).to_slice (by simp) as ⟨ds1, maskS, hds1, hml, hmask⟩
  have hml' : maskS.val.length = 5 := by simpa using hml
  set MA := (Std.Array.repeat 5#usize pre).from_slice maskS with hMA
  have hMAv : MA.val = maskS.val := Std.Array.from_slice_val _ _ (by simpa using hml')
  have hmaskb : ∀ j < 5, ∀ n < 256, -(2 ^ 19 : ℤ) < coeffZ (MA.val[j]!).simd_units n ∧
      coeffZ (MA.val[j]!).simd_units n ≤ 2 ^ 19 := by
    intro j hj n hn
    rw [hMAv, hmask j (by simpa using hj) n hn]
    have := bitsNat_lt 20 (fun t => byteBit (maskBytes ms.val ds.val j 640) (20 * n + t))
    constructor <;> push_cast <;> omega
  rw [poly_array_clone, bind_ok]
  step with sign65_ntt_loop_spec MA.to_slice.len (by simp) MA (2 ^ 19) (by norm_num)
    (fun j hj n hn => by
      have := hmaskb j hj n hn; rw [Std.Array.getElem!_Nat_eq]; constructor <;> omega) as ⟨Yn, hYn⟩
  have tsl : ∀ {n : Usize} (a : Std.Array Poly n) (j : ℕ), a.to_slice[j]! = a.val[j]! := by
    intro n a j; rw [Slice.getElem!_Nat_eq, Std.Array.val_to_slice]
  step with compute_matrix_x_mask_spec 6#usize 5#usize (by simp) matrix.to_slice Yn.to_slice
    (Std.Array.repeat 6#usize pre).to_slice (by simp) (by simp) (by simp)
    (fun r hr j hj n hn => by rw [tsl]; exact hAb _ (by simp at hr hj ⊢; omega) n hn)
    (fun j hj n hn => by
      rw [tsl, ← Std.Array.getElem!_Nat_eq]; have := (hYn j (by simpa using hj)).2 n hn; constructor <;> omega)
    (fun r hr n hn => by rw [tsl]; simp at hr; interval_cases r <;> simp [hpre n hn]) as ⟨Wres, hWl, hW⟩
  have hWl' : Wres.val.length = 6 := by simpa using hWl
  set WA := (Std.Array.repeat 6#usize pre).from_slice Wres with hWA
  have hWAv : WA.val = Wres.val := Std.Array.from_slice_val _ _ (by simpa using hWl')
  step as ⟨g2, hg2⟩
  step with decompose_vector_spec 6#usize g2 WA.to_slice (Std.Array.repeat 6#usize pre).to_slice
    (Std.Array.repeat 6#usize pre).to_slice (Or.inr hg2) (by simp) (by simp) (by simp)
    (fun r hr n hn => by
      rw [tsl, hWAv, ← Slice.getElem!_Nat_eq]; have := (hW r (by simpa using hr)).2 n hn
      constructor <;> omega) as ⟨w0S, w1S, hw0l, hw1l, hdec⟩
  have hWr : ∀ r < 6, ∀ n < 256, coeffZ (WA.to_slice[r]!).simd_units n = coeffZ (Wres.val[r]!).simd_units n := by
    intro r hr n hn; rw [tsl, hWAv]
  step as ⟨i2, hi2⟩
  have hw1l' : w1S.val.length = 6 := by simpa using hw1l
  set CA := (Std.Array.repeat 6#usize pre).from_slice w1S with hCA
  have hCAv : CA.val = w1S.val := Std.Array.from_slice_val _ _ (by simpa using hw1l')
  have hhigh : ∀ r < 6, ∀ n < 256, 0 ≤ coeffZ (CA.val[r]!).simd_units n ∧
      coeffZ (CA.val[r]!).simd_units n < 2 ^ 4 := by
    intro r hr n hn
    rw [hCAv, ← Slice.getElem!_Nat_eq, (hdec r (by simpa using hr) n hn).1, hg2]
    suffices H : ∀ x : ℤ, 0 ≤ decomposeHigh 261888 (x % 8380417) ∧
        decomposeHigh 261888 (x % 8380417) < 2 ^ 4 from H _
    intro x
    have := decomposeHigh_bounds (g := 261888) (Or.inr rfl)
      (Int.emod_nonneg x (b := 8380417) (by norm_num)) (Int.emod_lt_of_pos x (b := 8380417) (by norm_num))
    have h64 : (2 : ℤ) ^ 4 = 16 := by norm_num
    rw [h64]; omega
  step with commitment_serialize_vector_spec 4 (Or.inl rfl) i2 (by rw [hi2]) CA.to_slice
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
  step with xof_squeeze_spec x2 _ hx2 (Std.Array.repeat 48#usize 0#u8).to_slice as ⟨junk, s18, hs18⟩
  have hs18l : s18.val.length = 48 := by
    have := congrArg ByteArray.size hs18
    rw [VCVio.Algorithms.Keccak.shake256_size, size_toByteArray] at this
    rw [this]; rfl
  rw [from_slice_to_slice _ s18 (by rw [hs18l]; rfl)]
  -- The model's mask, `A y` and commitment hash, from the crate's.
  set y := ((within N).prims mldsa65).expandMask rhoP (att.val * mldsa65.l) with hy
  have hY : ∀ (j : Fin mldsa65.l) (n : Fin ringDegree),
      (y.get j).get n = (coeffZ (MA.val[j.val]!).simd_units n.val : Coeff) := by
    intro j n
    have hds' : att.val * mldsa65.l = ds.val := by rw [hds]; rfl
    rw [hy, hds', mask_coeff (within N) mldsa65 19 (Or.inr rfl) rfl rfl rhoP ms.val hms ds.val j.val
      (MA.val[j.val]!) (by rw [hMAv]; exact hmask j.val (by exact j.isLt)) j.isLt n.val n.isLt]
  have hYl : ∀ j (hj : j < mldsa65.l), ∀ m < 256, coeffQ (Yn.to_slice[j]!).simd_units m =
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
  have hWlink := w_link mldsa65 aHat y matrix.to_slice Yn.to_slice Wres
    (fun r s m => by rw [tsl]; exact hA r s m) hYl (fun r hr n hn => (hW r (by exact hr)).1 n hn)
  have hWv : ∀ (r : Fin mldsa65.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffMatVecMul aHat y).get r).get n =
        (coeffZ (Wres.val[r.val]!).simd_units n.val : Coeff) := fun r n =>
    (hWlink r n).trans (by rw [Slice.getElem!_Nat_eq])
  have hout : toByteArray s18.val = Keccak.shake256
      ⟨(mr.val.map toUInt8 ++ ser.val.map toUInt8).toArray⟩ (mldsa65.lambda / 4) := by
    rw [hs18]; simp only [List.nil_append, Std.Array.val_to_slice, Std.Array.length_eq]; rfl
  have hser' : ∀ i < mldsa65.k, PackedBits 4
      (fun n => (decomposeHigh mldsa65.gamma2 (coeffZ (Wres.val[i]!).simd_units n % 8380417)).toNat)
      ((window ser.val (32 * 4 * i) (32 * 4)).map toUInt8) := by
    intro i hi
    have hi4 : i < 6 := hi
    have h := hser i (by simpa using hi4)
    rw [hi2] at h
    rw [show 32 * 4 * i = 128 * i by ring, show 32 * 4 = 128 from rfl]
    refine PackedBits.congr (by norm_num) (N := 256) ?_ (fun n hn => ?_) h
    · simp only [List.length_map, window, List.length_take]; omega
    · rw [Std.Array.val_to_slice, hCAv, ← Slice.getElem!_Nat_eq, (hdec i (by simpa using hi4) n hn).1, hg2,
        hWr i hi4 n hn]; rfl
  have hch : toByteArray s18.val =
      vectorToByteArray (attemptHash mldsa65 ((within N).prims mldsa65) aHat mu rhoP (att.val * mldsa65.l)) :=
    commit_hash_link mldsa65 (within N) 4 (by unfold simpleWidth; rfl) (Or.inr rfl)
      (concreteNTTRingOps.coeffMatVecMul aHat y) (fun r n => coeffZ (Wres.val[r]!).simd_units n) hWv
      mu mr.val ser.val s18.val hmr (by rw [hserl']; rfl) hser' hout
  -- The challenge.
  have hball' : (sampleInBallWithin 49 N (toByteArray s18.val)).isSome := by rw [hch]; exact hball
  obtain ⟨hlim, hcl⟩ := challenge_link 49 N (by norm_num) hN s18.val hball'
  simp only [constants.ml_dsa_65.ONES_IN_VERIFIER_CHALLENGE]
  step with sample_challenge_spec s18 (by rw [hs18l]; norm_num) 49#usize (by decide) pre (N - 8) hlim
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
  have hcs1l' : cs1.val.length = 5 := by simpa using hcs1l
  have hcs2l' : cs2.val.length = 6 := by simpa using hcs2l
  set CS1 := s1n.from_slice cs1 with hCS1
  set CS2 := s2n.from_slice cs2 with hCS2
  have hCS1v : CS1.val = cs1.val := Std.Array.from_slice_val _ _ (by simpa using hcs1l')
  have hCS2v : CS2.val = cs2.val := Std.Array.from_slice_val _ _ (by simpa using hcs2l')
  have hX1v : ∀ j < 5, ∀ n < 256, -4211198 ≤ coeffZ (CS1.val[j]!).simd_units n ∧
      coeffZ (CS1.val[j]!).simd_units n ≤ 4211198 := by
    intro j hj n hn; rw [hCS1v, ← Slice.getElem!_Nat_eq]; exact (hcs1 j (by simpa using hj)).2 n hn
  have hX2v : ∀ j < 6, ∀ n < 256, -4211198 ≤ coeffZ (CS2.val[j]!).simd_units n ∧
      coeffZ (CS2.val[j]!).simd_units n ≤ 4211198 := by
    intro j hj n hn; rw [hCS2v, ← Slice.getElem!_Nat_eq]; exact (hcs2 j (by simpa using hj)).2 n hn
  have hw1l2 : w0S.val.length = 6 := by simpa using hw0l
  set W0 := (Std.Array.repeat 6#usize pre).from_slice w0S with hW0
  have hW0v : W0.val = w0S.val := Std.Array.from_slice_val _ _ (by simpa using hw1l2)
  have hlow : ∀ r < 6, ∀ n < 256, coeffZ (W0.val[r]!).simd_units n =
      decomposeLow 261888 (coeffZ (Wres.val[r]!).simd_units n % 8380417) := by
    intro r hr n hn
    rw [hW0v, ← Slice.getElem!_Nat_eq, (hdec r (by simpa using hr) n hn).2, hg2, hWr r hr n hn]
  have hlowb : ∀ r < 6, ∀ n < 256, -261888 ≤ coeffZ (W0.val[r]!).simd_units n ∧
      coeffZ (W0.val[r]!).simd_units n ≤ 261888 := by
    intro r hr n hn; rw [hlow r hr n hn]
    exact decomposeLow_bounds 261888 _ (Or.inr rfl) (Int.emod_nonneg _ (by norm_num))
      (Int.emod_lt_of_pos _ (by norm_num))
  step with add_vectors_spec 5#usize MA.to_slice CS1.to_slice (by simp) (by simp)
    (fun i hi n hn => by
      rw [tsl, tsl]; have := hmaskb i hi n hn; have := hX1v i hi n hn; constructor <;> omega) as ⟨zS, hzl, hz⟩
  step with subtract_vectors_spec 6#usize W0.to_slice CS2.to_slice (by simp) (by simp)
    (fun i hi n hn => by
      rw [tsl, tsl]; have := hlowb i hi n hn; have := hX2v i hi n hn; constructor <;> omega) as ⟨rS, hrl, hr⟩
  -- The model's challenge and products, from the crate's.
  set c := ((within N).prims mldsa65).sampleInBall
    (attemptHash mldsa65 ((within N).prims mldsa65) aHat mu rhoP (att.val * mldsa65.l)) with hc
  have hcget : ∀ m (hm : m < 256), c.get ⟨m, hm⟩ = (coeffZ C.simd_units m : Coeff) := by
    intro m hm
    have h1 : c = (sampleInBallWithin 49 N (toByteArray s18.val)).getD 0 := by rw [hch]; rfl
    rw [h1, (hcl m hm).1, hC m hm]
  have hCl : ∀ m < 256, coeffQ Cn.simd_units m = nttZ (coeffAt (polyBackend.coeff c)) m := by
    intro m hm; rw [hCn m hm]; refine nttZ_congr (fun m' hm' => ?_) m hm
    rw [coeffAt_of_lt _ (show m' < polyBackend.degree from hm')]
    show ((coeffZ C.simd_units m' : ℤ) : Coeff) = c.get ⟨m', hm'⟩
    exact (hcget m' hm').symm
  have hX1 : ∀ (j : Fin mldsa65.l) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul c sk.s1).get j).get n =
        (coeffZ (CS1.val[j.val]!).simd_units n.val : Coeff) := fun j n => by
    rw [smul_link c sk.s1 s1n.to_slice cs1 Cn hCl (fun j hj m hm => by rw [tsl]; exact (hs1n j hj).1 m hm)
      (fun j hj n hn => (hcs1 j (by have : j < 5 := hj; simpa using this)).1 n hn) j n,
      hCS1v, Slice.getElem!_Nat_eq]
  have hX2 : ∀ (j : Fin mldsa65.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul c sk.s2).get j).get n =
        (coeffZ (CS2.val[j.val]!).simd_units n.val : Coeff) := fun j n => by
    rw [smul_link c sk.s2 s2n.to_slice cs2 Cn hCl (fun j hj m hm => by rw [tsl]; exact (hs2n j hj).1 m hm)
      (fun j hj n hn => (hcs2 j (by have : j < 6 := hj; simpa using this)).1 n hn) j n,
      hCS2v, Slice.getElem!_Nat_eq]
  have key := fun (X0 : ℕ → ℕ → ℤ)
      (hX0 : ∀ (j : Fin mldsa65.k) (n : Fin ringDegree),
        ((concreteNTTRingOps.coeffScalarVecMul c sk.t0).get j).get n = (X0 j.val n.val : Coeff))
      (hX0b : ∀ j < mldsa65.k, ∀ n < 256, -4211198 ≤ X0 j n ∧ X0 j n ≤ 4211198) =>
    crate_attempt mldsa65 N (Or.inr rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hN sk aHat mu rhoP (att.val * mldsa65.l) E1 E2 E0 hE1 hE1b hE2 hE2b hE0 hE0b s18.val hch
      (fun j n => coeffZ (MA.val[j]!).simd_units n) (fun r n => coeffZ (Wres.val[r]!).simd_units n)
      (fun j n => coeffZ (CS1.val[j]!).simd_units n) (fun j n => coeffZ (CS2.val[j]!).simd_units n) X0
      hY hmaskb hWv hX1 hX1v hX2 hX2v hX0 hX0b
  -- The response `z = y + c s₁`.
  have hzl' : zS.val.length = 5 := by simpa using hzl
  set ZA := MA.from_slice zS with hZA
  have hZAv : ZA.val = zS.val := Std.Array.from_slice_val _ _ (by simpa using hzl')
  have hZ : ∀ j < 5, ∀ n < 256, coeffZ (ZA.val[j]!).simd_units n =
      coeffZ (MA.val[j]!).simd_units n + coeffZ (CS1.val[j]!).simd_units n := by
    intro j hj n hn; rw [hZAv, ← Slice.getElem!_Nat_eq, hz j hj n hn, tsl, tsl]
  have hrl' : rS.val.length = 6 := by simpa using hrl
  set RA := W0.from_slice rS with hRA
  have hRAv : RA.val = rS.val := Std.Array.from_slice_val _ _ (by simpa using hrl')
  have hR : ∀ j < 6, ∀ n < 256, coeffZ (RA.val[j]!).simd_units n =
      decomposeLow 261888 (coeffZ (Wres.val[j]!).simd_units n % 8380417) - coeffZ (CS2.val[j]!).simd_units n := by
    intro j hj n hn; rw [hRAv, ← Slice.getElem!_Nat_eq, hr j hj n hn, tsl, tsl, hlow j hj n hn]
  -- A stand-in for `c t₀` in the branches that reject before the crate computes it.
  set X0c : ℕ → ℕ → ℤ := fun j n => if h : j < 6 ∧ n < 256 then
    LatticeCrypto.centeredRepr (((concreteNTTRingOps.coeffScalarVecMul c sk.t0).get ⟨j, h.1⟩).get ⟨n, h.2⟩)
    else 0 with hX0c
  have hX0cl : ∀ (j : Fin mldsa65.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul c sk.t0).get j).get n = (X0c j.val n.val : Coeff) := by
    intro j n
    rw [hX0c]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ⟨j.isLt, n.isLt⟩)]
    exact LatticeCrypto.centeredRepr_intCast _
  have hX0cb : ∀ j < mldsa65.k, ∀ n < 256, -4211198 ≤ X0c j n ∧ X0c j n ≤ 4211198 := by
    intro j hj n hn
    rw [hX0c]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ⟨hj, hn⟩)]
    have := LatticeCrypto.centeredRepr_abs_le
      (((concreteNTTRingOps.coeffScalarVecMul c sk.t0).get ⟨j, hj⟩).get ⟨n, hn⟩)
    have hq : modulus / 2 = 4190208 := rfl
    omega
  have keyc := key X0c hX0cl hX0cb
  have e19 : (1#i32 <<< (19#usize) : Result Std.I32) = ok 524288#i32 := by rfl
  rw [e19, bind_ok]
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
    refine keyc.1 ⟨r, by exact (by simpa using hr : r < 5), n, hn, ?_⟩
    rw [tsl, hZ r (by simpa using hr) n hn] at hge
    have : ((mldsa65.gamma1 - mldsa65.beta : ℕ) : ℤ) = 524092 := rfl
    rw [this]; omega
  have hbf : ¬ ∃ j < mldsa65.l, ∃ n < 256, ((mldsa65.gamma1 - mldsa65.beta : ℕ) : ℤ) ≤
      |coeffZ (MA.val[j]!).simd_units n + coeffZ (CS1.val[j]!).simd_units n| := by
    rintro ⟨r, hr, n, hn, hge⟩
    have hr4 : r < 5 := hr
    apply hbt; apply hb.2
    refine ⟨r, by simpa using hr4, n, hn, ?_⟩
    rw [tsl, hZ r hr4 n hn]
    have : ((mldsa65.gamma1 - mldsa65.beta : ℕ) : ℤ) = 524092 := rfl
    rw [this] at hge; omega
  simp only [hbt, Bool.false_eq_true, ↓reduceIte]
  have hg2c : ((mldsa65.gamma2 : ℕ) : ℤ) = 261888 := rfl
  have hgb2 : ((mldsa65.gamma2 - mldsa65.beta : ℕ) : ℤ) = 261692 := rfl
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
    have hr4 : r < 6 := by simpa using hr
    refine keyc.2.1 ⟨r, hr4, n, hn, ?_⟩
    rw [tsl, hR r hr4 n hn] at hge
    rw [hgb2, hg2c]; omega
  have hb1f : ¬ ∃ r < mldsa65.k, ∃ n < 256, ((mldsa65.gamma2 - mldsa65.beta : ℕ) : ℤ) ≤
      |decomposeLow mldsa65.gamma2 (coeffZ (Wres.val[r]!).simd_units n % 8380417) -
        coeffZ (CS2.val[r]!).simd_units n| := by
    rintro ⟨r, hr, n, hn, hge⟩
    have hr4 : r < 6 := hr
    apply hb1t; apply hb1.2
    refine ⟨r, by simpa using hr4, n, hn, ?_⟩
    rw [tsl, hR r hr4 n hn]
    rw [hgb2, hg2c] at hge; omega
  simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
  -- The third check, on `c t₀`.
  rw [poly_array_clone, bind_ok]
  step with vector_times_ring_element_spec t0n.to_slice Cn
    (fun i hi n hn => by rw [tsl]; exact (ht0n i (by simpa using hi)).2 n hn) hCn26 as ⟨ct0, hct0l, hct0⟩
  have hct0l' : ct0.val.length = 6 := by simpa using hct0l
  set CT0 := t0n.from_slice ct0 with hCT0
  have hCT0v : CT0.val = ct0.val := Std.Array.from_slice_val _ _ (by simpa using hct0l')
  have hX0v : ∀ j < 6, ∀ n < 256, -4211198 ≤ coeffZ (CT0.val[j]!).simd_units n ∧
      coeffZ (CT0.val[j]!).simd_units n ≤ 4211198 := by
    intro j hj n hn; rw [hCT0v, ← Slice.getElem!_Nat_eq]; exact (hct0 j (by simpa using hj)).2 n hn
  have hX0 : ∀ (j : Fin mldsa65.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul c sk.t0).get j).get n =
        (coeffZ (CT0.val[j.val]!).simd_units n.val : Coeff) := fun j n => by
    rw [smul_link c sk.t0 t0n.to_slice ct0 Cn hCl (fun j hj m hm => by rw [tsl]; exact (ht0n j hj).1 m hm)
      (fun j hj n hn => (hct0 j (by have : j < 6 := hj; simpa using this)).1 n hn) j n,
      hCT0v, Slice.getElem!_Nat_eq]
  have keyt := key (fun j n => coeffZ (CT0.val[j]!).simd_units n) hX0 hX0v
  step with vector_infinity_norm_exceeds_spec CT0.to_slice g2 (fun r hr n hn => by
    rw [tsl]; have := hX0v r (by simpa using hr) n hn; constructor <;> omega) as ⟨b2, hb2⟩
  by_cases hb2t : b2 = true
  · simp only [hb2t, ↓reduceIte, WP.spec_ok]
    refine ⟨hlt, Or.inl ⟨?_, by rw [hds1, hds]; ring, by rw [hatt1], trivial⟩⟩
    obtain ⟨r, hr, n, hn, hge⟩ := hb2.1 hb2t
    have hr4 : r < 6 := by simpa using hr
    refine keyt.2.2.1 ⟨r, hr4, n, hn, ?_⟩
    rw [tsl, hg2] at hge
    rw [hg2c]; exact hge
  have hb2f : ¬ ∃ r < mldsa65.k, ∃ n < 256, (mldsa65.gamma2 : ℤ) ≤ |coeffZ (CT0.val[r]!).simd_units n| := by
    rintro ⟨r, hr, n, hn, hge⟩
    have hr4 : r < 6 := hr
    apply hb2t; apply hb2.2
    refine ⟨r, by simpa using hr4, n, hn, ?_⟩
    rw [tsl, hg2]; rw [hg2c] at hge; exact hge
  simp only [hb2t, Bool.false_eq_true, ↓reduceIte]
  -- The hint and its weight.
  step with add_vectors_spec 6#usize RA.to_slice CT0.to_slice (by simp) (by simp)
    (fun i hi n hn => by
      rw [tsl, tsl, hR i hi n hn]; have h1 := hlowb i hi n hn; have := hX2v i hi n hn
      have := hX0v i hi n hn
      rw [hlow i hi n hn] at h1
      constructor <;> omega) as ⟨hS, hhSl, hhS⟩
  have hhSl' : hS.val.length = 6 := by simpa using hhSl
  set HA := RA.from_slice hS with hHA
  have hHAv : HA.val = hS.val := Std.Array.from_slice_val _ _ (by simpa using hhSl')
  have hH : ∀ j < 6, ∀ n < 256, coeffZ (HA.val[j]!).simd_units n =
      decomposeLow 261888 (coeffZ (Wres.val[j]!).simd_units n % 8380417) - coeffZ (CS2.val[j]!).simd_units n +
        coeffZ (CT0.val[j]!).simd_units n := by
    intro j hj n hn; rw [hHAv, ← Slice.getElem!_Nat_eq, hhS j hj n hn, tsl, tsl, hR j hj n hn]
  have hhigh' : ∀ r < 6, ∀ n < 256, coeffZ (CA.val[r]!).simd_units n =
      decomposeHigh 261888 (coeffZ (Wres.val[r]!).simd_units n % 8380417) := by
    intro r hr n hn
    rw [hCAv, ← Slice.getElem!_Nat_eq, (hdec r (by simpa using hr) n hn).1, hg2, hWr r hr n hn]
  step with make_hint_spec HA.to_slice CA.to_slice g2
    (Std.Array.repeat 6#usize (Std.Array.repeat 256#usize 0#i32)).to_slice (by rw [hg2]; norm_num)
    (by simp) (by simp) (by simp) as ⟨ones, hint, hones, hhl, hhint⟩
  have hrows : ∀ i < 6, ∀ j < 256, decide (oneHint (coeffZ (HA.to_slice[i]!).simd_units j)
      (coeffZ (CA.to_slice[i]!).simd_units j) g2.val = 1) =
      crateHintRows mldsa65.gamma2 (fun r n => coeffZ (Wres.val[r]!).simd_units n)
        (fun j n => coeffZ (CS2.val[j]!).simd_units n) (fun j n => coeffZ (CT0.val[j]!).simd_units n) i j := by
    intro i hi j hj
    rw [tsl, tsl, hH i hi j hj, hhigh' i hi j hj, hg2]
    unfold crateHintRows; rw [hg2c]
  have hones' : ones.val = hintTotal (crateHintRows mldsa65.gamma2 (fun r n => coeffZ (Wres.val[r]!).simd_units n)
      (fun j n => coeffZ (CS2.val[j]!).simd_units n) (fun j n => coeffZ (CT0.val[j]!).simd_units n)) mldsa65.k := by
    rw [hones, vecHintCount_eq, show HA.to_slice.length = 6 by simp]
    exact hintTotal_congr _ _ 6 hrows
  simp only [constants.ml_dsa_65.MAX_ONES_IN_HINT]
  by_cases hot : ones > 55#usize
  · simp only [hot, ↓reduceIte, WP.spec_ok]
    refine ⟨hlt, Or.inl ⟨?_, by rw [hds1, hds]; ring, by rw [hatt1], trivial⟩⟩
    refine keyt.2.2.2.1 ?_
    rw [← hones']
    have : (55#usize).val < ones.val := hot
    exact this
  simp only [hot, ↓reduceIte, WP.spec_ok]
  have hhl' : hint.val.length = 6 := by simpa using hhl
  set HS := (Std.Array.repeat 6#usize (Std.Array.repeat 256#usize 0#i32)).from_slice hint with hHS
  have hHSv : HS.val = hint.val := Std.Array.from_slice_val _ _ (by simpa using hhl')
  obtain ⟨b, hbe, hrel⟩ := keyt.2.2.2.2 ZA.val HS.to_slice
    (fun j hj n hn => hZ j hj n hn)
    (fun i hi j hj => by
      have hi4 : i < 6 := hi
      rw [← hrows i hi4 j hj, ← hhint i (by simpa using hi4) j hj]
      unfold hintRows hintAt
      rw [Std.Array.val_to_slice, hHSv, Std.Array.getElem!_Nat_eq]
      simp only [IScalar.eq_equiv, decide_eq_decide]
      rfl)
    hbf hb1f hb2f (by
      rw [← hones']
      have : ¬ (55#usize).val < ones.val := hot
      have h55 : mldsa65.omega = 55 := rfl
      have h55' : (55#usize).val = 55 := rfl
      omega)
  have hs18v : ((Std.Array.repeat 48#usize 0#u8).from_slice s18).val = s18.val :=
    Std.Array.from_slice_val _ _ (by rw [hs18l]; rfl)
  refine ⟨hlt, Or.inr ⟨b, (Std.Array.repeat 48#usize 0#u8).from_slice s18, ZA, HS, hbe,
    (by simp only [constants.REJECTION_SAMPLE_BOUND_SIGN]; rfl), rfl, ?_⟩⟩
  rw [hs18v]; exact hrel


set_option maxRecDepth 4000 in
/-- **The attempt loop of ML-DSA-65**: the crate's loop finds the model's first accepted attempt
among the 814, with its signature in relation `SigRel`, or none. -/
theorem sign65_loop_spec (N : ℕ) (hN : 8 ≤ N) (sk : SecretKey mldsa65)
    (aHat : TqMatrix mldsa65.k mldsa65.l) (mu rhoP : Bytes 64)
    (E1 E2 E0 : ℕ → ℕ → ℤ)
    (hE1 : ∀ (j : Fin mldsa65.l) (n : Fin ringDegree), (sk.s1.get j).get n = (E1 j.val n.val : Coeff))
    (hE1b : ∀ j < 5, ∀ n < 256, -4 ≤ E1 j n ∧ E1 j n ≤ 4)
    (hE2 : ∀ (j : Fin mldsa65.k) (n : Fin ringDegree), (sk.s2.get j).get n = (E2 j.val n.val : Coeff))
    (hE2b : ∀ j < 6, ∀ n < 256, -4 ≤ E2 j n ∧ E2 j n ≤ 4)
    (hE0 : ∀ (j : Fin mldsa65.k) (n : Fin ringDegree), (sk.t0.get j).get n = (E0 j.val n.val : Coeff))
    (hE0b : ∀ j < 6, ∀ n < 256, -4096 ≤ E0 j n ∧ E0 j n ≤ 4096)
    (hWN : attemptsWithin mldsa65 N sk aHat mu rhoP 0)
    (pre : Poly) (hpre : ∀ n < 256, coeffZ pre.simd_units n = 0)
    (shake : hash_functions.portable.Shake256Xof) (hsh : Bridge.Keccak.ShakeAbsorbed shake.state [])
    (s1n : Std.Array Poly 5#usize) (s2n t0n : Std.Array Poly 6#usize)
    (hs1n : ∀ j (hj : j < 5), (∀ m < 256, coeffQ (s1n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.s1.get ⟨j, hj⟩))) m) ∧ Bounded (s1n.val[j]!).simd_units (2 ^ 26))
    (hs2n : ∀ j (hj : j < 6), (∀ m < 256, coeffQ (s2n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.s2.get ⟨j, hj⟩))) m) ∧ Bounded (s2n.val[j]!).simd_units (2 ^ 26))
    (ht0n : ∀ j (hj : j < 6), (∀ m < 256, coeffQ (t0n.val[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (sk.t0.get ⟨j, hj⟩))) m) ∧ Bounded (t0n.val[j]!).simd_units (2 ^ 26))
    (matrix : Std.Array Poly 30#usize)
    (hA : ∀ (r : Fin mldsa65.k) (s : Fin mldsa65.l) (m : Fin polyBackend.degree),
      polyBackend.coeff ((aHat.get r).get s).coeffs m = coeffQ (matrix.val[r.val * 5 + s.val]!).simd_units m.val)
    (hAb : ∀ idx < 30, ∀ n < 256, 0 ≤ coeffZ (matrix.val[idx]!).simd_units n ∧
      coeffZ (matrix.val[idx]!).simd_units n < 8380417)
    (mr ms : Std.Array Std.U8 64#usize) (hmr : toByteArray mr.val = vectorToByteArray mu)
    (hms : toByteArray ms.val = vectorToByteArray rhoP) :
    ml_dsa_generic.ml_dsa_65.sign_internal_loop0 portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      pre shake s1n s2n t0n matrix mr ms 0#u16 0#usize none none none ⦃ y =>
        match (List.range signingAttempts).findSome? (attempt65 N sk aHat mu rhoP) with
        | none => y = (none, none, none)
        | some b => ∃ c rs h, y = (some c, some rs, some h) ∧ SigRel mldsa65 b c.val rs.val h.to_slice ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.sign_internal_loop0
  refine sign_loop_spec 5 (fun (a, b, c, d, e) => ml_dsa_generic.ml_dsa_65.sign_internal_loop0.body portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      pre shake s1n s2n t0n matrix mr ms a b c d e) (attempt65 N sk aHat mu rhoP)
    (fun b c rs h => SigRel mldsa65 b c.val rs.val h.to_slice) ?_
  rintro ds att ⟨c, r, h⟩ hatt hpc
  dsimp only
  apply WP.spec_mono (sign65_body_spec N hN sk aHat mu rhoP E1 E2 E0 hE1 hE1b hE2 hE2b hE0 hE0b hWN pre hpre
    shake hsh s1n s2n t0n hs1n hs2n ht0n matrix hA hAb mr ms hmr hms ds att (c, r, h) hatt hpc)
  rintro (_ | _) hr <;> exact hr

/-- The packed size of a response polynomial of ML-DSA-65. -/
@[step] theorem gamma1_ring65_spec : ml_dsa_generic.ml_dsa_65.GAMMA1_RING_ELEMENT_SIZE ⦃ r => r.val = 640 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.GAMMA1_RING_ELEMENT_SIZE constants.gamma1_ring_element_size
    constants.ml_dsa_65.BITS_PER_GAMMA1_COEFFICIENT constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

set_option maxRecDepth 4000 in
/-- `sign_internal` of ML-DSA-65 (FIPS 204, Algorithm 7) is the model's: the signature of the
first accepted attempt, or the rejection-sampling error when all 814 attempts are rejected. The
secret key's `s₁` and `s₂` lie in `[-η, η]`, the sampled matrix and the attempts stay within the
bound `L`, and the hint region of the output buffer is zero. -/
theorem sign65_internal_spec (sk msg : Slice Std.U8) (dsc : Option pre_hash.DomainSeparationContext)
    (randomness : Std.Array Std.U8 32#usize) (signature : Std.Array Std.U8 3309#usize)
    (hsk : sk.length = 4032) (hrange : skInRange mldsa65 (toByteArray sk.val)) (L : ℕ)
    (hlanes : ∀ idx < 32, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa65 (toByteArray sk.val)).rho (idx / 5) (idx % 5))).isSome)
    (hatt : signWithin mldsa65 (3 * L) (toByteArray sk.val) (msgRep dsc msg.val) (seedOf randomness))
    (hsig : window signature.val 3248 61 = List.replicate 61 0#u8) :
    ml_dsa_generic.ml_dsa_65.sign_internal portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      sk msg dsc randomness signature ⦃ r =>
        match signInternal (within (3 * L)) mldsa65 (toByteArray sk.val) (msgRep dsc msg.val)
          (seedOf randomness) with
        | none => r.1 = .Err .RejectionSamplingError
        | some b => r.1 = .Ok () ∧ toByteArray r.2.val = b ⦄ := by
  unfold ml_dsa_generic.ml_dsa_65.sign_internal
  simp only [constants.SEED_FOR_A_SIZE, constants.SEED_FOR_SIGNING_SIZE,
    constants.BYTES_FOR_VERIFICATION_KEY_HASH, constants.ml_dsa_65.COLUMNS_IN_A, constants.ml_dsa_65.ROWS_IN_A,
    constants.ml_dsa_65.ETA, libcrux_secrets.mem_requests.ct_classify, bind_ok]
  have hskv : sk.val.length = 4032 := hsk
  step with core.slice.Slice.split_at.spec sk 32#usize (by simp; omega) as ⟨sA, r0, hsA1, hr01, hsA2, hr02⟩
  step with core.slice.Slice.split_at.spec r0 32#usize (by simp at *; omega)
    as ⟨sK, r1, hsK1, hr11, hsK2, hr12⟩
  step with core.slice.Slice.split_at.spec r1 64#usize (by simp at *; omega) as ⟨sV, r2, hsV1, hr21, hsV2, hr22⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with core.slice.Slice.split_at.spec r2 i1 (by simp at *; omega) as ⟨sS1, r3, hS11, hr31, hS12, hr32⟩
  step as ⟨i2, hi2⟩
  step with core.slice.Slice.split_at.spec r3 i2 (by simp at *; omega) as ⟨sS2, sT0, hS21, hT01, hS22, hT02⟩
  step with poly_zero_coeff_spec as ⟨pre, hpre⟩
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  have hS1l : sS1.length = 128 * 5 := by simp at *; omega
  have hS2l : sS2.length = 128 * 6 := by simp at *; omega
  have hT0l : sT0.length = 416 * 6 := by simp at *; omega
  step with error_deserialize_vec_ntt_spec constants.Eta.Four i (by rw [hi]; rfl) sS1 5
    (by rw [hi]; exact hS1l) (Std.Array.repeat 5#usize pre).to_slice (by simp) as ⟨s1v, hs1l, hs1⟩
  step with error_deserialize_vec_ntt_spec constants.Eta.Four i (by rw [hi]; rfl) sS2 6
    (by rw [hi]; exact hS2l) (Std.Array.repeat 6#usize pre).to_slice (by simp) as ⟨s2v, hs2l, hs2⟩
  step with t0_deserialize_vec_ntt_spec sT0 6 hT0l (Std.Array.repeat 6#usize pre).to_slice (by simp)
    as ⟨t0v, ht0l, ht0⟩
  -- The model's `ρ`, `K` and `tr` are the crate's first bytes.
  have hsAv : sA.val = window sk.val 0 32 := by rw [hsA2]; simp [window]
  have hrho : toByteArray sA.val = vectorToByteArray (decodeSk mldsa65 (toByteArray sk.val)).rho := by
    rw [hsAv]; exact (byteArrayToVector_window sk.val 0 32 (by omega)).symm
  simp only [samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler.matrix_flat]
  step with matrix_flat_spec 5#usize (by decide) sA (by simp at *; omega) (Std.Array.repeat 30#usize pre).to_slice
    (by simp) L (fun idx hidx => accD_of_within L _ sA.val hrho 5 idx
      (hlanes idx (by simpa using hidx))) as ⟨mat, hmatl, hmat⟩
  -- The message representative `μ`.
  have hsVl : sV.length = 64 := by simp at *; omega
  generalize hM : msgRep dsc msg.val = M at hatt ⊢
  rcases dsc with _ | ⟨ctx, oid⟩
  on_goal 1 =>
    step with derive_message_representative_spec sV hsVl false _ none msg _ as ⟨mrv, hmrv⟩
    replace hmrv : toByteArray mrv.val = Keccak.shake256 ⟨(sV.val.map toUInt8 ++ M).toArray⟩ 64 := by
      rw [hmrv, ← hM]; simp [msgRep, domainPrefix]
  on_goal 2 =>
    simp only [pre_hash.DomainSeparationContext.into_parts, bind_ok]
    step with derive_message_representative_spec sV hsVl true _ oid msg _ as ⟨mrv, hmrv⟩
    replace hmrv : toByteArray mrv.val = Keccak.shake256 ⟨(sV.val.map toUInt8 ++ M).toArray⟩ 64 := by
      rw [hmrv, ← hM]; simp [msgRep]
  all_goals
    -- `ρ'` and the model's `μ`, `ρ'`.
    step with xof_init_spec as ⟨x0, hx0⟩
    step with xof_absorb_spec x0 [] hx0 sK as ⟨x1, hx1⟩
    step with xof_absorb_spec x1 _ hx1 randomness.to_slice as ⟨x2, hx2⟩
    step with xof_absorb_final_spec x2 _ hx2 mrv.to_slice as ⟨x3, hx3⟩
    step with xof_squeeze_spec x3 _ hx3 (Std.Array.repeat 64#usize 0#u8).to_slice as ⟨junk, s11, hs11⟩
    set skM := decodeSk mldsa65 (toByteArray sk.val) with hskM
    set P := (within (3 * L)).prims mldsa65 with hP
    set mu := P.hashMessage skM.tr M with hmu
    set rhoP := P.hashPrivateSeed skM.key (seedOf randomness) mu with hrhoP
    have hsVv : sV.val = window sk.val 64 64 := by rw [hsV2, hr12, hr02]; simp [window, List.drop_drop]
    have hsKv : sK.val = window sk.val 32 32 := by rw [hsK2, hr02]; simp [window]
    have hmr : toByteArray mrv.val = vectorToByteArray mu := by
      rw [hmrv, hmu]
      show _ = vectorToByteArray (hashBytes _ _)
      unfold hashBytes
      rw [vectorToByteArray_byteArrayToVector _ _ (Keccak.shake256_size _ _)]
      refine congrArg (fun x => Keccak.shake256 x 64) ?_
      apply ByteArray.ext
      rw [ByteArray.data_append, hskM]
      show _ = (vectorToByteArray (byteArrayToVector (toByteArray sk.val) 64 64)).data ++ _
      rw [byteArrayToVector_window sk.val 64 64 (by omega), ← hsVv]
      simp [toByteArray]
    have hs11l : s11.val.length = 64 := by
      have := congrArg ByteArray.size hs11
      rw [VCVio.Algorithms.Keccak.shake256_size, size_toByteArray] at this
      rw [this]; rfl
    have hms : toByteArray ((Std.Array.repeat 64#usize 0#u8).from_slice s11).val = vectorToByteArray rhoP := by
      rw [Std.Array.from_slice_val _ _ (by rw [hs11l]; rfl), hs11, hrhoP]
      show _ = vectorToByteArray (hashBytes _ _)
      unfold hashBytes
      rw [vectorToByteArray_byteArrayToVector _ _ (Keccak.shake256_size _ _)]
      simp only [Std.Array.val_to_slice, List.nil_append]
      rw [Std.Array.length_eq]
      refine congrArg (fun x => Keccak.shake256 x 64) ?_
      rw [vectorToByteArray_seedOf, ← hmr, hskM]
      show _ = vectorToByteArray (byteArrayToVector (toByteArray sk.val) 32 32) ++ _ ++ _
      rw [byteArrayToVector_window sk.val 32 32 (by omega), ← hsKv, ← toByteArray_append,
        ← toByteArray_append]
      simp [toByteArray]
    -- The model's key vectors and matrix, from the crate's.
    have hS1v : sS1.val = window sk.val 128 640 := by
      rw [hS12, hi1, hi, hr22, hr12, hr02]; simp [window, List.drop_drop]
    have hS2v : sS2.val = window sk.val 768 768 := by
      rw [hS22, hi2, hi, hr32, hi1, hi, hr22, hr12, hr02]; simp [window, List.drop_drop]
    have hT0v : sT0.val = sk.val.drop 1536 := by
      rw [hT02, hi2, hi, hr32, hi1, hi, hr22, hr12, hr02]; simp [List.drop_drop]
    have hw3 : rangeWidth (-(mldsa65.eta : ℤ)) (mldsa65.eta : ℤ) = etaWidth .Four := rangeWidth_eta .Four
    have hE1 : ∀ (j : Fin mldsa65.l) (n : Fin ringDegree), (skM.s1.get j).get n =
        ((etaInt .Four - bitsNat (etaWidth .Four) (fun t =>
          byteBit (window sS1.val (128 * j.val) 128) (etaWidth .Four * n.val + t)) : ℤ) : Coeff) := by
      intro j n
      rw [hskM, decodeSk_s1_get mldsa65 sk.val 128 rfl (by rw [show mldsa65.l = 5 from rfl]; omega) j.val j.isLt n.val n.isLt, hS1v,
        window_window _ _ _ _ _ (by have := j.isLt; change j.val < 5 at this; omega), hw3]
      rfl
    have hE2 : ∀ (j : Fin mldsa65.k) (n : Fin ringDegree), (skM.s2.get j).get n =
        ((etaInt .Four - bitsNat (etaWidth .Four) (fun t =>
          byteBit (window sS2.val (128 * j.val) 128) (etaWidth .Four * n.val + t)) : ℤ) : Coeff) := by
      intro j n
      rw [hskM, decodeSk_s2_get mldsa65 sk.val 128 rfl
        (by rw [show mldsa65.l = 5 from rfl, show mldsa65.k = 6 from rfl]; omega) j.val j.isLt n.val n.isLt, hS2v,
        window_window _ _ _ _ _ (by have := j.isLt; change j.val < 6 at this; omega), hw3]
      rfl
    have hE0 : ∀ (j : Fin mldsa65.k) (n : Fin ringDegree), (skM.t0.get j).get n =
        (((4096 : ℤ) - bitsNat 13 (fun t =>
          byteBit (window sT0.val (416 * j.val) 416) (13 * n.val + t)) : ℤ) : Coeff) := by
      intro j n
      rw [hskM, decodeSk_t0_get mldsa65 sk.val 128 rfl
        (by rw [show mldsa65.l = 5 from rfl, show mldsa65.k = 6 from rfl]; omega) j.val j.isLt n.val n.isLt, hT0v]
      simp only [window, List.drop_drop]
      rfl
    have hE1b : ∀ j < 5, ∀ n < 256, -4 ≤ etaInt .Four - bitsNat (etaWidth .Four) (fun t =>
        byteBit (window sS1.val (128 * j) 128) (etaWidth .Four * n + t)) ∧ etaInt .Four - bitsNat (etaWidth .Four)
          (fun t => byteBit (window sS1.val (128 * j) 128) (etaWidth .Four * n + t)) ≤ 4 := by
      intro j hj n hn
      have hb := bitsNat_lt (etaWidth .Four) (fun t => byteBit (window sS1.val (128 * j) 128) (etaWidth .Four * n + t))
      have := small_of_centered _ (by simp only [etaInt, etaWidth] at hb ⊢; omega) _
        (hE1 ⟨j, hj⟩ ⟨n, hn⟩).symm 4 (by norm_num) (hrange.1 ⟨j, hj⟩ ⟨n, hn⟩)
      exact this
    have hE2b : ∀ j < 6, ∀ n < 256, -4 ≤ etaInt .Four - bitsNat (etaWidth .Four) (fun t =>
        byteBit (window sS2.val (128 * j) 128) (etaWidth .Four * n + t)) ∧ etaInt .Four - bitsNat (etaWidth .Four)
          (fun t => byteBit (window sS2.val (128 * j) 128) (etaWidth .Four * n + t)) ≤ 4 := by
      intro j hj n hn
      have hb := bitsNat_lt (etaWidth .Four) (fun t => byteBit (window sS2.val (128 * j) 128) (etaWidth .Four * n + t))
      have := small_of_centered _ (by simp only [etaInt, etaWidth] at hb ⊢; omega) _
        (hE2 ⟨j, hj⟩ ⟨n, hn⟩).symm 4 (by norm_num) (hrange.2 ⟨j, hj⟩ ⟨n, hn⟩)
      exact this
    have hE0b : ∀ j < 6, ∀ n < 256, -4096 ≤ (4096 : ℤ) - bitsNat 13 (fun t =>
        byteBit (window sT0.val (416 * j) 416) (13 * n + t)) ∧ (4096 : ℤ) - bitsNat 13 (fun t =>
        byteBit (window sT0.val (416 * j) 416) (13 * n + t)) ≤ 4096 := by
      intro j hj n hn
      have hb := bitsNat_lt 13 (fun t => byteBit (window sT0.val (416 * j) 416) (13 * n + t))
      constructor <;> omega
    have hs1vl : s1v.val.length = 5 := by simpa using hs1l
    have hs2vl : s2v.val.length = 6 := by simpa using hs2l
    have ht0vl : t0v.val.length = 6 := by simpa using ht0l
    have hmatvl : mat.val.length = 30 := by simpa using hmatl
    have hs1n : ∀ j (hj : j < 5), (∀ m < 256, coeffQ (((Std.Array.repeat 5#usize pre).from_slice s1v).val[j]!).simd_units m =
        nttZ (coeffAt (polyBackend.coeff (skM.s1.get ⟨j, hj⟩))) m) ∧
        Bounded (((Std.Array.repeat 5#usize pre).from_slice s1v).val[j]!).simd_units (2 ^ 26) := by
      intro j hj
      rw [Std.Array.from_slice_val _ _ (by rw [hs1vl]; rfl)]
      refine ⟨fun m hm => ?_, (hs1 j hj).2⟩
      rw [(hs1 j hj).1 m hm, hi]
      refine nttZ_congr (fun m' hm' => ?_) m hm
      rw [coeffAt_of_lt _ (show m' < polyBackend.degree from hm')]
      exact (hE1 ⟨j, hj⟩ ⟨m', hm'⟩).symm
    have hs2n : ∀ j (hj : j < 6), (∀ m < 256, coeffQ (((Std.Array.repeat 6#usize pre).from_slice s2v).val[j]!).simd_units m =
        nttZ (coeffAt (polyBackend.coeff (skM.s2.get ⟨j, hj⟩))) m) ∧
        Bounded (((Std.Array.repeat 6#usize pre).from_slice s2v).val[j]!).simd_units (2 ^ 26) := by
      intro j hj
      rw [Std.Array.from_slice_val _ _ (by rw [hs2vl]; rfl)]
      refine ⟨fun m hm => ?_, (hs2 j hj).2⟩
      rw [(hs2 j hj).1 m hm, hi]
      refine nttZ_congr (fun m' hm' => ?_) m hm
      rw [coeffAt_of_lt _ (show m' < polyBackend.degree from hm')]
      exact (hE2 ⟨j, hj⟩ ⟨m', hm'⟩).symm
    have ht0n : ∀ j (hj : j < 6), (∀ m < 256, coeffQ (((Std.Array.repeat 6#usize pre).from_slice t0v).val[j]!).simd_units m =
        nttZ (coeffAt (polyBackend.coeff (skM.t0.get ⟨j, hj⟩))) m) ∧
        Bounded (((Std.Array.repeat 6#usize pre).from_slice t0v).val[j]!).simd_units (2 ^ 26) := by
      intro j hj
      rw [Std.Array.from_slice_val _ _ (by rw [ht0vl]; rfl)]
      refine ⟨fun m hm => ?_, (ht0 j hj).2⟩
      rw [(ht0 j hj).1 m hm]
      refine nttZ_congr (fun m' hm' => ?_) m hm
      rw [coeffAt_of_lt _ (show m' < polyBackend.degree from hm')]
      exact (hE0 ⟨j, hj⟩ ⟨m', hm'⟩).symm
    have h256 : ∀ idx < 30, 256 ≤ (accD (dsaStream sA.val 5 L idx) L).length := fun idx hidx =>
      accD_of_within L _ sA.val hrho 5 idx (hlanes idx (by omega))
    have hA : ∀ (r : Fin mldsa65.k) (s : Fin mldsa65.l) (m : Fin polyBackend.degree),
        polyBackend.coeff (((P.expandA skM.rho).get r).get s).coeffs m =
          coeffQ (((Std.Array.repeat 30#usize pre).from_slice mat).val[r.val * 5 + s.val]!).simd_units m.val := by
      intro r s m
      have hr : r.val < 6 := r.isLt
      have hs : s.val < 5 := s.isLt
      have hm : m.val < 256 := m.isLt
      show polyBackend.coeff (((((within (3 * L)).prims mldsa65).expandA skM.rho).get r).get s).coeffs m = _
      rw [expandA_within_coeff mldsa65 L skM.rho sA.val hrho r s
        (h256 _ (by change r.val * 5 + s.val < 30; omega)) m,
        Std.Array.from_slice_val _ _ (by rw [hmatvl]; rfl), coeffQ, hmat _ (by simp; omega) _ hm]
      push_cast; rfl
    have hAb : ∀ idx < 30, ∀ n < 256, 0 ≤ coeffZ (((Std.Array.repeat 30#usize pre).from_slice mat).val[idx]!).simd_units n ∧
        coeffZ (((Std.Array.repeat 30#usize pre).from_slice mat).val[idx]!).simd_units n < 8380417 := by
      intro idx hidx n hn
      rw [Std.Array.from_slice_val _ _ (by rw [hmatvl]; rfl), hmat _ (by simp; omega) _ hn]
      have := accD_getElem!_lt (dsaStream sA.val 5 L idx) L n (by have := h256 idx hidx; omega)
      constructor <;> omega
    -- The attempt loop.
    have hL : 256 ≤ L := le_trans (h256 0 (by norm_num)) (length_accD_le _ _)
    have hWN : attemptsWithin mldsa65 (3 * L) skM (P.expandA skM.rho) mu rhoP 0 := by
      simp only [signWithin, Bool.and_eq_true] at hatt; exact hatt.2
    step with sign65_loop_spec (3 * L) (by omega) skM (P.expandA skM.rho) mu rhoP _ _ _ hE1 hE1b hE2 hE2b hE0 hE0b
      hWN pre hpre x0 hx0 _ _ _ hs1n hs2n ht0n _ hA hAb mrv _ hmr hms as ⟨cH, zR, hH, hpost⟩
    -- The model's signature, and the crate's bytes.
    have heq : signInternal (within (3 * L)) mldsa65 (toByteArray sk.val) M (seedOf randomness) =
        (List.range signingAttempts).findSome? (attempt65 (3 * L) skM (P.expandA skM.rho) mu rhoP) :=
      signInternal_eq _ _ _ _ _
    rw [heq]
    cases hF : (List.range signingAttempts).findSome? (attempt65 (3 * L) skM (P.expandA skM.rho) mu rhoP) with
    | none =>
      rw [hF] at hpost
      obtain ⟨rfl, rfl, rfl⟩ := hpost
      simp only [WP.spec_ok]
    | some b =>
      rw [hF] at hpost
      obtain ⟨c, rs, h, rfl, rfl, rfl, hrel⟩ := hpost
      simp only [constants.ml_dsa_65.COMMITMENT_HASH_SIZE, constants.ml_dsa_65.GAMMA1_EXPONENT,
        constants.ml_dsa_65.MAX_ONES_IN_HINT]
      step as ⟨i3, hi3⟩
      obtain ⟨cT, z, hv, -, hch, hzr, hrows, htot⟩ := id hrel
      have hcl : c.val.length = 48 := by
        have := congrArg ByteArray.size hch
        rw [size_toByteArray] at this; rw [this]; show cT.toArray.size = _; rw [Vector.size_toArray]; rfl
      have hzb : ∀ i < 5, ∀ n < 256, -2 ^ (19#usize).val < coeffZ (rs.to_slice.val[i]!).simd_units n ∧
          coeffZ (rs.to_slice.val[i]!).simd_units n ≤ 2 ^ (19#usize).val := by
        intro i hi n hn
        have := (hzr i hi n hn).2
        have hgb : ((mldsa65.gamma1 - mldsa65.beta : ℕ) : ℤ) = 524092 := rfl
        rw [hgb] at this
        rw [Std.Array.val_to_slice]
        have h19 : (2 : ℤ) ^ (19#usize).val = 524288 := by rfl
        rw [h19]; constructor <;> [skip; skip] <;> cases abs_lt.1 this <;> omega
      have htot' : hintTotal (hintRows h.to_slice) (6#usize).val ≤ (55#usize).val := by
        show hintTotal (hintRows h.to_slice) mldsa65.k ≤ mldsa65.omega
        rw [hintTotal_congr _ _ _ hrows]; exact htot
      step with signature_serialize_spec c.to_slice rs.to_slice h.to_slice 48#usize 5#usize 6#usize 19#usize i3
        55#usize (by simp [hcl]) (Or.inr rfl) (by rw [hi3]; rfl) (by simp) hzb (by simp) htot' signature.to_slice
        (by rw [hi3]; simp) as ⟨s16, hs16l, h0, hz', hh⟩
      have hs16v : s16.val.length = 3309 := by simpa using hs16l
      rw [Std.Array.from_slice_val _ _ (by rw [hs16v]; rfl)]
      refine sig_bytes_of_rel mldsa65 19 (Or.inr rfl) rfl 640 rfl b c.val rs.val h.to_slice hrel s16.val
        (by rw [hs16v]; rfl) ?_ (fun i hi => ?_) ?_
      · have := h0; simp only [Std.Array.val_to_slice] at this; exact this
      · have := hz' i hi; rw [hi3, Std.Array.val_to_slice] at this; exact this
      · rw [hi3] at hh
        have hw : window signature.to_slice.val (48 + 640 * 5) (55 + 6) = List.replicate 61 0#u8 := by
          rw [Std.Array.val_to_slice]; exact hsig
        rw [hw] at hh
        exact hh

/-- **Signing of ML-DSA-65** (FIPS 204, Algorithm 2): the crate's `sign` gives FIPS 204's
signature, or the error for a context longer than 255 bytes, or for all 814 attempts rejected. -/
theorem sign65_eq (sk : types.MLDSASigningKey 4032#usize) (msg ctx : Slice Std.U8)
    (randomness : Std.Array Std.U8 32#usize) (hrange : skInRange mldsa65 (toByteArray sk.value.val)) (L : ℕ)
    (hlanes : ∀ idx < 32, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa65 (toByteArray sk.value.val)).rho (idx / 5) (idx % 5))).isSome)
    (hatt : signWithin mldsa65 (3 * L) (toByteArray sk.value.val) (msgRep (some ⟨ctx, none⟩) msg.val)
      (seedOf randomness)) :
    ml_dsa_65.portable.sign sk msg ctx randomness ⦃ r =>
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .ContextTooLongError
      | some M => match signInternal exact mldsa65 (toByteArray sk.value.val) M (seedOf randomness) with
        | none => r = .Err .RejectionSamplingError
        | some b => ∃ s, r = .Ok s ∧ toByteArray s.value.val = b ⦄ := by
  unfold ml_dsa_65.portable.sign ml_dsa_generic.instantiations.portable.ml_dsa_65.sign
    ml_dsa_generic.ml_dsa_65.sign ml_dsa_generic.ml_dsa_65.sign_mut pre_hash.DomainSeparationContext.new
  simp only [types.MLDSASigningKey.as_ref, types.MLDSASignature.zero, lift, bind_ok, constants.CONTEXT_MAX_LEN]
  by_cases hc : ctx.length ≤ 255
  · have hc' : ¬ (Slice.len ctx > 255#usize) := by
      simp only [Slice.len, gt_iff_lt, UScalar.lt_equiv, not_lt]; simpa using hc
    simp only [hc', ↓reduceIte, bind_ok]
    rw [formatPure_eq ctx msg.val hc]; dsimp only; rw [sign_within hatt]
    have hz : window (Array.repeat 3309#usize 0#u8).val 3248 61 = List.replicate 61 0#u8 := by
      rw [window, Array.repeat_val, List.drop_replicate, List.take_replicate]
      exact congrArg (List.replicate · 0#u8) (by decide)
    have hsl : (sk.value.to_slice).val = sk.value.val := Std.Array.val_to_slice _
    step with sign65_internal_spec sk.value.to_slice msg _ randomness _
      (by rw [Slice.length, hsl, Std.Array.length_eq]; rfl) (by rw [hsl]; exact hrange) L
      (by rw [hsl]; exact hlanes) (by rw [hsl]; exact hatt) hz as ⟨res, sg, hpost⟩
    rw [hsl] at hpost
    revert hpost
    rcases signInternal (within (3 * L)) mldsa65 (toByteArray sk.value.val)
      (msgRep (some ⟨ctx, none⟩) msg.val) (seedOf randomness) with _ | b
    · rintro rfl; simp
    · rintro ⟨rfl, hb⟩; simp only [WP.spec_ok]; exact ⟨_, rfl, hb⟩
  · have hc' : Slice.len ctx > 255#usize := by
      simp only [Slice.len, gt_iff_lt, UScalar.lt_equiv]; simp at hc ⊢; omega
    have hf : formatPure (toByteArray ctx.val) (toByteArray msg.val) = none := by
      unfold formatPure; rw [size_toByteArray, ite_eq_right_iff.mpr]; intro h; exact absurd h hc
    simp only [hc', ↓reduceIte, hf, bind_ok]
    show WP.spec (ok (core.result.Result.Err types.SigningError.ContextTooLongError)) _
    rw [WP.spec_ok]

end Bridge.MlDsa
