module

public import Bridge.MlDsa.VerifyMath
public import Bridge.MlDsa.Fips204Sign87
import all LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# Verification of `libcrux-ml-dsa` for ML-DSA-87 against FIPS 204

The crate's `verify_internal` accepts exactly when the model's `ML-DSA.Verify_internal` does
(`verify87_internal_spec`): it unpacks the key and the signature, rejects malformed hints and a
response that is too large, samples the matrix and the challenge, computes `w'_approx` and its
`UseHint`, and compares the hash of the packed `w'₁` with the signature's `c̃`. The public `verify`
is FIPS 204's `ML-DSA.Verify` (`verify87_eq`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result MLDSA MLDSA.Concrete LatticeCrypto.NTTCert Bridge.Refine libcrux_ml_dsa
  VCVio.Algorithms

namespace Bridge.MlDsa

/-- The size of a signature of ML-DSA-87. -/
@[step] theorem sig87_spec : ml_dsa_generic.ml_dsa_87.SIGNATURE_SIZE ⦃ r => r.val = 4627 ⦄ := by
  unfold ml_dsa_generic.ml_dsa_87.SIGNATURE_SIZE constants.signature_size constants.ml_dsa_87.ROWS_IN_A
    constants.ml_dsa_87.COLUMNS_IN_A constants.ml_dsa_87.MAX_ONES_IN_HINT constants.ml_dsa_87.COMMITMENT_HASH_SIZE
    constants.ml_dsa_87.BITS_PER_GAMMA1_COEFFICIENT constants.gamma1_ring_element_size
    constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

/-- The NTT loop over the response of ML-DSA-87 in verification. -/
theorem verify87_ntt_loop_spec (e : Usize) (he : e.val = 7) (a : Std.Array Poly 7#usize) (B : ℤ)
    (hB : B + 8 * 6285312 < 2 ^ 31) (hb : ∀ j < 7, Bounded (a[j]!).simd_units B) :
    ml_dsa_generic.ml_dsa_87.verify_internal_loop portableOps ⟨0#usize, e⟩ a ⦃ r =>
      ∀ j < 7, (∀ n < 256, coeffQ (r[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (r[j]!).simd_units (B + 8 * 6285312) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_87.verify_internal_loop
  apply Bridge.Refine.range_loop_spec _ e
    (fun i (s : Std.Array Poly 7#usize) =>
      (∀ j < i, (∀ n < 256, coeffQ (s[j]!).simd_units n = nttZ (coeffQ (a[j]!).simd_units) n) ∧
        Bounded (s[j]!).simd_units (B + 8 * 6285312)) ∧ ∀ j, i ≤ j → s[j]! = a[j]!)
  · rintro i s hi ⟨h1, h2⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ e hi
    simp only [ml_dsa_generic.ml_dsa_87.verify_internal_loop.body, hn]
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
    simp only [ml_dsa_generic.ml_dsa_87.verify_internal_loop.body,
      Bridge.Refine.next_of_not_lt i e (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (ControlFlow.done s)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by omega)⟩
  · simp
  · exact ⟨fun j hj => absurd hj (by simp), fun j _ => rfl⟩

open Classical in
set_option maxRecDepth 4000 in
/-- `verify_internal` of ML-DSA-87 (FIPS 204, Algorithm 8) accepts exactly when the model does. The
matrix (every lane the crate samples, padding included) and the challenge of the signature's `c̃`
are sampled within the bound `L`. -/
theorem verify87_internal_spec (vk : Std.Array Std.U8 2592#usize) (msg : Slice Std.U8)
    (dsc : Option pre_hash.DomainSeparationContext) (sig : Std.Array Std.U8 4627#usize) (L : ℕ)
    (hlanes : ∀ idx < 56, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa87 (toByteArray vk.val)).1 (idx / 7) (idx % 7))).isSome)
    (hball : (sampleInBallWithin mldsa87.tau (3 * L) (toByteArray (window sig.val 0 64))).isSome) :
    ml_dsa_generic.ml_dsa_87.verify_internal portableOps
      samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler
      hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      vk msg dsc sig ⦃ r =>
        (r = .Ok () ↔ verifyInternal (within (3 * L)) mldsa87 (toByteArray vk.val) (msgRep dsc msg.val)
          (toByteArray sig.val) = true) ⦄ := by
  unfold ml_dsa_generic.ml_dsa_87.verify_internal
  simp only [constants.SEED_FOR_A_SIZE, constants.ml_dsa_87.COLUMNS_IN_A, constants.ml_dsa_87.ROWS_IN_A,
    constants.ml_dsa_87.COMMITMENT_HASH_SIZE, constants.ml_dsa_87.GAMMA1_EXPONENT,
    constants.ml_dsa_87.MAX_ONES_IN_HINT, lift, bind_ok, Std.Array.to_slice_mut]
  have hvkl : vk.to_slice.length = 2592 := by simp
  step with core.slice.Slice.split_at.spec vk.to_slice 32#usize (by simp) as ⟨sA, sT, hsA1, hsT1, hsA2, hsT2⟩
  step with poly_zero_coeff_spec as ⟨pre, hpre⟩
  step as ⟨i, hi⟩
  step with verification_key_deserialize_spec 8#usize i sT (Std.Array.repeat 8#usize pre).to_slice (by simp)
    (by rw [hi]; rfl) (by simp at *; omega) as ⟨t1v, ht1l, ht1⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hsigl : sig.to_slice.length = 4627 := by simp
  step with signature_deserialize_spec 7#usize 8#usize 64#usize 19#usize i1 75#usize i2 sig.to_slice
    (Array.repeat 64#usize 0#u8).to_slice (Array.repeat 7#usize pre).to_slice
    (Array.repeat 8#usize (Array.repeat 256#usize 0#i32)).to_slice (by rw [hi1, hi2]; rfl) (by rw [hi2]; exact hsigl)
    (Or.inr rfl) (by rw [hi1]; rfl) (by simp) (by simp) (by simp) (fun i hi j hj => by
      simp only [Slice.length, Std.Array.val_to_slice, Std.Array.length_eq] at hi
      simp only [hval, Std.Array.val_to_slice, Std.Array.repeat_val]
      have e : (List.replicate (8#usize).val (Std.Array.repeat 256#usize 0#i32))[i]! = Std.Array.repeat 256#usize 0#i32 :=
        List.getElem!_replicate _ hi
      rw [e, Std.Array.repeat_val, List.getElem!_replicate _ (show j < (256#usize).val from hj)])
    as ⟨r, s7, s8, s9, hchl, hch, hzl, hzc, hok, hhint⟩
  simp only [Std.Array.val_to_slice, hi1] at hch hzc hok hhint
  have hsigv : sig.val.length = 4627 := by simp
  rcases r with ⟨⟩ | e
  · have hH : HintsOk (lbyte (sig.val.drop (64 + 640 * 7))) 75 8 := hok.1 rfl
    obtain ⟨hhl, hhv⟩ := hhint rfl
    dsimp only
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have hi5' : i5.val = 524168 := by rw [hi5, hi3, hi4]; simp [I32.size, Int.bmod, I32.numBits]; decide
    have hs8l : s8.val.length = 7 := by simpa using hzl
    set Zs := (Std.Array.repeat 7#usize pre).from_slice s8 with hZs
    have hZsv : Zs.val = s8.val := Std.Array.from_slice_val _ _ (by simpa using hs8l)
    -- The response, as integers.
    set Z : ℕ → ℕ → ℤ := fun j n => 2 ^ 19 - bitsNat (19 + 1) fun t =>
      byteBit (window sig.val (64 + 640 * j) 640) ((19 + 1) * n + t) with hZdef
    have hZ : ∀ j < 7, ∀ n < 256, coeffZ (Zs.val[j]!).simd_units n = Z j n := by
      intro j hj n hn; rw [hZsv]; exact hzc j hj n hn
    have hZb : ∀ j < 7, ∀ n < 256, -524288 ≤ Z j n ∧ Z j n ≤ 524288 := by
      intro j hj n hn
      have := bitsNat_lt (19 + 1) fun t => byteBit (window sig.val (64 + 640 * j) 640) ((19 + 1) * n + t)
      simp only [hZdef]; norm_num at this ⊢; omega
    step with vector_infinity_norm_exceeds_spec Zs.to_slice i5 (fun r hr n hn => by
      rw [Std.Array.val_to_slice] at *
      have hr4 : r < 7 := by simpa using hr
      rw [Slice.getElem!_Nat_eq, Std.Array.val_to_slice, hZ r hr4 n hn]
      have := hZb r hr4 n hn; constructor <;> omega) as ⟨b, hb⟩
    have hb' : b = true ↔ ∃ j < mldsa87.l, ∃ n < 256, ((mldsa87.gamma1 - mldsa87.beta : ℕ) : ℤ) ≤ |Z j n| := by
      rw [hb]
      have hg : ((mldsa87.gamma1 - mldsa87.beta : ℕ) : ℤ) = 524168 := rfl
      have hl : Zs.to_slice.length = 7 := by simp
      rw [hl, hg, hi5']
      refine exists_congr fun j => and_congr_right fun hj => exists_congr fun n => and_congr_right fun hn => ?_
      rw [Slice.getElem!_Nat_eq, Std.Array.val_to_slice, hZ j (by exact hj) n hn]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte, WP.spec_ok]
      rw [verify_reject_norm mldsa87 (within (3 * L)) 19 (Or.inr rfl) rfl (by decide) 640 rfl rfl _ _ sig.val
        hsigv Z (fun j hj n hn => rfl) (hb'.1 hbt)]
      simp
    · have hnorm := mt hb'.2 hbt
      simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      -- The matrix.
      set pkM := pkDecode mldsa87 (toByteArray vk.val) with hpkM
      have hsAv : sA.val = window vk.val 0 32 := by rw [hsA2]; simp [window]
      have hrho : toByteArray sA.val = vectorToByteArray pkM.1 := by
        rw [hsAv, hpkM]; exact (byteArrayToVector_window vk.val 0 32 (by simp)).symm
      simp only [samplex4.portable.PortableSampler.Insts.Libcrux_ml_dsaSamplex4X4Sampler.matrix_flat]
      step with matrix_flat_spec 7#usize (by decide) sA (by simp at *; omega) (Std.Array.repeat 56#usize pre).to_slice
        (by simp) L (fun idx hidx => accD_of_within L _ sA.val hrho 7 idx
          (hlanes idx (by simpa using hidx))) as ⟨mat, hmatl, hmat⟩
      -- The hash of the key and `μ`.
      simp only [hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof.shake256]
      step with shake256_spec vk.to_slice (Std.Array.repeat 64#usize 0#u8) as ⟨vh, hvh⟩
      have hvhl : vh.to_slice.length = 64 := by simp
      generalize hM : msgRep dsc msg.val = M
      rcases dsc with _ | ⟨ctx, oid⟩
      on_goal 1 =>
        step with derive_message_representative_spec vh.to_slice hvhl false _ none msg _ as ⟨mrv, hmrv⟩
        replace hmrv : toByteArray mrv.val = Keccak.shake256 ⟨(vh.val.map toUInt8 ++ M).toArray⟩ 64 := by
          rw [hmrv, ← hM]; simp [msgRep, domainPrefix]
      on_goal 2 =>
        simp only [pre_hash.DomainSeparationContext.into_parts, bind_ok]
        step with derive_message_representative_spec vh.to_slice hvhl true _ oid msg _ as ⟨mrv, hmrv⟩
        replace hmrv : toByteArray mrv.val = Keccak.shake256 ⟨(vh.val.map toUInt8 ++ M).toArray⟩ 64 := by
          rw [hmrv, ← hM]; simp [msgRep]
      all_goals
        set P := (within (3 * L)).prims mldsa87 with hP
        have hmr : toByteArray mrv.val = vectorToByteArray (P.hashMessage (P.hashPublicKey pkM.1 pkM.2) M) := by
          rw [hmrv, hpkM, hashPublicKey_decode mldsa87 _ vk.val (by simp; rfl)]
          show _ = vectorToByteArray (hashBytes _ _)
          unfold hashBytes
          rw [vectorToByteArray_byteArrayToVector _ _ (Keccak.shake256_size _ _)]
          refine congrArg (fun x => Keccak.shake256 x 64) ?_
          rw [vectorToByteArray_byteArrayToVector _ _ (Keccak.shake256_size _ _)]
          rw [Std.Array.val_to_slice] at hvh
          rw [← hvh]
          apply ByteArray.ext
          simp [toByteArray]
        -- The challenge.
        have hmatvl : mat.val.length = 56 := by simpa using hmatl
        have h256 : ∀ idx < 56, 256 ≤ (accD (dsaStream sA.val 7 L idx) L).length := fun idx hidx =>
          accD_of_within L _ sA.val hrho 7 idx (hlanes idx (by omega))
        have hL : 256 ≤ L := le_trans (h256 0 (by norm_num)) (length_accD_le _ _)
        have hs7l : s7.val.length = 64 := by simpa using hchl
        have hs7v : s7.val = window sig.val 0 64 := by
          rw [← hch, window, List.drop_zero, List.take_of_length_le (by omega)]
        set CH := (Std.Array.repeat 64#usize 0#u8).from_slice s7 with hCH
        have hCHv : CH.val = window sig.val 0 64 := by
          rw [hCH, Std.Array.from_slice_val _ _ (by rw [hs7l]; rfl), hs7v]
        have hball' : (sampleInBallWithin 60 (3 * L) (toByteArray CH.to_slice.val)).isSome := by
          rw [Std.Array.val_to_slice, hCHv]; exact hball
        obtain ⟨hlim, hcl⟩ := challenge_link 60 (3 * L) (by norm_num) (by omega) CH.to_slice.val hball'
        simp only [constants.ml_dsa_87.ONES_IN_VERIFIER_CHALLENGE]
        step with sample_challenge_spec CH.to_slice (by simp) 60#usize (by decide) pre (3 * L - 8) hlim
          as ⟨C, hC⟩
        have hCb : ∀ n < 256, -1 ≤ coeffZ C.simd_units n ∧ coeffZ C.simd_units n ≤ 1 := by
          intro n hn; rw [hC n hn]; exact ⟨(hcl n hn).2.1, (hcl n hn).2.2⟩
        step with poly_ntt_spec 1 C hCb (by norm_num) as ⟨Cn, hCn, hCnb⟩
        -- The NTT of `z`.
        step with verify87_ntt_loop_spec Zs.to_slice.len (by simp [Slice.len]) Zs 524288 (by norm_num) (fun j hj n hn => by
          rw [Std.Array.getElem!_Nat_eq, hZ j hj n hn]; exact hZb j hj n hn) as ⟨Zn, hZn⟩
        -- `w'_approx`.
        set MA := (Std.Array.repeat 56#usize pre).from_slice mat with hMA
        have hMAv : MA.val = mat.val := Std.Array.from_slice_val _ _ (by rw [hmatvl]; rfl)
        have ht1vl : t1v.val.length = 8 := by simpa using ht1l
        set T1A := (Std.Array.repeat 8#usize pre).from_slice t1v with hT1A
        have hT1Av : T1A.val = t1v.val := Std.Array.from_slice_val _ _ (by rw [ht1vl]; rfl)
        have hAb : ∀ idx < 56, ∀ n < 256, 0 ≤ coeffZ (MA.to_slice[idx]!).simd_units n ∧
            coeffZ (MA.to_slice[idx]!).simd_units n < 8380417 := by
          intro idx hidx n hn
          rw [Slice.getElem!_Nat_eq, Std.Array.val_to_slice, hMAv, hmat _ (by simp; omega) _ hn]
          have := accD_getElem!_lt (dsaStream sA.val 7 L idx) L n (by have := h256 idx hidx; omega)
          constructor <;> omega
        have hT1b : ∀ r < 8, ∀ n < 256, 0 ≤ coeffZ (T1A.to_slice[r]!).simd_units n ∧
            coeffZ (T1A.to_slice[r]!).simd_units n < 2 ^ 10 := by
          intro r hr n hn
          rw [Slice.getElem!_Nat_eq, Std.Array.val_to_slice, hT1Av, ht1 r hr n hn]
          have := bitsNat_lt 10 fun t => byteBit (window sT.val (320 * r) 320) (10 * n + t)
          constructor <;> omega
        step with compute_w_approx_spec 8#usize 7#usize (by decide) MA.to_slice Zn.to_slice Cn T1A.to_slice
          (by simp) (by simp) (by simp) (fun r hr j hj n hn => hAb _ (by simp only [show (8#usize).val = 8 from rfl, show (7#usize).val = 7 from rfl] at hr hj ⊢; omega) n hn)
          (fun j hj n hn => by
            rw [Slice.getElem!_Nat_eq, Std.Array.val_to_slice, ← Std.Array.getElem!_Nat_eq]
            have := (hZn j (by simpa using hj)).2 n hn; constructor <;> omega)
          (fun n hn => by have := hCnb n hn; constructor <;> omega)
          (fun r hr n hn => hT1b r (by simpa using hr) n hn) as ⟨res, hresl, hres⟩
        have hresvl : res.val.length = 8 := by simpa using hresl
        rw [from_slice_to_slice _ res (by rw [hresvl]; rfl)]
        -- `UseHint`.
        step as ⟨g2, hg2⟩
        have hs9l : s9.val.length = 8 := by simpa using hhl
        set DH := (Std.Array.repeat 8#usize (Std.Array.repeat 256#usize 0#i32)).from_slice s9 with hDH
        have hDHv : DH.val = s9.val := Std.Array.from_slice_val _ _ (by rw [hs9l]; rfl)
        set b := lbyte (sig.val.drop (64 + 640 * 7)) with hbdef
        have hhint : ∀ r < 8, ∀ n < 256, hintAt DH.to_slice r n = if hintBit b 75 r n then 1 else 0 := by
          intro r hr n hn
          have := hhv r (by simpa using hr) n hn
          simp only [hval] at this
          rw [hintAt, Std.Array.val_to_slice, hDHv, Std.Array.getElem!_Nat_eq, this]
          by_cases hb : hintBit b 75 r n
          · simp [hr, hb]
          · simp [hb]
        step with use_hint_vector_spec g2 DH.to_slice res (Or.inr hg2) (by simp at *; omega) (by simp at *; omega)
          (fun r hr n hn => by have := (hres r (by simpa [hresvl] using hr)).2 n hn; constructor <;> omega)
          (fun r hr n hn => by rw [hhint r (by simpa [hresvl] using hr) n hn]; split_ifs <;> simp)
          as ⟨uh, huhl, huh⟩
        have huhvl : uh.val.length = 8 := by simpa [hresvl] using huhl
        rw [from_slice_to_slice _ uh (by rw [huhvl]; rfl)]
        -- The packed `w'₁` and its hash.
        step as ⟨i8, hi8⟩
        have hUb : ∀ i < uh.length, ∀ n < 256, 0 ≤ coeffZ (uh.val[i]!).simd_units n ∧
            coeffZ (uh.val[i]!).simd_units n < 2 ^ 4 := by
          intro i hi n hn
          have hi4 : i < 8 := by simpa [huhvl] using hi
          rw [← Slice.getElem!_Nat_eq, huh i (by simpa [hresvl] using hi4) n hn, hg2]
          have H := fun h => useOneHint_lt_width 261888 (coeffZ (res[i]!).simd_units n % 8380417) h
            (Or.inr rfl) (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))
          exact ⟨(H _).1, lt_of_lt_of_le (H _).2 (by norm_num)⟩
        step with commitment_serialize_vector_spec 4 (Or.inl rfl) i8 (by rw [hi8]) uh hUb
          (Std.Array.repeat 1024#usize 0#u8).to_slice (by simp [hi8, huhvl]) as ⟨ser, hserl, hser⟩
        have hserl' : ser.val.length = 1024 := by simpa using hserl
        rw [from_slice_to_slice _ ser (by rw [hserl']; rfl)]
        step with xof_init_spec as ⟨x0, hx0⟩
        step with xof_absorb_spec x0 [] hx0 mrv.to_slice as ⟨x1, hx1⟩
        step with xof_absorb_final_spec x1 _ hx1 ser as ⟨x2, hx2⟩
        step with xof_squeeze_spec x2 _ hx2 (Std.Array.repeat 64#usize 0#u8).to_slice as ⟨junk, s29, hs29⟩
        simp only [eq_bytes, bind_ok]
        -- The model's verdict.
        have hs29l : s29.val.length = 64 := by
          have := congrArg ByteArray.size hs29
          rw [VCVio.Algorithms.Keccak.shake256_size, size_toByteArray] at this
          rw [this]; rfl
        have hOUTv : ((Std.Array.repeat 64#usize 0#u8).from_slice s29).val = s29.val :=
          Std.Array.from_slice_val _ _ (by rw [hs29l]; rfl)
        have hA : ∀ (r : Fin mldsa87.k) (j : Fin mldsa87.l) (m : Fin polyBackend.degree),
            polyBackend.coeff (((P.expandA pkM.1).get r).get j).coeffs m =
              coeffQ (MA.to_slice[r.val * mldsa87.l + j.val]!).simd_units m.val := by
          intro r j m
          have hr : r.val < 8 := r.isLt
          have hj : j.val < 7 := j.isLt
          have hm : m.val < 256 := m.isLt
          show polyBackend.coeff (((((within (3 * L)).prims mldsa87).expandA pkM.1).get r).get j).coeffs m = _
          rw [expandA_within_coeff mldsa87 L pkM.1 sA.val hrho r j
            (h256 _ (by change r.val * 7 + j.val < 56; omega)) m,
            Slice.getElem!_Nat_eq, Std.Array.val_to_slice, hMAv, coeffQ, hmat _ (by simp; change r.val * 7 + j.val < 56; omega) _ hm]
          push_cast; rfl
        have hCn' : ∀ m < 256, coeffQ Cn.simd_units m = nttZ (coeffAt (polyBackend.coeff
            ((sampleInBallWithin 60 (3 * L) (toByteArray CH.to_slice.val)).getD 0))) m := by
          intro m hm
          rw [hCn m hm]
          refine nttZ_congr (fun m' hm' => ?_) m hm
          rw [coeffAt_of_lt _ (show m' < polyBackend.degree from hm'), coeffQ, hC m' hm']
          exact ((hcl m' hm').1).symm
        rw [Std.Array.val_to_slice, hCHv] at hCn'
        have hZn' : ∀ j < mldsa87.l, ∀ m < 256, coeffQ (Zn.to_slice[j]!).simd_units m =
            nttZ (fun m' => (Z j m' : Coeff)) m := by
          intro j hj m hm
          rw [Slice.getElem!_Nat_eq, Std.Array.val_to_slice, ← Std.Array.getElem!_Nat_eq, (hZn j hj).1 m hm]
          refine nttZ_congr (fun m' hm' => ?_) m hm
          rw [coeffQ, Std.Array.getElem!_Nat_eq, hZ j hj m' hm']
        have hT1' : ∀ r < mldsa87.k, ∀ m < 256, coeffZ (T1A.to_slice[r]!).simd_units m =
            bitsNat 10 (fun t => byteBit (window vk.val (32 + 320 * r) 320) (10 * m + t)) := by
          intro r hr m hm
          rw [Slice.getElem!_Nat_eq, Std.Array.val_to_slice, hT1Av, ht1 r hr m hm, hsT2, Std.Array.val_to_slice]
          simp only [window, List.drop_drop]
        have hser' : ∀ i < mldsa87.k, PackedBits 4 (fun n => (useOneHint mldsa87.gamma2
            (coeffZ (res[i]!).simd_units n % 8380417) (if hintBit b mldsa87.omega i n then 1 else 0)).toNat)
            ((window ser.val (32 * 4 * i) (32 * 4)).map toUInt8) := by
          intro i hi
          have hi4 : i < 8 := hi
          have h := hser i (by simpa [huhvl] using hi4)
          rw [hi8] at h
          rw [show 32 * 4 * i = 128 * i by ring, show 32 * 4 = 128 from rfl]
          refine PackedBits.congr (by norm_num) (N := 256) ?_ (fun n hn => ?_) h
          · simp only [List.length_map, window, List.length_take]; omega
          · rw [← Slice.getElem!_Nat_eq, huh i (by simpa [hresvl] using hi4) n hn, hg2, hhint i hi4 n hn]; rfl
        have hout : toByteArray s29.val = Keccak.shake256
            ⟨(mrv.val.map toUInt8 ++ ser.val.map toUInt8).toArray⟩ (mldsa87.lambda / 4) := by
          rw [hs29]; simp only [List.nil_append, Std.Array.val_to_slice, Std.Array.length_eq]; rfl
        have hacc := verify_accept mldsa87 (3 * L) (Or.inr rfl) 19 (Or.inr rfl) rfl (by decide) 640 rfl rfl 4
          (by unfold simpleWidth; rfl) vk.val sig.val (by simp; rfl) hsigv M hH Z (fun j hj n hn => rfl) hnorm
          MA.to_slice hA mrv.val hmr Cn hCn' Zn.to_slice hZn' T1A.to_slice hT1' res (fun r hr n hn => (hres r hr).1 n hn)
          ser.val s29.val (by rw [hserl']; rfl) hser' hout
        rw [hacc]
        have hiff : CH = (Std.Array.repeat 64#usize 0#u8).from_slice s29 ↔
            toByteArray s29.val = toByteArray (window sig.val 0 (mldsa87.lambda / 4)) := by
          constructor
          · intro h
            have hv := congrArg (fun a : Std.Array Std.U8 64#usize => a.val) h
            simp only [hCHv, hOUTv] at hv
            rw [← hv]; rfl
          · intro h
            have := congrArg (fun x : ByteArray => x.data.toList.map ofUInt8) h
            simp only [toByteArray, List.map_map, Function.comp_def, ofUInt8_toUInt8, List.map_id'] at this
            apply Aeneas.Std.Array.ext
            rw [hCHv, hOUTv]
            exact this.symm
        by_cases heq : CH = (Std.Array.repeat 64#usize 0#u8).from_slice s29
        · simp only [heq, decide_true, ↓reduceIte, WP.spec_ok, true_iff]
          exact decide_eq_true (hiff.1 heq)
        · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, reduceCtorEq, false_iff]
          simpa using mt hiff.2 heq
  · have hno : ¬ HintsOk (lbyte (sig.val.drop (64 + 640 * 7))) 75 8 := fun h => by
      have := hok.2 h; cases this
    simp only [WP.spec_ok]
    rw [verify_reject_hints mldsa87 (within (3 * L)) 19 (Or.inr rfl) rfl 640 rfl rfl _ _ sig.val hsigv hno]
    simp

/-- **Verification of ML-DSA-87** (FIPS 204, Algorithm 3): the crate's `verify` accepts exactly
when FIPS 204's `ML-DSA.Verify` does, and rejects a context longer than 255 bytes. The matrix and
the signature's challenge are sampled within the bound `L`. -/
theorem verify87_eq (vk : types.MLDSAVerificationKey 2592#usize) (msg ctx : Slice Std.U8)
    (sig : types.MLDSASignature 4627#usize) (L : ℕ)
    (hlanes : ∀ idx < 56, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa87 (toByteArray vk.value.val)).1 (idx / 7) (idx % 7))).isSome)
    (hball : (sampleInBallWithin mldsa87.tau (3 * L) (toByteArray (window sig.value.val 0 64))).isSome) :
    ml_dsa_87.portable.verify vk msg ctx sig ⦃ r =>
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .VerificationContextTooLongError
      | some M => (r = .Ok () ↔
          verifyInternal exact mldsa87 (toByteArray vk.value.val) M (toByteArray sig.value.val) = true) ⦄ := by
  unfold ml_dsa_87.portable.verify ml_dsa_generic.instantiations.portable.ml_dsa_87.verify
    ml_dsa_generic.ml_dsa_87.verify pre_hash.DomainSeparationContext.new
  simp only [types.MLDSAVerificationKey.as_ref, types.MLDSASignature.as_ref, bind_ok, constants.CONTEXT_MAX_LEN]
  by_cases hc : ctx.length ≤ 255
  · have hc' : ¬ (Slice.len ctx > 255#usize) := by
      simp only [Slice.len, gt_iff_lt, UScalar.lt_equiv, not_lt]; simpa using hc
    simp only [hc', ↓reduceIte, bind_ok]
    rw [formatPure_eq ctx msg.val hc]; dsimp only
    rw [verify_within _ (verifyWithin_of mldsa87 19 (Or.inr rfl) rfl 640 rfl rfl (by decide) L 56 (by decide)
      vk.value.val sig.value.val (by simp; rfl) hlanes hball)]
    exact verify87_internal_spec vk.value msg _ sig.value L hlanes hball
  · have hc' : Slice.len ctx > 255#usize := by
      simp only [Slice.len, gt_iff_lt, UScalar.lt_equiv]; simp at hc ⊢; omega
    have hf : formatPure (toByteArray ctx.val) (toByteArray msg.val) = none := by
      unfold formatPure; rw [size_toByteArray, ite_eq_right_iff.mpr]; intro h; exact absurd h hc
    simp only [hc', ↓reduceIte, hf, bind_ok]
    show WP.spec (ok (core.result.Result.Err types.VerificationError.VerificationContextTooLongError)) _
    rw [WP.spec_ok]

end Bridge.MlDsa
