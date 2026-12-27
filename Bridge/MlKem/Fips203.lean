module

public import Bridge.MlKem.Kem

/-!
# `libcrux-ml-kem` computes like FIPS 203

The end of the ML-KEM proof: for ML-KEM-512, ML-KEM-768 and ML-KEM-1024, the crate's portable
`generate_key_pair`, `encapsulate`, `decapsulate`, `validate_public_key` and `validate_private_key`
return on every input, and their bytes are those of the model of `Bridge.MlKem.Model`, which is
VCVio's ML-KEM with FIPS 203's hash functions and samplers: `keygen`, `encaps`, `decaps`, `checkEk`
and `checkDk` with `primitives`, the samplers that FIPS 203 means.

The one hypothesis is `matrixWithin params limit ρ`: rejection sampling for the matrix `Â` of the
seed `ρ` ends within `limit` rounds. Without it the crate's loop never ends, while the model reads
FIPS 203's unbounded loop as zero; with it the two agree. The probability that a SHAKE128 stream
needs more than a few rounds is negligible, and `decide` checks the hypothesis for a given seed.

The generic theorems take the const generic parameters of the crate's instantiations; the
per-set theorems apply them to the values that `mlkem512`, `mlkem768` and `mlkem1024` pass.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Bridge.Refine MLKEM MLKEM.Concrete
namespace Bridge.MlKem
open libcrux_ml_kem

/-- `matrixWithin` as a statement on every entry of the matrix. -/
theorem matrixWithin_forall {params : Params} {limit : ℕ} {rho : Seed32} (h : matrixWithin params limit rho) :
    ∀ a < params.k, ∀ b < params.k, (sampleNTTWithin limit (entrySeed rho a b)).isSome := by
  simp only [matrixWithin, List.all_eq_true, List.mem_finRange, true_implies] at h
  exact fun a ha b hb => h ⟨b, hb⟩ ⟨a, ha⟩

/-! ## The generic instantiations -/

/-- **Key generation** of the portable instantiation is `keygen` on `d = randomness[0..32]` and
`z = randomness[32..64]`. -/
theorem portable_generate_keypair_eq (params : Params) (hk : params.k = 2 ∨ params.k = 3 ∨ params.k = 4)
    (heta : params.eta1 = 2 ∨ params.eta1 = 3)
    (K CPA_PRIVATE_KEY_SIZE PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE ETA1 ETA1_RANDOMNESS_SIZE : Usize)
    (hK : K.val = params.k) (hS : CPA_PRIVATE_KEY_SIZE.val = 384 * K.val)
    (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32) (hSK : PRIVATE_KEY_SIZE.val = 768 * K.val + 96)
    (hE : ETA1.val = params.eta1) (hR : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val)
    (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin params limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push params.k.toUInt8)).1) :
    ind_cca.instantiations.portable.generate_keypair K CPA_PRIVATE_KEY_SIZE PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE ETA1
      ETA1_RANDOMNESS_SIZE randomness ⦃ kp =>
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives params) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) ⦄ := by
  have hd : ofVector (toVector (toByteArray randomness.val) 0 32) = toByteArray (randomness.val.take 32) := by
    rw [ofVector_toVector _ _ _ (by simp), toByteArray_take]
  have hz : ofVector (toVector (toByteArray randomness.val) 32 32) = toByteArray (randomness.val.drop 32) := by
    rw [ofVector_toVector _ _ _ (by simp), toByteArray_drop]
    simp
  rw [keygen_within h, keygen_eq, hd, hz]
  unfold ind_cca.instantiations.portable.generate_keypair
  refine WP.spec_mono (generate_keypair_cca_spec (by omega) CPA_PRIVATE_KEY_SIZE PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE
    ETA1 ETA1_RANDOMNESS_SIZE hS hP hSK (by omega) hR randomness limit ?_) ?_
  · rw [hK, ← hd]
    exact matrixWithin_forall h
  · rintro kp ⟨h1, h2⟩
    rw [h1, h2, hK, hE]

/-- The bytes of `toVector` of a 32-byte array are the array's. -/
theorem ofVector_toVector_32 (a : Std.Array Std.U8 32#usize) :
    ofVector (toVector (toByteArray a.val) 0 32) = toByteArray a.val := by
  rw [ofVector_toVector _ _ _ (by simp)]
  have := ByteArray.extract_zero_size (b := toByteArray a.val)
  rwa [size_toByteArray, show a.val.length = 32 by simp] at this

/-- **Encapsulation** of the portable instantiation is `encaps` on the message `randomness`. -/
theorem portable_encapsulate_eq (params : Params) (hk : params.k = 2 ∨ params.k = 3 ∨ params.k = 4)
    (heta1 : params.eta1 = 2 ∨ params.eta1 = 3) (heta2 : params.eta2 = 2 ∨ params.eta2 = 3)
    (hdu' : params.du = 10 ∨ params.du = 11) (hdv' : params.dv = 4 ∨ params.dv = 5)
    (K CIPHERTEXT_SIZE PUBLIC_KEY_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1
      ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE : Usize)
    (hK : K.val = params.k) (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32)
    (hT : T_AS_NTT_ENCODED_SIZE.val = 384 * K.val) (hdu : du.val = params.du) (hdv : dv.val = params.dv)
    (hB : BLOCK_LEN.val = 32 * du.val) (hC1 : C1_LEN.val = K.val * (32 * du.val)) (hC2 : C2_LEN.val = 32 * dv.val)
    (hCT : CIPHERTEXT_SIZE.val = C1_LEN.val + C2_LEN.val)
    (hE1 : ETA1.val = params.eta1) (hR1 : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val)
    (hE2 : ETA2.val = params.eta2) (hR2 : ETA2_RANDOMNESS_SIZE.val = 64 * ETA2.val)
    (pk : types.MlKemPublicKey PUBLIC_KEY_SIZE) (randomness : Std.Array Std.U8 32#usize) (limit : ℕ)
    (h : matrixWithin params limit (decodeEk params (toByteArray pk.value.val)).rho) :
    ind_cca.instantiations.portable.encapsulate K CIPHERTEXT_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv
      BLOCK_LEN ETA1 ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE pk randomness ⦃ r =>
      toByteArray r.1.value.val =
          (encaps (primitives params) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector
          (encaps (primitives params) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).1 ⦄ := by
  have hek : (toByteArray pk.value.val).size = 384 * params.k + 32 := by simp [hP, hK]
  obtain ⟨e1, e2⟩ := encaps_eq params limit _ hek (toVector (toByteArray randomness.val) 0 32)
  rw [encaps_within h, e1, e2, ofVector_toVector_32]
  unfold ind_cca.instantiations.portable.encapsulate
  refine WP.spec_mono (encapsulate_cca_spec (K := K) (by omega) CIPHERTEXT_SIZE PUBLIC_KEY_SIZE T_AS_NTT_ENCODED_SIZE
    C1_LEN C2_LEN du dv BLOCK_LEN ETA1 ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE hP hT (by omega) (by omega)
    hB hC1 hC2 hCT (by omega) hR1 (by omega) hR2 pk randomness limit ?_) ?_
  · rw [hK]
    exact matrixWithin_forall h
  · rintro r ⟨h1, h2⟩
    rw [hK, hdu, hdv, hE1, hE2] at h1 h2
    exact ⟨h1, h2⟩

/-- **Decapsulation** of the portable instantiation is `decaps`. -/
theorem portable_decapsulate_eq (params : Params) (hk : params.k = 2 ∨ params.k = 3 ∨ params.k = 4)
    (heta1 : params.eta1 = 2 ∨ params.eta1 = 3) (heta2 : params.eta2 = 2 ∨ params.eta2 = 3)
    (hdu' : params.du = 10 ∨ params.du = 11) (hdv' : params.dv = 4 ∨ params.dv = 5)
    {SECRET_KEY_SIZE CIPHERTEXT_SIZE : Usize}
    (K CPA_SECRET_KEY_SIZE PUBLIC_KEY_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1
      ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE IMPLICIT_REJECTION_HASH_INPUT_SIZE : Usize)
    (hK : K.val = params.k) (hSK : SECRET_KEY_SIZE.val = 768 * K.val + 96)
    (hS : CPA_SECRET_KEY_SIZE.val = 384 * K.val) (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32)
    (hT : T_AS_NTT_ENCODED_SIZE.val = 384 * K.val) (hdu : du.val = params.du) (hdv : dv.val = params.dv)
    (hB : BLOCK_LEN.val = 32 * du.val) (hC1 : C1_LEN.val = K.val * (32 * du.val)) (hC2 : C2_LEN.val = 32 * dv.val)
    (hCT : CIPHERTEXT_SIZE.val = C1_LEN.val + C2_LEN.val)
    (hE1 : ETA1.val = params.eta1) (hR1 : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val)
    (hE2 : ETA2.val = params.eta2) (hR2 : ETA2_RANDOMNESS_SIZE.val = 64 * ETA2.val)
    (hI : IMPLICIT_REJECTION_HASH_INPUT_SIZE.val = 32 + CIPHERTEXT_SIZE.val)
    (sk : types.MlKemPrivateKey SECRET_KEY_SIZE) (ct : types.MlKemCiphertext CIPHERTEXT_SIZE) (limit : ℕ)
    (h : matrixWithin params limit (decodeDk params (toByteArray sk.value.val)).ekPKE.rho) :
    ind_cca.instantiations.portable.decapsulate K CPA_SECRET_KEY_SIZE PUBLIC_KEY_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN
      C2_LEN du dv BLOCK_LEN ETA1 ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE IMPLICIT_REJECTION_HASH_INPUT_SIZE
      sk ct ⦃ r => toByteArray r.val =
        ofVector (decaps (primitives params) (toByteArray sk.value.val) (toByteArray ct.value.val)) ⦄ := by
  rw [decaps_within h, decaps_eq params limit _ _ (by simp [hSK, hK]) (by
    simp [hCT, hC1, hC2, hK, hdu, hdv, Params.ciphertextBytes]
    ring)]
  unfold ind_cca.instantiations.portable.decapsulate
  refine WP.spec_mono (decapsulate_cca_spec (K := K) (by omega) CPA_SECRET_KEY_SIZE PUBLIC_KEY_SIZE
    T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1 ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE
    IMPLICIT_REJECTION_HASH_INPUT_SIZE hSK hS hP hT (by omega) (by omega) hB hC1 hC2 hCT (by omega) hR1 (by omega)
    hR2 hI sk ct limit ?_) ?_
  · rw [hK]
    exact matrixWithin_forall h
  · intro r h1
    rw [h1, hK, hdu, hdv, hE1, hE2]

/-- **The public-key check** of the portable instantiation is `checkEk`. -/
theorem portable_validate_public_key_eq (params : Params) (hk : params.k ≤ 4) (K : Usize) (hK : K.val = params.k)
    {PUBLIC_KEY_SIZE : Usize} (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32)
    (pk : Std.Array Std.U8 PUBLIC_KEY_SIZE) :
    ind_cca.instantiations.portable.validate_public_key K pk ⦃ b => b = checkEk params (toByteArray pk.val) ⦄ := by
  unfold ind_cca.instantiations.portable.validate_public_key
  refine WP.spec_mono (validate_public_key_spec (by omega) hP pk) ?_
  intro b hb
  rw [hb, checkEk_eq params _ (by simp [hP, hK]), ← toByteArray_take, hK]
  by_cases e : byteEncode12Vec (byteDecode12Vec params.k (toByteArray (pk.val.take (384 * params.k)))) =
      toByteArray (pk.val.take (384 * params.k))
  · simp [e]
  · simp [e]

/-- **The private-key check** of the portable instantiation is `checkDk`. -/
theorem portable_validate_private_key_eq (params : Params) (hk : params.k ≤ 4) (K : Usize) (hK : K.val = params.k)
    {SECRET_KEY_SIZE CIPHERTEXT_SIZE : Usize} (hSK : SECRET_KEY_SIZE.val = 768 * K.val + 96)
    (sk : types.MlKemPrivateKey SECRET_KEY_SIZE) (ct : types.MlKemCiphertext CIPHERTEXT_SIZE) :
    ind_cca.instantiations.portable.validate_private_key K sk ct ⦃ b =>
      b = checkDk (primitives params) (toByteArray sk.value.val) ⦄ := by
  unfold ind_cca.instantiations.portable.validate_private_key
  refine WP.spec_mono (validate_private_key_spec (by omega) hSK sk ct) ?_
  intro b hb
  rw [show checkDk (primitives params) (toByteArray sk.value.val) =
    checkDk (primitivesWithin 0 params) (toByteArray sk.value.val) from rfl,
    checkDk_eq params 0 _ (by simp [hSK, hK]), hb, hK]
  by_cases e : VCVio.Algorithms.Keccak.sha3Digest256 ((toByteArray sk.value.val).extract (384 * params.k) (768 * params.k + 32)) =
      (toByteArray sk.value.val).extract (768 * params.k + 32) (768 * params.k + 64)
  · simp [e]
  · simp [e]

/-! ## ML-KEM-512 -/

/-- **ML-KEM-512 key generation is the model's**: on every 64 bytes `d ‖ z` whose matrix seed needs
at most `limit` rounds of rejection sampling, the crate returns the keys of FIPS 203's
`ML-KEM.KeyGen_internal(d, z)`. -/
theorem generate_key_pair_512 (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem512 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem512.k.toUInt8)).1) :
    ∃ kp, mlkem512.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem512) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) := by
  apply exists_ok_of_spec
  unfold mlkem512.portable.generate_key_pair
  step with portable_generate_keypair_eq mlkem512 (by decide) (by decide) 2#usize 768#usize 1632#usize
    800#usize 3#usize 192#usize
    (by simp [mlkem512, ParameterSet.params]) (by simp) (by simp) (by simp)
    (by simp [mlkem512, ParameterSet.params]) (by simp) randomness limit h as ⟨kp, hkp⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), WP.spec_ok]
  exact hkp

/-- **ML-KEM-512 encapsulation is the model's**: on every encapsulation key whose matrix seed needs
at most `limit` rounds of rejection sampling and every message, the crate returns the ciphertext
and shared key of FIPS 203's `ML-KEM.Encaps_internal(ek, m)`. -/
theorem encapsulate_512 (pk : types.MlKemPublicKey 800#usize) (randomness : Std.Array Std.U8 32#usize)
    (limit : ℕ) (h : matrixWithin mlkem512 limit (decodeEk mlkem512 (toByteArray pk.value.val)).rho) :
    ∃ r, mlkem512.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val =
          (encaps (primitives mlkem512) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector
          (encaps (primitives mlkem512) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).1 := by
  apply exists_ok_of_spec
  unfold mlkem512.portable.encapsulate
  step with portable_encapsulate_eq mlkem512 (by decide) (by decide) (by decide) (by decide) (by decide) 2#usize
    768#usize 800#usize 768#usize 640#usize 128#usize 10#usize 4#usize 320#usize 3#usize 192#usize 2#usize 128#usize
    (by simp [mlkem512, ParameterSet.params]) (by simp) (by simp)
    (by simp [mlkem512, ParameterSet.params]) (by simp [mlkem512, ParameterSet.params]) (by simp) (by simp) (by simp)
    (by simp) (by simp [mlkem512, ParameterSet.params]) (by simp) (by simp [mlkem512, ParameterSet.params]) (by simp)
    pk randomness limit h as ⟨r, h1, h2⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), WP.spec_ok]
  exact ⟨h1, h2⟩

/-- **ML-KEM-512 decapsulation is the model's**: on every decapsulation key whose matrix seed needs
at most `limit` rounds of rejection sampling and every ciphertext, the crate returns the shared key
of FIPS 203's `ML-KEM.Decaps_internal(dk, c)`. -/
theorem decapsulate_512 (sk : types.MlKemPrivateKey 1632#usize) (ct : types.MlKemCiphertext 768#usize)
    (limit : ℕ) (h : matrixWithin mlkem512 limit (decodeDk mlkem512 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, mlkem512.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val = ofVector (decaps (primitives mlkem512) (toByteArray sk.value.val) (toByteArray ct.value.val)) := by
  apply exists_ok_of_spec
  unfold mlkem512.portable.decapsulate
  exact portable_decapsulate_eq mlkem512 (by decide) (by decide) (by decide) (by decide) (by decide) 2#usize
    768#usize 800#usize 768#usize 640#usize 128#usize 10#usize 4#usize 320#usize 3#usize 192#usize 2#usize 128#usize 800#usize
    (by simp [mlkem512, ParameterSet.params]) (by simp) (by simp) (by simp) (by simp)
    (by simp [mlkem512, ParameterSet.params]) (by simp [mlkem512, ParameterSet.params]) (by simp) (by simp) (by simp)
    (by simp) (by simp [mlkem512, ParameterSet.params]) (by simp) (by simp [mlkem512, ParameterSet.params]) (by simp)
    (by simp) sk ct limit h

/-- **ML-KEM-512's public-key check is the model's** `checkEk`, on every key. -/
theorem validate_public_key_512 (pk : types.MlKemPublicKey 800#usize) :
    mlkem512.portable.validate_public_key pk = ok (checkEk mlkem512 (toByteArray pk.value.val)) := by
  obtain ⟨b, hb, hbv⟩ := exists_ok_of_spec (portable_validate_public_key_eq mlkem512 (by decide) 2#usize
    (by simp [mlkem512, ParameterSet.params]) (by simp) pk.value)
  rw [mlkem512.portable.validate_public_key, hb, hbv]

/-- **ML-KEM-512's private-key check is the model's** `checkDk`, on every key and ciphertext. -/
theorem validate_private_key_512 (sk : types.MlKemPrivateKey 1632#usize)
    (ct : types.MlKemCiphertext 768#usize) :
    mlkem512.portable.validate_private_key sk ct = ok (checkDk (primitives mlkem512) (toByteArray sk.value.val)) := by
  obtain ⟨b, hb, hbv⟩ := exists_ok_of_spec (portable_validate_private_key_eq mlkem512 (by decide) 2#usize
    (by simp [mlkem512, ParameterSet.params]) (by simp) sk ct)
  rw [mlkem512.portable.validate_private_key, hb, hbv]

/-! ## ML-KEM-768 -/

/-- **ML-KEM-768 key generation is the model's**: on every 64 bytes `d ‖ z` whose matrix seed needs
at most `limit` rounds of rejection sampling, the crate returns the keys of FIPS 203's
`ML-KEM.KeyGen_internal(d, z)`. -/
theorem generate_key_pair_768 (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem768 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem768.k.toUInt8)).1) :
    ∃ kp, mlkem768.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem768) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) := by
  apply exists_ok_of_spec
  unfold mlkem768.portable.generate_key_pair
  step with portable_generate_keypair_eq mlkem768 (by decide) (by decide) 3#usize 1152#usize 2400#usize
    1184#usize 2#usize 128#usize
    (by simp [mlkem768, ParameterSet.params]) (by simp) (by simp) (by simp)
    (by simp [mlkem768, ParameterSet.params]) (by simp) randomness limit h as ⟨kp, hkp⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), WP.spec_ok]
  exact hkp

/-- **ML-KEM-768 encapsulation is the model's**: on every encapsulation key whose matrix seed needs
at most `limit` rounds of rejection sampling and every message, the crate returns the ciphertext
and shared key of FIPS 203's `ML-KEM.Encaps_internal(ek, m)`. -/
theorem encapsulate_768 (pk : types.MlKemPublicKey 1184#usize) (randomness : Std.Array Std.U8 32#usize)
    (limit : ℕ) (h : matrixWithin mlkem768 limit (decodeEk mlkem768 (toByteArray pk.value.val)).rho) :
    ∃ r, mlkem768.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val =
          (encaps (primitives mlkem768) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector
          (encaps (primitives mlkem768) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).1 := by
  apply exists_ok_of_spec
  unfold mlkem768.portable.encapsulate
  step with portable_encapsulate_eq mlkem768 (by decide) (by decide) (by decide) (by decide) (by decide) 3#usize
    1088#usize 1184#usize 1152#usize 960#usize 128#usize 10#usize 4#usize 320#usize 2#usize 128#usize 2#usize 128#usize
    (by simp [mlkem768, ParameterSet.params]) (by simp) (by simp)
    (by simp [mlkem768, ParameterSet.params]) (by simp [mlkem768, ParameterSet.params]) (by simp) (by simp) (by simp)
    (by simp) (by simp [mlkem768, ParameterSet.params]) (by simp) (by simp [mlkem768, ParameterSet.params]) (by simp)
    pk randomness limit h as ⟨r, h1, h2⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), WP.spec_ok]
  exact ⟨h1, h2⟩

/-- **ML-KEM-768 decapsulation is the model's**: on every decapsulation key whose matrix seed needs
at most `limit` rounds of rejection sampling and every ciphertext, the crate returns the shared key
of FIPS 203's `ML-KEM.Decaps_internal(dk, c)`. -/
theorem decapsulate_768 (sk : types.MlKemPrivateKey 2400#usize) (ct : types.MlKemCiphertext 1088#usize)
    (limit : ℕ) (h : matrixWithin mlkem768 limit (decodeDk mlkem768 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, mlkem768.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val = ofVector (decaps (primitives mlkem768) (toByteArray sk.value.val) (toByteArray ct.value.val)) := by
  apply exists_ok_of_spec
  unfold mlkem768.portable.decapsulate
  exact portable_decapsulate_eq mlkem768 (by decide) (by decide) (by decide) (by decide) (by decide) 3#usize
    1152#usize 1184#usize 1152#usize 960#usize 128#usize 10#usize 4#usize 320#usize 2#usize 128#usize 2#usize 128#usize 1120#usize
    (by simp [mlkem768, ParameterSet.params]) (by simp) (by simp) (by simp) (by simp)
    (by simp [mlkem768, ParameterSet.params]) (by simp [mlkem768, ParameterSet.params]) (by simp) (by simp) (by simp)
    (by simp) (by simp [mlkem768, ParameterSet.params]) (by simp) (by simp [mlkem768, ParameterSet.params]) (by simp)
    (by simp) sk ct limit h

/-- **ML-KEM-768's public-key check is the model's** `checkEk`, on every key. -/
theorem validate_public_key_768 (pk : types.MlKemPublicKey 1184#usize) :
    mlkem768.portable.validate_public_key pk = ok (checkEk mlkem768 (toByteArray pk.value.val)) := by
  obtain ⟨b, hb, hbv⟩ := exists_ok_of_spec (portable_validate_public_key_eq mlkem768 (by decide) 3#usize
    (by simp [mlkem768, ParameterSet.params]) (by simp) pk.value)
  rw [mlkem768.portable.validate_public_key, hb, hbv]

/-- **ML-KEM-768's private-key check is the model's** `checkDk`, on every key and ciphertext. -/
theorem validate_private_key_768 (sk : types.MlKemPrivateKey 2400#usize)
    (ct : types.MlKemCiphertext 1088#usize) :
    mlkem768.portable.validate_private_key sk ct = ok (checkDk (primitives mlkem768) (toByteArray sk.value.val)) := by
  obtain ⟨b, hb, hbv⟩ := exists_ok_of_spec (portable_validate_private_key_eq mlkem768 (by decide) 3#usize
    (by simp [mlkem768, ParameterSet.params]) (by simp) sk ct)
  rw [mlkem768.portable.validate_private_key, hb, hbv]

/-! ## ML-KEM-1024 -/

/-- **ML-KEM-1024 key generation is the model's**: on every 64 bytes `d ‖ z` whose matrix seed needs
at most `limit` rounds of rejection sampling, the crate returns the keys of FIPS 203's
`ML-KEM.KeyGen_internal(d, z)`. -/
theorem generate_key_pair_1024 (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem1024 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem1024.k.toUInt8)).1) :
    ∃ kp, mlkem1024.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem1024) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) := by
  apply exists_ok_of_spec
  unfold mlkem1024.portable.generate_key_pair
  step with portable_generate_keypair_eq mlkem1024 (by decide) (by decide) 4#usize 1536#usize 3168#usize
    1568#usize 2#usize 128#usize
    (by simp [mlkem1024, ParameterSet.params]) (by simp) (by simp) (by simp)
    (by simp [mlkem1024, ParameterSet.params]) (by simp) randomness limit h as ⟨kp, hkp⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), WP.spec_ok]
  exact hkp

/-- **ML-KEM-1024 encapsulation is the model's**: on every encapsulation key whose matrix seed needs
at most `limit` rounds of rejection sampling and every message, the crate returns the ciphertext
and shared key of FIPS 203's `ML-KEM.Encaps_internal(ek, m)`. -/
theorem encapsulate_1024 (pk : types.MlKemPublicKey 1568#usize) (randomness : Std.Array Std.U8 32#usize)
    (limit : ℕ) (h : matrixWithin mlkem1024 limit (decodeEk mlkem1024 (toByteArray pk.value.val)).rho) :
    ∃ r, mlkem1024.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val =
          (encaps (primitives mlkem1024) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector
          (encaps (primitives mlkem1024) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).1 := by
  apply exists_ok_of_spec
  unfold mlkem1024.portable.encapsulate
  step with portable_encapsulate_eq mlkem1024 (by decide) (by decide) (by decide) (by decide) (by decide) 4#usize
    1568#usize 1568#usize 1536#usize 1408#usize 160#usize 11#usize 5#usize 352#usize 2#usize 128#usize 2#usize 128#usize
    (by simp [mlkem1024, ParameterSet.params]) (by simp) (by simp)
    (by simp [mlkem1024, ParameterSet.params]) (by simp [mlkem1024, ParameterSet.params]) (by simp) (by simp) (by simp)
    (by simp) (by simp [mlkem1024, ParameterSet.params]) (by simp) (by simp [mlkem1024, ParameterSet.params]) (by simp)
    pk randomness limit h as ⟨r, h1, h2⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), WP.spec_ok]
  exact ⟨h1, h2⟩

/-- **ML-KEM-1024 decapsulation is the model's**: on every decapsulation key whose matrix seed needs
at most `limit` rounds of rejection sampling and every ciphertext, the crate returns the shared key
of FIPS 203's `ML-KEM.Decaps_internal(dk, c)`. -/
theorem decapsulate_1024 (sk : types.MlKemPrivateKey 3168#usize) (ct : types.MlKemCiphertext 1568#usize)
    (limit : ℕ) (h : matrixWithin mlkem1024 limit (decodeDk mlkem1024 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, mlkem1024.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val = ofVector (decaps (primitives mlkem1024) (toByteArray sk.value.val) (toByteArray ct.value.val)) := by
  apply exists_ok_of_spec
  unfold mlkem1024.portable.decapsulate
  exact portable_decapsulate_eq mlkem1024 (by decide) (by decide) (by decide) (by decide) (by decide) 4#usize
    1536#usize 1568#usize 1536#usize 1408#usize 160#usize 11#usize 5#usize 352#usize 2#usize 128#usize 2#usize 128#usize 1600#usize
    (by simp [mlkem1024, ParameterSet.params]) (by simp) (by simp) (by simp) (by simp)
    (by simp [mlkem1024, ParameterSet.params]) (by simp [mlkem1024, ParameterSet.params]) (by simp) (by simp) (by simp)
    (by simp) (by simp [mlkem1024, ParameterSet.params]) (by simp) (by simp [mlkem1024, ParameterSet.params]) (by simp)
    (by simp) sk ct limit h

/-- **ML-KEM-1024's public-key check is the model's** `checkEk`, on every key. -/
theorem validate_public_key_1024 (pk : types.MlKemPublicKey 1568#usize) :
    mlkem1024.portable.validate_public_key pk = ok (checkEk mlkem1024 (toByteArray pk.value.val)) := by
  obtain ⟨b, hb, hbv⟩ := exists_ok_of_spec (portable_validate_public_key_eq mlkem1024 (by decide) 4#usize
    (by simp [mlkem1024, ParameterSet.params]) (by simp) pk.value)
  rw [mlkem1024.portable.validate_public_key, hb, hbv]

/-- **ML-KEM-1024's private-key check is the model's** `checkDk`, on every key and ciphertext. -/
theorem validate_private_key_1024 (sk : types.MlKemPrivateKey 3168#usize)
    (ct : types.MlKemCiphertext 1568#usize) :
    mlkem1024.portable.validate_private_key sk ct = ok (checkDk (primitives mlkem1024) (toByteArray sk.value.val)) := by
  obtain ⟨b, hb, hbv⟩ := exists_ok_of_spec (portable_validate_private_key_eq mlkem1024 (by decide) 4#usize
    (by simp [mlkem1024, ParameterSet.params]) (by simp) sk ct)
  rw [mlkem1024.portable.validate_private_key, hb, hbv]

end Bridge.MlKem
