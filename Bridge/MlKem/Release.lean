module

public import Bridge.MlKem.Fips203
public import Bridge.Unchecked.MlKem

/-!
# The release build of `libcrux-ml-kem` computes like FIPS 203

`Bridge.MlKem.Fips203` is about the build with overflow checks and debug assertions; here are the
same theorems for the release build, the namespace `libcrux_ml_kem.unchecked`. Each follows from the
checked theorem and `agrees` of `Bridge.Unchecked.MlKem`: whenever the checked build returns, the
release build returns the same.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Bridge.Refine MLKEM MLKEM.Concrete
namespace Bridge.MlKem
open libcrux_ml_kem

/-! ## ML-KEM-512 -/

/-- **ML-KEM-512 key generation in the release build is the model's**, under the hypothesis of
`generate_key_pair_512`. -/
theorem release_generate_key_pair_512 (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem512 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem512.k.toUInt8)).1) :
    ∃ kp, unchecked.mlkem512.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem512) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) := by
  obtain ⟨kp, hkp, heq⟩ := generate_key_pair_512 randomness limit h
  exact ⟨kp, mlkem512.portable.generate_key_pair.agrees randomness kp hkp, heq⟩

/-- **ML-KEM-512 encapsulation in the release build is the model's**, under the hypothesis of
`encapsulate_512`. -/
theorem release_encapsulate_512 (pk : types.MlKemPublicKey 800#usize)
    (randomness : Std.Array Std.U8 32#usize) (limit : ℕ)
    (h : matrixWithin mlkem512 limit (decodeEk mlkem512 (toByteArray pk.value.val)).rho) :
    ∃ r, unchecked.mlkem512.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val = (encaps (primitives mlkem512) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector (encaps (primitives mlkem512) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).1 := by
  obtain ⟨r, hr, heq⟩ := encapsulate_512 pk randomness limit h
  exact ⟨r, mlkem512.portable.encapsulate.agrees pk randomness r hr, heq⟩

/-- **ML-KEM-512 decapsulation in the release build is the model's**, under the hypothesis of
`decapsulate_512`. -/
theorem release_decapsulate_512 (sk : types.MlKemPrivateKey 1632#usize)
    (ct : types.MlKemCiphertext 768#usize) (limit : ℕ)
    (h : matrixWithin mlkem512 limit (decodeDk mlkem512 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, unchecked.mlkem512.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val =
        ofVector (decaps (primitives mlkem512) (toByteArray sk.value.val) (toByteArray ct.value.val)) := by
  obtain ⟨r, hr, heq⟩ := decapsulate_512 sk ct limit h
  exact ⟨r, mlkem512.portable.decapsulate.agrees sk ct r hr, heq⟩

/-- **ML-KEM-512's public-key check in the release build is the model's** `checkEk`. -/
theorem release_validate_public_key_512 (pk : types.MlKemPublicKey 800#usize) :
    unchecked.mlkem512.portable.validate_public_key pk =
      ok (checkEk mlkem512 (toByteArray pk.value.val)) :=
  mlkem512.portable.validate_public_key.agrees pk _ (validate_public_key_512 pk)

/-- **ML-KEM-512's private-key check in the release build is the model's** `checkDk`. -/
theorem release_validate_private_key_512 (sk : types.MlKemPrivateKey 1632#usize)
    (ct : types.MlKemCiphertext 768#usize) :
    unchecked.mlkem512.portable.validate_private_key sk ct =
      ok (checkDk (primitives mlkem512) (toByteArray sk.value.val)) :=
  mlkem512.portable.validate_private_key.agrees sk ct _ (validate_private_key_512 sk ct)

/-! ## ML-KEM-768 -/

/-- **ML-KEM-768 key generation in the release build is the model's**, under the hypothesis of
`generate_key_pair_768`. -/
theorem release_generate_key_pair_768 (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem768 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem768.k.toUInt8)).1) :
    ∃ kp, unchecked.mlkem768.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem768) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) := by
  obtain ⟨kp, hkp, heq⟩ := generate_key_pair_768 randomness limit h
  exact ⟨kp, mlkem768.portable.generate_key_pair.agrees randomness kp hkp, heq⟩

/-- **ML-KEM-768 encapsulation in the release build is the model's**, under the hypothesis of
`encapsulate_768`. -/
theorem release_encapsulate_768 (pk : types.MlKemPublicKey 1184#usize)
    (randomness : Std.Array Std.U8 32#usize) (limit : ℕ)
    (h : matrixWithin mlkem768 limit (decodeEk mlkem768 (toByteArray pk.value.val)).rho) :
    ∃ r, unchecked.mlkem768.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val = (encaps (primitives mlkem768) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector (encaps (primitives mlkem768) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).1 := by
  obtain ⟨r, hr, heq⟩ := encapsulate_768 pk randomness limit h
  exact ⟨r, mlkem768.portable.encapsulate.agrees pk randomness r hr, heq⟩

/-- **ML-KEM-768 decapsulation in the release build is the model's**, under the hypothesis of
`decapsulate_768`. -/
theorem release_decapsulate_768 (sk : types.MlKemPrivateKey 2400#usize)
    (ct : types.MlKemCiphertext 1088#usize) (limit : ℕ)
    (h : matrixWithin mlkem768 limit (decodeDk mlkem768 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, unchecked.mlkem768.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val =
        ofVector (decaps (primitives mlkem768) (toByteArray sk.value.val) (toByteArray ct.value.val)) := by
  obtain ⟨r, hr, heq⟩ := decapsulate_768 sk ct limit h
  exact ⟨r, mlkem768.portable.decapsulate.agrees sk ct r hr, heq⟩

/-- **ML-KEM-768's public-key check in the release build is the model's** `checkEk`. -/
theorem release_validate_public_key_768 (pk : types.MlKemPublicKey 1184#usize) :
    unchecked.mlkem768.portable.validate_public_key pk =
      ok (checkEk mlkem768 (toByteArray pk.value.val)) :=
  mlkem768.portable.validate_public_key.agrees pk _ (validate_public_key_768 pk)

/-- **ML-KEM-768's private-key check in the release build is the model's** `checkDk`. -/
theorem release_validate_private_key_768 (sk : types.MlKemPrivateKey 2400#usize)
    (ct : types.MlKemCiphertext 1088#usize) :
    unchecked.mlkem768.portable.validate_private_key sk ct =
      ok (checkDk (primitives mlkem768) (toByteArray sk.value.val)) :=
  mlkem768.portable.validate_private_key.agrees sk ct _ (validate_private_key_768 sk ct)

/-! ## ML-KEM-1024 -/

/-- **ML-KEM-1024 key generation in the release build is the model's**, under the hypothesis of
`generate_key_pair_1024`. -/
theorem release_generate_key_pair_1024 (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem1024 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem1024.k.toUInt8)).1) :
    ∃ kp, unchecked.mlkem1024.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem1024) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) := by
  obtain ⟨kp, hkp, heq⟩ := generate_key_pair_1024 randomness limit h
  exact ⟨kp, mlkem1024.portable.generate_key_pair.agrees randomness kp hkp, heq⟩

/-- **ML-KEM-1024 encapsulation in the release build is the model's**, under the hypothesis of
`encapsulate_1024`. -/
theorem release_encapsulate_1024 (pk : types.MlKemPublicKey 1568#usize)
    (randomness : Std.Array Std.U8 32#usize) (limit : ℕ)
    (h : matrixWithin mlkem1024 limit (decodeEk mlkem1024 (toByteArray pk.value.val)).rho) :
    ∃ r, unchecked.mlkem1024.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val = (encaps (primitives mlkem1024) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector (encaps (primitives mlkem1024) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).1 := by
  obtain ⟨r, hr, heq⟩ := encapsulate_1024 pk randomness limit h
  exact ⟨r, mlkem1024.portable.encapsulate.agrees pk randomness r hr, heq⟩

/-- **ML-KEM-1024 decapsulation in the release build is the model's**, under the hypothesis of
`decapsulate_1024`. -/
theorem release_decapsulate_1024 (sk : types.MlKemPrivateKey 3168#usize)
    (ct : types.MlKemCiphertext 1568#usize) (limit : ℕ)
    (h : matrixWithin mlkem1024 limit (decodeDk mlkem1024 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, unchecked.mlkem1024.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val =
        ofVector (decaps (primitives mlkem1024) (toByteArray sk.value.val) (toByteArray ct.value.val)) := by
  obtain ⟨r, hr, heq⟩ := decapsulate_1024 sk ct limit h
  exact ⟨r, mlkem1024.portable.decapsulate.agrees sk ct r hr, heq⟩

/-- **ML-KEM-1024's public-key check in the release build is the model's** `checkEk`. -/
theorem release_validate_public_key_1024 (pk : types.MlKemPublicKey 1568#usize) :
    unchecked.mlkem1024.portable.validate_public_key pk =
      ok (checkEk mlkem1024 (toByteArray pk.value.val)) :=
  mlkem1024.portable.validate_public_key.agrees pk _ (validate_public_key_1024 pk)

/-- **ML-KEM-1024's private-key check in the release build is the model's** `checkDk`. -/
theorem release_validate_private_key_1024 (sk : types.MlKemPrivateKey 3168#usize)
    (ct : types.MlKemCiphertext 1568#usize) :
    unchecked.mlkem1024.portable.validate_private_key sk ct =
      ok (checkDk (primitives mlkem1024) (toByteArray sk.value.val)) :=
  mlkem1024.portable.validate_private_key.agrees sk ct _ (validate_private_key_1024 sk ct)

end Bridge.MlKem
