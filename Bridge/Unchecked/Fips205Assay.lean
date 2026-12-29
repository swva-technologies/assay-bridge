module

public import Bridge.SlhDsa.Fips205Assay
public import Bridge.Unchecked.Fips205

/-!
# `fips205` without overflow checks is assay-slhdsa

`Bridge.SlhDsa.Fips205Assay` says that the crate's public functions are assay-slhdsa's. Here is the
same for the functions as built without overflow checks, for each of the twelve parameter sets.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA Bridge.Refine Bridge.SlhDsa fips205

namespace Bridge.Unchecked

/-! ## SLH-DSA-SHAKE-128s -/

section Shake128s

open slh_dsa_shake_128s

/-- The public functions of the crate's SLH-DSA-SHAKE-128s, built without overflow checks. -/
def uncheckedFunctions_shake_128s :
    PublicFunctions 16#usize 32#usize 64#usize 7856#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign :=
    unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify
  hashVerify :=
    unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify

/-- **The crate's SLH-DSA-SHAKE-128s without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_shake_128s :
    IsAssayModel .SLHDSA_SHAKE_128s (fun _ => True) uncheckedFunctions_shake_128s :=
  isAssayModel_shake_128s.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify.agrees

end Shake128s

/-! ## SLH-DSA-SHAKE-128f -/

section Shake128f

open slh_dsa_shake_128f

/-- The public functions of the crate's SLH-DSA-SHAKE-128f, built without overflow checks. -/
def uncheckedFunctions_shake_128f :
    PublicFunctions 16#usize 32#usize 64#usize 17088#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign :=
    unchecked.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify
  hashVerify :=
    unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify

/-- **The crate's SLH-DSA-SHAKE-128f without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_shake_128f :
    IsAssayModel .SLHDSA_SHAKE_128f (fun _ => True) uncheckedFunctions_shake_128f :=
  isAssayModel_shake_128f.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify.agrees

end Shake128f

/-! ## SLH-DSA-SHAKE-192s -/

section Shake192s

open slh_dsa_shake_192s

/-- The public functions of the crate's SLH-DSA-SHAKE-192s, built without overflow checks. -/
def uncheckedFunctions_shake_192s :
    PublicFunctions 24#usize 48#usize 96#usize 16224#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign :=
    unchecked.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify
  hashVerify :=
    unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify

/-- **The crate's SLH-DSA-SHAKE-192s without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_shake_192s :
    IsAssayModel .SLHDSA_SHAKE_192s (fun _ => True) uncheckedFunctions_shake_192s :=
  isAssayModel_shake_192s.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify.agrees

end Shake192s

/-! ## SLH-DSA-SHAKE-192f -/

section Shake192f

open slh_dsa_shake_192f

/-- The public functions of the crate's SLH-DSA-SHAKE-192f, built without overflow checks. -/
def uncheckedFunctions_shake_192f :
    PublicFunctions 24#usize 48#usize 96#usize 35664#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign :=
    unchecked.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify
  hashVerify :=
    unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify

/-- **The crate's SLH-DSA-SHAKE-192f without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_shake_192f :
    IsAssayModel .SLHDSA_SHAKE_192f (fun _ => True) uncheckedFunctions_shake_192f :=
  isAssayModel_shake_192f.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify.agrees

end Shake192f

/-! ## SLH-DSA-SHAKE-256s -/

section Shake256s

open slh_dsa_shake_256s

/-- The public functions of the crate's SLH-DSA-SHAKE-256s, built without overflow checks. -/
def uncheckedFunctions_shake_256s :
    PublicFunctions 32#usize 64#usize 128#usize 29792#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign :=
    unchecked.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify
  hashVerify :=
    unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify

/-- **The crate's SLH-DSA-SHAKE-256s without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_shake_256s :
    IsAssayModel .SLHDSA_SHAKE_256s (fun _ => True) uncheckedFunctions_shake_256s :=
  isAssayModel_shake_256s.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify.agrees

end Shake256s

/-! ## SLH-DSA-SHAKE-256f -/

section Shake256f

open slh_dsa_shake_256f

/-- The public functions of the crate's SLH-DSA-SHAKE-256f, built without overflow checks. -/
def uncheckedFunctions_shake_256f :
    PublicFunctions 32#usize 64#usize 128#usize 49856#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign :=
    unchecked.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify
  hashVerify :=
    unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify

/-- **The crate's SLH-DSA-SHAKE-256f without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_shake_256f :
    IsAssayModel .SLHDSA_SHAKE_256f (fun _ => True) uncheckedFunctions_shake_256f :=
  isAssayModel_shake_256f.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify.agrees

end Shake256f

/-! ## SLH-DSA-SHA2-128s -/

section Sha2128s

open slh_dsa_sha2_128s

/-- The public functions of the crate's SLH-DSA-SHA2-128s, built without overflow checks. -/
def uncheckedFunctions_sha2_128s :
    PublicFunctions 16#usize 32#usize 64#usize 7856#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign :=
    unchecked.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify
  hashVerify :=
    unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify

/-- **The crate's SLH-DSA-SHA2-128s without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_sha2_128s :
    IsAssayModel .SLHDSA_SHA2_128s (· < 2 ^ 59 - 257) uncheckedFunctions_sha2_128s :=
  isAssayModel_sha2_128s.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify.agrees

end Sha2128s

/-! ## SLH-DSA-SHA2-128f -/

section Sha2128f

open slh_dsa_sha2_128f

/-- The public functions of the crate's SLH-DSA-SHA2-128f, built without overflow checks. -/
def uncheckedFunctions_sha2_128f :
    PublicFunctions 16#usize 32#usize 64#usize 17088#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign :=
    unchecked.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify
  hashVerify :=
    unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify

/-- **The crate's SLH-DSA-SHA2-128f without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_sha2_128f :
    IsAssayModel .SLHDSA_SHA2_128f (· < 2 ^ 59 - 257) uncheckedFunctions_sha2_128f :=
  isAssayModel_sha2_128f.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify.agrees

end Sha2128f

/-! ## SLH-DSA-SHA2-192s -/

section Sha2192s

open slh_dsa_sha2_192s

/-- The public functions of the crate's SLH-DSA-SHA2-192s, built without overflow checks. -/
def uncheckedFunctions_sha2_192s :
    PublicFunctions 24#usize 48#usize 96#usize 16224#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign :=
    unchecked.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify
  hashVerify :=
    unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify

/-- **The crate's SLH-DSA-SHA2-192s without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_sha2_192s :
    IsAssayModel .SLHDSA_SHA2_192s (· < 2 ^ 59 - 257) uncheckedFunctions_sha2_192s :=
  isAssayModel_sha2_192s.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify.agrees

end Sha2192s

/-! ## SLH-DSA-SHA2-192f -/

section Sha2192f

open slh_dsa_sha2_192f

/-- The public functions of the crate's SLH-DSA-SHA2-192f, built without overflow checks. -/
def uncheckedFunctions_sha2_192f :
    PublicFunctions 24#usize 48#usize 96#usize 35664#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign :=
    unchecked.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify
  hashVerify :=
    unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify

/-- **The crate's SLH-DSA-SHA2-192f without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_sha2_192f :
    IsAssayModel .SLHDSA_SHA2_192f (· < 2 ^ 59 - 257) uncheckedFunctions_sha2_192f :=
  isAssayModel_sha2_192f.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify.agrees

end Sha2192f

/-! ## SLH-DSA-SHA2-256s -/

section Sha2256s

open slh_dsa_sha2_256s

/-- The public functions of the crate's SLH-DSA-SHA2-256s, built without overflow checks. -/
def uncheckedFunctions_sha2_256s :
    PublicFunctions 32#usize 64#usize 128#usize 29792#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign :=
    unchecked.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify
  hashVerify :=
    unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify

/-- **The crate's SLH-DSA-SHA2-256s without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_sha2_256s :
    IsAssayModel .SLHDSA_SHA2_256s (· < 2 ^ 59 - 257) uncheckedFunctions_sha2_256s :=
  isAssayModel_sha2_256s.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify.agrees

end Sha2256s

/-! ## SLH-DSA-SHA2-256f -/

section Sha2256f

open slh_dsa_sha2_256f

/-- The public functions of the crate's SLH-DSA-SHA2-256f, built without overflow checks. -/
def uncheckedFunctions_sha2_256f :
    PublicFunctions 32#usize 64#usize 128#usize 49856#usize PublicKey
    PrivateKey where
  keygen :=
    unchecked.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng :=
    unchecked.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  privateKeyBytes :=
    unchecked.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign :=
    unchecked.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
  hashSign :=
    unchecked.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng
  verify := unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify
  hashVerify :=
    unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify

/-- **The crate's SLH-DSA-SHA2-256f without overflow checks is assay-slhdsa's**. -/
theorem unchecked_isAssayModel_sha2_256f :
    IsAssayModel .SLHDSA_SHA2_256f (· < 2 ^ 59 - 257) uncheckedFunctions_sha2_256f :=
  isAssayModel_sha2_256f.of_agrees
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
    (fun I => KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
    PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes.agrees
    PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    (fun I => PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng.agrees
      I (CryptoRngCoreAgrees.refl I))
    PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify.agrees
    PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify.agrees

end Sha2256f

end Bridge.Unchecked
