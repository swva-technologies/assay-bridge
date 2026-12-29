module

public import Bridge.SlhDsa.AssayApi
public import Bridge.SlhDsa.Fips205Sha2Sign
public import Bridge.SlhDsa.Fips205Sign

/-!
# `fips205` is assay-slhdsa

For each of the twelve parameter sets of FIPS 205, the crate's public functions `functions_*` return
on every input and compute the functions of the public model
[assay-slhdsa](https://github.com/swva-technologies/assay-slhdsa) (`isAssayModel_*`): key
generation, signing and verification, with pure and with pre-hash framing. `IsAssayModel.verify_sign` then says that
the crate accepts what it signs.

For the six SHA-2 sets, messages have fewer than `2 ^ 59 - 257` bytes, as in
`Bridge.SlhDsa.Fips205Sha2`. No hash function is assumed.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

/-! ## SLH-DSA-SHAKE-128s -/

section Shake128s

open slh_dsa_shake_128s

/-- The public functions of the crate's SLH-DSA-SHAKE-128s. -/
def functions_shake_128s : PublicFunctions 16#usize 32#usize 64#usize 7856#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify

/-- **The crate's SLH-DSA-SHAKE-128s is assay-slhdsa's**. -/
theorem isAssayModel_shake_128s :
    IsAssayModel .SLHDSA_SHAKE_128s (fun _ => True) functions_shake_128s :=
  .of_model rfl keygen_shake_128s (fun key m ctx _ I _ _ _ _ h _ => sign_shake_128s key m ctx I h)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_shake_128s key d ctx oid I h)
    (fun pk m sig ctx _ => verify_shake_128s pk m sig ctx) hash_verify_shake_128s

end Shake128s

/-! ## SLH-DSA-SHAKE-128f -/

section Shake128f

open slh_dsa_shake_128f

/-- The public functions of the crate's SLH-DSA-SHAKE-128f. -/
def functions_shake_128f : PublicFunctions 16#usize 32#usize 64#usize 17088#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify

/-- **The crate's SLH-DSA-SHAKE-128f is assay-slhdsa's**. -/
theorem isAssayModel_shake_128f :
    IsAssayModel .SLHDSA_SHAKE_128f (fun _ => True) functions_shake_128f :=
  .of_model rfl keygen_shake_128f (fun key m ctx _ I _ _ _ _ h _ => sign_shake_128f key m ctx I h)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_shake_128f key d ctx oid I h)
    (fun pk m sig ctx _ => verify_shake_128f pk m sig ctx) hash_verify_shake_128f

end Shake128f

/-! ## SLH-DSA-SHAKE-192s -/

section Shake192s

open slh_dsa_shake_192s

/-- The public functions of the crate's SLH-DSA-SHAKE-192s. -/
def functions_shake_192s : PublicFunctions 24#usize 48#usize 96#usize 16224#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify

/-- **The crate's SLH-DSA-SHAKE-192s is assay-slhdsa's**. -/
theorem isAssayModel_shake_192s :
    IsAssayModel .SLHDSA_SHAKE_192s (fun _ => True) functions_shake_192s :=
  .of_model rfl keygen_shake_192s (fun key m ctx _ I _ _ _ _ h _ => sign_shake_192s key m ctx I h)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_shake_192s key d ctx oid I h)
    (fun pk m sig ctx _ => verify_shake_192s pk m sig ctx) hash_verify_shake_192s

end Shake192s

/-! ## SLH-DSA-SHAKE-192f -/

section Shake192f

open slh_dsa_shake_192f

/-- The public functions of the crate's SLH-DSA-SHAKE-192f. -/
def functions_shake_192f : PublicFunctions 24#usize 48#usize 96#usize 35664#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify

/-- **The crate's SLH-DSA-SHAKE-192f is assay-slhdsa's**. -/
theorem isAssayModel_shake_192f :
    IsAssayModel .SLHDSA_SHAKE_192f (fun _ => True) functions_shake_192f :=
  .of_model rfl keygen_shake_192f (fun key m ctx _ I _ _ _ _ h _ => sign_shake_192f key m ctx I h)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_shake_192f key d ctx oid I h)
    (fun pk m sig ctx _ => verify_shake_192f pk m sig ctx) hash_verify_shake_192f

end Shake192f

/-! ## SLH-DSA-SHAKE-256s -/

section Shake256s

open slh_dsa_shake_256s

/-- The public functions of the crate's SLH-DSA-SHAKE-256s. -/
def functions_shake_256s : PublicFunctions 32#usize 64#usize 128#usize 29792#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify

/-- **The crate's SLH-DSA-SHAKE-256s is assay-slhdsa's**. -/
theorem isAssayModel_shake_256s :
    IsAssayModel .SLHDSA_SHAKE_256s (fun _ => True) functions_shake_256s :=
  .of_model rfl keygen_shake_256s (fun key m ctx _ I _ _ _ _ h _ => sign_shake_256s key m ctx I h)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_shake_256s key d ctx oid I h)
    (fun pk m sig ctx _ => verify_shake_256s pk m sig ctx) hash_verify_shake_256s

end Shake256s

/-! ## SLH-DSA-SHAKE-256f -/

section Shake256f

open slh_dsa_shake_256f

/-- The public functions of the crate's SLH-DSA-SHAKE-256f. -/
def functions_shake_256f : PublicFunctions 32#usize 64#usize 128#usize 49856#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify

/-- **The crate's SLH-DSA-SHAKE-256f is assay-slhdsa's**. -/
theorem isAssayModel_shake_256f :
    IsAssayModel .SLHDSA_SHAKE_256f (fun _ => True) functions_shake_256f :=
  .of_model rfl keygen_shake_256f (fun key m ctx _ I _ _ _ _ h _ => sign_shake_256f key m ctx I h)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_shake_256f key d ctx oid I h)
    (fun pk m sig ctx _ => verify_shake_256f pk m sig ctx) hash_verify_shake_256f

end Shake256f

/-! ## SLH-DSA-SHA2-128s -/

section Sha2128s

open slh_dsa_sha2_128s

/-- The public functions of the crate's SLH-DSA-SHA2-128s. -/
def functions_sha2_128s : PublicFunctions 16#usize 32#usize 64#usize 7856#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify

/-- **The crate's SLH-DSA-SHA2-128s is assay-slhdsa's**. -/
theorem isAssayModel_sha2_128s :
    IsAssayModel .SLHDSA_SHA2_128s (· < 2 ^ 59 - 257) functions_sha2_128s :=
  .of_model rfl keygen_sha2_128s (fun key m ctx _ I _ _ _ _ h hm => sign_sha2_128s key m ctx I h hm)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_sha2_128s key d ctx oid I h)
    verify_sha2_128s hash_verify_sha2_128s

end Sha2128s

/-! ## SLH-DSA-SHA2-128f -/

section Sha2128f

open slh_dsa_sha2_128f

/-- The public functions of the crate's SLH-DSA-SHA2-128f. -/
def functions_sha2_128f : PublicFunctions 16#usize 32#usize 64#usize 17088#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify

/-- **The crate's SLH-DSA-SHA2-128f is assay-slhdsa's**. -/
theorem isAssayModel_sha2_128f :
    IsAssayModel .SLHDSA_SHA2_128f (· < 2 ^ 59 - 257) functions_sha2_128f :=
  .of_model rfl keygen_sha2_128f (fun key m ctx _ I _ _ _ _ h hm => sign_sha2_128f key m ctx I h hm)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_sha2_128f key d ctx oid I h)
    verify_sha2_128f hash_verify_sha2_128f

end Sha2128f

/-! ## SLH-DSA-SHA2-192s -/

section Sha2192s

open slh_dsa_sha2_192s

/-- The public functions of the crate's SLH-DSA-SHA2-192s. -/
def functions_sha2_192s : PublicFunctions 24#usize 48#usize 96#usize 16224#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify

/-- **The crate's SLH-DSA-SHA2-192s is assay-slhdsa's**. -/
theorem isAssayModel_sha2_192s :
    IsAssayModel .SLHDSA_SHA2_192s (· < 2 ^ 59 - 257) functions_sha2_192s :=
  .of_model rfl keygen_sha2_192s (fun key m ctx _ I _ _ _ _ h hm => sign_sha2_192s key m ctx I h hm)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_sha2_192s key d ctx oid I h)
    verify_sha2_192s hash_verify_sha2_192s

end Sha2192s

/-! ## SLH-DSA-SHA2-192f -/

section Sha2192f

open slh_dsa_sha2_192f

/-- The public functions of the crate's SLH-DSA-SHA2-192f. -/
def functions_sha2_192f : PublicFunctions 24#usize 48#usize 96#usize 35664#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify

/-- **The crate's SLH-DSA-SHA2-192f is assay-slhdsa's**. -/
theorem isAssayModel_sha2_192f :
    IsAssayModel .SLHDSA_SHA2_192f (· < 2 ^ 59 - 257) functions_sha2_192f :=
  .of_model rfl keygen_sha2_192f (fun key m ctx _ I _ _ _ _ h hm => sign_sha2_192f key m ctx I h hm)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_sha2_192f key d ctx oid I h)
    verify_sha2_192f hash_verify_sha2_192f

end Sha2192f

/-! ## SLH-DSA-SHA2-256s -/

section Sha2256s

open slh_dsa_sha2_256s

/-- The public functions of the crate's SLH-DSA-SHA2-256s. -/
def functions_sha2_256s : PublicFunctions 32#usize 64#usize 128#usize 29792#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify

/-- **The crate's SLH-DSA-SHA2-256s is assay-slhdsa's**. -/
theorem isAssayModel_sha2_256s :
    IsAssayModel .SLHDSA_SHA2_256s (· < 2 ^ 59 - 257) functions_sha2_256s :=
  .of_model rfl keygen_sha2_256s (fun key m ctx _ I _ _ _ _ h hm => sign_sha2_256s key m ctx I h hm)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_sha2_256s key d ctx oid I h)
    verify_sha2_256s hash_verify_sha2_256s

end Sha2256s

/-! ## SLH-DSA-SHA2-256f -/

section Sha2256f

open slh_dsa_sha2_256f

/-- The public functions of the crate's SLH-DSA-SHA2-256f. -/
def functions_sha2_256f : PublicFunctions 32#usize 64#usize 128#usize 49856#usize PublicKey
    PrivateKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  keygenWithRng := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  privateKeyBytes := PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign := PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
  hashSign := PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify
  hashVerify := PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify

/-- **The crate's SLH-DSA-SHA2-256f is assay-slhdsa's**. -/
theorem isAssayModel_sha2_256f :
    IsAssayModel .SLHDSA_SHA2_256f (· < 2 ^ 59 - 257) functions_sha2_256f :=
  .of_model rfl keygen_sha2_256f (fun key m ctx _ I _ _ _ _ h hm => sign_sha2_256f key m ctx I h hm)
    (fun key d ctx oid _ I _ _ _ _ h => hash_sign_sha2_256f key d ctx oid I h)
    verify_sha2_256f hash_verify_sha2_256f

end Sha2256f

end Bridge.SlhDsa
