module

public import Bridge.SlhDsa.Fips205Sign
public import Bridge.SlhDsa.Security

/-!
# The unforgeability of `fips205`

For each of the six SHAKE parameter sets of FIPS 205, the crate's public functions form a signature
scheme, `crateScheme_shake_*` (key generation from three uniformly random seeds, hedged signing with
a fixed context, and verification of byte strings). It is the random-oracle scheme
`romScheme_shake_*` with every query answered by SHAKE256 (`crateScheme_shake_*_eq`). VCVio bounds
the strong unforgeability of the random-oracle scheme against every adversary that makes at most
`qh` oracle queries and `qs` signing queries (`unforgeable_shake_*`).

The bound holds for the random oracle, not for SHAKE256: that the scheme stays unforgeable when the
oracle is SHAKE256 is the random-oracle heuristic, which no theorem here proves. As everywhere in
this library, the crate's calls to RustCrypto's `sha3` crate are modelled as VCVio's SHAKE256.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete SLHDSA.Security OracleComp OracleSpec
open SignatureAlg fips205 FipsParameterSet
open scoped ENNReal

namespace Bridge.SlhDsa

/-! ## SLH-DSA-SHAKE-128s -/

section Shake128s

open slh_dsa_shake_128s

/-- The public functions of the crate's SLH-DSA-SHAKE-128s: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_shake_128s : Api 16#usize 32#usize 7856#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify

/-- The crate's SLH-DSA-SHAKE-128s as a signature scheme, for a fixed context. -/
noncomputable abbrev crateScheme_shake_128s (ctx : PureContext) :=
  api_shake_128s.scheme SLHDSA_SHAKE_128s.validatedParams sizes_shake_128s.n_val ctx

/-- VCVio's random-oracle SLH-DSA-SHAKE-128s in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_shake_128s (ctx : PureContext) :=
  romWireScheme SLHDSA_SHAKE_128s.validatedParams sizes_shake_128s.n_val ctx

/-- **The crate's SLH-DSA-SHAKE-128s, as a signature scheme, is the random-oracle scheme with every
query answered by SHAKE256**, for every context. -/
theorem crateScheme_shake_128s_eq (ctx : PureContext) :
    crateScheme_shake_128s ctx =
      (romScheme_shake_128s ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) :=
  Api.scheme_eq api_shake_128s SLHDSA_SHAKE_128s.validatedParams sizes_shake_128s.n_val
    (approvedRandomizerOfPkSeed SLHDSA_SHAKE_128s)
    PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes ctx (by decide) (by decide)
    (by decide)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_shake_128s a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_shake_128s
    (fun key m c _ _ _ _ h => sign_shake_128s key m c streamRng h)
    verify_shake_128s

/-- **The strong unforgeability of the crate's SLH-DSA-SHAKE-128s**, under the random-oracle
heuristic: the crate's scheme is `romScheme_shake_128s` with every query answered by SHAKE256, and
against every adversary that makes at most `qh` oracle queries and `qs` signing queries, the
random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_shake_128s (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_shake_128s ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_shake_128s ctx =
      (romScheme_shake_128s ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) ∧
    strongUnforgeableAdvantage (shakeRuntime SLHDSA_SHAKE_128s.validatedParams) adv ≤
      byteBoundHedged SLHDSA_SHAKE_128s.validatedParams qh qs +
        honestAdrsCount SLHDSA_SHAKE_128s.validatedParams / 2 ^ 256 *
          weakSeedFactor SLHDSA_SHAKE_128s.validatedParams
            (everySeedBoundHedged SLHDSA_SHAKE_128s.validatedParams qh qs) :=
  ⟨crateScheme_shake_128s_eq ctx,
    romWireScheme_bound SLHDSA_SHAKE_128s sizes_shake_128s.n_val ctx adv hadv⟩

end Shake128s

/-! ## SLH-DSA-SHAKE-128f -/

section Shake128f

open slh_dsa_shake_128f

/-- The public functions of the crate's SLH-DSA-SHAKE-128f: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_shake_128f : Api 16#usize 32#usize 17088#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify

/-- The crate's SLH-DSA-SHAKE-128f as a signature scheme, for a fixed context. -/
noncomputable abbrev crateScheme_shake_128f (ctx : PureContext) :=
  api_shake_128f.scheme SLHDSA_SHAKE_128f.validatedParams sizes_shake_128f.n_val ctx

/-- VCVio's random-oracle SLH-DSA-SHAKE-128f in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_shake_128f (ctx : PureContext) :=
  romWireScheme SLHDSA_SHAKE_128f.validatedParams sizes_shake_128f.n_val ctx

/-- **The crate's SLH-DSA-SHAKE-128f, as a signature scheme, is the random-oracle scheme with every
query answered by SHAKE256**, for every context. -/
theorem crateScheme_shake_128f_eq (ctx : PureContext) :
    crateScheme_shake_128f ctx =
      (romScheme_shake_128f ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) :=
  Api.scheme_eq api_shake_128f SLHDSA_SHAKE_128f.validatedParams sizes_shake_128f.n_val
    (approvedRandomizerOfPkSeed SLHDSA_SHAKE_128f)
    PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes ctx (by decide) (by decide)
    (by decide)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_shake_128f a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_shake_128f
    (fun key m c _ _ _ _ h => sign_shake_128f key m c streamRng h)
    verify_shake_128f

/-- **The strong unforgeability of the crate's SLH-DSA-SHAKE-128f**, under the random-oracle
heuristic: the crate's scheme is `romScheme_shake_128f` with every query answered by SHAKE256, and
against every adversary that makes at most `qh` oracle queries and `qs` signing queries, the
random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_shake_128f (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_shake_128f ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_shake_128f ctx =
      (romScheme_shake_128f ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) ∧
    strongUnforgeableAdvantage (shakeRuntime SLHDSA_SHAKE_128f.validatedParams) adv ≤
      byteBoundHedged SLHDSA_SHAKE_128f.validatedParams qh qs +
        honestAdrsCount SLHDSA_SHAKE_128f.validatedParams / 2 ^ 256 *
          weakSeedFactor SLHDSA_SHAKE_128f.validatedParams
            (everySeedBoundHedged SLHDSA_SHAKE_128f.validatedParams qh qs) :=
  ⟨crateScheme_shake_128f_eq ctx,
    romWireScheme_bound SLHDSA_SHAKE_128f sizes_shake_128f.n_val ctx adv hadv⟩

end Shake128f

/-! ## SLH-DSA-SHAKE-192s -/

section Shake192s

open slh_dsa_shake_192s

/-- The public functions of the crate's SLH-DSA-SHAKE-192s: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_shake_192s : Api 24#usize 48#usize 16224#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify

/-- The crate's SLH-DSA-SHAKE-192s as a signature scheme, for a fixed context. -/
noncomputable abbrev crateScheme_shake_192s (ctx : PureContext) :=
  api_shake_192s.scheme SLHDSA_SHAKE_192s.validatedParams sizes_shake_192s.n_val ctx

/-- VCVio's random-oracle SLH-DSA-SHAKE-192s in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_shake_192s (ctx : PureContext) :=
  romWireScheme SLHDSA_SHAKE_192s.validatedParams sizes_shake_192s.n_val ctx

/-- **The crate's SLH-DSA-SHAKE-192s, as a signature scheme, is the random-oracle scheme with every
query answered by SHAKE256**, for every context. -/
theorem crateScheme_shake_192s_eq (ctx : PureContext) :
    crateScheme_shake_192s ctx =
      (romScheme_shake_192s ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) :=
  Api.scheme_eq api_shake_192s SLHDSA_SHAKE_192s.validatedParams sizes_shake_192s.n_val
    (approvedRandomizerOfPkSeed SLHDSA_SHAKE_192s)
    PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes ctx (by decide) (by decide)
    (by decide)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_shake_192s a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_shake_192s
    (fun key m c _ _ _ _ h => sign_shake_192s key m c streamRng h)
    verify_shake_192s

/-- **The strong unforgeability of the crate's SLH-DSA-SHAKE-192s**, under the random-oracle
heuristic: the crate's scheme is `romScheme_shake_192s` with every query answered by SHAKE256, and
against every adversary that makes at most `qh` oracle queries and `qs` signing queries, the
random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_shake_192s (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_shake_192s ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_shake_192s ctx =
      (romScheme_shake_192s ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) ∧
    strongUnforgeableAdvantage (shakeRuntime SLHDSA_SHAKE_192s.validatedParams) adv ≤
      byteBoundHedged SLHDSA_SHAKE_192s.validatedParams qh qs +
        honestAdrsCount SLHDSA_SHAKE_192s.validatedParams / 2 ^ 256 *
          weakSeedFactor SLHDSA_SHAKE_192s.validatedParams
            (everySeedBoundHedged SLHDSA_SHAKE_192s.validatedParams qh qs) :=
  ⟨crateScheme_shake_192s_eq ctx,
    romWireScheme_bound SLHDSA_SHAKE_192s sizes_shake_192s.n_val ctx adv hadv⟩

end Shake192s

/-! ## SLH-DSA-SHAKE-192f -/

section Shake192f

open slh_dsa_shake_192f

/-- The public functions of the crate's SLH-DSA-SHAKE-192f: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_shake_192f : Api 24#usize 48#usize 35664#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify

/-- The crate's SLH-DSA-SHAKE-192f as a signature scheme, for a fixed context. -/
noncomputable abbrev crateScheme_shake_192f (ctx : PureContext) :=
  api_shake_192f.scheme SLHDSA_SHAKE_192f.validatedParams sizes_shake_192f.n_val ctx

/-- VCVio's random-oracle SLH-DSA-SHAKE-192f in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_shake_192f (ctx : PureContext) :=
  romWireScheme SLHDSA_SHAKE_192f.validatedParams sizes_shake_192f.n_val ctx

/-- **The crate's SLH-DSA-SHAKE-192f, as a signature scheme, is the random-oracle scheme with every
query answered by SHAKE256**, for every context. -/
theorem crateScheme_shake_192f_eq (ctx : PureContext) :
    crateScheme_shake_192f ctx =
      (romScheme_shake_192f ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) :=
  Api.scheme_eq api_shake_192f SLHDSA_SHAKE_192f.validatedParams sizes_shake_192f.n_val
    (approvedRandomizerOfPkSeed SLHDSA_SHAKE_192f)
    PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes ctx (by decide) (by decide)
    (by decide)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_shake_192f a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_shake_192f
    (fun key m c _ _ _ _ h => sign_shake_192f key m c streamRng h)
    verify_shake_192f

/-- **The strong unforgeability of the crate's SLH-DSA-SHAKE-192f**, under the random-oracle
heuristic: the crate's scheme is `romScheme_shake_192f` with every query answered by SHAKE256, and
against every adversary that makes at most `qh` oracle queries and `qs` signing queries, the
random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_shake_192f (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_shake_192f ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_shake_192f ctx =
      (romScheme_shake_192f ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) ∧
    strongUnforgeableAdvantage (shakeRuntime SLHDSA_SHAKE_192f.validatedParams) adv ≤
      byteBoundHedged SLHDSA_SHAKE_192f.validatedParams qh qs +
        honestAdrsCount SLHDSA_SHAKE_192f.validatedParams / 2 ^ 256 *
          weakSeedFactor SLHDSA_SHAKE_192f.validatedParams
            (everySeedBoundHedged SLHDSA_SHAKE_192f.validatedParams qh qs) :=
  ⟨crateScheme_shake_192f_eq ctx,
    romWireScheme_bound SLHDSA_SHAKE_192f sizes_shake_192f.n_val ctx adv hadv⟩

end Shake192f

/-! ## SLH-DSA-SHAKE-256s -/

section Shake256s

open slh_dsa_shake_256s

/-- The public functions of the crate's SLH-DSA-SHAKE-256s: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_shake_256s : Api 32#usize 64#usize 29792#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify

/-- The crate's SLH-DSA-SHAKE-256s as a signature scheme, for a fixed context. -/
noncomputable abbrev crateScheme_shake_256s (ctx : PureContext) :=
  api_shake_256s.scheme SLHDSA_SHAKE_256s.validatedParams sizes_shake_256s.n_val ctx

/-- VCVio's random-oracle SLH-DSA-SHAKE-256s in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_shake_256s (ctx : PureContext) :=
  romWireScheme SLHDSA_SHAKE_256s.validatedParams sizes_shake_256s.n_val ctx

/-- **The crate's SLH-DSA-SHAKE-256s, as a signature scheme, is the random-oracle scheme with every
query answered by SHAKE256**, for every context. -/
theorem crateScheme_shake_256s_eq (ctx : PureContext) :
    crateScheme_shake_256s ctx =
      (romScheme_shake_256s ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) :=
  Api.scheme_eq api_shake_256s SLHDSA_SHAKE_256s.validatedParams sizes_shake_256s.n_val
    (approvedRandomizerOfPkSeed SLHDSA_SHAKE_256s)
    PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes ctx (by decide) (by decide)
    (by decide)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_shake_256s a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_shake_256s
    (fun key m c _ _ _ _ h => sign_shake_256s key m c streamRng h)
    verify_shake_256s

/-- **The strong unforgeability of the crate's SLH-DSA-SHAKE-256s**, under the random-oracle
heuristic: the crate's scheme is `romScheme_shake_256s` with every query answered by SHAKE256, and
against every adversary that makes at most `qh` oracle queries and `qs` signing queries, the
random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_shake_256s (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_shake_256s ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_shake_256s ctx =
      (romScheme_shake_256s ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) ∧
    strongUnforgeableAdvantage (shakeRuntime SLHDSA_SHAKE_256s.validatedParams) adv ≤
      byteBoundHedged SLHDSA_SHAKE_256s.validatedParams qh qs +
        honestAdrsCount SLHDSA_SHAKE_256s.validatedParams / 2 ^ 256 *
          weakSeedFactor SLHDSA_SHAKE_256s.validatedParams
            (everySeedBoundHedged SLHDSA_SHAKE_256s.validatedParams qh qs) :=
  ⟨crateScheme_shake_256s_eq ctx,
    romWireScheme_bound SLHDSA_SHAKE_256s sizes_shake_256s.n_val ctx adv hadv⟩

end Shake256s

/-! ## SLH-DSA-SHAKE-256f -/

section Shake256f

open slh_dsa_shake_256f

/-- The public functions of the crate's SLH-DSA-SHAKE-256f: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_shake_256f : Api 32#usize 64#usize 49856#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify

/-- The crate's SLH-DSA-SHAKE-256f as a signature scheme, for a fixed context. -/
noncomputable abbrev crateScheme_shake_256f (ctx : PureContext) :=
  api_shake_256f.scheme SLHDSA_SHAKE_256f.validatedParams sizes_shake_256f.n_val ctx

/-- VCVio's random-oracle SLH-DSA-SHAKE-256f in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_shake_256f (ctx : PureContext) :=
  romWireScheme SLHDSA_SHAKE_256f.validatedParams sizes_shake_256f.n_val ctx

/-- **The crate's SLH-DSA-SHAKE-256f, as a signature scheme, is the random-oracle scheme with every
query answered by SHAKE256**, for every context. -/
theorem crateScheme_shake_256f_eq (ctx : PureContext) :
    crateScheme_shake_256f ctx =
      (romScheme_shake_256f ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) :=
  Api.scheme_eq api_shake_256f SLHDSA_SHAKE_256f.validatedParams sizes_shake_256f.n_val
    (approvedRandomizerOfPkSeed SLHDSA_SHAKE_256f)
    PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes ctx (by decide) (by decide)
    (by decide)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_shake_256f a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_shake_256f
    (fun key m c _ _ _ _ h => sign_shake_256f key m c streamRng h)
    verify_shake_256f

/-- **The strong unforgeability of the crate's SLH-DSA-SHAKE-256f**, under the random-oracle
heuristic: the crate's scheme is `romScheme_shake_256f` with every query answered by SHAKE256, and
against every adversary that makes at most `qh` oracle queries and `qs` signing queries, the
random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_shake_256f (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_shake_256f ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_shake_256f ctx =
      (romScheme_shake_256f ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer _))) ∧
    strongUnforgeableAdvantage (shakeRuntime SLHDSA_SHAKE_256f.validatedParams) adv ≤
      byteBoundHedged SLHDSA_SHAKE_256f.validatedParams qh qs +
        honestAdrsCount SLHDSA_SHAKE_256f.validatedParams / 2 ^ 256 *
          weakSeedFactor SLHDSA_SHAKE_256f.validatedParams
            (everySeedBoundHedged SLHDSA_SHAKE_256f.validatedParams qh qs) :=
  ⟨crateScheme_shake_256f_eq ctx,
    romWireScheme_bound SLHDSA_SHAKE_256f sizes_shake_256f.n_val ctx adv hadv⟩

end Shake256f

end Bridge.SlhDsa
