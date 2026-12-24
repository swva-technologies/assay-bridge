module

public import Bridge.SlhDsa.Fips205Sha2Sign
public import Bridge.SlhDsa.Sha2Security

/-!
# The unforgeability of `fips205`: the SHA-2 sets

For each of the six SHA-2 parameter sets of FIPS 205, the crate's public functions form a signature
scheme, `crateScheme_sha2_*` (key generation from three uniformly random seeds, hedged signing with
a fixed context, and verification of byte strings), on messages of fewer than `2 ^ 59 - 257` bytes.
It is the random-oracle scheme `romScheme_sha2_*` with every query answered by SHA-256 and SHA-512
(`crateScheme_sha2_*_eq`). VCVio bounds the strong unforgeability of the random-oracle scheme
against every adversary that makes at most `qh` oracle queries and `qs` signing queries
(`unforgeable_sha2_*`).

The bound holds for SHA-256 and SHA-512 as random oracles on whole messages. They are
Merkle–Damgård hashes, and the model hides their length-extension structure: that the scheme stays
unforgeable with the real functions is the random-oracle heuristic, which no theorem here proves,
and the bound says nothing about attacks on the compression function. The crate's SHA-256 and
SHA-512 are `libcrux-sha2`'s, translated and proved, so no hash function is assumed.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete SLHDSA.Security OracleComp OracleSpec
open SignatureAlg fips205 FipsParameterSet
open scoped ENNReal

namespace Bridge.SlhDsa

/-! ## SLH-DSA-SHA2-128s -/

section Sha2128s

open slh_dsa_sha2_128s

/-- The public functions of the crate's SLH-DSA-SHA2-128s: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_sha2_128s : Api 16#usize 32#usize 7856#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify

/-- The crate's SLH-DSA-SHA2-128s as a signature scheme, for a fixed context, on messages of fewer
than `2 ^ 59 - 257` bytes. -/
noncomputable abbrev crateScheme_sha2_128s (ctx : PureContext) :=
  api_sha2_128s.byteScheme SLHDSA_SHA2_128s.validatedParams (sha2RomHashes _) sizes_sha2_128s.n_val
    (Subtype.val : ShortSlice → Slice Std.U8) ctx

/-- VCVio's random-oracle SLH-DSA-SHA2-128s in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_sha2_128s (ctx : PureContext) :=
  sha2RomWireScheme SLHDSA_SHA2_128s.validatedParams sizes_sha2_128s.n_val ctx

/-- **The crate's SLH-DSA-SHA2-128s, as a signature scheme, is the random-oracle scheme with every
query answered by SHA-256 and SHA-512**, for every context. -/
theorem crateScheme_sha2_128s_eq (ctx : PureContext) :
    crateScheme_sha2_128s ctx =
      (romScheme_sha2_128s ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) :=
  Api.sha2Scheme_eq SLHDSA_SHA2_128s.validatedParams api_sha2_128s refines_sha2_128s
    refinesSecret_sha2_128s sizes_sha2_128s PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes ctx
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m => show _ < 2 ^ 59 by have := m.2; omega) (by decide) (by decide) (by decide)
    (SignerPrivateKeyArrayU87856PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig1279143516ArrayU87856
      streamRng) () (fun _ => rfl)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_sha2_128s a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_sha2_128s
    (fun key m c _ _ _ _ h hm => sign_sha2_128s key m c streamRng h hm)
    (fun pk m sig c hm => verify_sha2_128s pk m sig c hm)

/-- **The strong unforgeability of the crate's SLH-DSA-SHA2-128s**, with SHA-256 and SHA-512 as
random oracles: the crate's scheme is `romScheme_sha2_128s` with every query answered by SHA-256 and
SHA-512, and against every adversary that makes at most `qh` oracle queries and `qs` signing
queries, the random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_sha2_128s (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_sha2_128s ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_sha2_128s ctx =
      (romScheme_sha2_128s ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) ∧
    strongUnforgeableAdvantage sha2Runtime adv ≤ sha2Bound SLHDSA_SHA2_128s.validatedParams qh qs +
      3 / (256 ^ SLHDSA_SHA2_128s.validatedParams.params.n : ℕ) :=
  ⟨crateScheme_sha2_128s_eq ctx,
    sha2RomWireScheme_bound SLHDSA_SHA2_128s sizes_sha2_128s.n_val ctx adv hadv⟩

end Sha2128s

/-! ## SLH-DSA-SHA2-128f -/

section Sha2128f

open slh_dsa_sha2_128f

/-- The public functions of the crate's SLH-DSA-SHA2-128f: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_sha2_128f : Api 16#usize 32#usize 17088#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify

/-- The crate's SLH-DSA-SHA2-128f as a signature scheme, for a fixed context, on messages of fewer
than `2 ^ 59 - 257` bytes. -/
noncomputable abbrev crateScheme_sha2_128f (ctx : PureContext) :=
  api_sha2_128f.byteScheme SLHDSA_SHA2_128f.validatedParams (sha2RomHashes _) sizes_sha2_128f.n_val
    (Subtype.val : ShortSlice → Slice Std.U8) ctx

/-- VCVio's random-oracle SLH-DSA-SHA2-128f in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_sha2_128f (ctx : PureContext) :=
  sha2RomWireScheme SLHDSA_SHA2_128f.validatedParams sizes_sha2_128f.n_val ctx

/-- **The crate's SLH-DSA-SHA2-128f, as a signature scheme, is the random-oracle scheme with every
query answered by SHA-256 and SHA-512**, for every context. -/
theorem crateScheme_sha2_128f_eq (ctx : PureContext) :
    crateScheme_sha2_128f ctx =
      (romScheme_sha2_128f ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) :=
  Api.sha2Scheme_eq SLHDSA_SHA2_128f.validatedParams api_sha2_128f refines_sha2_128f
    refinesSecret_sha2_128f sizes_sha2_128f PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes ctx
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m => show _ < 2 ^ 59 by have := m.2; omega) (by decide) (by decide) (by decide)
    (SignerPrivateKeyArrayU817088PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig6223333516ArrayU817088
      streamRng) () (fun _ => rfl)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_sha2_128f a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_sha2_128f
    (fun key m c _ _ _ _ h hm => sign_sha2_128f key m c streamRng h hm)
    (fun pk m sig c hm => verify_sha2_128f pk m sig c hm)

/-- **The strong unforgeability of the crate's SLH-DSA-SHA2-128f**, with SHA-256 and SHA-512 as
random oracles: the crate's scheme is `romScheme_sha2_128f` with every query answered by SHA-256 and
SHA-512, and against every adversary that makes at most `qh` oracle queries and `qs` signing
queries, the random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_sha2_128f (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_sha2_128f ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_sha2_128f ctx =
      (romScheme_sha2_128f ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) ∧
    strongUnforgeableAdvantage sha2Runtime adv ≤ sha2Bound SLHDSA_SHA2_128f.validatedParams qh qs +
      3 / (256 ^ SLHDSA_SHA2_128f.validatedParams.params.n : ℕ) :=
  ⟨crateScheme_sha2_128f_eq ctx,
    sha2RomWireScheme_bound SLHDSA_SHA2_128f sizes_sha2_128f.n_val ctx adv hadv⟩

end Sha2128f

/-! ## SLH-DSA-SHA2-192s -/

section Sha2192s

open slh_dsa_sha2_192s

/-- The public functions of the crate's SLH-DSA-SHA2-192s: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_sha2_192s : Api 24#usize 48#usize 16224#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify

/-- The crate's SLH-DSA-SHA2-192s as a signature scheme, for a fixed context, on messages of fewer
than `2 ^ 59 - 257` bytes. -/
noncomputable abbrev crateScheme_sha2_192s (ctx : PureContext) :=
  api_sha2_192s.byteScheme SLHDSA_SHA2_192s.validatedParams (sha2RomHashes _) sizes_sha2_192s.n_val
    (Subtype.val : ShortSlice → Slice Std.U8) ctx

/-- VCVio's random-oracle SLH-DSA-SHA2-192s in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_sha2_192s (ctx : PureContext) :=
  sha2RomWireScheme SLHDSA_SHA2_192s.validatedParams sizes_sha2_192s.n_val ctx

/-- **The crate's SLH-DSA-SHA2-192s, as a signature scheme, is the random-oracle scheme with every
query answered by SHA-256 and SHA-512**, for every context. -/
theorem crateScheme_sha2_192s_eq (ctx : PureContext) :
    crateScheme_sha2_192s ctx =
      (romScheme_sha2_192s ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) :=
  Api.sha2Scheme_eq SLHDSA_SHA2_192s.validatedParams api_sha2_192s refines_sha2_192s
    refinesSecret_sha2_192s sizes_sha2_192s PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes ctx
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m => show _ < 2 ^ 59 by have := m.2; omega) (by decide) (by decide) (by decide)
    (SignerPrivateKeyArrayU816224PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig1479175124ArrayU816224
      streamRng) () (fun _ => rfl)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_sha2_192s a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_sha2_192s
    (fun key m c _ _ _ _ h hm => sign_sha2_192s key m c streamRng h hm)
    (fun pk m sig c hm => verify_sha2_192s pk m sig c hm)

/-- **The strong unforgeability of the crate's SLH-DSA-SHA2-192s**, with SHA-256 and SHA-512 as
random oracles: the crate's scheme is `romScheme_sha2_192s` with every query answered by SHA-256 and
SHA-512, and against every adversary that makes at most `qh` oracle queries and `qs` signing
queries, the random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_sha2_192s (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_sha2_192s ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_sha2_192s ctx =
      (romScheme_sha2_192s ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) ∧
    strongUnforgeableAdvantage sha2Runtime adv ≤ sha2Bound SLHDSA_SHA2_192s.validatedParams qh qs +
      3 / (256 ^ SLHDSA_SHA2_192s.validatedParams.params.n : ℕ) :=
  ⟨crateScheme_sha2_192s_eq ctx,
    sha2RomWireScheme_bound SLHDSA_SHA2_192s sizes_sha2_192s.n_val ctx adv hadv⟩

end Sha2192s

/-! ## SLH-DSA-SHA2-192f -/

section Sha2192f

open slh_dsa_sha2_192f

/-- The public functions of the crate's SLH-DSA-SHA2-192f: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_sha2_192f : Api 24#usize 48#usize 35664#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify

/-- The crate's SLH-DSA-SHA2-192f as a signature scheme, for a fixed context, on messages of fewer
than `2 ^ 59 - 257` bytes. -/
noncomputable abbrev crateScheme_sha2_192f (ctx : PureContext) :=
  api_sha2_192f.byteScheme SLHDSA_SHA2_192f.validatedParams (sha2RomHashes _) sizes_sha2_192f.n_val
    (Subtype.val : ShortSlice → Slice Std.U8) ctx

/-- VCVio's random-oracle SLH-DSA-SHA2-192f in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_sha2_192f (ctx : PureContext) :=
  sha2RomWireScheme SLHDSA_SHA2_192f.validatedParams sizes_sha2_192f.n_val ctx

/-- **The crate's SLH-DSA-SHA2-192f, as a signature scheme, is the random-oracle scheme with every
query answered by SHA-256 and SHA-512**, for every context. -/
theorem crateScheme_sha2_192f_eq (ctx : PureContext) :
    crateScheme_sha2_192f ctx =
      (romScheme_sha2_192f ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) :=
  Api.sha2Scheme_eq SLHDSA_SHA2_192f.validatedParams api_sha2_192f refines_sha2_192f
    refinesSecret_sha2_192f sizes_sha2_192f PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes ctx
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m => show _ < 2 ^ 59 by have := m.2; omega) (by decide) (by decide) (by decide)
    (SignerPrivateKeyArrayU835664PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig8223335124ArrayU835664
      streamRng) () (fun _ => rfl)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_sha2_192f a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_sha2_192f
    (fun key m c _ _ _ _ h hm => sign_sha2_192f key m c streamRng h hm)
    (fun pk m sig c hm => verify_sha2_192f pk m sig c hm)

/-- **The strong unforgeability of the crate's SLH-DSA-SHA2-192f**, with SHA-256 and SHA-512 as
random oracles: the crate's scheme is `romScheme_sha2_192f` with every query answered by SHA-256 and
SHA-512, and against every adversary that makes at most `qh` oracle queries and `qs` signing
queries, the random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_sha2_192f (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_sha2_192f ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_sha2_192f ctx =
      (romScheme_sha2_192f ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) ∧
    strongUnforgeableAdvantage sha2Runtime adv ≤ sha2Bound SLHDSA_SHA2_192f.validatedParams qh qs +
      3 / (256 ^ SLHDSA_SHA2_192f.validatedParams.params.n : ℕ) :=
  ⟨crateScheme_sha2_192f_eq ctx,
    sha2RomWireScheme_bound SLHDSA_SHA2_192f sizes_sha2_192f.n_val ctx adv hadv⟩

end Sha2192f

/-! ## SLH-DSA-SHA2-256s -/

section Sha2256s

open slh_dsa_sha2_256s

/-- The public functions of the crate's SLH-DSA-SHA2-256s: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_sha2_256s : Api 32#usize 64#usize 29792#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify

/-- The crate's SLH-DSA-SHA2-256s as a signature scheme, for a fixed context, on messages of fewer
than `2 ^ 59 - 257` bytes. -/
noncomputable abbrev crateScheme_sha2_256s (ctx : PureContext) :=
  api_sha2_256s.byteScheme SLHDSA_SHA2_256s.validatedParams (sha2RomHashes _) sizes_sha2_256s.n_val
    (Subtype.val : ShortSlice → Slice Std.U8) ctx

/-- VCVio's random-oracle SLH-DSA-SHA2-256s in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_sha2_256s (ctx : PureContext) :=
  sha2RomWireScheme SLHDSA_SHA2_256s.validatedParams sizes_sha2_256s.n_val ctx

/-- **The crate's SLH-DSA-SHA2-256s, as a signature scheme, is the random-oracle scheme with every
query answered by SHA-256 and SHA-512**, for every context. -/
theorem crateScheme_sha2_256s_eq (ctx : PureContext) :
    crateScheme_sha2_256s ctx =
      (romScheme_sha2_256s ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) :=
  Api.sha2Scheme_eq SLHDSA_SHA2_256s.validatedParams api_sha2_256s refines_sha2_256s
    refinesSecret_sha2_256s sizes_sha2_256s PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes ctx
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m => show _ < 2 ^ 59 by have := m.2; omega) (by decide) (by decide) (by decide)
    (SignerPrivateKeyArrayU829792PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig1488226732ArrayU829792
      streamRng) () (fun _ => rfl)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_sha2_256s a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_sha2_256s
    (fun key m c _ _ _ _ h hm => sign_sha2_256s key m c streamRng h hm)
    (fun pk m sig c hm => verify_sha2_256s pk m sig c hm)

/-- **The strong unforgeability of the crate's SLH-DSA-SHA2-256s**, with SHA-256 and SHA-512 as
random oracles: the crate's scheme is `romScheme_sha2_256s` with every query answered by SHA-256 and
SHA-512, and against every adversary that makes at most `qh` oracle queries and `qs` signing
queries, the random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_sha2_256s (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_sha2_256s ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_sha2_256s ctx =
      (romScheme_sha2_256s ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) ∧
    strongUnforgeableAdvantage sha2Runtime adv ≤ sha2Bound SLHDSA_SHA2_256s.validatedParams qh qs +
      3 / (256 ^ SLHDSA_SHA2_256s.validatedParams.params.n : ℕ) :=
  ⟨crateScheme_sha2_256s_eq ctx,
    sha2RomWireScheme_bound SLHDSA_SHA2_256s sizes_sha2_256s.n_val ctx adv hadv⟩

end Sha2256s

/-! ## SLH-DSA-SHA2-256f -/

section Sha2256f

open slh_dsa_sha2_256f

/-- The public functions of the crate's SLH-DSA-SHA2-256f: key generation from seeds, the bytes of
a public key, reading a public key, signing with a generator, and verification. -/
def api_sha2_256f : Api 32#usize 64#usize 49856#usize PublicKey where
  keygen := KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes := PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey := PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign key rng m ctx hedged :=
    PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng streamRng key rng m
      ctx hedged
  verify := PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify

/-- The crate's SLH-DSA-SHA2-256f as a signature scheme, for a fixed context, on messages of fewer
than `2 ^ 59 - 257` bytes. -/
noncomputable abbrev crateScheme_sha2_256f (ctx : PureContext) :=
  api_sha2_256f.byteScheme SLHDSA_SHA2_256f.validatedParams (sha2RomHashes _) sizes_sha2_256f.n_val
    (Subtype.val : ShortSlice → Slice Std.U8) ctx

/-- VCVio's random-oracle SLH-DSA-SHA2-256f in the crate's formats, for a fixed context. -/
noncomputable abbrev romScheme_sha2_256f (ctx : PureContext) :=
  sha2RomWireScheme SLHDSA_SHA2_256f.validatedParams sizes_sha2_256f.n_val ctx

/-- **The crate's SLH-DSA-SHA2-256f, as a signature scheme, is the random-oracle scheme with every
query answered by SHA-256 and SHA-512**, for every context. -/
theorem crateScheme_sha2_256f_eq (ctx : PureContext) :
    crateScheme_sha2_256f ctx =
      (romScheme_sha2_256f ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) :=
  Api.sha2Scheme_eq SLHDSA_SHA2_256f.validatedParams api_sha2_256f refines_sha2_256f
    refinesSecret_sha2_256f sizes_sha2_256f PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes ctx
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m => show _ < 2 ^ 59 by have := m.2; omega) (by decide) (by decide) (by decide)
    (SignerPrivateKeyArrayU849856PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig9174356732ArrayU849856
      streamRng) () (fun _ => rfl)
    (fun a b c => by
      obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := keygen_sha2_256f a b c
      exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄⟩)
    private_key_into_bytes_sha2_256f
    (fun key m c _ _ _ _ h hm => sign_sha2_256f key m c streamRng h hm)
    (fun pk m sig c hm => verify_sha2_256f pk m sig c hm)

/-- **The strong unforgeability of the crate's SLH-DSA-SHA2-256f**, with SHA-256 and SHA-512 as
random oracles: the crate's scheme is `romScheme_sha2_256f` with every query answered by SHA-256 and
SHA-512, and against every adversary that makes at most `qh` oracle queries and `qs` signing
queries, the random-oracle scheme's strong unforgeability advantage is at most VCVio's bound. -/
theorem unforgeable_sha2_256f (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romScheme_sha2_256f ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    crateScheme_sha2_256f ctx =
      (romScheme_sha2_256f ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) ∧
    strongUnforgeableAdvantage sha2Runtime adv ≤ sha2Bound SLHDSA_SHA2_256f.validatedParams qh qs +
      3 / (256 ^ SLHDSA_SHA2_256f.validatedParams.params.n : ℕ) :=
  ⟨crateScheme_sha2_256f_eq ctx,
    sha2RomWireScheme_bound SLHDSA_SHA2_256f sizes_sha2_256f.n_val ctx adv hadv⟩

end Sha2256f

end Bridge.SlhDsa
