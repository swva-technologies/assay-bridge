# API surface

Headline declarations and their status. A pull request that adds, removes or changes the statement
of a headline declaration updates this table and `scripts/HeadlineStatements.lean` in the same diff.

**Status vocabulary**, as in Assay:

- **Proved**: no hypotheses beyond the theorem's explicit arguments and type-class context.
- **Proved under assumption**: carries a named hypothesis. Every citation names it.
- **Tested**: executable code checked by `lake exe translation_tests` or `acvp_tests`; not a theorem.

A proved theorem here is about the Lean translation of a crate. What it relies on besides Lean is
in [`PLAN.md` § 8](PLAN.md#8-trusted-base-and-assumptions).

The tables of the crates are about the translation of a build with overflow checks and debug
assertions. That a call returns therefore also says that no integer operation overflows and that no
debug assertion fails. [The release build](#the-release-build), which compiles neither, returns the
same values.

## `libcrux-sha3` 0.0.13, portable

| Rust function | Lean statement | Status |
|---|---|---|
| `generic_keccak::KeccakState::<1, u64>::keccakf1600` | `Bridge.Keccak.lanes_keccakf1600`, `Bridge.Keccak.keccakf1600_eq_f1600` (`Bridge/Keccak/Permutation.lean`): on every state the call returns, and the result is `VCVio.Algorithms.Keccak.f1600` of the lanes | Proved |
| `portable::sha224`, `sha256`, `sha384`, `sha512` | `Bridge.Keccak.sha224_eq`, `sha256_eq`, `sha384_eq`, `sha512_eq` (`Bridge/Keccak/Hash.lean`): on every message, and a digest buffer of 28, 32, 48 or 64 bytes, the call returns and the digest is `VCVio.Algorithms.Keccak.sha3Digest224`, `sha3Digest256`, `sha3Digest384` or `sha3Digest512` of the message | Proved |
| `portable::shake128`, `shake256` | `Bridge.Keccak.shake128_eq`, `shake256_eq` (`Bridge/Keccak/Hash.lean`): on every message and output buffer, the call returns and fills the buffer with that many bytes of `VCVio.Algorithms.Keccak.shake128` or `shake256` | Proved |
| `generic_keccak::portable::keccak1` | `Bridge.Keccak.keccak1_eq`: the sponge for any rate of 8 to 200 bytes that is a multiple of 8, and any padding byte | Proved |
| `portable::incremental::Shake256Xof`: `new`, `absorb`, `absorb_final`, `squeeze` | `Bridge.Keccak.shake256Xof_new_eq`, `shake256Xof_absorb_eq`, `shake256Xof_finish_eq` (`Bridge/Keccak/Xof.lean`): `new` has absorbed nothing, each `absorb` appends the bytes of its slice, and `absorb_final` with no bytes followed by one `squeeze` fills the buffer with VCVio's SHAKE256 of everything absorbed. The general forms `xof_absorb_eq`, `xof_absorb_final_eq` and `xof_squeeze_eq` hold for every rate | Proved |

"Every message" means every slice, so at most `usize::MAX` bytes. The theorems hold for 32-bit and
64-bit `usize`. The caller's old buffer contents do not affect the result.

## `libcrux-sha2` 0.0.11 with our changes

The changes write HACL\*'s unrolled loops as loops and, on x86_64, add SHA-256 compression with the
SHA extensions (`translation/libcrux-sha2/source.patch`). The intrinsics it calls are the models of
`Bridge/X86/Intrinsics.lean`, transcribed from Intel's pseudocode and tested against the processor
(`scripts/check_intrinsics.sh`). Whether the processor has the extensions (`shani::available`) is
an opaque constant in Lean, so the statements below hold on both branches.

| Rust function | Lean statement | Status |
|---|---|---|
| `sha256` | `Bridge.Sha2.sha256_eq` (`Bridge/Sha2/Sha256.lean`): on every message of fewer than `2^32` bytes, the call returns a digest whose bytes are `VCVio.Algorithms.Sha2.sha256` of the message | Proved |
| `sha512` | `Bridge.Sha2.sha512_eq` (`Bridge/Sha2/Sha512.lean`): the same with `VCVio.Algorithms.Sha2.sha512` | Proved |
| `hacl::sha256_update`, `sha512_update` (the compression functions) | `Bridge.Sha2.update_eq` (`Bridge/Sha2/ShaNi.lean`), `update_eq64` (`Bridge/Sha2/Compress512.lean`): one block, VCVio's compression function, whichever compression `sha256_update` runs | Proved |
| `hacl::sha256_update_portable` | `Bridge.Sha2.update_portable_eq` (`Bridge/Sha2/Compress256.lean`): one block, VCVio's compression function | Proved |
| `shani::sha256_update` (SHA-NI, x86_64) | `Bridge.Sha2.ShaNi.shani_update_eq` (`Bridge/Sha2/ShaNi.lean`): one block, VCVio's compression function, with the models of the eight intrinsics | Proved |
| `_mm_sha256rnds2_epu32`, `_mm_sha256msg1_epu32`, `_mm_sha256msg2_epu32` | `Bridge.Sha2.ShaNi.rnds2_eq`, `msg1_eq`, `msg2_eq`, `schedule_eq` (`Bridge/Sha2/ShaNiRounds.lean`): on the models, two rounds of FIPS 180-4 and the next four words of the message schedule | Proved |
| `impl_hacl::Sha256` and `Sha512`: `new`, `update`, `finish` (HACL\*'s streaming API) | `Bridge.Sha2.new256_eq`, `update256_eq`, `finish256_eq` (`Bridge/Sha2/Stream256.lean`) and `new512_eq`, `update512_eq`, `finish512_eq` (`Bridge/Sha2/Stream512.lean`): `new` has absorbed nothing, each `update` with fewer than `2^32` bytes appends them, and `finish` returns VCVio's SHA-256 or SHA-512 of everything absorbed, as long as the total stays below `2^61` bytes | Proved |

The crate stores the message length in 32 bits and panics on a message of `2^32` bytes or more.
Its streaming `update` takes at most `2^32 - 1` bytes per call, and once the total would pass
`2^61 - 1` bytes it returns an error code that `impl_hacl` ignores, so the bytes are silently left
out. The streaming theorems therefore require a total below `2^61` bytes (`2^64 - 1` would do for
SHA-512; one bound serves both).

## `fips205` 0.5.0, SHAKE parameter sets

Version 0.5.0 with the changes in [our fork](https://github.com/swva-technologies/fips205/compare/9199add82e2b647c908e416c4c7ece2c92112ae2...a1fa403a9ac0b11e5ffa44352d159612c5f15a85).
"Each set" is SLH-DSA-SHAKE-128s, 128f, 192s, 192f, 256s and
256f. The crate hashes through `libcrux-sha3`'s `Shake256Xof`, which is translated and proved with
it, so no hash function is assumed. The tests run NIST's ACVP vectors for FIPS 205 on the
translation: most of them with VCVio's hash functions in the crate's hash trait, because executing
the translated hash code is 30 to 80 times slower, and a sample end to end with the translated hash
code (`tests/AcvpTests.lean`).

**Random generators.** A theorem about a function that takes a generator holds for every generator.
Its hypothesis `Bridge.SlhDsa.Fills` says that a call of `try_fill_bytes` succeeds and which bytes it
returns. `Bridge.SlhDsa.streamRng_fills` proves it for a generator that reads a sequence of bytes.

**Pre-hash strength.** FIPS 205 § 10.2 wants a digest of at least `2 n` bytes. The crate's
documentation leaves this to the caller, and `hash_sign` and `hash_verify` accept shorter ones.
VCVio's `Prehash.verify` adds this check; on hash functions that pass it, it is the same function
(`Bridge.SlhDsa.prehash_verify_eq`).

| Rust function | Lean statement, or what is tested | Status |
|---|---|---|
| `PublicKey::try_from_bytes` and `verify`, for each set | `Bridge.SlhDsa.verify_shake_128s`, `verify_shake_128f`, `verify_shake_192s`, `verify_shake_192f`, `verify_shake_256s`, `verify_shake_256f` (`Bridge/SlhDsa/Fips205.lean`): on every public key, message, signature and context, both calls return, and the verdict is that of VCVio's strict decoders followed by `SLHDSA.External.verifyPure` on `approvedPrimitives` | Proved |
| `slh::slh_verify_internal`, for any const generics within `Bridge.SlhDsa.Sizes` | `Bridge.SlhDsa.slh_verify_internal_eq` (`Bridge/SlhDsa/Verify.lean`): for any hash functions that compute the model's primitives (`Bridge.SlhDsa.Refines`), the call returns the verdict of `SLHDSA.GeneralScheme.verifyInternal` on every message whose length satisfies the bound `Refines.msgOk` (every message for SHAKE) | Proved under assumption: `Refines`, which `Bridge.SlhDsa.shakeRefines` proves for SHAKE and `sha2Cat1Refines`, `sha2Cat35Refines` for SHA-2 |
| `KG::keygen_from_seed` and `try_keygen_with_rng`, for each set | `Bridge.SlhDsa.keygen_shake_128s` and its five siblings (`Bridge/SlhDsa/Fips205Sign.lean`): on every three seeds, the call returns, and the bytes of both keys are those of `SLHDSA.GeneralScheme.keygenInternal`. `try_keygen_with_rng` returns the same keys if the generator returns those seeds | Proved |
| `PrivateKey::try_sign_with_rng`, for each set | `Bridge.SlhDsa.sign_shake_128s` and siblings: on every private key, message and context, the call returns the signature of `SLHDSA.External.signPureDeterministic`, or of `signPureWithRandomizer` with the bytes that the generator returns. It returns an error exactly if the context is longer than 255 bytes | Proved |
| `PrivateKey::try_hash_sign_with_rng`, for each set | `Bridge.SlhDsa.hash_sign_shake_128s` and siblings: on every digest and hash identifier, the call returns the model's signature, or an error if the context is too long or `Bridge.SlhDsa.preHashAccepts` rejects them. For the digest of a message under one of the model's twelve hash functions, this is `signPrehashWithDescriptorAndRandomizer`, or its deterministic variant (`modelSignDigest_eq`) | Proved |
| `PublicKey::hash_verify`, for each set | `Bridge.SlhDsa.hash_verify_shake_128s` and siblings: the same for the verdict, with `verifyPrehashWithDescriptor` (`modelVerifyDigest_eq`) | Proved |
| `into_bytes` and `try_from_bytes` of both keys, `get_public_key`, for each set | `Bridge.SlhDsa.public_key_shake_128s`, `private_key_shake_128s`, `get_public_key_shake_128s` and siblings: a public key is read back from its bytes; a private key is read exactly if its public root is that of its seeds in the model; the public key is the last `2 n` bytes of the private key | Proved |
| `slh::slh_keygen_internal`, `slh_sign_internal`, for any const generics within `Bridge.SlhDsa.Sizes` | `Bridge.SlhDsa.slh_keygen_internal_eq`, `slh_sign_internal_eq` (`Bridge/SlhDsa/Sign.lean`): for any hash functions that compute the model's primitives, the calls return the results of `SLHDSA.GeneralScheme.keygenInternal` and `signInternal`, signing on messages within `Refines.msgOk` | Proved under assumption: `Refines` and `RefinesSecret`, which `shakeRefines` and `shakeRefinesSecret` prove for SHAKE, and `sha2Cat1Refines`, `sha2Cat35Refines` and their `RefinesSecret` for SHA-2 |
| `hashers::shake::shake256` (the call into `libcrux-sha3`) | `Bridge.SlhDsa.shake256_eq` (`Bridge/SlhDsa/Shake.lean`): the output buffer holds VCVio's SHAKE256 of the joined parts | Proved |
| `slh::slh_keygen_with_rng`, `slh_sign_with_rng`, if the generator fails | `Bridge.SlhDsa.slh_keygen_with_rng_fails`, `slh_sign_with_rng_fails` (`Bridge/SlhDsa/Random.lean`): the call returns an error. Not restated for each set | Proved |
| The public functions of each set, together | `Bridge.SlhDsa.isAssayModel_shake_128s` and its five siblings (`Bridge/SlhDsa/Fips205Assay.lean`): they return on every input, and compute `SlhDsa.keygen`, `SlhDsa.sign` and `SlhDsa.verify` of [assay-slhdsa](https://github.com/swva-technologies/assay-slhdsa), with pure framing for `try_sign_with_rng` and `verify`, and with pre-hash framing for `try_hash_sign_with_rng` and `hash_verify` on the digest of a message under one of the model's twelve hash functions | Proved |
| Signing, then verifying, for each set | `Bridge.SlhDsa.IsAssayModel.verify_sign` (`Bridge/SlhDsa/AssayApi.lean`): for all seeds, messages and contexts of at most 255 bytes, deterministic or with the randomizer that a generator returns, the crate accepts the signature that it makes. This is assay-slhdsa's `SlhDsa.verify_sign` | Proved |
| The crate's public functions of each set as a signature scheme (`Bridge.SlhDsa.Api.scheme`: `keygen_from_seed` on uniform seeds, hedged `try_sign_with_rng` with a fixed context, `try_from_bytes` and `verify`) | `Bridge.SlhDsa.crateScheme_shake_128s_eq` and siblings (`Bridge/SlhDsa/Fips205Security.lean`): the scheme is VCVio's random-oracle SLH-DSA in the crate's formats (`Bridge.SlhDsa.romWireScheme`) with every query answered by SHAKE256 | Proved |
| The same, unforgeability | `Bridge.SlhDsa.unforgeable_shake_128s` and siblings: the equation above, and VCVio's bound on the strong unforgeability advantage against the random-oracle scheme, for adversaries with at most `qh` oracle and `qs` signing queries. That the bound carries over to SHAKE256 is the random-oracle heuristic, which no theorem proves; `docs/PLAN.md` § 7 says what may be claimed | Proved (the equation); the bound is about the random oracle |
| `slh::slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` under a random oracle | `Bridge.SlhDsa.keygen_answeredScheme`, `sign_answeredScheme`, `verify_answeredScheme` (`Bridge/SlhDsa/RandomOracle.lean`): VCVio's `SLHDSA.Security.romScheme` with each query answered by any hash functions that satisfy `Refines` and `RefinesSecret` runs the crate's internal functions with them, signing and verifying on messages within `Refines.msgOk` | Proved under assumption: `Refines`, `RefinesSecret` and VCVio's `hprf` |

## `fips205` 0.5.0, SHA-2 parameter sets

The same version and changes. "Each set" is SLH-DSA-SHA2-128s, 128f, 192s, 192f, 256s and 256f.
The proofs about byte strings, keys and the public functions hold for any family of hash functions
on byte strings (`Bridge.SlhDsa.ByteHashes`), so they are shared with the SHAKE sets. The crate
hashes through `libcrux-sha2`'s streaming `Sha256` and `Sha512`, translated and proved with it.

**Message bound.** Because that code drops input past `2^61 - 1` bytes, the theorems about signing
and verification take a message of fewer than `2^59 - 257` bytes, which leaves room for the
context, its two header bytes and what `H_msg` and `PRF_msg` hash besides the message. Inside the
proofs the bound is `Bridge.SlhDsa.Refines.msgOk`, which is `True` for SHAKE. The theorems about
key generation, keys and the pre-hash variants have no bound, since their inputs are short.

The tests run NIST's ACVP vectors on the translation, in the same two ways as for SHAKE.

| Rust function | Lean statement | Status |
|---|---|---|
| `PublicKey::try_from_bytes` and `verify`, for each set | `Bridge.SlhDsa.verify_sha2_128s` and its five siblings (`Bridge/SlhDsa/Fips205Sha2.lean`): as for SHAKE, on messages of fewer than `2^59 - 257` bytes | Proved |
| `KG::keygen_from_seed`, `try_keygen_with_rng`, `PrivateKey::try_sign_with_rng`, `try_hash_sign_with_rng`, `PublicKey::hash_verify`, `into_bytes`, `try_from_bytes`, `get_public_key`, for each set | `Bridge.SlhDsa.keygen_sha2_128s`, `sign_sha2_128s`, `hash_sign_sha2_128s`, `hash_verify_sha2_128s`, `public_key_sha2_128s`, `private_key_sha2_128s`, `get_public_key_sha2_128s` and their siblings (`Bridge/SlhDsa/Fips205Sha2Sign.lean`): as for SHAKE; signing takes a message of fewer than `2^59 - 257` bytes | Proved |
| `hashers::sha2_cat_1` and `hashers::sha2_cat_3_5`: `f`, `h`, `t_l`, `prf`, `prf_msg`, `h_msg` | `Bridge.SlhDsa.sha2Cat1Refines`, `sha2Cat35Refines`, `sha2Cat1RefinesSecret`, `sha2Cat35RefinesSecret` (`Bridge/SlhDsa/Sha2.lean`): on the addresses of the model's domain, the functions compute `sha2Primitives`. Categories 3 and 5 need `T_l` on lists of more than one node, which holds for every set. `h_msg` and `prf_msg` are covered on messages of fewer than `2^59` bytes (`msgOk`) | Proved |
| `hashers::sha2_cat_1::hmac_sha_256`, `sha2_cat_3_5::hmac_sha_512` | `Bridge.SlhDsa.sha2_cat_1_hmac_sha_256_eq`, `sha2_cat_3_5_hmac_sha_512_eq`: for a key of at most one block and fewer than `2^60` bytes of input, VCVio's `hmacSha256` and `hmacSha512` | Proved |
| `hashers::sha2_cat_1::mgf1`, `sha2_cat_3_5::mgf1` | `Bridge.SlhDsa.sha2_cat_1_mgf1_eq`, `sha2_cat_3_5_mgf1_eq`: for an output of fewer than `2^31` bytes and a seed of fewer than `2^60`, the first bytes of VCVio's `mgf1` and `mgf1Sha512` | Proved |
| `hashers::sha2_cat_1::sha2_256`, `sha2_cat_3_5::sha2_256`, `sha2_512` (the calls into `libcrux-sha2`) | `Bridge.SlhDsa.sha2_cat_1_sha2_256_eq`, `sha2_cat_3_5_sha2_256_eq`, `sha2_cat_3_5_sha2_512_eq` (`Bridge/SlhDsa/Sha2Stream.lean`): on fewer than `2^61` bytes in all, the output buffer holds the first bytes of VCVio's SHA-256 or SHA-512 of the joined parts | Proved |

| The public functions of each set, together | `Bridge.SlhDsa.isAssayModel_sha2_128s` and its five siblings (`Bridge/SlhDsa/Fips205Assay.lean`): they return on every input with messages of fewer than `2^59 - 257` bytes, and compute `SlhDsa.keygen`, `SlhDsa.sign` and `SlhDsa.verify` of [assay-slhdsa](https://github.com/swva-technologies/assay-slhdsa), with pure framing for `try_sign_with_rng` and `verify`, and with pre-hash framing for `try_hash_sign_with_rng` and `hash_verify` on the digest of a message under one of the model's twelve hash functions | Proved |
| Signing, then verifying, for each set | `Bridge.SlhDsa.IsAssayModel.verify_sign` (`Bridge/SlhDsa/AssayApi.lean`): for all seeds, messages of fewer than `2^59 - 257` bytes and contexts of at most 255 bytes, deterministic or with the randomizer that a generator returns, the crate accepts the signature that it makes. This is assay-slhdsa's `SlhDsa.verify_sign` | Proved |
| The crate's public functions of each set as a signature scheme (`Bridge.SlhDsa.Api.byteScheme`: `keygen_from_seed` on uniform seeds, hedged `try_sign_with_rng` with a fixed context, `try_from_bytes` and `verify`, on messages of fewer than `2^59 - 257` bytes) | `Bridge.SlhDsa.crateScheme_sha2_128s_eq` and siblings (`Bridge/SlhDsa/Fips205Sha2Security.lean`): the scheme is VCVio's random-oracle SLH-DSA for SHA-2 (`SLHDSA.Security.sha2RomScheme`, SHA-256 and SHA-512 as random oracles) in the crate's formats (`Bridge.SlhDsa.sha2RomWireScheme`), with every query answered by VCVio's SHA-256 and SHA-512 (`sha2Answer`) | Proved |
| The same, unforgeability | `Bridge.SlhDsa.unforgeable_sha2_128s` and siblings: the equation above, and VCVio's bound (`sha2StrongAdvantage_le_sha2Bound_validatedParams`): against adversaries with at most `qh` oracle and `qs` signing queries, the strong unforgeability advantage against the random-oracle scheme is at most `securityBound + sha2BadBound + 3 / 256^n`. That the bound carries over to SHA-256 and SHA-512 is the random-oracle heuristic, which no theorem proves and which hides Merkle–Damgård attacks such as length extension; `docs/PLAN.md` § 8d says what may be claimed | Proved (the equation); the bound is about the random oracles |
| `Bridge.SlhDsa.sha2RomHashes` (the model's SHA-2 primitives, `sha2RomPrimitives`, as a byte family) | `Bridge.SlhDsa.keygenBytes_sha2Rom`, `signBytes_sha2Rom`, `verifyBytes_sha2Rom` (`Bridge/SlhDsa/Sha2Rom.lean`): the model on byte strings returns the same with these primitives as with the checked ones of the crate (`sha2Hashes`), which differ only in the secret-key `PRF` off the addresses of `InDomain` | Proved |

## `libcrux-ml-kem` 0.0.13, portable

Translated in both builds, **Proved** equal to the model, and **Tested** (`lake exe mlkem_tests`):
the portable `generate_key_pair`, `encapsulate`, `decapsulate`, `validate_public_key` and
`validate_private_key` of `mlkem512`, `mlkem768` and `mlkem1024` reproduce all of NIST's ACVP
vectors for ML-KEM, and so does the model. Both builds also agree with the compiled crate, its
portable code and the code it picks for the processor, on random and modified inputs
(`scripts/check_differential.sh`). The hash functions are the translated `libcrux-sha3`,
proved too, so no hash function is modelled. The one hypothesis, for key generation, encapsulation
and decapsulation, is `matrixWithin params limit ρ`: rejection sampling ends within `limit` rounds
for every entry of the matrix of the seed `ρ`. FIPS 203's loop has no bound and the crate's loop
runs until it has 256 coefficients, so without the hypothesis the crate would not return.

| Declaration | Content | Status |
|---|---|---|
| `Bridge.MlKem.keygen`, `encaps`, `decaps`, `checkEk`, `checkDk` (`Bridge/MlKem/Model.lean`) | FIPS 203's ML-KEM on byte strings, built on VCVio's `MLKEM` specification, with `Bridge.MlKem.primitives`: SHA-3 and SHAKE from VCVio's Keccak, and `SampleNTT` reading as much SHAKE128 output as it needs | Definitions |
| `Bridge.MlKem.sampleNTT_eq`, `keygen_within`, `encaps_within`, `decaps_within` | the model with `SampleNTT` stopped after `limit` iterations (`primitivesWithin`) returns the same, whenever that limit suffices for the matrix (`matrixWithin`) | Proved |
| `mlkemN::portable::generate_key_pair`, for N = 512, 768, 1024 | `Bridge.MlKem.generate_key_pair_512` and its two siblings (`Bridge/MlKem/Fips203.lean`): on every 64 bytes `d ‖ z` whose matrix seed satisfies `matrixWithin`, the crate returns a key pair whose bytes are `keygen (primitives mlkemN) d z` | Proved |
| `mlkemN::portable::encapsulate` | `Bridge.MlKem.encapsulate_512` and siblings: on every public key whose seed satisfies `matrixWithin` and every 32 bytes `m`, the ciphertext and shared secret are those of `encaps (primitives mlkemN) ek m`; the key is not checked first, as in the crate | Proved |
| `mlkemN::portable::decapsulate` | `Bridge.MlKem.decapsulate_512` and siblings: on every private key whose public seed satisfies `matrixWithin` and every ciphertext, the shared secret is `decaps (primitives mlkemN) dk c`, implicit rejection included | Proved |
| `mlkemN::portable::validate_public_key`, `validate_private_key` | `Bridge.MlKem.validate_public_key_512`, `validate_private_key_512` and siblings: on every input, `checkEk` and `checkDk` | Proved |
| The same functions in the release build | `Bridge.MlKem.release_generate_key_pair_512` and the other fourteen (`Bridge/MlKem/Release.lean`), with the same hypotheses | Proved |
| `ind_cca::generate_keypair`, `encapsulate`, `decapsulate`, `validate_public_key`, `validate_private_key` for any parameters | `Bridge.MlKem.generate_keypair_cca_spec`, `encapsulate_cca_spec`, `decapsulate_cca_spec`, `validate_public_key_spec`, `validate_private_key_spec` (`Bridge/MlKem/IndCca.lean`), with `keygen_eq`, `encaps_eq`, `decaps_eq`, `checkEk_eq`, `checkDk_eq` (`Bridge/MlKem/Kem.lean`) relating their bytes to the model | Proved |

## Lean-sha256 and lean-boot's signature check

Not translated from Rust: [Lean-sha256](https://github.com/swva-technologies/lean-sha256) (the
SHA-256 that Odo and lean-boot link) and [lean-boot](https://github.com/swva-technologies/lean-boot)
(a UEFI firmware that checks SLH-DSA-SHA2-128s signatures) are written and proved in Lean apart from
VCVio, with their own specifications. The theorems below say that those specifications are VCVio's
functions, so that each project's proofs and VCVio's check each other. Both are required at pinned
commits in `lakefile.lean`; only their specifications are imported.

| Specification | Lean statement | Status |
|---|---|---|
| `LeanSha256.Spec.digest` | `Bridge.Sha2.sha256_eq_digest` (`Bridge/Sha2/Lean256.lean`): on every message, the bytes of VCVio's `sha256` | Proved |
| `LeanBoot.Spec.SlhDsa.verify` | `Bridge.SlhDsa.LeanBoot.leanBoot_verify_eq` (`Bridge/SlhDsa/LeanBoot.lean`): on every public key, signature and message, VCVio's strict decoders followed by `SLHDSA.GeneralScheme.verifyInternal` on the SHA-2 primitives, whatever the secret-key `PRF` that verification never calls. `leanBoot_verify_message_eq`: on a message that starts with a pure context of at most 255 bytes, `slh_verify` in VCVio's model (`Bridge.SlhDsa.modelVerify`) | Proved |
| The same, unforgeability | `Bridge.SlhDsa.LeanBoot.leanBoot_unforgeable`: VCVio's random-oracle scheme for SLH-DSA-SHA2-128s in FIPS 205's formats (`romScheme`) verifies exactly as `LeanBoot.Spec.SlhDsa.verify` once every query is answered by VCVio's SHA-256 and SHA-512, and VCVio's bound holds for it: against adversaries with at most `qh` oracle and `qs` signing queries, the strong unforgeability advantage is at most `sha2Bound + 3 / 256^n`. That the bound carries over to SHA-256 is the random-oracle heuristic, as in [§ 8d of the plan](PLAN.md#8d-security-corollaries-for-the-sha-2-sets) | Proved (the equation); the bound is about the random oracles |

## `libcrux-ml-dsa` 0.0.13, portable

Translated in both builds and **Tested** (`lake exe mldsa_tests`): the portable
`generate_key_pair`, `sign`, `sign_internal`, `sign_pre_hashed_shake128`, `verify`,
`verify_internal` and `verify_pre_hashed_shake128` of `ml_dsa_44`, `ml_dsa_65` and `ml_dsa_87`
reproduce NIST's ACVP vectors for ML-DSA, except those that give `μ` from outside or pre-hash with
a function other than SHAKE128, which the crate does not offer; so does the model. **Proved**
equal to the model for key generation, signing and verification, in both builds, with the hash
functions of the translated `libcrux-sha3`, so no hash function is modelled. The hypotheses: the
rejection samplers that a function runs finish within `3 L` bytes of SHAKE, counting the lanes past
the last entry that the crate samples because it runs four lanes at a time (`keygenLanes`,
`signWithin`, and for verification the matrix and `SampleInBall`); for signing, the secret key's
`s₁` and `s₂` have coefficients in `[-η, η]` (`skInRange`), as every key from key generation has.

| Declaration | Content | Status |
|---|---|---|
| `Bridge.MlDsa.keygen`, `signInternal`, `verifyInternal`, `formatPure`, `formatPreHashShake128` (`Bridge/MlDsa/Model.lean`) | FIPS 204's ML-DSA on byte strings (Algorithms 6 to 8, and the messages `M'` of Algorithms 2 to 5 with SHAKE128), built on VCVio's `MLDSA` specification, with samplers `exact` that read as much SHAKE output as they need and SHAKE from VCVio's Keccak; signing gives up after 814 attempts | Definitions |
| `Bridge.MlDsa.rejNTTPoly_eq`, `rejBoundedPoly_eq`, `sampleInBall_eq`, `expandA_within`, `keygen_within`, `sign_within`, `verify_within` | the samplers stopped after `n` bytes (`within n`) return what the unbounded ones return when they finish; key generation, signing and verification return the same with both when the bytes suffice (`keygenWithin`, `signWithin`, `verifyWithin`) | Proved |
| `ml_dsa_N::portable::generate_key_pair`, for N = 44, 65, 87 | `Bridge.MlDsa.generate_key_pair_44_eq` and its two siblings (`Bridge/MlDsa/Fips204Keygen.lean`): on every 32-byte seed satisfying `keygenLanes`, the key pair's bytes are `keygen exact mldsaN seed` | Proved |
| `ml_dsa_N::portable::sign` | `Bridge.MlDsa.sign44_eq`, `sign65_eq`, `sign87_eq` (`Fips204Sign44.lean` to `Fips204Sign87.lean`): on every secret key in range whose samplers finish, message, context and randomness, the result is `SignsAs`: the crate's error for a context over 255 bytes, otherwise the signature of `signInternal exact` on FIPS 204's `M'`, or `RejectionSamplingError` if signing gives up after 814 attempts | Proved |
| `ml_dsa_N::portable::verify` | `Bridge.MlDsa.verify44_eq`, `verify65_eq`, `verify87_eq` (`Fips204Verify44.lean` to `Fips204Verify87.lean`): on every key, message, context and signature whose samplers finish, the crate's error for a context over 255 bytes, otherwise `Ok` exactly when `verifyInternal exact` accepts | Proved |
| The same functions in the release build | `Bridge.MlDsa.release_generate_key_pair_44` and the other eight (`Bridge/MlDsa/Release.lean`), with the same hypotheses | Proved |

## The release build

The same source translated without overflow checks and debug assertions, as `cargo build --release`
compiles it, is in the namespaces `libcrux_sha3.unchecked`, `libcrux_sha2.unchecked`,
`fips205.unchecked`, `libcrux_ml_kem.unchecked` and `libcrux_ml_dsa.unchecked`.

| Functions | Lean statement | Status |
|---|---|---|
| Every translated function `f` of the five crates that can fail | `f.agrees` (`Bridge/Unchecked/Sha3.lean`, `Sha2.lean`, `Fips205.lean`, `MlKem.lean`, `MlDsa.lean`): whenever `f` returns a value on the build with checks, `unchecked.f` returns the same value on the same arguments. A function that takes a random generator may be given another generator that agrees with the first. The two exceptions are the last loops of `SlhDsaSig::serialize` and `deserialize`, whose types differ between the builds; `loop_dropPosition` relates them inside the theorems about their callers. With the tables above, `unchecked.f` returns the model's bytes. The headline file states this for every public function | Proved |
| The public functions of `fips205`, for each of the twelve sets | `Bridge.Unchecked.unchecked_isAssayModel_shake_128s` and its eleven siblings (`Bridge/Unchecked/Fips205Assay.lean`): the release build's functions are assay-slhdsa's too, in the sense of `Bridge.SlhDsa.isAssayModel_shake_128s` | Proved |
| The public functions of `fips205` as a signature scheme, for each SHAKE set | `Bridge.Unchecked.uncheckedApi_shake_128s_eq` and its five siblings (`Bridge/Unchecked/Security.lean`): the functions that `Bridge.SlhDsa.Api.scheme` is built from are the same in both builds, so the unforgeability statements hold for the release build | Proved |
| The same, for each SHA-2 set | `Bridge.Unchecked.uncheckedScheme_sha2_128s_eq` and its five siblings (`Bridge/Unchecked/Sha2Security.lean`): the release build's functions give the same scheme as `Bridge.SlhDsa.crateScheme_sha2_128s` | Proved |

A build with overflow checks but without debug assertions, or the reverse, is not translated. It
runs a part of the checks of the first build, and a check that passes has no effect.

## Refinement layer

| Declaration | Content | Status |
|---|---|---|
| `Bridge.Refine.rotate_left_ofUInt64` | Rust's `u64::rotate_left` by less than 64 is the two shifts on `UInt64` | Proved |
| `Bridge.Refine.loop_range_eq_foldl`, `loop_range_eq_foldl_of_inv` | a translated `for i in a..b` loop is a `List.foldl` over the indices, without or with an invariant | Proved |
| `Bridge.Refine.from_le_bytes_eq`, `to_le_bytes_val` | Rust's `u64::from_le_bytes` and `to_le_bytes` are the little-endian word of eight bytes and its bytes | Proved |
| `Bridge.Refine.loop_of_states` | a translated loop that passes through a given sequence of states returns what the last one gives | Proved |
| `Bridge.Refine.index_range`, `index_mut_range`, `copy_from_slice_eq` | `&s[a..b]`, `&mut s[a..b]` and `copy_from_slice` succeed inside the bounds, and what they return | Proved |
| `Bridge.Refine.add_eq_ok`, `sub_eq_ok`, `mul_eq_ok` and the shifts in `Bridge/Refine/Checked.lean` | a checked operation that returns gives the wrapped result, and it fits | Proved |
| `Bridge.Refine.loop_map`, `Agrees.loop` | two loops whose bodies agree return the same, up to a map on the result | Proved |
| `Bridge.Refine.slice_from_eq` and the other equations in `Bridge/Refine/Compile.lean` | linear-time versions of ten Aeneas functions on arrays and slices, for compiled code, equal the originals | Proved |
