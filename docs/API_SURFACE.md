# API surface

Headline declarations and their status. A pull request that adds, removes or changes the statement
of a headline declaration updates this table and `scripts/HeadlineStatements.lean` in the same diff.

**Status vocabulary**, as in Assay:

- **Proved**: no hypotheses beyond the theorem's explicit arguments and type-class context.
- **Proved under assumption**: carries a named hypothesis. Every citation names it.
- **Proved for modelled SHAKE256**: no hypotheses, but the crate's call into RustCrypto's `sha3` is
  defined as VCVio's SHAKE256 in `Translated/Fips205/FunsExternal.lean`. Every citation says so.
- **Proved for modelled SHA-256 and SHA-512**: the same, for the crate's calls into RustCrypto's
  `sha2`, defined as VCVio's SHA-256 and SHA-512 in the same file.
- **Tested**: executable code checked by `lake exe translation_tests` or `acvp_tests`; not a theorem.

A proved theorem here is about the Lean translation of a crate. What it relies on besides Lean is
in [`PLAN.md` § 8](PLAN.md#8-trusted-base-and-assumptions).

## `libcrux-sha3` 0.0.13, portable

| Rust function | Lean statement | Status |
|---|---|---|
| `generic_keccak::KeccakState::<1, u64>::keccakf1600` | `Bridge.Keccak.lanes_keccakf1600`, `Bridge.Keccak.keccakf1600_eq_f1600` (`Bridge/Keccak/Permutation.lean`): on every state the call returns, and the result is `VCVio.Algorithms.Keccak.f1600` of the lanes | Proved |
| `portable::sha224`, `sha256`, `sha384`, `sha512` | `Bridge.Keccak.sha224_eq`, `sha256_eq`, `sha384_eq`, `sha512_eq` (`Bridge/Keccak/Hash.lean`): on every message, and a digest buffer of 28, 32, 48 or 64 bytes, the call returns and the digest is `VCVio.Algorithms.Keccak.sha3Digest224`, `sha3Digest256`, `sha3Digest384` or `sha3Digest512` of the message | Proved |
| `portable::shake128`, `shake256` | `Bridge.Keccak.shake128_eq`, `shake256_eq` (`Bridge/Keccak/Hash.lean`): on every message and output buffer, the call returns and fills the buffer with that many bytes of `VCVio.Algorithms.Keccak.shake128` or `shake256` | Proved |
| `generic_keccak::portable::keccak1` | `Bridge.Keccak.keccak1_eq`: the sponge for any rate of 8 to 200 bytes that is a multiple of 8, and any padding byte | Proved |

"Every message" means every slice, so at most `usize::MAX` bytes. The theorems hold for 32-bit and
64-bit `usize`. The caller's old buffer contents do not affect the result.

## `libcrux-sha2` 0.0.11 with our changes, portable

The changes write HACL\*'s unrolled loops as loops (`translation/libcrux-sha2/source.patch`).

| Rust function | Lean statement | Status |
|---|---|---|
| `sha256` | `Bridge.Sha2.sha256_eq` (`Bridge/Sha2/Sha256.lean`): on every message of fewer than `2^32` bytes, the call returns a digest whose bytes are `VCVio.Algorithms.Sha2.sha256` of the message | Proved |
| `sha512` | `Bridge.Sha2.sha512_eq` (`Bridge/Sha2/Sha512.lean`): the same with `VCVio.Algorithms.Sha2.sha512` | Proved |
| `hacl::sha256_update`, `sha512_update` (the compression functions) | `Bridge.Sha2.update_eq`, `update_eq64` (`Bridge/Sha2/Compress256.lean`, `Compress512.lean`): one block, VCVio's compression function | Proved |

The crate stores the message length in 32 bits and panics on a message of `2^32` bytes or more.

## `fips205` 0.5.0, SHAKE parameter sets

Version 0.5.0 with the changes in [our fork](https://github.com/swva-technologies/fips205/compare/9199add82e2b647c908e416c4c7ece2c92112ae2...171a5bf1a536793b74294400f4d8b70a8e4fce8c).
"Each set" is SLH-DSA-SHAKE-128s, 128f, 192s, 192f, 256s and
256f. The tests run NIST's ACVP vectors for FIPS 205 on the translation, with VCVio's SHAKE256 as
the hash function.

**Random generators.** A theorem about a function that takes a generator holds for every generator.
Its hypothesis `Bridge.SlhDsa.Fills` says that a call of `try_fill_bytes` succeeds and which bytes it
returns. `Bridge.SlhDsa.streamRng_fills` proves it for a generator that reads a sequence of bytes.

**Pre-hash strength.** FIPS 205 § 10.2 wants a digest of at least `2 n` bytes. The crate's
documentation leaves this to the caller, and `hash_sign` and `hash_verify` accept shorter ones.
VCVio's `Prehash.verify` adds this check; on hash functions that pass it, it is the same function
(`Bridge.SlhDsa.prehash_verify_eq`).

| Rust function | Lean statement, or what is tested | Status |
|---|---|---|
| `PublicKey::try_from_bytes` and `verify`, for each set | `Bridge.SlhDsa.verify_shake_128s`, `verify_shake_128f`, `verify_shake_192s`, `verify_shake_192f`, `verify_shake_256s`, `verify_shake_256f` (`Bridge/SlhDsa/Fips205.lean`): on every public key, message, signature and context, both calls return, and the verdict is that of VCVio's strict decoders followed by `SLHDSA.External.verifyPure` on `approvedPrimitives` | Proved for modelled SHAKE256 |
| `slh::slh_verify_internal`, for any const generics within `Bridge.SlhDsa.Sizes` | `Bridge.SlhDsa.slh_verify_internal_eq` (`Bridge/SlhDsa/Verify.lean`): for any hash functions that compute the model's primitives (`Bridge.SlhDsa.Refines`), the call returns the verdict of `SLHDSA.GeneralScheme.verifyInternal` | Proved under assumption: `Refines`, which `Bridge.SlhDsa.shakeRefines` proves for SHAKE and `sha2Cat1Refines`, `sha2Cat35Refines` for SHA-2 |
| `KG::keygen_from_seed` and `try_keygen_with_rng`, for each set | `Bridge.SlhDsa.keygen_shake_128s` and its five siblings (`Bridge/SlhDsa/Fips205Sign.lean`): on every three seeds, the call returns, and the bytes of both keys are those of `SLHDSA.GeneralScheme.keygenInternal`. `try_keygen_with_rng` returns the same keys if the generator returns those seeds | Proved for modelled SHAKE256 |
| `PrivateKey::try_sign_with_rng`, for each set | `Bridge.SlhDsa.sign_shake_128s` and siblings: on every private key, message and context, the call returns the signature of `SLHDSA.External.signPureDeterministic`, or of `signPureWithRandomizer` with the bytes that the generator returns. It returns an error exactly if the context is longer than 255 bytes | Proved for modelled SHAKE256 |
| `PrivateKey::try_hash_sign_with_rng`, for each set | `Bridge.SlhDsa.hash_sign_shake_128s` and siblings: on every digest and hash identifier, the call returns the model's signature, or an error if the context is too long or `Bridge.SlhDsa.preHashAccepts` rejects them. For the digest of a message under one of the model's twelve hash functions, this is `signPrehashWithDescriptorAndRandomizer`, or its deterministic variant (`modelSignDigest_eq`) | Proved for modelled SHAKE256 |
| `PublicKey::hash_verify`, for each set | `Bridge.SlhDsa.hash_verify_shake_128s` and siblings: the same for the verdict, with `verifyPrehashWithDescriptor` (`modelVerifyDigest_eq`) | Proved for modelled SHAKE256 |
| `into_bytes` and `try_from_bytes` of both keys, `get_public_key`, for each set | `Bridge.SlhDsa.public_key_shake_128s`, `private_key_shake_128s`, `get_public_key_shake_128s` and siblings: a public key is read back from its bytes; a private key is read exactly if its public root is that of its seeds in the model; the public key is the last `2 n` bytes of the private key | Proved for modelled SHAKE256 |
| `slh::slh_keygen_internal`, `slh_sign_internal`, for any const generics within `Bridge.SlhDsa.Sizes` | `Bridge.SlhDsa.slh_keygen_internal_eq`, `slh_sign_internal_eq` (`Bridge/SlhDsa/Sign.lean`): for any hash functions that compute the model's primitives, the calls return the results of `SLHDSA.GeneralScheme.keygenInternal` and `signInternal` | Proved under assumption: `Refines` and `RefinesSecret`, which `shakeRefines` and `shakeRefinesSecret` prove for SHAKE, and `sha2Cat1Refines`, `sha2Cat35Refines` and their `RefinesSecret` for SHA-2 |
| `slh::slh_keygen_with_rng`, `slh_sign_with_rng`, if the generator fails | `Bridge.SlhDsa.slh_keygen_with_rng_fails`, `slh_sign_with_rng_fails` (`Bridge/SlhDsa/Random.lean`): the call returns an error. Not restated for each set | Proved |
| The crate's public functions of each set as a signature scheme (`Bridge.SlhDsa.Api.scheme`: `keygen_from_seed` on uniform seeds, hedged `try_sign_with_rng` with a fixed context, `try_from_bytes` and `verify`) | `Bridge.SlhDsa.crateScheme_shake_128s_eq` and siblings (`Bridge/SlhDsa/Fips205Security.lean`): the scheme is VCVio's random-oracle SLH-DSA in the crate's formats (`Bridge.SlhDsa.romWireScheme`) with every query answered by SHAKE256 | Proved for modelled SHAKE256 |
| The same, unforgeability | `Bridge.SlhDsa.unforgeable_shake_128s` and siblings: the equation above, and VCVio's bound on the strong unforgeability advantage against the random-oracle scheme, for adversaries with at most `qh` oracle and `qs` signing queries. That the bound carries over to SHAKE256 is the random-oracle heuristic, which no theorem proves; `docs/PLAN.md` § 7 says what may be claimed | Proved for modelled SHAKE256 (the equation); the bound is about the random oracle |
| `slh::slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` under a random oracle | `Bridge.SlhDsa.keygen_answeredScheme`, `sign_answeredScheme`, `verify_answeredScheme` (`Bridge/SlhDsa/RandomOracle.lean`): VCVio's `SLHDSA.Security.romScheme` with each query answered by any hash functions that satisfy `Refines` and `RefinesSecret` runs the crate's internal functions with them | Proved under assumption: `Refines`, `RefinesSecret` and VCVio's `hprf` |

## `fips205` 0.5.0, SHA-2 parameter sets

The same version and changes. "Each set" is SLH-DSA-SHA2-128s, 128f, 192s, 192f, 256s and 256f.
The proofs about byte strings, keys and the public functions hold for any family of hash functions
on byte strings (`Bridge.SlhDsa.ByteHashes`), so they are shared with the SHAKE sets. The tests run
NIST's ACVP vectors with VCVio's SHA-256 and SHA-512 as the hash functions.

| Rust function | Lean statement | Status |
|---|---|---|
| `PublicKey::try_from_bytes` and `verify`, for each set | `Bridge.SlhDsa.verify_sha2_128s` and its five siblings (`Bridge/SlhDsa/Fips205Sha2.lean`): as for SHAKE | Proved for modelled SHA-256 and SHA-512 |
| `KG::keygen_from_seed`, `try_keygen_with_rng`, `PrivateKey::try_sign_with_rng`, `try_hash_sign_with_rng`, `PublicKey::hash_verify`, `into_bytes`, `try_from_bytes`, `get_public_key`, for each set | `Bridge.SlhDsa.keygen_sha2_128s`, `sign_sha2_128s`, `hash_sign_sha2_128s`, `hash_verify_sha2_128s`, `public_key_sha2_128s`, `private_key_sha2_128s`, `get_public_key_sha2_128s` and their siblings (`Bridge/SlhDsa/Fips205Sha2Sign.lean`): as for SHAKE | Proved for modelled SHA-256 and SHA-512 |
| `hashers::sha2_cat_1` and `hashers::sha2_cat_3_5`: `f`, `h`, `t_l`, `prf`, `prf_msg`, `h_msg` | `Bridge.SlhDsa.sha2Cat1Refines`, `sha2Cat35Refines`, `sha2Cat1RefinesSecret`, `sha2Cat35RefinesSecret` (`Bridge/SlhDsa/Sha2.lean`): on the addresses of the model's domain, the functions compute `sha2Primitives`. Categories 3 and 5 need `T_l` on lists of more than one node, which holds for every set | Proved for modelled SHA-256 and SHA-512 |
| `hashers::sha2_cat_1::hmac_sha_256`, `sha2_cat_3_5::hmac_sha_512` | `Bridge.SlhDsa.sha2_cat_1_hmac_sha_256_eq`, `sha2_cat_3_5_hmac_sha_512_eq`: for a key of at most one block, VCVio's `hmacSha256` and `hmacSha512` | Proved for modelled SHA-256 and SHA-512 |
| `hashers::sha2_cat_1::mgf1`, `sha2_cat_3_5::mgf1` | `Bridge.SlhDsa.sha2_cat_1_mgf1_eq`, `sha2_cat_3_5_mgf1_eq`: for an output of fewer than `2^31` bytes, the first bytes of VCVio's `mgf1` and `mgf1Sha512` | Proved for modelled SHA-256 and SHA-512 |

There is no security corollary for these sets: VCVio's unforgeability bound is for SHAKE only.

## Refinement layer

| Declaration | Content | Status |
|---|---|---|
| `Bridge.Refine.rotate_left_ofUInt64` | Rust's `u64::rotate_left` by less than 64 is the two shifts on `UInt64` | Proved |
| `Bridge.Refine.loop_range_eq_foldl`, `loop_range_eq_foldl_of_inv` | a translated `for i in a..b` loop is a `List.foldl` over the indices, without or with an invariant | Proved |
| `Bridge.Refine.from_le_bytes_eq`, `to_le_bytes_val` | Rust's `u64::from_le_bytes` and `to_le_bytes` are the little-endian word of eight bytes and its bytes | Proved |
| `Bridge.Refine.loop_of_states` | a translated loop that passes through a given sequence of states returns what the last one gives | Proved |
| `Bridge.Refine.index_range`, `index_mut_range`, `copy_from_slice_eq` | `&s[a..b]`, `&mut s[a..b]` and `copy_from_slice` succeed inside the bounds, and what they return | Proved |
| `Bridge.Refine.slice_from_eq` and the other equations in `Bridge/Refine/Compile.lean` | linear-time versions of ten Aeneas functions on arrays and slices, for compiled code, equal the originals | Proved |
