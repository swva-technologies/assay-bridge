# assay-bridge

Proofs that shipped cryptographic code computes the same bytes as its
[Assay](https://github.com/swva-technologies/assay) model.

Assay models a signature scheme as executable Lean, checks the model against the
official test vectors, and proves security theorems about it. Those theorems are
about the model. Real implementations are only tested against it. This repository
closes that gap: it translates an implementation's Rust source into Lean with
[Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas), and proves that the translated
functions return the model's bytes on every input. The model's theorems then apply
to the translated code.

## Status

**SHA-3 and SHAKE of `libcrux-sha3` are proved.** For every message and every output length, the
translated portable `sha224`, `sha256`, `sha384`, `sha512`, `shake128` and `shake256` return the
same bytes as VCVio's SHA-3 and SHAKE, and never panic. The SHA-3 functions need a digest buffer of
the right length; there are no other hypotheses.

**SHA-256 and SHA-512 of `libcrux-sha2` are proved.** For every message of fewer than `2^32` bytes,
the translated portable `sha256` and `sha512` return the same digest as VCVio's SHA-256 and SHA-512.
The crate itself panics on longer messages. Its streaming `Sha256` and `Sha512` (`new`, `update`,
`finish`) return VCVio's digest of everything passed to `update`, below `2^61` bytes in all. On
x86_64 our patch makes SHA-256 use the processor's SHA extensions when it has them; the proof
covers both branches. It rests on a model of each instruction written from Intel's pseudocode,
which CI tests against the processor.

**SLH-DSA in `fips205` is proved for all twelve parameter sets, SHAKE and SHA-2.** The translated
functions never panic, and return what VCVio's model of FIPS 205 returns:

- **key generation**, for every three seeds;
- **signing**, for every private key, message and context, deterministic or with the randomizer
  that a random generator returns;
- **verification**, for every public key, message, signature and context;
- the **pre-hash** variants `hash_sign` and `hash_verify`, for every digest and hash identifier.

They are therefore the functions of Assay's public model of SLH-DSA, [assay-slhdsa](https://github.com/swva-technologies/assay-slhdsa): at every parameter set,
in both builds, the crate's functions return exactly what `SlhDsa.keygen`, `SlhDsa.sign` and
`SlhDsa.verify` return (`Bridge/SlhDsa/Fips205Assay.lean`). What is proved about that model holds for
the crate, such as its correctness theorem: the crate accepts every signature that it makes.

No hash function is assumed. `fips205` (in our fork) hashes through `libcrux-sha3`'s incremental
SHAKE256 and `libcrux-sha2`'s streaming SHA-256 and SHA-512, and those are translated and proved
with it. For the SHA-2 sets the proof covers the rest of the hashing that FIPS 205 § 11.2
specifies: the padded `F`, `H` and `T_l`, `PRF`, `PRF_msg` through HMAC, and `H_msg` through MGF1.
`libcrux-sha2`'s streaming code silently drops input once the total passes `2^61 - 1` bytes, so for
the SHA-2 sets signing and verification are proved for messages of fewer than `2^59 - 257` bytes.

**Its unforgeability carries over, under the random-oracle heuristic,** for all twelve sets. As
a signature scheme with key generation from uniform seeds, hedged signing and a fixed context, the
crate's public functions are VCVio's random-oracle model of SLH-DSA with every oracle query answered
by the real hash function: SHAKE256 for the SHAKE sets, and for the SHA-2 sets SHA-256 and SHA-512,
each a random oracle in the model (messages under `2^59 - 257` bytes). VCVio bounds the
strong unforgeability of these random-oracle schemes against adversaries with a bounded number of
queries. That the bound also holds with the real hash functions in place of the oracles is the
random-oracle heuristic, which no theorem proves; the plan (§ 7 and § 8d) says what may be claimed.
For SHA-2 the heuristic is weaker than for SHAKE: SHA-256 and SHA-512 are Merkle–Damgård
constructions, and treating each as a random oracle hides attacks on that structure, such as length
extension (eprint 2022/1061).

**ML-KEM in `libcrux-ml-kem` is proved to compute like FIPS 203.** For all three parameter sets
(512, 768 and 1024), the crate's portable `generate_key_pair`, `encapsulate`, `decapsulate`,
`validate_public_key` and `validate_private_key` return on every input, with the same bytes as a
pure Lean model of FIPS 203 built on VCVio's ML-KEM specification (`Bridge/MlKem/Model.lean`):
`keygen`, `encaps`, `decaps`, `checkEk` and `checkDk`, with SHA3-256, SHA3-512, SHAKE128 and
SHAKE256 computed by the translated `libcrux-sha3`, which is proved too. Key generation,
encapsulation and decapsulation assume that rejection sampling for the matrix ends within some
number of rounds (`matrixWithin`): FIPS 203's loop has no bound, and the crate's runs until it has
enough coefficients. Implicit rejection is covered: on a ciphertext that does not re-encrypt to
itself, decapsulation returns `SHAKE256(z ‖ c)`. The headline theorems are in
`Bridge/MlKem/Fips203.lean` and, for the release build, `Bridge/MlKem/Release.lean`.

**ML-DSA in `libcrux-ml-dsa` is proved to compute like FIPS 204.** For all three parameter sets
(44, 65 and 87), the crate's portable `generate_key_pair`, `sign` and `verify` return the same as a
pure Lean model of FIPS 204 built on VCVio's ML-DSA specification (`Bridge/MlDsa/Model.lean`):
`keygen`, and `signInternal` and `verifyInternal` on FIPS 204's message with a context, with SHAKE128
and SHAKE256 computed by the translated `libcrux-sha3`. A context of more than 255 bytes gives the
crate's error, and so does signing that gives up after 814 attempts. Each theorem assumes that the
rejection samplers it runs finish within some number of SHAKE bytes, including the padding lanes
that the crate samples four at a time; signing also assumes that the secret key's `s₁` and `s₂`
have coefficients in `[-η, η]`, as every key from key generation has. Verification assumes nothing
about the signature. The headline theorems are in `Bridge/MlDsa/Fips204Keygen.lean`,
`Fips204Sign44.lean` to `Fips204Sign87.lean`, `Fips204Verify44.lean` to `Fips204Verify87.lean` and,
for the release build, `Bridge/MlDsa/Release.lean`.

**Two Lean specifications from elsewhere are proved equal to the models.** The SHA-256 of
[Lean-sha256](https://github.com/swva-technologies/lean-sha256), which Odo and lean-boot link, is
VCVio's SHA-256 on every message (`Bridge/Sha2/Lean256.lean`). lean-boot's specification of
SLH-DSA-SHA2-128s verification is VCVio's on every key, signature and message, and VCVio's bound
on forging a signature holds, with SHA-256 and SHA-512 as random oracles, for a scheme that
verifies exactly as lean-boot's specification does (`Bridge/SlhDsa/LeanBoot.lean`).

**The results hold for builds with and without overflow checks.** Each crate is translated twice:
as `cargo build` compiles it, where an integer overflow or a failed debug assertion panics, and as
`cargo build --release` compiles it, where neither is checked. The theorems are proved about the
first, so no overflow occurs and no debug assertion fails. A second set of theorems, one for every
function, says that the release build returns the same values.

| Implementation | Covers | Status |
|---|---|---|
| `libcrux-sha3` 0.0.13 (portable) | SHA-3 and SHAKE | proved, and tested on NIST's vectors |
| `libcrux-sha2` 0.0.11 (portable, and SHA-NI on x86_64) | SHA-256 and SHA-512 | proved, and tested on NIST's vectors; the instruction models tested against the processor |
| `fips205` 0.5.0 | SLH-DSA (FIPS 205), the six SHAKE parameter sets | key generation, signing and verification proved with the hash code, and tested on NIST's vectors; the model's unforgeability bound carried over in the random-oracle model |
| `fips205` 0.5.0 | SLH-DSA (FIPS 205), the six SHA-2 parameter sets | key generation, signing and verification proved with the hash code (messages under `2^59 - 257` bytes), and tested on NIST's vectors; the model's unforgeability bound carried over with SHA-256 and SHA-512 as random oracles |
| `libcrux-ml-kem` 0.0.13 (portable) | ML-KEM (FIPS 203), the three parameter sets | key generation, encapsulation, decapsulation and key checks proved with the hash code (assuming matrix sampling ends), and tested on NIST's vectors |
| Lean-sha256 (specification) | SHA-256 | proved equal to VCVio's |
| lean-boot (specification) | SLH-DSA-SHA2-128s verification | proved equal to VCVio's; the model's unforgeability bound stated for it with SHA-256 and SHA-512 as random oracles |
| `libcrux-ml-dsa` 0.0.13 (portable) | ML-DSA (FIPS 204), the three parameter sets | key generation, signing and verification proved with the hash code (assuming sampling ends, and for signing a secret key in range, as from key generation), and tested on NIST's vectors |
| LMS/HSS, FAEST, SDitH | | planned, conditions in the plan |

"Tested on NIST's vectors" means that the Lean translation, when run, reproduces them. The tests run
the translation with overflow checks; that the release build returns the same is a theorem, so they
need not be run twice.

- for SHA-3 and SHAKE, NIST's short, long and variable-output vectors. The translation also agrees
  with VCVio's Keccak on random inputs;
- for SHA-2, NIST's short and long vectors for SHA-224, SHA-256, SHA-384 and SHA-512. The
  translation also agrees with VCVio's SHA-2 on random inputs. Compiled Lean takes the portable
  branch, so the tests also run the SHA-NI compression on random blocks;
- for the x86 instructions of the SHA-NI compression, the models agree with the processor on
  pseudorandom operands and every immediate value (`scripts/check_intrinsics.sh`, which needs a
  processor with the SHA extensions);
- for SLH-DSA, NIST's ACVP vectors for key generation, signing and verification with all twelve
  parameter sets. Executing the translated `libcrux` hash code is 30 to 80 times slower than
  VCVio's hash functions, so most tests run the translated `fips205` with VCVio's hash functions in
  its hash trait, which the proofs show equal to the translated code. A sample of key-generation
  and verification tests runs the public functions end to end, with the translated hash code. The
  full run covers every vector only in the first way. The source is version 0.5.0 with
  [these changes](https://github.com/swva-technologies/fips205/compare/9199add82e2b647c908e416c4c7ece2c92112ae2...a1fa403a9ac0b11e5ffa44352d159612c5f15a85),
  made in [our fork](https://github.com/swva-technologies/fips205) so that it can be translated
  and calls `libcrux`'s hashes. They do not change any result;
- for ML-KEM, NIST's ACVP vectors for key generation, encapsulation, decapsulation and the key
  checks, with the three parameter sets, on both builds of the translation and on the model, which
  also agree on random seeds. These tests run the translated `libcrux-sha3` code end to end;
- for ML-DSA, NIST's ACVP vectors for key generation, signing and verification, with the three
  parameter sets, on both builds of the translation and on a pure model of FIPS 204 built on
  VCVio's ML-DSA specification (`Bridge/MlDsa/Model.lean`), which also agree on random seeds and
  messages and reject modified signatures. Signing and verification are tested through the
  internal interface, the external one with a context, and HashML-DSA with SHAKE128. The crate
  does not take the message representative `μ` from outside or pre-hash with other functions, so
  those tests, 85 to 87 of the 180 signing and verification tests of each parameter set, are
  skipped and counted.

The translation is also compared with the compiled crates it comes from, built by the stable Rust
compiler as `cargo build --release` builds them, on the same random inputs
(`scripts/check_differential.sh`): the ten `libcrux` hash functions on messages around every block
boundary and of random lengths, and SLH-DSA key generation, signing and verification, where
verification must also give the same verdict on modified signatures, messages and public keys. On
a processor with the SHA extensions this compares the compiled SHA-NI branch with the translation.
For ML-KEM, both builds of the translation are compared with the published `libcrux-ml-kem` on key
generation, encapsulation, decapsulation and the key checks, with honest and modified keys and
ciphertexts: with its portable functions, which are the ones translated and proved, and with the
functions its users call, which run AVX2 or Neon code where the processor has it. That comparison is
a test of the SIMD code on the inputs drawn, not a proof about it.
A disagreement would point at what no theorem covers: Charon, Aeneas, our models of Rust's library,
a patch, or one of the two compilers.

## Checks beyond the build

The build checks every proof with Lean's kernel. Further checks remove other tools from what must
be trusted ([`docs/PLAN.md` § 8](docs/PLAN.md#8-trusted-base-and-assumptions)):

- **An independent proof checker.** Every week, Lean's kernel replays every declaration that the
  bridge rests on, Mathlib's included, into a fresh environment, and
  [nanoda](https://github.com/ammkrn/nanoda_lib), a type checker for Lean written separately in
  Rust, checks all of them again from an export, allowing only the axioms `propext`,
  `Classical.choice` and `Quot.sound` (`scripts/replay_proofs.sh`).
- **The translator built from source.** Every week, Aeneas and Charon are built from the source of
  the pinned commit, with the Nix flake that their release is built from, and must regenerate the
  committed translation exactly (`scripts/translate_from_source.sh`). On every pull request the
  pinned release, checked by its hash, must do the same.
- **The fork's copies of the hash crates.** The `fips205` fork compiles its own copies of
  `libcrux-sha2` and `libcrux-sha3`. On every pull request CI checks that they are the published
  crates with exactly the patches that the translation applies (`scripts/check_vendor.sh`).

The exact statements are in [`docs/API_SURFACE.md`](docs/API_SURFACE.md). The route, the
milestones, the trusted base and the decisions are in [`docs/PLAN.md`](docs/PLAN.md). The design and working rules are in
[`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md).

## What a result here does not say

A theorem in this repository is about the Lean translation of a crate's portable
Rust source. It does not cover timing or other side channels, hand-written SIMD or
assembly paths, the erasure of secrets from memory, or the compiler from Rust's
intermediate representation down to machine code. The full list is in
[`docs/PLAN.md` § 8](docs/PLAN.md#8-trusted-base-and-assumptions).

## Building

```bash
./scripts/setup_lean_env.sh     # elan and the Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get              # Mathlib build cache
lake build                      # the Bridge and Translated libraries
./scripts/fetch_vectors.sh      # NIST's test vectors, SHA-256 verified
lake exe translation_tests      # slow the first time: compiles Mathlib's C code
lake exe acvp_tests             # a sample of NIST's SLH-DSA vectors; --full runs all
lake exe mlkem_tests            # all of NIST's ML-KEM vectors
lake exe mldsa_tests            # NIST's ML-DSA vectors the crate supports (about 20 minutes)
./scripts/check_differential.sh # the translation against the compiled crates (needs cargo)
./scripts/replay_proofs.sh      # Lean's kernel replay and nanoda (about 25 minutes)
./scripts/check_vendor.sh       # the fork's vendored crates against the published ones
```

`./scripts/translate.sh` regenerates `Translated/` from the pinned crates and translator. It needs
Linux on x86-64 and rustup. `./scripts/translate_from_source.sh` builds the translator from source
first, which also needs Nix.

CI runs Assay's shared gates (`assay-gates.yml`) at the Assay commit pinned in
`lakefile.lean`, then the layering check, the tests and a sample of the differential tests, and
checks that regenerating the translation changes nothing and that the fork's vendored crates are
the published ones. The tests are a sample of NIST's vectors. Every Sunday the `Full NIST vectors`
workflow runs all of them, and the `Independent checks` workflow replays the proofs, builds the
translator from source and runs the differential tests on all twelve SLH-DSA parameter sets and,
with more inputs, on the three of ML-KEM.

## License

MIT; see [`LICENSE`](LICENSE). The generated files under `Translated/` are derived from the crates
they translate: `libcrux-sha3`, `libcrux-sha2` and `libcrux-ml-kem` are under the Apache License 2.0
([copy](translation/libcrux-sha3/LICENSE), [copy](translation/libcrux-sha2/LICENSE),
[copy](translation/libcrux-ml-kem/LICENSE)), and `fips205` is under the MIT license
([copy](translation/fips205/LICENSE-MIT)) or the Apache License 2.0
([copy](translation/fips205/LICENSE-APACHE)).
