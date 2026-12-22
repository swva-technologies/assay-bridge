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

**The Keccak permutation of `libcrux-sha3` is proved.** On every state, the translated portable
`keccakf1600` returns the same 25 lanes as VCVio's Keccak-f[1600]. The hash functions built on it
are translated and pass NIST's test vectors, but are not proved yet.

| Implementation | Covers | Status |
|---|---|---|
| `libcrux-sha3` 0.0.13 (portable) | SHA-3 and SHAKE | permutation proved; the hash functions are tested, and their proofs are next |
| `fips205` | SLH-DSA (FIPS 205) | planned |
| LMS/HSS, FAEST, SDitH | | planned, conditions in the plan |

"Tested" means that the translation of the six one-shot functions (`sha224`, `sha256`, `sha384`,
`sha512`, `shake128`, `shake256` of `libcrux_sha3::portable`) reproduces NIST's short, long and
variable-output vectors and agrees with VCVio's Keccak on random inputs.

The exact statements are in [`docs/API_SURFACE.md`](docs/API_SURFACE.md). The route, the milestones, the trusted base and the decisions are in
[`docs/PLAN.md`](docs/PLAN.md). The design and working rules are in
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
```

`./scripts/translate.sh` regenerates `Translated/` from the pinned crate and translator. It needs
Linux on x86-64 and rustup.

CI runs Assay's shared gates (`assay-gates.yml`) at the Assay commit pinned in
`lakefile.lean`, then the layering check and the tests, and checks that regenerating the translation changes nothing.

## License

MIT; see [`LICENSE`](LICENSE). The generated files under `Translated/` are derived from the crates
they translate: `libcrux-sha3` is under the Apache License 2.0
([copy](translation/libcrux-sha3/LICENSE)).
