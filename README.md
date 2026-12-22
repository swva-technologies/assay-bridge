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

The repository is a skeleton. It contains the plan, the build and the CI gates. It has
**no translated code and no proofs**, and nothing here verifies any implementation yet.

| Implementation | Covers | Status |
|---|---|---|
| `libcrux-sha3` (portable) | SHA-3 and SHAKE | planned, first target |
| `fips205` | SLH-DSA (FIPS 205) | planned |
| LMS/HSS, FAEST, SDitH | | planned, conditions in the plan |

The route, the milestones, the trusted base and the open questions are in
[`docs/PLAN.md`](docs/PLAN.md). The design and working rules are in
[`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md).

## What a result here will not say

A theorem in this repository will be about the Lean translation of a crate's portable
Rust source. It will not cover timing or other side channels, hand-written SIMD or
assembly paths, the erasure of secrets from memory, or the compiler from Rust's
intermediate representation down to machine code. The full list is in
[`docs/PLAN.md` § 8](docs/PLAN.md#8-trusted-base-and-assumptions).

## Building

```bash
./scripts/setup_lean_env.sh     # elan and the Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get              # Mathlib build cache
lake build                      # the Bridge library
```

CI runs Assay's shared gates (`assay-gates.yml`) at the Assay commit pinned in
`lakefile.lean`.

## License

MIT; see [`LICENSE`](LICENSE).
