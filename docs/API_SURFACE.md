# API surface

Headline declarations and their status. A pull request that adds, removes or changes the statement
of a headline declaration updates this table and `scripts/HeadlineStatements.lean` in the same diff.

**Status vocabulary**, as in Assay:

- **Proved**: no hypotheses beyond the theorem's explicit arguments and type-class context.
- **Proved under assumption**: carries a named hypothesis. Every citation names it.
- **Tested**: executable code checked by `lake exe translation_tests`; not a theorem.

A proved theorem here is about the Lean translation of a crate. What it relies on besides Lean is
in [`PLAN.md` § 8](PLAN.md#8-trusted-base-and-assumptions).

## `libcrux-sha3` 0.0.13, portable

| Rust function | Lean statement | Status |
|---|---|---|
| `generic_keccak::KeccakState::<1, u64>::keccakf1600` | `Bridge.Keccak.lanes_keccakf1600`, `Bridge.Keccak.keccakf1600_eq_f1600` (`Bridge/Keccak/Permutation.lean`): on every state the call returns, and the result is `VCVio.Algorithms.Keccak.f1600` of the lanes | Proved |
| `portable::sha224`, `sha256`, `sha384`, `sha512`, `shake128`, `shake256` | none yet | Tested |

## Refinement layer

| Declaration | Content | Status |
|---|---|---|
| `Bridge.Refine.rotate_left_ofUInt64` | Rust's `u64::rotate_left` by less than 64 is the two shifts on `UInt64` | Proved |
| `Bridge.Refine.loop_range_eq_foldl` | a translated `for i in a..b` loop is a `List.foldl` over the indices | Proved |
