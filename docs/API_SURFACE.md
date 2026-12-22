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
| `portable::sha224`, `sha256`, `sha384`, `sha512` | `Bridge.Keccak.sha224_eq`, `sha256_eq`, `sha384_eq`, `sha512_eq` (`Bridge/Keccak/Hash.lean`): on every message, and a digest buffer of 28, 32, 48 or 64 bytes, the call returns and the digest is `VCVio.Algorithms.Keccak.sha3Digest224`, `sha3Digest256`, `sha3Digest384` or `sha3Digest512` of the message | Proved |
| `portable::shake128`, `shake256` | `Bridge.Keccak.shake128_eq`, `shake256_eq` (`Bridge/Keccak/Hash.lean`): on every message and output buffer, the call returns and fills the buffer with that many bytes of `VCVio.Algorithms.Keccak.shake128` or `shake256` | Proved |
| `generic_keccak::portable::keccak1` | `Bridge.Keccak.keccak1_eq`: the sponge for any rate of 8 to 200 bytes that is a multiple of 8, and any padding byte | Proved |

"Every message" means every slice, so at most `usize::MAX` bytes. The theorems hold for 32-bit and
64-bit `usize`. The caller's old buffer contents do not affect the result.

## Refinement layer

| Declaration | Content | Status |
|---|---|---|
| `Bridge.Refine.rotate_left_ofUInt64` | Rust's `u64::rotate_left` by less than 64 is the two shifts on `UInt64` | Proved |
| `Bridge.Refine.loop_range_eq_foldl`, `loop_range_eq_foldl_of_inv` | a translated `for i in a..b` loop is a `List.foldl` over the indices, without or with an invariant | Proved |
| `Bridge.Refine.from_le_bytes_eq`, `to_le_bytes_val` | Rust's `u64::from_le_bytes` and `to_le_bytes` are the little-endian word of eight bytes and its bytes | Proved |
| `Bridge.Refine.index_range`, `index_mut_range`, `copy_from_slice_eq` | `&s[a..b]`, `&mut s[a..b]` and `copy_from_slice` succeed inside the bounds, and what they return | Proved |
