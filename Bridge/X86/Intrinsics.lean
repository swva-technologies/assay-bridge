module

/-!
# The x86 intrinsics of SHA-256, after Intel's pseudocode

The eight intrinsics that `libcrux-sha2`'s SHA-NI compression calls, as functions on 128-bit
registers. Each definition transcribes the "Operation" pseudocode of the Intel Intrinsics Guide
(and of the instruction's page in the Intel 64 and IA-32 Architectures Software Developer's Manual,
volume 2): a register is a `BitVec 128`, Intel's bit range `a[hi:lo]` is `a.extractLsb hi lo`,
and a result written as bit ranges, highest first, is their concatenation. An immediate is its
byte, `imm8`.

| Intrinsic | Instruction | Definition |
|---|---|---|
| `_mm_set_epi32` | (several) | `setEpi32` |
| `_mm_extract_epi32` | `PEXTRD` | `extractEpi32` |
| `_mm_add_epi32` | `PADDD` | `addEpi32` |
| `_mm_shuffle_epi32` | `PSHUFD` | `shuffleEpi32` |
| `_mm_alignr_epi8` | `PALIGNR` | `alignrEpi8` |
| `_mm_sha256msg1_epu32` | `SHA256MSG1` | `sha256msg1` |
| `_mm_sha256msg2_epu32` | `SHA256MSG2` | `sha256msg2` |
| `_mm_sha256rnds2_epu32` | `SHA256RNDS2` | `sha256rnds2` |

The definitions are part of the trusted base: they are what the proofs take the processor to
compute. `tests/intrinsics` checks them against the processor (`docs/PLAN.md`, § 8b). The file
imports nothing, so that it holds only the transcription; the SHA-256 functions below are Intel's,
and `Bridge.Sha2.ShaNi` proves that they are those of FIPS 180-4.
-/

@[expose] public section

namespace Bridge.X86

/-- A 128-bit register. -/
abbrev M128 := BitVec 128

/-- `a ROR n`: rotation of a 32-bit word to the right by `n` bits. -/
def ror (a : BitVec 32) (n : Nat) : BitVec 32 := a.rotateRight n

/-- `Ch(E, F, G) := (E AND F) XOR ((NOT E) AND G)`. -/
def ch (e f g : BitVec 32) : BitVec 32 := (e &&& f) ^^^ (~~~e &&& g)

/-- `Maj(A, B, C) := (A AND B) XOR (A AND C) XOR (B AND C)`. -/
def maj (a b c : BitVec 32) : BitVec 32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- `Σ0(A) := (A ROR 2) XOR (A ROR 13) XOR (A ROR 22)`. -/
def sum0 (a : BitVec 32) : BitVec 32 := ror a 2 ^^^ ror a 13 ^^^ ror a 22

/-- `Σ1(E) := (E ROR 6) XOR (E ROR 11) XOR (E ROR 25)`. -/
def sum1 (e : BitVec 32) : BitVec 32 := ror e 6 ^^^ ror e 11 ^^^ ror e 25

/-- `σ0(W) := (W ROR 7) XOR (W ROR 18) XOR (W >> 3)`. -/
def sigma0 (w : BitVec 32) : BitVec 32 := ror w 7 ^^^ ror w 18 ^^^ (w >>> 3)

/-- `σ1(W) := (W ROR 17) XOR (W ROR 19) XOR (W >> 10)`. -/
def sigma1 (w : BitVec 32) : BitVec 32 := ror w 17 ^^^ ror w 19 ^^^ (w >>> 10)

/-- `_mm_set_epi32(e3, e2, e1, e0)`: `dst[31:0] := e0`, `dst[63:32] := e1`,
`dst[95:64] := e2`, `dst[127:96] := e3`. -/
def setEpi32 (e3 e2 e1 e0 : BitVec 32) : M128 := e3 ++ e2 ++ e1 ++ e0

/-- `_mm_extract_epi32(a, imm8)` (`PEXTRD`): `dst[31:0] := (a[127:0] >> (imm8[1:0] * 32))[31:0]`.
-/
def extractEpi32 (a : M128) (imm8 : BitVec 8) : BitVec 32 :=
  (a >>> ((imm8.extractLsb 1 0).toNat * 32)).extractLsb 31 0

/-- `_mm_add_epi32(a, b)` (`PADDD`): for `j` from 0 to 3, with `i := j * 32`,
`dst[i+31:i] := a[i+31:i] + b[i+31:i]`. -/
def addEpi32 (a b : M128) : M128 :=
  (a.extractLsb 127 96 + b.extractLsb 127 96) ++ (a.extractLsb 95 64 + b.extractLsb 95 64) ++
    (a.extractLsb 63 32 + b.extractLsb 63 32) ++ (a.extractLsb 31 0 + b.extractLsb 31 0)

/-- `SELECT4(src, control)`: `src[31:0]`, `src[63:32]`, `src[95:64]` or `src[127:96]` as
`control[1:0]` is 0, 1, 2 or 3. -/
def select4 (src : M128) (control : BitVec 2) : BitVec 32 :=
  match control.toNat with
  | 0 => src.extractLsb 31 0
  | 1 => src.extractLsb 63 32
  | 2 => src.extractLsb 95 64
  | _ => src.extractLsb 127 96

/-- `_mm_shuffle_epi32(a, imm8)` (`PSHUFD`): `dst[31:0] := SELECT4(a[127:0], imm8[1:0])`,
`dst[63:32] := SELECT4(a[127:0], imm8[3:2])`, `dst[95:64] := SELECT4(a[127:0], imm8[5:4])`,
`dst[127:96] := SELECT4(a[127:0], imm8[7:6])`. -/
def shuffleEpi32 (a : M128) (imm8 : BitVec 8) : M128 :=
  select4 a (imm8.extractLsb 7 6) ++ select4 a (imm8.extractLsb 5 4) ++
    select4 a (imm8.extractLsb 3 2) ++ select4 a (imm8.extractLsb 1 0)

/-- `_mm_alignr_epi8(a, b, imm8)` (`PALIGNR`):
`tmp1[255:0] := ((a[127:0] << 128)[255:0] OR b[127:0]) >> (imm8 * 8)`, `dst[127:0] := tmp1[127:0]`.
The 256-bit value `(a << 128) OR b` is the concatenation `a ++ b`. -/
def alignrEpi8 (a b : M128) (imm8 : BitVec 8) : M128 :=
  ((a ++ b) >>> (imm8.toNat * 8)).extractLsb 127 0

/-- `_mm_sha256msg1_epu32(a, b)` (`SHA256MSG1`): with `W4 := b[31:0]`, `W3 := a[127:96]`,
`W2 := a[95:64]`, `W1 := a[63:32]`, `W0 := a[31:0]`: `dst[127:96] := W3 + σ0(W4)`,
`dst[95:64] := W2 + σ0(W3)`, `dst[63:32] := W1 + σ0(W2)`, `dst[31:0] := W0 + σ0(W1)`. -/
def sha256msg1 (a b : M128) : M128 :=
  let w4 := b.extractLsb 31 0
  let w3 := a.extractLsb 127 96
  let w2 := a.extractLsb 95 64
  let w1 := a.extractLsb 63 32
  let w0 := a.extractLsb 31 0
  (w3 + sigma0 w4) ++ (w2 + sigma0 w3) ++ (w1 + sigma0 w2) ++ (w0 + sigma0 w1)

/-- `_mm_sha256msg2_epu32(a, b)` (`SHA256MSG2`): with `W14 := b[95:64]`, `W15 := b[127:96]`,
`W16 := a[31:0] + σ1(W14)`, `W17 := a[63:32] + σ1(W15)`, `W18 := a[95:64] + σ1(W16)`,
`W19 := a[127:96] + σ1(W17)`: `dst[127:96] := W19`, `dst[95:64] := W18`, `dst[63:32] := W17`,
`dst[31:0] := W16`. -/
def sha256msg2 (a b : M128) : M128 :=
  let w14 := b.extractLsb 95 64
  let w15 := b.extractLsb 127 96
  let w16 := a.extractLsb 31 0 + sigma1 w14
  let w17 := a.extractLsb 63 32 + sigma1 w15
  let w18 := a.extractLsb 95 64 + sigma1 w16
  let w19 := a.extractLsb 127 96 + sigma1 w17
  w19 ++ w18 ++ w17 ++ w16

/-- One iteration of the loop of `SHA256RNDS2`, on `(A, B, C, D, E, F, G, H)`:
`A' := Ch(E, F, G) + Σ1(E) + WK + H + Maj(A, B, C) + Σ0(A)`, `B' := A`, `C' := B`, `D' := C`,
`E' := Ch(E, F, G) + Σ1(E) + WK + H + D`, `F' := E`, `G' := F`, `H' := G`. -/
def rnds2Step (s : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
    BitVec 32 × BitVec 32) (wk : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
      BitVec 32 :=
  let (a, b, c, d, e, f, g, h) := s
  (ch e f g + sum1 e + wk + h + maj a b c + sum0 a, a, b, c,
    ch e f g + sum1 e + wk + h + d, e, f, g)

/-- `_mm_sha256rnds2_epu32(a, b, k)` (`SHA256RNDS2`): with `A0 := b[127:96]`, `B0 := b[95:64]`,
`C0 := a[127:96]`, `D0 := a[95:64]`, `E0 := b[63:32]`, `F0 := b[31:0]`, `G0 := a[63:32]`,
`H0 := a[31:0]`, `WK0 := k[31:0]`, `WK1 := k[63:32]`, two iterations of `rnds2Step`, then
`dst[127:96] := A2`, `dst[95:64] := B2`, `dst[63:32] := E2`, `dst[31:0] := F2`. -/
def sha256rnds2 (a b k : M128) : M128 :=
  let s0 := (b.extractLsb 127 96, b.extractLsb 95 64, a.extractLsb 127 96, a.extractLsb 95 64,
    b.extractLsb 63 32, b.extractLsb 31 0, a.extractLsb 63 32, a.extractLsb 31 0)
  let s1 := rnds2Step s0 (k.extractLsb 31 0)
  let (a2, b2, _, _, e2, f2, _, _) := rnds2Step s1 (k.extractLsb 63 32)
  a2 ++ b2 ++ e2 ++ f2

end Bridge.X86
