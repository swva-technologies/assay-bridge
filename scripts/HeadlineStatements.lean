import Bridge

/-!
# Headline statement freeze

Each `example` below restates a headline theorem and proves it by the theorem itself.
Propositions are written out in full, without this repository's own definitions, so that
weakening one of those also breaks this file. If a pull request changes what a headline theorem
claims, this file stops compiling, and the edit to it is where reviewers see the change of claim.
Run with `lake env lean scripts/HeadlineStatements.lean` (CI does).

Every theorem listed here is **Proved** (no hypotheses beyond its arguments), in the status
vocabulary of `docs/API_SURFACE.md`.
-/

open Aeneas Aeneas.Std Result
open libcrux_sha3 libcrux_sha3.generic_keccak

-- `libcrux-sha3` 0.0.13, portable: on every state, the Keccak permutation returns, and its lanes
-- are VCVio's Keccak-f[1600] of the input lanes.
example (s : KeccakState U64 1#usize) :
    ∃ t : KeccakState U64 1#usize,
      KeccakState.keccakf1600 U64.Insts.Libcrux_sha3TraitsKeccakItem1 s = ok t ∧
      (t.st.val.map fun x => UInt64.ofBitVec x.bv).toArray =
        VCVio.Algorithms.Keccak.f1600 (s.st.val.map fun x => UInt64.ofBitVec x.bv).toArray :=
  Bridge.Keccak.lanes_keccakf1600 s

-- `libcrux-sha3` 0.0.13, portable: on every message, the four SHA-3 functions return on a digest
-- buffer of the right length, and the digest is VCVio's. A `Slice` holds at most `Usize.max` bytes.
example (digest data : Slice U8) (h : digest.val.length = 28) :
    ∃ out : Slice U8, portable.sha224 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.sha3Digest224
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ :=
  Bridge.Keccak.sha224_eq digest data h

example (digest data : Slice U8) (h : digest.val.length = 32) :
    ∃ out : Slice U8, portable.sha256 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.sha3Digest256
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ :=
  Bridge.Keccak.sha256_eq digest data h

example (digest data : Slice U8) (h : digest.val.length = 48) :
    ∃ out : Slice U8, portable.sha384 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.sha3Digest384
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ :=
  Bridge.Keccak.sha384_eq digest data h

example (digest data : Slice U8) (h : digest.val.length = 64) :
    ∃ out : Slice U8, portable.sha512 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.sha3Digest512
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ :=
  Bridge.Keccak.sha512_eq digest data h

-- `libcrux-sha3` 0.0.13, portable: on every message and every output buffer, SHAKE128 and SHAKE256
-- return, and fill the buffer with VCVio's output of that length.
example (digest data : Slice U8) :
    ∃ out : Slice U8, portable.shake128 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.shake128
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ digest.val.length :=
  Bridge.Keccak.shake128_eq digest data

example (digest data : Slice U8) :
    ∃ out : Slice U8, portable.shake256 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.shake256
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ digest.val.length :=
  Bridge.Keccak.shake256_eq digest data
