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
