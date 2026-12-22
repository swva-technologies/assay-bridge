module

public import Bridge.Keccak.Steps

/-!
# The Keccak permutation of `libcrux-sha3` is the model's

`keccakf1600_eq_f1600`: on every state, the translated `keccakf1600` of `libcrux-sha3` succeeds
and returns the state whose lanes are VCVio's `VCVio.Algorithms.Keccak.f1600` of the input lanes.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms

namespace Bridge.Keccak

open Bridge.Refine libcrux_sha3 libcrux_sha3.generic_keccak

/-- The 24 rounds of the code on an encoded state. -/
theorem keccakf1600_encode (A : Keccak.State) :
    KeccakState.keccakf1600 laneInst (encode A) =
      ok (encode
        ((List.range 24).foldl (fun B r => roundLanes B Keccak.roundConstants[r]!) A)) := by
  rw [List.range_eq_range']
  refine loop_range_eq_foldl _ encode
    (fun B r => roundLanes B Keccak.roundConstants[r]!) 24#usize ?_ ?_ 0#usize A
  · intro i B hi
    obtain ⟨i', hi', hnext⟩ := next_of_lt i 24#usize hi
    refine ⟨i', hi', ?_⟩
    simp [KeccakState.keccakf1600_loop.body, hnext, theta_encode, rho_encode, pi_encode,
      chi_encode, iota_encode _ i hi, roundLanes]
  · intro i B hi
    simp [KeccakState.keccakf1600_loop.body, next_of_not_lt i _ hi]

/-- Rounds on named lanes are VCVio's rounds on arrays. -/
theorem laneArray_foldl_roundLanes (l : List ℕ) (A : Keccak.State) :
    laneArray (l.foldl (fun B r => roundLanes B Keccak.roundConstants[r]!) A) =
      l.foldl (fun a r => Keccak.round a Keccak.roundConstants[r]!) (laneArray A) := by
  induction l generalizing A with
  | nil => rfl
  | cons r l ih => simp only [List.foldl_cons, ih, laneArray_roundLanes]

/-- **The Keccak permutation.** On every state, the portable `keccakf1600` of `libcrux-sha3`
succeeds, and its result is the state whose lanes are the model's permutation of the input
lanes. `lanes_keccakf1600` states the same without `ofLanes`. -/
theorem keccakf1600_eq_f1600 (s : RustState) :
    KeccakState.keccakf1600 laneInst s = ok (ofLanes (Keccak.f1600 (lanes s))) := by
  have hs : encode (laneState (lanes s)) = s := ofLanes_lanes s
  have h := keccakf1600_encode (laneState (lanes s))
  rw [hs] at h
  rw [h, ofLanes, Keccak.f1600, ← laneArray_laneState (lanes s) (size_lanes s),
    ← laneArray_foldl_roundLanes, laneState_laneArray, laneState_laneArray]

/-- The permutation theorem read on lanes: the call returns a state, and the lanes of that state
are the model's permutation of the input lanes. -/
theorem lanes_keccakf1600 (s : RustState) :
    ∃ t : RustState, KeccakState.keccakf1600 laneInst s = ok t ∧
      lanes t = Keccak.f1600 (lanes s) := by
  refine ⟨_, keccakf1600_eq_f1600 s, lanes_ofLanes _ ?_⟩
  rw [Keccak.f1600, ← laneArray_laneState (lanes s) (size_lanes s), ← laneArray_foldl_roundLanes]
  rfl

end Bridge.Keccak
