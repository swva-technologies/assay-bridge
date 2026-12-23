module

public import Bridge.Refine.Array
public import Bridge.Refine.Checked
public import Translated.LibcruxSha3.Funs
public import VCVio.Algorithms.Keccak
import Mathlib.Tactic.IntervalCases

/-!
# The Keccak state in the translated code and in the model

`libcrux-sha3` keeps the state as an array of 25 `u64`, with lane `(x, y)` at index `5 * y + x`.
VCVio's model works on an `Array UInt64` in the same order. `lanes` reads the implementation's
state as such an array, and `ofLanes` is its inverse on arrays with 25 entries.

The proofs work on the 25 lanes as named variables, in VCVio's structure
`VCVio.Algorithms.Keccak.State`; `encode` and `laneArray` write those lanes in the two forms.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open VCVio.Algorithms

namespace Bridge.Keccak

open Bridge.Refine libcrux_sha3 libcrux_sha3.generic_keccak

/-- The portable instance of the Keccak lane operations: one `u64` per lane. -/
abbrev laneInst : traits.KeccakItem U64 1#usize := U64.Insts.Libcrux_sha3TraitsKeccakItem1

/-- The state of the portable implementation: 25 lanes of one `u64`. -/
abbrev RustState : Type := KeccakState U64 1#usize

/-- Named lanes as the state of the implementation. -/
def encode (A : Keccak.State) : RustState :=
  ⟨Array.make 25#usize [
    ofUInt64 A.a0, ofUInt64 A.a1, ofUInt64 A.a2, ofUInt64 A.a3, ofUInt64 A.a4,
    ofUInt64 A.a5, ofUInt64 A.a6, ofUInt64 A.a7, ofUInt64 A.a8, ofUInt64 A.a9,
    ofUInt64 A.a10, ofUInt64 A.a11, ofUInt64 A.a12, ofUInt64 A.a13, ofUInt64 A.a14,
    ofUInt64 A.a15, ofUInt64 A.a16, ofUInt64 A.a17, ofUInt64 A.a18, ofUInt64 A.a19,
    ofUInt64 A.a20, ofUInt64 A.a21, ofUInt64 A.a22, ofUInt64 A.a23, ofUInt64 A.a24]⟩

/-- Named lanes as the array of lanes that the model works on. -/
def laneArray (A : Keccak.State) : _root_.Array UInt64 :=
  #[A.a0, A.a1, A.a2, A.a3, A.a4,
    A.a5, A.a6, A.a7, A.a8, A.a9,
    A.a10, A.a11, A.a12, A.a13, A.a14,
    A.a15, A.a16, A.a17, A.a18, A.a19,
    A.a20, A.a21, A.a22, A.a23, A.a24]

/-- The first 25 entries of an array as named lanes; missing entries read as `0`. -/
def laneState (a : _root_.Array UInt64) : Keccak.State :=
  ⟨a.getD 0 0, a.getD 1 0, a.getD 2 0, a.getD 3 0, a.getD 4 0,
   a.getD 5 0, a.getD 6 0, a.getD 7 0, a.getD 8 0, a.getD 9 0,
   a.getD 10 0, a.getD 11 0, a.getD 12 0, a.getD 13 0, a.getD 14 0,
   a.getD 15 0, a.getD 16 0, a.getD 17 0, a.getD 18 0, a.getD 19 0,
   a.getD 20 0, a.getD 21 0, a.getD 22 0, a.getD 23 0, a.getD 24 0⟩

/-- The implementation's state as the array of lanes that the model works on. -/
def lanes (s : RustState) : _root_.Array UInt64 := (s.st.val.map toUInt64).toArray

/-- An array of lanes as the implementation's state. Missing entries read as `0`, and entries
past the 25th are ignored. -/
def ofLanes (a : _root_.Array UInt64) : RustState := encode (laneState a)

/-- The state of the implementation always has 25 lanes. -/
@[simp] theorem size_lanes (s : RustState) : (lanes s).size = 25 := by
  simp [lanes]

/-- The lanes of an encoded state are its named lanes. -/
@[simp] theorem lanes_encode (A : Keccak.State) : lanes (encode A) = laneArray A := by
  simp [lanes, encode, laneArray]

/-- Naming the lanes of an array written from named lanes gives them back. -/
@[simp] theorem laneState_laneArray (A : Keccak.State) : laneState (laneArray A) = A := by
  simp [laneState, laneArray]

/-- An array with 25 entries is given by its named lanes. -/
theorem laneArray_laneState (a : _root_.Array UInt64) (h : a.size = 25) :
    laneArray (laneState a) = a := by
  apply _root_.Array.ext
  · simp [laneArray, h]
  · intro i hi hi'
    rw [h] at hi'
    interval_cases i <;> simp [laneArray, laneState, h]

/-- `lanes` inverts `ofLanes` on arrays with 25 entries. -/
theorem lanes_ofLanes (a : _root_.Array UInt64) (h : a.size = 25) : lanes (ofLanes a) = a := by
  simp [ofLanes, laneArray_laneState a h]

/-- `ofLanes` inverts `lanes`: a state of the implementation is determined by its lanes. -/
@[simp] theorem ofLanes_lanes (s : RustState) : ofLanes (lanes s) = s := by
  have h : lanes (ofLanes (lanes s)) = lanes s := lanes_ofLanes _ (size_lanes s)
  have h' : (ofLanes (lanes s)).st.val = s.st.val :=
    List.map_injective_iff.mpr toUInt64_injective (by simpa [lanes] using h)
  cases s
  exact congrArg KeccakState.mk (Aeneas.Std.Array.ext _ _ h')

/-- Every state of the implementation is a list of 25 lanes. -/
theorem exists_mk (s : RustState) :
    ∃ (l : List U64) (h : l.length = (25#usize).val), s = ⟨Array.make 25#usize l h⟩ := by
  obtain ⟨st⟩ := s
  exact ⟨st.val, st.property, congrArg KeccakState.mk (Array.val_from st st.property).symm⟩

/-- The code reads and writes lane `(i, j)` at index `5 * i + j`, whose computation does not
overflow. -/
theorem ij_eq (i j : Usize) (hij : 5 * i.val + j.val < 25) :
    ∃ k : Usize, k.val = 5 * i.val + j.val ∧
      (∀ arr : Array U64 25#usize, traits.get_ij laneInst arr i j = Array.index_usize arr k) ∧
      ∀ (arr : Array U64 25#usize) (v : U64),
        traits.set_ij laneInst arr i j v = Array.update arr k v := by
  have hmax : 25 ≤ Usize.max := by scalar_tac
  have h5 : (5#usize).val * i.val = 5 * i.val := rfl
  have v := val_wrapping_mul 5#usize i (by omega)
  refine ⟨_, (val_wrapping_add (Usize.wrapping_mul 5#usize i) j (by omega)).trans (by omega),
    fun arr => ?_, fun arr x => ?_⟩
  · rw [traits.get_ij, usize_mul (by omega), bind_ok, usize_add (by omega), bind_ok]
  · rw [traits.set_ij, usize_mul (by omega), bind_ok, usize_add (by omega), bind_ok]

/-- Reading lane `(i, j)` of a state given as a list. -/
theorem index_mk (l : List U64) (h : l.length = (25#usize).val) (i j : Usize)
    (hij : 5 * i.val + j.val < l.length) :
    KeccakState.Insts.CoreOpsIndexIndexPairUsizeUsizeT.index laneInst
      ⟨Array.make 25#usize l h⟩ (i, j) = ok l[5 * i.val + j.val] := by
  obtain ⟨k, hv, hk, -⟩ := ij_eq i j (by simpa [h] using hij)
  change traits.get_ij laneInst _ i j = _
  rw [hk]
  rw [index_make l h _ (by rw [hv]; exact hij)]
  simp only [hv]

/-- Writing lane `(i, j)` of a state given as a list. -/
theorem set_mk (l : List U64) (h : l.length = (25#usize).val) (i j : Usize) (v : U64)
    (hij : 5 * i.val + j.val < l.length) :
    KeccakState.set laneInst ⟨Array.make 25#usize l h⟩ i j v =
      ok ⟨Array.make 25#usize (l.set (5 * i.val + j.val) v) (by simpa using h)⟩ := by
  obtain ⟨k, hv, -, hk⟩ := ij_eq i j (by simpa [h] using hij)
  simp only [KeccakState.set, hk]
  rw [update_make l h _ v (by rw [hv]; exact hij)]
  simp only [hv, bind_ok]

end Bridge.Keccak
