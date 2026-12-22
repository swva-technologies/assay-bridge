module

public import Aeneas

/-!
# Rust arrays written as literal lists

Reading and writing an array `Array.make n l` at an index inside its bounds, as equations between
`Result` values. Rewriting with them evaluates straight-line code on arrays of a fixed length.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

universe u

namespace Bridge.Refine

variable {α : Type u} {n : Usize}

/-- Reading inside the bounds succeeds and returns the list entry. -/
theorem index_make (l : List α) (h : l.length = n.val) (i : Usize) (hi : i.val < l.length) :
    Array.index_usize (Array.make n l h) i = ok l[i.val] := by
  simp [Array.index_usize, hi]

/-- Writing inside the bounds succeeds and sets the list entry. -/
theorem update_make (l : List α) (h : l.length = n.val) (i : Usize) (x : α)
    (hi : i.val < l.length) :
    Array.update (Array.make n l h) i x =
      ok (Array.make n (l.set i.val x) (by simpa using h)) := by
  simp [Array.update, Array.make, hi]

/-- Reading inside the bounds, with the entry read through a default value `d`. -/
theorem index_eq (t : Array α n) (i : Usize) (d : α) (hi : i.val < n.val) :
    Array.index_usize t i = ok (t.val.getD i.val d) := by
  have h : i.val < t.val.length := by simpa using hi
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some]

/-- Writing inside the bounds. -/
theorem update_eq (t : Array α n) (i : Usize) (x : α) (hi : i.val < n.val) :
    Array.update t i x = ok (Array.from (t.val.set i.val x) (by simp)) := by
  have h : i.val < t.val.length := by simpa using hi
  simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem h]

/-! ## Arrays filled entry by entry -/

/-- An array filled with `d`, the first `i` entries of which are those of `l`. -/
def filled (n : Usize) (l : List α) (d : α) (i : ℕ) : Array α n :=
  Array.from ((List.range n.val).map fun j => if j < i then l.getD j d else d) (by simp)

/-- Before the first write the array is constant. -/
theorem filled_zero (l : List α) (d : α) : filled n l d 0 = Array.repeat n d := by
  apply Aeneas.Std.Array.ext
  simp [filled, Array.repeat_val]

/-- After the last write the array is the list. -/
theorem filled_val (l : List α) (d : α) (i : ℕ) (h : l.length = n.val) (hi : i = n.val) :
    (filled n l d i).val = l := by
  subst hi
  apply List.ext_getElem
  · simp [h]
  · intro j h₁ h₂
    simp [filled, List.getD_eq_getElem?_getD, h₂, h ▸ h₂]

/-- Writing the next entry. -/
theorem update_filled (l : List α) (d : α) (i : Usize) (hi : i.val < n.val) :
    Array.update (filled n l d i.val) i (l.getD i.val d) = ok (filled n l d (i.val + 1)) := by
  rw [update_eq _ _ _ hi]
  refine congrArg ok (Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) ?_))
  intro j h₁ h₂
  simp only [filled, Array.from_val, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : i.val = j
  · subst h; simp
  · have : j < i.val ↔ j < i.val + 1 := by omega
    simp [h, this]

end Bridge.Refine
