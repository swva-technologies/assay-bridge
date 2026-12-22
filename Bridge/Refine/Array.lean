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

end Bridge.Refine
