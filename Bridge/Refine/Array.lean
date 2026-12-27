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

/-- The next entry is not written yet. -/
theorem filled_getD_self (l : List α) (d : α) (i : ℕ) : (filled n l d i).val.getD i d = d := by
  by_cases h : i < n.val <;> simp [filled, List.getD_eq_getElem?_getD, h]

/-- Replacing the next entry in memory. -/
theorem set_filled (l : List α) (d : α) (i : Usize) (hi : i.val < n.val) (x : α)
    (hx : l.getD i.val d = x) : (filled n l d i.val).set i x = filled n l d (i.val + 1) := by
  have h := update_filled l d i hi
  rw [update_eq _ _ _ hi, hx] at h
  exact Result.ok_injective h

/-- `&mut a[i]` inside the bounds, with the entry read through a default value `d`. -/
theorem index_mut_eq (t : Array α n) (i : Usize) (d : α) (hi : i.val < n.val) :
    Array.index_mut_usize t i = ok (t.val.getD i.val d, t.set i) := by
  rw [Array.index_mut_usize, index_eq t i d hi, bind_tc_ok]

/-- A computation that meets a specification returns a value. -/
theorem exists_ok_of_spec {β : Type u} {r : Result β} {post : β → Prop} (h : WP.spec r post) :
    ∃ b, r = ok b ∧ post b := by
  cases hr : r with
  | ret b => exact ⟨b, rfl, (WP.spec_ok b).1 (hr ▸ h)⟩
  | vis e k => exact ((WP.spec_vis e k).1 (hr ▸ h)).elim
  | div => exact (WP.spec_div.1 (hr ▸ h)).elim

/-- A bind that returns a value runs its first computation to a value. -/
theorem exists_of_bind_eq_ok {β γ : Type u} {x : Result β} {f : β → Result γ} {c : γ}
    (h : x >>= f = ok c) : ∃ b, x = ok b ∧ f b = ok c := by
  cases hx : x with
  | ret b => exact ⟨b, rfl, by rw [hx] at h; simpa using h⟩
  | vis e k => rw [hx] at h; simp at h
  | div => rw [hx] at h; simp at h

/-- `core::array::from_fn` with a closure that always returns `v`. -/
theorem from_fn_const {F : Type u} (inst : core.ops.function.FnMut F Usize α) (f : F) (v : α)
    (h : ∀ i, inst.call_mut f i = ok (v, f)) :
    core.array.from_fn n inst f = ok (Array.repeat n v) := by
  have hs := core.array.from_fn.spec_stateless n inst f (post := fun _ r => r = (v, f))
    (fun i _ => by rw [h i]; simp) (fun _ r hr => by rw [hr])
  obtain ⟨a, ha, hp⟩ : ∃ a : Array α n, core.array.from_fn n inst f = ok a ∧
      ∀ j (hj : j < a.val.length), (a.val[j], f) = (v, f) := by
    exact exists_ok_of_spec hs
  rw [ha]
  refine congrArg ok (Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) ?_))
  intro j h₁ h₂
  have := hp j h₁
  simpa [Array.repeat_val] using this

/-! ## Comparing byte arrays -/

/-- The comparison of two byte lists entry by entry. -/
theorem allM_eq_bytes : ∀ l l' : List Std.U8, l.length = l'.length →
    List.allM (fun (x, y) => do
      let b ← core.cmp.PartialEqU8.ne x y
      (ok (¬ b) : Result Bool)) (List.zip l l') = ok (decide (l = l')) := by
  intro l
  induction l with
  | nil => intro l' h; cases l' with
    | nil => simp [pure]
    | cons _ _ => simp at h
  | cons x l ih =>
    intro l' h
    cases l' with
    | nil => simp at h
    | cons y l' =>
      have := ih l' (by simpa using h)
      by_cases hxy : x = y
      · subst hxy
        simp_all
      · simp_all [pure]

/-- `==` for byte arrays. -/
theorem eq_bytes {n : Std.Usize} (a b : Array Std.U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  rw [core.array.equality.PartialEqArray.eq, ite_eq_left (by simp)]
  refine (allM_eq_bytes a.val b.val (by simp)).trans ?_
  refine congrArg ok (decide_eq_decide.2 ⟨fun h => Aeneas.Std.Array.ext _ _ h, fun h => by rw [h]⟩)

end Bridge.Refine
