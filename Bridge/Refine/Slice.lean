module

public import Aeneas

/-!
# Reading and writing sub-slices

`&s[a..b]` and `s[a..b].copy_from_slice(..)` as equations between `Result` values, for ranges
inside the bounds. A write is described by `overwrite`, which replaces a run of entries by the
values of a function; consecutive writes combine by `overwrite_overwrite`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

universe u

namespace Bridge.Refine

variable {α : Type u}

/-- `&s[a..b]` inside the bounds. -/
theorem index_range (s : Slice α) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨a, b⟩ =
      ok (Slice.from (s.val.slice a.val b.val) (by scalar_tac)) := by
  have h : a ≤ b ∧ b ≤ s.length := ⟨hab, hb⟩
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [ite_eq_left h]

/-- `&mut s[a..b]` inside the bounds: the sub-slice, and the function that puts a new one back. -/
theorem index_mut_range (s : Slice α) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨a, b⟩ =
      ok (Slice.from (s.val.slice a.val b.val) (by scalar_tac),
        fun s' => Slice.from (s.val.setSlice! a.val s'.val) (by simp)) := by
  have h : a ≤ b ∧ b ≤ s.length := ⟨hab, hb⟩
  simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  rw [ite_eq_left h]

/-- `copy_from_slice` between slices of equal length. -/
theorem copy_from_slice_eq (inst : core.marker.Copy α) (s t : Slice α)
    (h : s.val.length = t.val.length) :
    core.slice.Slice.copy_from_slice inst s t = ok t := by
  have h' : s.len = t.len := by scalar_tac
  simp only [core.slice.Slice.copy_from_slice]
  rw [ite_eq_left h']

/-- `&mut a[x..y]` for an array, inside the bounds. -/
theorem array_index_mut_range {n : Usize} (t : Array α n) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ n.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice α)) t ⟨a, b⟩ =
      ok (Slice.from (t.val.slice a.val b.val) (by scalar_tac),
        fun s' => Array.from (t.val.setSlice! a.val s'.val) (by simp)) := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice]
  rw [index_mut_range _ a b hab (by simpa using hb)]
  simp [Array.from_slice]

/-- `&a[..b]` for an array, inside the bounds. -/
theorem array_index_to {n : Usize} (t : Array α n) (b : Usize) (hb : b.val ≤ n.val) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) t ⟨b⟩ =
      ok (Slice.from (t.val.slice 0 b.val) (by scalar_tac)) := by
  have h : b ≤ t.to_slice.length := by simpa using hb
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [ite_eq_left h]
  simp [Array.to_slice]

/-- Slices with equal entries are equal. -/
theorem from_congr {l l' : List α} (h : l.length ≤ Usize.max) (e : l = l') :
    Slice.from l h = Slice.from l' (e ▸ h) := by
  subst e
  rfl

/-- A slice is determined by its entries. -/
theorem eq_from {s : Slice α} {l : List α} (h : l.length ≤ Usize.max) (e : s.val = l) :
    s = Slice.from l h := by
  subst e
  exact (Slice.val_from s h).symm

/-- The list `l` with the `n` entries from index `a` on replaced by `g 0`, …, `g (n - 1)`. Entries
past the end of `l` are dropped. -/
def overwrite (l : List α) (a n : ℕ) (g : ℕ → α) : List α :=
  l.mapIdx fun k x => if a ≤ k ∧ k < a + n then g (k - a) else x

/-- Overwriting keeps the length. -/
@[simp] theorem length_overwrite (l : List α) (a n : ℕ) (g : ℕ → α) :
    (overwrite l a n g).length = l.length := by
  simp [overwrite]

/-- Overwriting nothing changes nothing. -/
@[simp] theorem overwrite_zero (l : List α) (a : ℕ) (g : ℕ → α) : overwrite l a 0 g = l := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp [overwrite]

/-- Overwriting everything leaves the new values. -/
theorem overwrite_all (l : List α) (g : ℕ → α) :
    overwrite l 0 l.length g = (List.range l.length).map g := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  have : k < l.length := by simpa using h₁
  simp [overwrite, this]

/-- The new values matter only on the entries written. -/
theorem overwrite_congr (l : List α) (a n : ℕ) {g g' : ℕ → α} (h : ∀ i < n, g i = g' i) :
    overwrite l a n g = overwrite l a n g' := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp only [overwrite, List.getElem_mapIdx]
  split_ifs with hk
  · exact h _ (by omega)
  · rfl

/-- Two writes, the second starting where the first ends, are one write. -/
theorem overwrite_overwrite (l : List α) (a m n : ℕ) (g : ℕ → α) :
    overwrite (overwrite l a m g) (a + m) n (fun i => g (m + i)) = overwrite l a (m + n) g := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp only [overwrite, List.getElem_mapIdx]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Putting back a sub-slice overwrites its entries. -/
theorem setSlice!_eq_overwrite (l : List α) (a n : ℕ) (g : ℕ → α) (h : a + n ≤ l.length) :
    l.setSlice! a ((List.range n).map g) = overwrite l a n g := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  have hk : k < l.length := by simpa using h₂
  have hmin : min n (l.length - a) = n := by omega
  have hlen : (l.take a).length = a := by simp; omega
  simp only [List.setSlice!, overwrite, List.getElem_mapIdx, List.length_map, List.length_range,
    hmin, List.getElem_append, List.length_append, hlen, List.length_take]
  split_ifs <;> first | omega | (simp; done) | (simp; congr 1; omega)

/-- Reading back an overwritten list. -/
theorem getD_overwrite (l : List α) (a n : ℕ) (g : ℕ → α) (k : ℕ) (d : α) (hk : k < l.length) :
    (overwrite l a n g).getD k d = if a ≤ k ∧ k < a + n then g (k - a) else l.getD k d := by
  simp [overwrite, List.getD_eq_getElem?_getD, hk]

/-- A sub-slice by its entries. -/
theorem slice_eq_map (l : List α) (a b : ℕ) (d : α) (hb : b ≤ l.length) :
    l.slice a b = (List.range (b - a)).map fun i => l.getD (a + i) d := by
  apply List.ext_getElem (by simp [List.slice]; omega)
  intro k h₁ h₂
  have hk : k < b - a := by simpa using h₂
  simp [List.slice, List.getD_eq_getElem?_getD, show a + k < l.length by omega]

end Bridge.Refine
