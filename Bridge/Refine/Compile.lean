module

public import Aeneas

/-!
# Faster compiled code for translated programs

Aeneas's arrays and slices are lists that carry their length at every element. Its functions
build one from a plain list with `ListN.fromList`, which recomputes the length of the remaining
list at every element. A write to part of an array of `n` elements then takes time proportional
to `n ^ 2`, and a loop that fills an array of 17,000 bytes block by block takes minutes.

This file defines versions that count the length down instead, and proves each one equal to
Aeneas's function. The equations are `@[csimp]`: code that is compiled in a module importing this
one calls the faster versions. Nothing else changes. Theorems are about Aeneas's functions.
-/

@[expose] public section

namespace Bridge.Refine

open Aeneas Aeneas.Std Aeneas.Data.ListN Result core.ops.range

universe u v w

/-- The elements of `l`, given its length: `ListN.fromList` without computing the length. -/
def listNOfLength {α : Type u} : (l : List α) → (n : ℕ) → l.length = n → ListN α n
  | [], 0, _ => .nil
  | a :: l, n + 1, h => .cons a (listNOfLength l n (Nat.succ.inj h))

theorem listNOfLength_eq {α : Type u} (l : List α) (n : ℕ) (h : l.length = n) :
    listNOfLength l n h = cast (congrArg (ListN α) h) (ListN.fromList l) := by
  subst h
  induction l with
  | nil => rfl
  | cons a l ih => simpa [listNOfLength, ListN.fromList] using ih

/-- `Slice.from` in linear time. -/
def sliceFrom {α : Type u} (l : List α) (h : l.length ≤ Usize.max) : Slice α :=
  { leng := l.length, list := listNOfLength l l.length rfl, bound := h }

@[csimp] theorem slice_from_eq : @Slice.from = @sliceFrom := by
  funext α l h
  simp [Slice.from, sliceFrom, listNOfLength_eq]

/-- `Array.from` in linear time. -/
def arrayFrom {α : Type u} {n : Usize} (l : List α) (h : l.length = n.val) : Std.Array α n :=
  { list := listNOfLength l n.val h }

@[csimp] theorem array_from_eq : @Std.Array.from = @arrayFrom := by
  funext α n l h
  simp [Std.Array.from, arrayFrom, listNOfLength_eq]

/-- `Array.to_slice` in linear time. -/
def toSlice {α : Type u} {n : Usize} (a : Std.Array α n) : Slice α :=
  { leng := n.val, list := a.list, bound := by scalar_tac }

@[csimp] theorem to_slice_eq : @Std.Array.to_slice = @toSlice := by
  funext α n a
  exact (Slice.eq_iff _ _).2 (Slice.from_val _ _)

/-- `Array.from_slice` in linear time. -/
def fromSlice {α : Type u} {n : Usize} (a : Std.Array α n) (s : Slice α) : Std.Array α n :=
  if h : s.leng = n.val then { list := cast (congrArg (ListN α) h) s.list } else a

theorem slice_val_length {α : Type u} (s : Slice α) : s.val.length = s.leng := ListN_length _

@[csimp] theorem from_slice_eq : @Std.Array.from_slice = @fromSlice := by
  funext α n a s
  simp only [Std.Array.from_slice, fromSlice, slice_val_length]
  split
  · rename_i h
    refine (Std.Array.eq_iff _ _).2 ?_
    rw [Std.Array.from_val]
    obtain ⟨m, l, b⟩ := s
    dsimp only at h
    cases n
    subst h
    rfl
  · rfl

/-- `Array.to_slice_mut` in linear time. -/
def toSliceMut {α : Type u} {n : Usize} (a : Std.Array α n) :
    Slice α × (Slice α → Std.Array α n) :=
  (toSlice a, fromSlice a)

@[csimp] theorem to_slice_mut_eq : @Std.Array.to_slice_mut = @toSliceMut := by
  funext α n a
  rw [Std.Array.to_slice_mut, to_slice_eq, from_slice_eq, toSliceMut]

/-- `&a[i]` for an array, on the faster conversion to a slice. -/
def arrayIndex {T : Type u} {I : Type v} {Output : Type w} {N : Usize}
    (inst : core.ops.index.Index (Slice T) I Output) (a : Std.Array T N) (i : I) : Result Output :=
  inst.index (toSlice a) i

@[csimp] theorem array_index_eq : @core.array.Array.index = @arrayIndex := by
  funext T I Output N inst a i
  rw [core.array.Array.index, to_slice_eq, arrayIndex]

/-- `&mut a[i]` for an array, on the faster conversions. -/
def arrayIndexMut {T : Type u} {I : Type v} {Output : Type w} {N : Usize}
    (inst : core.ops.index.IndexMut (Slice T) I Output) (a : Std.Array T N) (i : I) :
    Result (Output × (Output → Std.Array T N)) := do
  let (s, back) ← inst.index_mut (toSlice a) i
  ok (s, fun o => fromSlice a (back o))

@[csimp] theorem array_index_mut_eq : @core.array.Array.index_mut = @arrayIndexMut := by
  funext T I Output N inst a i
  rw [core.array.Array.index_mut, to_slice_eq, from_slice_eq]
  rfl

/-- `&s[a..b]` in linear time. -/
def rangeIndex {T : Type u} (r : Range Usize) (s : Slice T) : Result (Slice T) :=
  if r.start ≤ r.end ∧ r.end.val ≤ s.leng then
    ok (sliceFrom (s.val.slice r.start r.end) (by have := s.property; scalar_tac))
  else fail .panic

/-- `&mut s[a..b]` in linear time. -/
def rangeIndexMut {T : Type u} (r : Range Usize) (s : Slice T) :
    Result (Slice T × (Slice T → Slice T)) :=
  if r.start ≤ r.end ∧ r.end.val ≤ s.leng then
    ok (sliceFrom (s.val.slice r.start r.end) (by have := s.property; scalar_tac),
      fun s' => sliceFrom (List.setSlice! s.val r.start s') (by simp))
  else fail .panic

@[csimp] theorem range_index_eq :
    @core.slice.index.SliceIndexRangeUsizeSlice.index = @rangeIndex := by
  funext T r s
  simp [core.slice.index.SliceIndexRangeUsizeSlice.index, rangeIndex, slice_from_eq,
    ← slice_val_length]

@[csimp] theorem range_index_mut_eq :
    @core.slice.index.SliceIndexRangeUsizeSlice.index_mut = @rangeIndexMut := by
  funext T r s
  simp [core.slice.index.SliceIndexRangeUsizeSlice.index_mut, rangeIndexMut, slice_from_eq,
    ← slice_val_length]

/-- The operations of indexing by a range, with the faster `index` and `index_mut`. -/
@[reducible] def rangeSlice (T : Type u) :
    core.slice.index.SliceIndex (Range Usize) (Slice T) (Slice T) :=
  { core.slice.index.SliceIndexRangeUsizeSlice T with
    index := rangeIndex
    index_mut := rangeIndexMut }

@[csimp] theorem range_slice_eq :
    @core.slice.index.SliceIndexRangeUsizeSlice = @rangeSlice := by
  funext T
  rw [core.slice.index.SliceIndexRangeUsizeSlice, range_index_eq, range_index_mut_eq]

end Bridge.Refine
