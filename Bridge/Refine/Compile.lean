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

/-! ## Functions that Aeneas compiles with the slow conversion

Each definition below repeats the body of an Aeneas function. Compiled here, after the equations
above, it builds its result with `sliceFrom` or `arrayFrom`; the equation that follows it is `rfl`
and makes compiled code call it in place of Aeneas's. -/

/-- `Slice.drop`, compiled with the faster conversion. -/
def sliceDrop {α : Type u} (s : Slice α) (i : Usize) : Slice α :=
  .from (s.val.drop i.val) (by scalar_tac)

@[csimp] theorem slice_drop_eq : @Slice.drop = @sliceDrop := rfl

/-- `Slice.setAtNat`, compiled with the faster conversion. -/
def sliceSetAtNat {α : Type u} (v : Slice α) (i : ℕ) (x : α) : Slice α :=
  .from (v.val.set i x) (by have := v.property; simp [*])

@[csimp] theorem slice_setAtNat_eq : @Slice.setAtNat = @sliceSetAtNat := rfl

/-- `Slice.set`, compiled with the faster conversion. -/
def sliceSet {α : Type u} (v : Slice α) (i : Usize) (x : α) : Slice α :=
  sliceSetAtNat v i.val x

@[csimp] theorem slice_set_eq : @Slice.set = @sliceSet := rfl

/-- `Slice.update`, compiled with the faster conversion. -/
def sliceUpdate {α : Type u} (v : Slice α) (i : Usize) (x : α) : Result (Slice α) :=
  match v.val[i.val]? with
  | none => fail .arrayOutOfBounds
  | some _ => ok (.from (v.val.set i.val x) (by have := v.property; simp [*]))

@[csimp] theorem slice_update_eq : @Slice.update = @sliceUpdate := rfl

/-- `Array.set`, compiled with the faster conversion. -/
def arraySet {α : Type u} {n : Usize} (v : Std.Array α n) (i : Usize) (x : α) : Std.Array α n :=
  .from (v.val.set i.val x) (by have := v.property; simp [*])

@[csimp] theorem array_set_eq : @Std.Array.set = @arraySet := rfl

/-- `Array.update`, compiled with the faster conversion. -/
def arrayUpdate {α : Type u} {n : Usize} (v : Std.Array α n) (i : Usize) (x : α) :
    Result (Std.Array α n) :=
  match v[i]? with
  | none => fail .arrayOutOfBounds
  | some _ => ok (.from (v.val.set i.val x) (by have := v.property; simp [*]))

@[csimp] theorem array_update_eq : @Std.Array.update = @arrayUpdate := rfl

/-- `Array.repeat`, compiled with the faster conversion. -/
def arrayRepeat {α : Type u} (n : Usize) (x : α) : Std.Array α n :=
  .from (List.replicate n.val x) (by simp_all)

@[csimp] theorem array_repeat_eq : @Std.Array.repeat = @arrayRepeat := rfl

/-- `Array.make`, compiled with the faster conversion. -/
def arrayMake {α : Type u} (n : Usize) (init : List α) (hl : init.length = n.val) :
    Std.Array α n :=
  .from init (by apply hl)

@[csimp] theorem array_make_eq : @Std.Array.make = @arrayMake := rfl

/-- `<[T]>::split_at`, compiled with the faster conversion. -/
def splitAt {T : Type u} (s : Slice T) (n : Usize) : Result (Slice T × Slice T) :=
  if h0 : n ≤ s.length then
    ok (.from (s.val.splitAt n.val).fst (by scalar_tac),
      .from (s.val.splitAt n.val).snd (by scalar_tac))
  else fail .panic

@[csimp] theorem split_at_eq : @core.slice.Slice.split_at = @splitAt := rfl

/-- `&s[a..]`, compiled with the faster conversion. -/
def rangeFromIndex {T : Type u} (r : RangeFrom Usize) (s : Slice T) : Result (Slice T) :=
  if r.start.val ≤ s.length then ok (sliceDrop s r.start) else fail .undef

@[csimp] theorem range_from_index_eq :
    @core.slice.index.SliceIndexRangeFromUsizeSlice.index = @rangeFromIndex := rfl

/-- `&mut s[a..]`, compiled with the faster conversion. -/
def rangeFromIndexMut {T : Type u} (r : RangeFrom Usize) (s : Slice T) :
    Result (Slice T × (Slice T → Slice T)) :=
  if r.start ≤ s.length then
    ok (sliceDrop s r.start, fun s2 => .from (s.val.setSlice! r.start s2) (by simp))
  else fail .panic

@[csimp] theorem range_from_index_mut_eq :
    @core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut = @rangeFromIndexMut := rfl

/-- The operations of indexing from a position, with the faster `index` and `index_mut`. -/
@[reducible] def rangeFromSlice (T : Type u) :
    core.slice.index.SliceIndex (RangeFrom Usize) (Slice T) (Slice T) :=
  { core.slice.index.SliceIndexRangeFromUsizeSlice T with
    index := rangeFromIndex
    index_mut := rangeFromIndexMut }

@[csimp] theorem range_from_slice_eq :
    @core.slice.index.SliceIndexRangeFromUsizeSlice = @rangeFromSlice := rfl

end Bridge.Refine
