module

public import Bridge.MlDsa.KeyEncoding
import all LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# Signature encoding in `libcrux-ml-dsa`

A signature is `c̃`, the response `z` packed polynomial by polynomial, and the hints. The crate
    packs
the hints row by row: the positions of the ones, then where each row ends. The specifications here
describe that packing as a fold (`hintPackFold`) and the model's `HintBitPack` as the same fold, and
describe unpacking by when an encoding is well formed (`HintsOk`) and which hints it sets
(`hintBit`), for the crate and for the model's `HintBitUnpack` alike.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLDSA MLDSA.Concrete

namespace Bridge.MlDsa

open libcrux_ml_dsa Bridge.Refine

/-! ## Packing the hints -/

/-- The byte `j mod 256`. -/
def byteOf (j : ℕ) : Std.U8 := ⟨BitVec.ofNat 8 j⟩

/-- One step of the crate's hint loop over a row: a one at `j` writes `j` at `base + count`. -/
def hintRowStep (row : ℕ → Bool) (base : ℕ) (st : List Std.U8 × ℕ) (j : ℕ) : List Std.U8 × ℕ :=
  if row j then (st.1.set (base + st.2) (byteOf j), st.2 + 1) else st

/-- The crate's hint loop over the first `n` entries of a row. -/
def hintRowFold (row : ℕ → Bool) (base : ℕ) (st : List Std.U8 × ℕ) (n : ℕ) : List Std.U8 × ℕ :=
  (List.range n).foldl (hintRowStep row base) st

/-- The row loop one entry further. -/
theorem hintRowFold_succ (row base st n) :
    hintRowFold row base st (n + 1) = hintRowStep row base (hintRowFold row base st n) n := by
  simp [hintRowFold, List.range_succ, List.foldl_append]

/-- The number of ones among the first `n` entries of a row. -/
def onesBelow (row : ℕ → Bool) (n : ℕ) : ℕ := ((List.range n).filter row).length

/-- Counting the ones one entry further. -/
theorem onesBelow_succ (row n) : onesBelow row (n + 1) = onesBelow row n + if row n then 1 else 0
    := by
  simp only [onesBelow, List.range_succ, List.filter_append, List.length_append]
  by_cases h : row n <;> simp [List.filter, h]

/-- Counting the ones is monotone. -/
theorem onesBelow_mono (row) {a b : ℕ} (h : a ≤ b) : onesBelow row a ≤ onesBelow row b := by
  induction b with
  | zero => simp at h; subst h; rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [onesBelow_succ]; have := ih (by omega); omega
    · rw [show a = b + 1 by omega]

/-- The row loop's count is the number of ones seen. -/
theorem hintRowFold_snd (row base st n) : (hintRowFold row base st n).2 = st.2 + onesBelow row n :=
    by
  induction n with
  | zero => simp [hintRowFold, onesBelow]
  | succ n ih =>
    rw [hintRowFold_succ, onesBelow_succ]
    unfold hintRowStep; split <;> simp_all; omega

/-- The row loop keeps the length. -/
theorem hintRowFold_length (row base st n) : (hintRowFold row base st n).1.length = st.1.length :=
    by
  induction n with
  | zero => simp [hintRowFold]
  | succ n ih => rw [hintRowFold_succ]; unfold hintRowStep; split <;> simp_all

/-- Casting an index to a byte. -/
theorem cast_u8_eq (j : Usize) : UScalar.cast .U8 j = byteOf j.val := by
  simp only [byteOf, UScalar.cast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [UScalar.bv_toNat]

/-- The rows of a hint array: `true` where the entry is `1`. -/
def hintRows (hint : Slice (Array Std.I32 256#usize)) (i j : ℕ) : Bool :=
  decide ((hint.val[i]!).val[j]! = 1#i32)

/-- **The crate's hint loop over one row** is the row fold. -/
theorem hint_inner_spec (hint : Slice (Array Std.I32 256#usize)) (offset i : Usize)
    (sig : Slice Std.U8) (c : Usize) (ω : ℕ) (hi : i.val < hint.length)
    (hfit : c.val + onesBelow (hintRows hint i.val) 256 ≤ ω)
    (hlen : offset.val + ω ≤ sig.length) :
    encoding.signature.serialize_loop1_loop0 { start := 0#usize, «end» := 256#usize } hint sig
      offset c i ⦃ r => r.1.val = (hintRowFold (hintRows hint i.val) offset.val (sig.val, c.val)
          256).1 ∧
        r.2.val = c.val + onesBelow (hintRows hint i.val) 256 ⦄ := by
  unfold encoding.signature.serialize_loop1_loop0
  refine Bridge.Refine.range_loop_spec _ 256#usize (fun j (st : Slice Std.U8 × Usize) =>
    j ≤ 256 ∧ (st.1.val, st.2.val) = hintRowFold (hintRows hint i.val) offset.val (sig.val, c.val)
        j)
    _ ?_ ?_ 0#usize (sig, c) (by simp) ⟨by simp, by simp [hintRowFold]⟩
  · rintro j ⟨s, t⟩ hj ⟨_, hinv⟩
    simp only [encoding.signature.serialize_loop1_loop0.body]
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j 256#usize hj
    simp only [hn, bind_ok]
    have hj256 : j.val < 256 := by simpa using hj
    have ht : t.val = c.val + onesBelow (hintRows hint i.val) j.val := by
      have := congrArg Prod.snd hinv; rw [hintRowFold_snd] at this; simpa using this
    have hsl : s.length = sig.length := by
      have := congrArg (fun p => p.1.length) hinv; simp only [hintRowFold_length] at this
      simpa [Slice.length] using this
    step as ⟨a, ha⟩
    step as ⟨e, he⟩
    have hie : hintRows hint i.val j.val = decide (e = 1#i32) := by
      have h1 : hint.val[i.val]! = a := by
        rw [ha, getElem!_pos hint.val i.val (by simpa [Slice.length] using hi)]
      have h2 : a.val[j.val]! = e := by
        rw [he, getElem!_pos a.val j.val (by simp; omega)]
      simp only [hintRows, h1, h2]
    by_cases hone : e = 1#i32
    · have hrow : hintRows hint i.val j.val = true := by simp [hie, hone]
      have hm := onesBelow_mono (hintRows hint i.val) (show j.val + 1 ≤ 256 by omega)
      rw [onesBelow_succ, hrow] at hm; simp only [↓reduceIte] at hm
      simp only [hone, ↓reduceIte]
      step as ⟨p, hp⟩
      step as ⟨b, hb⟩
      step as ⟨s2, hs2⟩
      step as ⟨t2, ht2⟩
      refine ⟨j', _, hj', by omega, ?_, rfl⟩
      rw [hintRowFold_succ, ← hinv]
      simp only [hintRowStep, hrow, ↓reduceIte, Prod.mk.injEq]
      refine ⟨?_, by omega⟩
      rw [hs2, Slice.set_val_eq, hp, hb, cast_u8_eq]
    · have hrow : hintRows hint i.val j.val = false := by simp [hie, hone]
      simp only [hone, ↓reduceIte, WP.spec_ok]
      refine ⟨j', _, hj', by omega, ?_, rfl⟩
      rw [hintRowFold_succ, ← hinv]
      simp [hintRowStep, hrow]
  · rintro j ⟨s, t⟩ hj ⟨_, hinv⟩
    simp only [encoding.signature.serialize_loop1_loop0.body]
    rw [Bridge.Refine.next_of_not_lt j 256#usize (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done (s, t))) _
    rw [WP.spec_ok]
    change _ = hintRowFold _ _ _ 256 at hinv
    refine ⟨_, rfl, ?_, ?_⟩
    · have := congrArg Prod.fst hinv; simpa using this
    · have := congrArg Prod.snd hinv; rw [hintRowFold_snd] at this; simpa using this

/-- One step of the crate's hint loop over the rows: the row, then its end count at
`off + ω + i`. -/
def hintPackStep (rows : ℕ → ℕ → Bool) (off ω : ℕ) (st : List Std.U8 × ℕ) (i : ℕ) :
    List Std.U8 × ℕ :=
  let st' := hintRowFold (rows i) off st 256
  (st'.1.set (off + ω + i) (byteOf st'.2), st'.2)

/-- The crate's hint loop over the first `k` rows. -/
def hintPackFold (rows : ℕ → ℕ → Bool) (off ω : ℕ) (st : List Std.U8 × ℕ) (k : ℕ) :
    List Std.U8 × ℕ :=
  (List.range k).foldl (hintPackStep rows off ω) st

/-- The number of ones in the first `k` rows. -/
def hintTotal (rows : ℕ → ℕ → Bool) (k : ℕ) : ℕ :=
  ((List.range k).map fun i => onesBelow (rows i) 256).sum

/-- The hint loop one row further. -/
theorem hintPackFold_succ (rows off ω st k) :
    hintPackFold rows off ω st (k + 1) = hintPackStep rows off ω (hintPackFold rows off ω st k) k
        := by
  simp [hintPackFold, List.range_succ, List.foldl_append]

/-- Counting the ones one row further. -/
theorem hintTotal_succ (rows k) : hintTotal rows (k + 1) = hintTotal rows k + onesBelow (rows k)
    256 := by
  simp [hintTotal, List.range_succ]

/-- Counting the ones over rows is monotone. -/
theorem hintTotal_mono (rows) {a b : ℕ} (h : a ≤ b) : hintTotal rows a ≤ hintTotal rows b := by
  induction b with
  | zero => simp at h; subst h; rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [hintTotal_succ]; have := ih (by omega); omega
    · rw [show a = b + 1 by omega]

/-- The hint loop's count is the number of ones in the rows seen. -/
theorem hintPackFold_snd (rows off ω st k) :
    (hintPackFold rows off ω st k).2 = st.2 + hintTotal rows k := by
  induction k with
  | zero => simp [hintPackFold, hintTotal]
  | succ k ih =>
    rw [hintPackFold_succ, hintTotal_succ]
    simp only [hintPackStep, hintRowFold_snd, ih]; omega

/-- The hint loop keeps the length. -/
theorem hintPackFold_length (rows off ω st k) :
    (hintPackFold rows off ω st k).1.length = st.1.length := by
  induction k with
  | zero => simp [hintPackFold]
  | succ k ih => rw [hintPackFold_succ]; simp [hintPackStep, hintRowFold_length, ih]

/-- **The crate's hint packing** is the hint fold, when there are at most `ω` ones. -/
theorem hint_pack_spec (hint : Slice (Array Std.I32 256#usize)) (rowsA maxOnes offset : Usize)
    (sig : Slice Std.U8) (hk : rowsA.val ≤ hint.length)
    (htot : hintTotal (hintRows hint) rowsA.val ≤ maxOnes.val)
    (hlen : offset.val + maxOnes.val + rowsA.val ≤ sig.length) :
    encoding.signature.serialize_loop1 { start := 0#usize, «end» := rowsA } hint maxOnes sig
      offset 0#usize ⦃ r =>
        r.val = (hintPackFold (hintRows hint) offset.val maxOnes.val (sig.val, 0) rowsA.val).1 ⦄ :=
            by
  unfold encoding.signature.serialize_loop1
  refine Bridge.Refine.range_loop_spec _ rowsA (fun i (st : Slice Std.U8 × Usize) =>
    (st.1.val, st.2.val) = hintPackFold (hintRows hint) offset.val maxOnes.val (sig.val, 0) i)
    _ ?_ ?_ 0#usize (sig, 0#usize) (by simp) (by simp [hintPackFold])
  · rintro i ⟨s, t⟩ hi hinv
    simp only [encoding.signature.serialize_loop1.body]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i rowsA hi
    simp only [hn, bind_ok]
    have ht : t.val = hintTotal (hintRows hint) i.val := by
      have := congrArg Prod.snd hinv; rw [hintPackFold_snd] at this; simpa using this
    have hsl : s.length = sig.length := by
      have := congrArg (fun p => p.1.length) hinv; simp only [hintPackFold_length] at this
      simpa [Slice.length] using this
    have hm := hintTotal_mono (hintRows hint) (show i.val + 1 ≤ rowsA.val by omega)
    rw [hintTotal_succ] at hm
    step as ⟨a, ha⟩
    step as ⟨sa, hsa⟩
    have h256 : Slice.len sa = 256#usize := by
      rw [UScalar.eq_equiv]; simp [Slice.len, hsa]
    rw [h256]
    refine WP.spec_bind (hint_inner_spec hint offset i s t maxOnes.val (by omega) (by omega)
      (by omega)) (fun r hr => ?_)
    obtain ⟨r1, r2⟩ := r
    obtain ⟨hr1, hr2⟩ := hr
    have hr1l : r1.length = sig.length := by
      rw [← hsl]; simp only [Slice.length] at hr1 ⊢; rw [hr1, hintRowFold_length]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨b, hb⟩
    step as ⟨s2, hs2⟩
    refine ⟨i', _, hi', ?_, rfl⟩
    rw [hintPackFold_succ, ← hinv]
    simp only [hintPackStep, Prod.mk.injEq]
    refine ⟨?_, by simp [hr2, hintRowFold_snd]⟩
    rw [hs2, Slice.set_val_eq, hq, hp, hb, cast_u8_eq, hr1, hr2, hintRowFold_snd]
  · rintro i ⟨s, t⟩ hi hinv
    simp only [encoding.signature.serialize_loop1.body]
    rw [Bridge.Refine.next_of_not_lt i rowsA (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done s)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, by have := congrArg Prod.fst hinv; simpa using this⟩

/-- One step of the model's hint loop over a row. -/
def modelRowStep (row : ℕ → Bool) (ω : ℕ) (b : Array UInt8 × ℕ) (a : ℕ) : Array UInt8 × ℕ :=
  if row a then if b.2 < ω then (b.1.set! b.2 a.toUInt8, b.2 + 1) else (b.1, b.2 + 1) else (b.1,
      b.2)

/-- `byteOf` as a `UInt8`. -/
theorem toUInt8_byteOf (j : ℕ) : toUInt8 (byteOf j) = j.toUInt8 := by
  simp only [toUInt8, byteOf]; rfl

/-- The model's row loop is the crate's row fold, while the count stays within `ω`. -/
theorem modelRow_fold (row : ℕ → Bool) (ω : ℕ) (st : List Std.U8 × ℕ) (arr : Array UInt8)
    (harr : arr.toList = st.1.map toUInt8) (n : ℕ) (hb : st.2 + onesBelow row n ≤ ω) :
    ((List.range n).foldl (modelRowStep row ω) (arr, st.2)).1.toList =
      (hintRowFold row 0 st n).1.map toUInt8 ∧
    ((List.range n).foldl (modelRowStep row ω) (arr, st.2)).2 = (hintRowFold row 0 st n).2 := by
  induction n with
  | zero => simp [hintRowFold, harr]
  | succ n ih =>
    have hb' := hb; rw [onesBelow_succ] at hb'
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [hintRowFold_succ, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hc := hintRowFold_snd row 0 st n
    generalize List.foldl (modelRowStep row ω) (arr, st.2) (List.range n) = F at ih1 ih2 ⊢
    obtain ⟨F1, F2⟩ := F
    dsimp only at ih1 ih2
    subst ih2
    unfold modelRowStep hintRowStep
    by_cases hr : row n
    · simp only [hr, ↓reduceIte] at hb' ⊢
      have hlt : (hintRowFold row 0 st n).2 < ω := by omega
      simp [hlt, ih1, List.map_set, toUInt8_byteOf]
    · simp [hr, ih1]

/-- One step of the model's hint loop over the rows. -/
def modelPackStep (rows : ℕ → ℕ → Bool) (ω : ℕ) (b : Array UInt8 × ℕ) (a : ℕ) : Array UInt8 × ℕ :=
  let r := (List.range 256).foldl (modelRowStep (rows a) ω) (b.1, b.2)
  (r.1.set! (ω + a) r.2.toUInt8, r.2)

/-- The model's hint loop is the crate's hint fold, while the count stays within `ω`. -/
theorem modelPack_fold (rows : ℕ → ℕ → Bool) (ω : ℕ) (st : List Std.U8 × ℕ) (arr : Array UInt8)
    (harr : arr.toList = st.1.map toUInt8) (k : ℕ) (hb : st.2 + hintTotal rows k ≤ ω) :
    ((List.range k).foldl (modelPackStep rows ω) (arr, st.2)).1.toList =
      (hintPackFold rows 0 ω st k).1.map toUInt8 ∧
    ((List.range k).foldl (modelPackStep rows ω) (arr, st.2)).2 = (hintPackFold rows 0 ω st k).2 :=
        by
  induction k with
  | zero => simp [hintPackFold, harr]
  | succ k ih =>
    have hb' := hb; rw [hintTotal_succ] at hb'
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [hintPackFold_succ, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hc := hintPackFold_snd rows 0 ω st k
    generalize List.foldl (modelPackStep rows ω) (arr, st.2) (List.range k) = F at ih1 ih2 ⊢
    obtain ⟨F1, F2⟩ := F
    dsimp only at ih1 ih2
    subst ih2
    obtain ⟨r1, r2⟩ := modelRow_fold (rows k) ω (hintPackFold rows 0 ω st k) F1 ih1 256 (by omega)
    simp only [modelPackStep, hintPackStep, Nat.zero_add]
    rw [Array.toList_set!, r1, r2, List.map_set, toUInt8_byteOf]
    simp

/-- The rows of a model hint vector. -/
def modelHintRows {k : ℕ} (h : Vector Hint k) (i j : ℕ) : Bool :=
  (h.toArray.getD i (Vector.ofFn fun _ => false)).toArray.getD j false

/-- Both branches yield, so the `if` moves inside. -/
theorem ite_pure_yield {m : Type → Type} [Pure m] {β : Type} (c : Prop) [Decidable c] (x y : β) :
    (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : m (ForInStep β)) =
      pure (ForInStep.yield (if c then x else y)) := by
  split <;> rfl

/-- **The model's `HintBitPack` as the fold**, when the hints have at most `ω` ones. -/
theorem hintBitPack_toList (p : Params) (h : Vector Hint p.k)
    (hb : hintTotal (modelHintRows h) p.k ≤ p.omega) :
    (hintBitPack p h).data.toList = (hintPackFold (modelHintRows h) 0 p.omega
      (List.replicate (p.omega + p.k) 0#u8, 0) p.k).1.map toUInt8 := by
  unfold hintBitPack
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run, ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, ← List.range_eq_range', pure_bind,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have := (modelPack_fold (modelHintRows h) p.omega (List.replicate (p.omega + p.k) 0#u8, 0)
    (Array.replicate (p.omega + p.k) 0)
        (by simp only [Array.toList_replicate, List.map_replicate]; rfl) p.k (by simpa using hb)).1
  exact this

/-- Writing at or past a window's start writes into the window. -/
theorem window_set (l : List Std.U8) (p off W : ℕ) (v : Std.U8) (h : off ≤ p) :
    window (l.set p v) off W = (window l off W).set (p - off) v := by
  simp only [window, List.drop_set, show ¬ p < off by omega, ↓reduceIte, List.take_set]

/-- Writing past a window's end leaves it. -/
theorem window_set_past (l : List Std.U8) (p off W : ℕ) (v : Std.U8) (h : off + W ≤ p) :
    window (l.set p v) off W = window l off W := by
  rw [window_set _ _ _ _ _ (by omega)]
  exact List.set_eq_of_length_le (by simp [window]; omega)

/-- The row fold seen through a window starting at its base. -/
theorem window_hintRowFold (row off st n W) :
    window (hintRowFold row off st n).1 off W = (hintRowFold row 0 (window st.1 off W, st.2) n).1 ∧
    (hintRowFold row off st n).2 = (hintRowFold row 0 (window st.1 off W, st.2) n).2 := by
  induction n with
  | zero => simp [hintRowFold]
  | succ n ih =>
    rw [hintRowFold_succ, hintRowFold_succ]
    obtain ⟨ih1, ih2⟩ := ih
    unfold hintRowStep
    split
    · simp only
      rw [window_set _ _ _ _ _ (by omega), ih1, ih2]
      simp
    · exact ⟨ih1, ih2⟩

/-- The row fold leaves a window before its base. -/
theorem window_hintRowFold_past (row off st n a W) (h : a + W ≤ off) :
    window (hintRowFold row off st n).1 a W = window st.1 a W := by
  induction n with
  | zero => simp [hintRowFold]
  | succ n ih =>
    rw [hintRowFold_succ]
    unfold hintRowStep
    split
    · rw [window_set_past _ _ _ _ _ (by omega), ih]
    · exact ih

/-- The hint fold seen through a window starting at its base: the fold at base `0`. -/
theorem window_hintPackFold (rows off ω st k W) :
    window (hintPackFold rows off ω st k).1 off W =
      (hintPackFold rows 0 ω (window st.1 off W, st.2) k).1 ∧
    (hintPackFold rows off ω st k).2 = (hintPackFold rows 0 ω (window st.1 off W, st.2) k).2 := by
  induction k with
  | zero => simp [hintPackFold]
  | succ k ih =>
    rw [hintPackFold_succ, hintPackFold_succ]
    obtain ⟨ih1, ih2⟩ := ih
    simp only [hintPackStep]
    obtain ⟨r1, r2⟩ := window_hintRowFold (rows k) off (hintPackFold rows off ω st k) 256 W
    rw [window_set _ _ _ _ _ (by omega), r1, r2]
    have e : (window (hintPackFold rows off ω st k).1 off W, (hintPackFold rows off ω st k).2) =
        hintPackFold rows 0 ω (window st.1 off W, st.2) k := by
      rw [ih1, ih2]
    rw [e, show off + ω + k - off = 0 + ω + k by omega]
    simp

/-- The hint fold leaves a window before its base. -/
theorem window_hintPackFold_past (rows off ω st k a W) (h : a + W ≤ off) :
    window (hintPackFold rows off ω st k).1 a W = window st.1 a W := by
  induction k with
  | zero => simp [hintPackFold]
  | succ k ih =>
    rw [hintPackFold_succ]
    simp only [hintPackStep]
    rw [window_set_past _ _ _ _ _ (by omega), window_hintRowFold_past _ _ _ _ _ _ h, ih]

/-- Packing `z` polynomial by polynomial with `γ1`. -/
theorem sig_loop0_spec (ge W cols : Usize) (hge : ge.val = 17 ∨ ge.val = 19)
    (hW : W.val = 32 * (ge.val + 1)) (zs : Slice Poly) (hcols : cols.val ≤ zs.length)
    (hz : ∀ i < cols.val, ∀ n < 256, -2 ^ ge.val < coeffZ (zs.val[i]!).simd_units n ∧
      coeffZ (zs.val[i]!).simd_units n ≤ 2 ^ ge.val)
    (out : Slice Std.U8) (off : Usize) (hfit : off.val + W.val * cols.val ≤ out.length)
    (Keep : List Std.U8 → Prop)
    (hkeep : ∀ (l v : List Std.U8) (a : ℕ), off.val ≤ a → a + v.length ≤ off.val + W.val * cols.val
        →
      a + v.length ≤ l.length → Keep l → Keep (l.setSlice! a v))
    (hk0 : Keep out.val) :
    encoding.signature.serialize_loop0 portableOps ⟨0#usize, cols⟩ zs ge W out off
      ⦃ o off' => o.length = out.length ∧ off'.val = off.val + W.val * cols.val ∧
        Keep o.val ∧ ∀ i < cols.val, PackedBits (ge.val + 1)
          (fun n => (2 ^ ge.val - coeffZ (zs.val[i]!).simd_units n).toNat)
          ((window o.val (off.val + W.val * i) W.val).map toUInt8) ⦄ := by
  unfold encoding.signature.serialize_loop0
  refine range_loop_spec _ cols (fun j (st : Slice Std.U8 × Usize) =>
      st.1.length = out.length ∧ st.2.val = off.val + W.val * j ∧ Keep st.1.val ∧
      ∀ i < j, PackedBits (ge.val + 1)
          (fun n => (2 ^ ge.val - coeffZ (zs.val[i]!).simd_units n).toNat)
          ((window st.1.val (off.val + W.val * i) W.val).map toUInt8)) _ ?_ ?_
    0#usize (out, off) (by simp) ⟨rfl, by simp, hk0, fun i hi => absurd hi (by simp)⟩
  · rintro j ⟨o, of⟩ hj ⟨hlen, hof, hk, hinv⟩
    dsimp only at hlen hof hk hinv
    have hj' : j.val < zs.length := by omega
    simp only [encoding.signature.serialize_loop0.body]
    obtain ⟨j', hj'', hn⟩ := Bridge.Refine.next_of_lt j cols hj
    simp only [hn, bind_ok]
    step as ⟨pre, hpre⟩
    have hle : W.val * (j.val + 1) ≤ W.val * cols.val := Nat.mul_le_mul_left W.val (by omega)
    rw [Nat.mul_succ] at hle
    have hol : o.val.length = out.length := hlen
    have hfit' : of.val + W.val ≤ o.val.length := by rw [hof, hol]; omega
    step as ⟨i1, hi1⟩
    step as ⟨sl, back, hsl, hsll, hback⟩
    have hpre' : pre = zs.val[j.val]! := by rw [hpre, getElem!_pos zs.val j.val hj']
    subst hpre'
    refine WP.spec_bind (poly_gamma1_serialize_spec ge hge _ sl ?hl (hz j.val hj))
      (fun r ⟨hr, hrb⟩ => ?_)
    case hl => rw [hsll, hi1, ← hW]; omega
    rw [WP.spec_ok]
    have hrl : r.val.length = W.val := by simp only [Slice.length] at hr; rw [hr, hW]
    have hofs : of.val + r.val.length ≤ o.val.length := by rw [hrl]; exact hfit'
    refine ⟨j', _, hj'', ?_, ?_, ?_, fun i hi => ?_, rfl⟩
    · simp [hback, Slice.length, hlen]
    · simp only; rw [hi1, hof]; ring
    · simp only [hback, Slice.setSlice!_val]
      exact hkeep _ _ _ (by rw [hof]; omega) (by rw [hrl, hof]; omega) hofs hk
    · simp only [hback, Slice.setSlice!_val]
      by_cases hij : i = j.val
      · subst hij
        rw [← hof, ← hrl, window_setSlice_self _ _ _ hofs]
        exact hrb
      · rw [window_setSlice_disjoint _ _ _ _ _ hofs
          (by
            rw [hrl, hof]
            rcases Nat.lt_or_gt_of_ne hij with h | h <;> [left; right] <;> nlinarith)]
        exact hinv i (by omega)
  · rintro j ⟨o, of⟩ hj hinv
    simp only [encoding.signature.serialize_loop0.body]
    rw [Bridge.Refine.next_of_not_lt j cols (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done (o, of))) _
    rw [WP.spec_ok]
    refine ⟨(o, of), rfl, ?_⟩
    simpa using hinv

/-- **Signature packing**: `c̃`, then each `z` polynomial packed with `γ1`, then the hint bytes,
written by the hint fold into the last `ω + k` bytes. -/
theorem signature_serialize_spec (chash : Slice Std.U8) (zs : Slice Poly)
    (hint : Slice (Array Std.I32 256#usize)) (chs cols rows ge W omega : Usize)
    (hch : chash.length = chs.val) (hge : ge.val = 17 ∨ ge.val = 19)
    (hW : W.val = 32 * (ge.val + 1)) (hcols : cols.val ≤ zs.length)
    (hz : ∀ i < cols.val, ∀ n < 256, -2 ^ ge.val < coeffZ (zs.val[i]!).simd_units n ∧
      coeffZ (zs.val[i]!).simd_units n ≤ 2 ^ ge.val)
    (hrows : rows.val ≤ hint.length) (htot : hintTotal (hintRows hint) rows.val ≤ omega.val)
    (sig : Slice Std.U8)
    (hsig : sig.length = chs.val + W.val * cols.val + omega.val + rows.val) :
    encoding.signature.serialize portableOps chash zs hint chs cols rows ge W omega sig ⦃ r =>
      r.length = sig.length ∧ window r.val 0 chs.val = chash.val ∧
      (∀ i < cols.val, PackedBits (ge.val + 1)
        (fun n => (2 ^ ge.val - coeffZ (zs.val[i]!).simd_units n).toNat)
        ((window r.val (chs.val + W.val * i) W.val).map toUInt8)) ∧
      window r.val (chs.val + W.val * cols.val) (omega.val + rows.val) =
        (hintPackFold (hintRows hint) 0 omega.val
          (window sig.val (chs.val + W.val * cols.val) (omega.val + rows.val), 0) rows.val).1 ⦄ :=
              by
  unfold encoding.signature.serialize
  have hsv : sig.val.length = chs.val + W.val * cols.val + omega.val + rows.val := hsig
  have hcv : chash.val.length = chs.val := hch
  step as ⟨i, hi⟩
  step as ⟨sa, back, hsa, hsal, hback⟩
  rw [copy_from_slice_eq _ _ _ (by rw [hsa]; simp [List.slice, hi, hcv]; omega)]
  simp only [bind_ok, hback]
  have l1 : 0 + chash.val.length ≤ sig.val.length := by omega
  have hL : (sig.setSlice! 0 chash.val).length = sig.length := by
    simp [Slice.length, List.length_setSlice!]
  let hOff := chs.val + W.val * cols.val
  let Keep : List Std.U8 → Prop := fun l => window l 0 chs.val = chash.val ∧
    window l hOff (omega.val + rows.val) = window sig.val hOff (omega.val + rows.val)
  have hk0 : Keep (sig.setSlice! 0 chash.val).val := by
    simp only [Keep, Slice.setSlice!_val]
    refine ⟨?_, ?_⟩
    · have e := window_setSlice_self _ _ _ l1
      rw [hcv] at e
      exact e
    · exact window_setSlice_disjoint _ _ _ _ _ l1 (Or.inr (by simp only [hOff]; omega))
  refine WP.spec_bind (sig_loop0_spec ge W cols hge hW zs hcols hz _ i
    (by rw [hL, hi]; simp only [Slice.length] at hsig ⊢; omega) Keep
    (fun l v a ha hav hal hk => ?_) hk0) ?_
  · obtain ⟨k1, k2⟩ := hk
    refine ⟨?_, ?_⟩
    · rw [window_setSlice_disjoint _ _ _ _ _ hal (Or.inl (by rw [hi] at ha; omega))]; exact k1
    · rw [window_setSlice_disjoint _ _ _ _ _ hal (Or.inr
          (by rw [hi] at hav; simp only [hOff]; omega))]
      exact k2
  rintro ⟨o, of⟩ ⟨hol, hof, ⟨k1, k2⟩, hpk⟩
  have hof' : of.val = hOff := by rw [hof, hi]; simp [hOff]
  refine WP.spec_mono (hint_pack_spec hint rows omega of o hrows htot
    (by rw [hof', hol, hL]; simp only [hOff]; omega)) ?_
  intro r hr
  have hrl : r.val.length = o.val.length := by rw [hr, hintPackFold_length]
  refine ⟨?_, ?_, fun i hi' => ?_, ?_⟩
  · simp only [Slice.length] at hol hL ⊢; rw [hrl, hol, hL]
  · rw [hr, window_hintPackFold_past _ _ _ _ _ _ _ (by rw [hof']; simp only [hOff]; omega)]
    exact k1
  · rw [hr, window_hintPackFold_past _ _ _ _ _ _ _ (by
      rw [hof']; simp only [hOff]
      have : W.val * (i + 1) ≤ W.val * cols.val := Nat.mul_le_mul_left W.val (by omega)
      rw [Nat.mul_succ] at this; omega)]
    rw [hi] at hpk
    simpa using hpk i hi'
  · have k2' : window o.val of.val (omega.val + rows.val) =
        window sig.val of.val (omega.val + rows.val) := by rw [hof']; exact k2
    rw [hr, show chs.val + W.val * cols.val = of.val from hof'.symm,
      (window_hintPackFold _ _ _ _ _ _).1, k2']

/-! ## Unpacking a signature in the crate -/

/-- Entry `(i, j)` of a hint array. -/
def hval (out : Slice (Array Std.I32 256#usize)) (i j : ℕ) : Std.I32 := (out.val[i]!).val[j]!

/-- The bytes in `[c, e)` increase strictly. -/
def RowOk (b : ℕ → ℕ) (c e : ℕ) : Prop := ∀ t, c < t → t < e → b (t - 1) < b t

/-- Casting a byte to `usize` keeps its value. -/
theorem cast_u8_usize_val (x : Std.U8) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

/-- `set_hint` sets one entry to `1`. -/
theorem set_hint_spec (out : Slice (Array Std.I32 256#usize)) (i j : Usize)
    (hi : i.val < out.length) (hj : j.val < 256) :
    encoding.signature.set_hint out i j ⦃ r => r.length = out.length ∧
      ∀ i' < out.length, ∀ j' < 256,
        hval r i' j' = if i' = i.val ∧ j' = j.val then 1#i32 else hval out i' j' ⦄ := by
  unfold encoding.signature.set_hint
  step as ⟨a, back, ha, hback⟩
  step as ⟨a1, ha1⟩
  refine ⟨by simp [hback], fun i' hi' j' hj' => ?_⟩
  simp only [hval, hback]
  by_cases hii : i' = i.val
  · subst hii
    rw [← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩, ha1]
    by_cases hjj : j' = j.val
    · subst hjj
      rw [← Std.Array.getElem!_Nat_eq, Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp; omega⟩]
      simp
    · rw [← Std.Array.getElem!_Nat_eq, Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
      simp only [hjj, and_false, ↓reduceIte, ha, Std.Array.getElem!_Nat_eq]
      rw [getElem!_pos out.val i.val (by simpa [Slice.length] using hi)]
  · rw [← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]
    simp [hii, Slice.getElem!_Nat_eq]

attribute [local instance] Classical.propDecidable

/-- The byte function of a slice. -/
def bfun (s : Slice Std.U8) (t : ℕ) : ℕ := (s.val[t]!).val

/-- **Unpacking one hint row in the crate**: it fails exactly when the bytes of the row do not
increase, and otherwise sets the entries they name. -/
theorem hint_row_unpack_spec (hs : Slice Std.U8) (prev cur i : Usize)
    (out : Slice (Array Std.I32 256#usize)) (hpc : prev.val ≤ cur.val)
    (hcur : cur.val ≤ hs.length) (hi : i.val < out.length) :
    encoding.signature.deserialize_loop1_loop0 { start := prev, «end» := cur } out hs prev false i
      ⦃ r => (r.2 = true → ¬ RowOk (bfun hs) prev.val cur.val) ∧
        (r.2 = false → RowOk (bfun hs) prev.val cur.val ∧ r.1.length = out.length ∧
          ∀ i' < out.length, ∀ j' < 256, hval r.1 i' j' =
            if i' = i.val ∧ ∃ t, prev.val ≤ t ∧ t < cur.val ∧ bfun hs t = j' then 1#i32
            else hval out i' j') ⦄ := by
  unfold encoding.signature.deserialize_loop1_loop0
  apply loop.spec_decr_nat (fun x => cur.val - x.1.start.val)
    (fun x => x.1.«end» = cur ∧ prev.val ≤ x.1.start.val ∧ x.1.start.val ≤ cur.val ∧
      RowOk (bfun hs) prev.val x.1.start.val ∧ x.2.length = out.length ∧
      ∀ i' < out.length, ∀ j' < 256, hval x.2 i' j' =
        if i' = i.val ∧ ∃ t, prev.val ≤ t ∧ t < x.1.start.val ∧ bfun hs t = j' then 1#i32
        else hval out i' j')
  · rintro ⟨⟨j, e⟩, o⟩ ⟨rfl, hpj, hjc, hok, hol, hinv⟩
    dsimp only at hpj hjc hok hol hinv hpc hcur ⊢
    simp only [encoding.signature.deserialize_loop1_loop0.body]
    by_cases hj : j.val < e.val
    · obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j e hj
      simp only [hn, bind_ok]
      have hjl : j.val < hs.length := by omega
      have hset : ∀ o' : Slice (Array Std.I32 256#usize), o'.length = out.length →
          (∀ i' < out.length, ∀ j'' < 256, hval o' i' j'' =
            if i' = i.val ∧ j'' = bfun hs j.val then 1#i32 else hval o i' j'') →
          ∀ i' < out.length, ∀ j'' < 256, hval o' i' j'' =
            if i' = i.val ∧ ∃ t, prev.val ≤ t ∧ t < j.val + 1 ∧ bfun hs t = j'' then 1#i32
            else hval out i' j'' := by
        intro o' _ ho' i' hi' j'' hj''
        rw [ho' i' hi' j'' hj'', hinv i' hi' j'' hj'']
        by_cases hii : i' = i.val
        · by_cases hb : j'' = bfun hs j.val
          · rw [ite_eq_left ⟨hii, hb⟩, ite_eq_left ⟨hii, j.val, hpj, by omega, hb.symm⟩]
          · rw [ite_eq_right (fun h => hb h.2)]
            by_cases hex : ∃ t, prev.val ≤ t ∧ t < j.val ∧ bfun hs t = j''
            · rw [ite_eq_left ⟨hii, hex⟩,
                ite_eq_left ⟨hii, by obtain ⟨t, a, b, c⟩ := hex; exact ⟨t, a, by omega, c⟩⟩]
            · rw [ite_eq_right (fun h => hex h.2), ite_eq_right]
              rintro ⟨_, t, a, b, c⟩
              rcases Nat.lt_or_ge t j.val with h | h
              · exact hex ⟨t, a, h, c⟩
              · exact hb (by rw [← c, show t = j.val by omega])
        · rw [ite_eq_right (fun h => hii h.1), ite_eq_right (fun h => hii h.1),
            ite_eq_right (fun h => hii h.1)]
      have hbv : ∀ x : Std.U8, x = hs.val[j.val]! → (UScalar.cast .Usize x).val = bfun hs j.val :=
          by
        intro x hx; rw [cast_u8_usize_val, hx]; rfl
      change WP.spec (if j > prev then _ else _) _
      by_cases hgt : j > prev
      · simp only [hgt, ↓reduceIte]
        step as ⟨b1, hb1⟩
        step as ⟨jm, hjm⟩
        step as ⟨b0, hb0⟩
        have e1 : b1.val = bfun hs j.val := by
          rw [hb1, bfun, getElem!_pos hs.val j.val (by simpa [Slice.length] using hjl)]
        have e0 : b0.val = bfun hs (j.val - 1) := by
          rw [hb0, bfun, ← hjm, getElem!_pos hs.val jm.val
              (by simp only [Slice.length] at hjl; omega)]
        by_cases hle : b1 ≤ b0
        · simp only [hle, ↓reduceIte]
          rw [WP.spec_ok]
          refine ⟨fun _ hr => ?_, fun h => absurd h (by simp)⟩
          have := hr j.val (by simpa using hgt) hj
          have : b1.val ≤ b0.val := hle
          omega
        · simp only [hle, ↓reduceIte]
          step as ⟨c1, hc1⟩
          have hc1v : c1.val = bfun hs j.val := by rw [hc1, cast_u8_usize_val, e1]
          step with set_hint_spec o i c1 (by omega) (by rw [hc1v, ← e1]; exact b1.hBounds)
            as ⟨o2, ho2l, ho2⟩
          rw [hj']
          refine ⟨by omega, by omega, fun t h1 h2 => ?_, by rw [ho2l, hol],
            hset o2 (by rw [ho2l, hol]) (fun i' hi' j'' hj'' =>
                by rw [ho2 i' (by omega) j'' hj'', hc1v]),
            by omega⟩
          · rcases Nat.lt_or_ge t j.val with h | h
            · exact hok t h1 h
            · have : ¬ b1.val ≤ b0.val := hle
              rw [show t = j.val by omega]; omega
      · simp only [hgt, ↓reduceIte]
        step as ⟨b1, hb1⟩
        step as ⟨c1, hc1⟩
        have hc1v : c1.val = bfun hs j.val := by
          rw [hc1, cast_u8_usize_val, hb1, bfun, getElem!_pos hs.val j.val
              (by simpa [Slice.length] using hjl)]
        step with set_hint_spec o i c1 (by omega) (by rw [hc1v]; exact (hs.val[j.val]!).hBounds)
          as ⟨o2, ho2l, ho2⟩
        have hjp : j.val = prev.val := by have : ¬ prev.val < j.val := hgt; omega
        rw [hj']
        refine ⟨by omega, by omega, fun t h1 h2 => absurd h2 (by omega), by rw [ho2l, hol],
          hset o2 (by rw [ho2l, hol]) (fun i' hi' j'' hj'' =>
              by rw [ho2 i' (by omega) j'' hj'', hc1v]),
          by omega⟩
    · rw [Bridge.Refine.next_of_not_lt j e hj]
      simp only [bind_ok]
      show WP.spec (ok (done (o, false))) _
      rw [WP.spec_ok]
      have hje : j.val = e.val := by omega
      refine ⟨by simp, fun _ => ⟨?_, hol, ?_⟩⟩
      · rw [← hje]; exact hok
      · rw [← hje]; exact hinv
  · refine ⟨rfl, le_refl _, hpc, fun t h1 h2 => absurd h2 (by dsimp only; omega), rfl,
      fun i' _ j' _ => ?_⟩
    dsimp only
    rw [ite_eq_right (by rintro ⟨_, t, h1, h2, _⟩; omega)]

/-- Where row `i` of the hints ends: byte `ω + i`. -/
def hEnd (b : ℕ → ℕ) (ω i : ℕ) : ℕ := b (ω + i)

/-- Where row `i` of the hints starts: `0`, then where the row before ends. -/
def hStart (b : ℕ → ℕ) (ω : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => b (ω + i)

/-- The first `n` rows of a hint encoding are well formed. -/
def RowsOk (b : ℕ → ℕ) (ω n : ℕ) : Prop :=
  ∀ i < n, hStart b ω i ≤ hEnd b ω i ∧ hEnd b ω i ≤ ω ∧ RowOk b (hStart b ω i) (hEnd b ω i)

/-- Hint `(i, j)` is set: `j` is among the bytes of row `i`. -/
def hintBit (b : ℕ → ℕ) (ω i j : ℕ) : Prop := ∃ t, hStart b ω i ≤ t ∧ t < hEnd b ω i ∧ b t = j

/-- **Unpacking the hint rows in the crate**, into hints that start at zero. -/
theorem hint_unpack_rows_spec (hs : Slice Std.U8) (rows omega : Usize)
    (out : Slice (Array Std.I32 256#usize)) (hrows : rows.val ≤ out.length)
    (hlen : hs.length = omega.val + rows.val)
    (hz : ∀ i < out.length, ∀ j < 256, hval out i j = 0#i32) :
    encoding.signature.deserialize_loop1 { start := 0#usize, «end» := rows } omega out hs 0#usize
        false
      ⦃ r => (r.2.2 = true → ¬ RowsOk (bfun hs) omega.val rows.val) ∧
        (r.2.2 = false → RowsOk (bfun hs) omega.val rows.val ∧
          r.2.1.val = hStart (bfun hs) omega.val rows.val ∧ r.1.length = out.length ∧
          ∀ i < out.length, ∀ j < 256, hval r.1 i j =
            if i < rows.val ∧ hintBit (bfun hs) omega.val i j then 1#i32 else 0#i32) ⦄ := by
  unfold encoding.signature.deserialize_loop1
  apply loop.spec_decr_nat (fun x => rows.val - x.1.start.val)
    (fun x => x.1.«end» = rows ∧ x.1.start.val ≤ rows.val ∧ x.2.2.2 = false ∧
      x.2.2.1.val = hStart (bfun hs) omega.val x.1.start.val ∧
      RowsOk (bfun hs) omega.val x.1.start.val ∧ x.2.1.length = out.length ∧
      ∀ i < out.length, ∀ j < 256, hval x.2.1 i j =
        if i < x.1.start.val ∧ hintBit (bfun hs) omega.val i j then 1#i32 else 0#i32)
  · rintro ⟨⟨i, e⟩, o, prev, mal⟩ ⟨rfl, hie, hmal, hprev, hok, hol, hinv⟩
    dsimp only at hie hmal hprev hok hol hinv hrows hlen ⊢
    subst hmal
    simp only [encoding.signature.deserialize_loop1.body]
    by_cases hi : i.val < e.val
    · obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i e hi
      simp only [hn, bind_ok]
      change WP.spec (do let i1 ← omega + i; _) _
      step as ⟨p1, hp1⟩
      step as ⟨cb, hcb⟩
      step as ⟨cur, hcur⟩
      have hcurv : cur.val = hEnd (bfun hs) omega.val i.val := by
        rw [hcur, cast_u8_usize_val, hcb, hEnd, bfun, ← hp1,
          getElem!_pos hs.val p1.val (by simp only [Slice.length] at hlen; omega)]
      have hiv : i.val < e.val := hi
      by_cases hlt : cur < prev
      · simp only [hlt, ↓reduceIte]
        rw [WP.spec_ok]
        refine ⟨fun _ hr => ?_, fun h => absurd h (by simp)⟩
        have := (hr i.val hiv).1
        have : cur.val < prev.val := hlt
        omega
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : cur > omega
        · simp only [hgt, ↓reduceIte]
          rw [WP.spec_ok]
          refine ⟨fun _ hr => ?_, fun h => absurd h (by simp)⟩
          have := (hr i.val hiv).2.1
          have : omega.val < cur.val := hgt
          omega
        · simp only [hgt, ↓reduceIte]
          have h1 : prev.val ≤ cur.val := by have : ¬ cur.val < prev.val := hlt; omega
          have h2 : cur.val ≤ omega.val := by have : ¬ omega.val < cur.val := hgt; omega
          refine WP.spec_bind (hint_row_unpack_spec hs prev cur i o h1 (by omega) (by omega))
            (fun r hr => ?_)
          obtain ⟨o1, m1⟩ := r
          obtain ⟨hr1, hr2⟩ := hr
          dsimp only at hr1 hr2
          cases m1
          · obtain ⟨hrow, ho1l, ho1⟩ := hr2 rfl
            show WP.spec (ok (cont (({ start := i', «end» := e } : core.ops.range.Range Usize), o1,
                cur, false))) _
            rw [WP.spec_ok]
            have hst : hStart (bfun hs) omega.val (i.val + 1) = hEnd (bfun hs) omega.val i.val :=
                rfl
            refine ⟨rfl, ?_, rfl, ?_, fun i2 hi2 => ?_, ?_, fun i2 hi2 j hj => ?_, ?_⟩
            · dsimp only; omega
            · dsimp only; rw [hi', hst, hcurv]
            · dsimp only at hi2; rw [hi'] at hi2
              rcases Nat.lt_or_ge i2 i.val with h | h
              · exact hok i2 h
              · rw [show i2 = i.val by omega, ← hprev, ← hcurv]; exact ⟨h1, h2, hrow⟩
            · dsimp only; rw [ho1l, hol]
            · dsimp only; rw [hi', ho1 i2 (by omega) j hj, hinv i2 hi2 j hj]
              by_cases hii : i2 = i.val
              · rw [hii]
                simp only [hintBit, ← hprev, ← hcurv, lt_irrefl, false_and, true_and, ↓reduceIte,
                  show i.val < i.val + 1 from by omega]
              · simp only [hii, false_and, ↓reduceIte, show i2 < i.val + 1 ↔ i2 < i.val by omega]
            · dsimp only; omega
          · show WP.spec (ok (done (o1, prev, true))) _
            rw [WP.spec_ok]
            refine ⟨fun _ hr => hr1 rfl ?_, fun h => absurd h (by simp)⟩
            have := (hr i.val hiv).2.2
            rwa [← hprev, ← hcurv] at this
    · rw [Bridge.Refine.next_of_not_lt i e hi]
      simp only [bind_ok]
      show WP.spec (ok (done (o, prev, false))) _
      rw [WP.spec_ok]
      have hie' : i.val = e.val := by omega
      refine ⟨by simp, fun _ => ⟨?_, ?_, hol, ?_⟩⟩
      · rw [← hie']; exact hok
      · rw [← hie']; exact hprev
      · rw [← hie']; exact hinv
  · refine ⟨rfl, by simp, rfl, by simp [hStart], fun i hi => absurd hi (by simp), rfl,
      fun i hi j hj => ?_⟩
    rw [hz i hi j hj, ite_eq_right (fun h => absurd h.1 (by simp))]

/-- The crate's check that the bytes after the rows are zero. -/
theorem hint_trailing_spec (hs : Slice Std.U8) (prev omega : Usize) (mal : Bool)
    (hlen : omega.val ≤ hs.length) :
    encoding.signature.deserialize_loop2 { start := prev, «end» := omega } hs mal
      ⦃ r => (r = false ↔ mal = false ∧ ∀ t, prev.val ≤ t → t < omega.val → bfun hs t = 0) ⦄ := by
  unfold encoding.signature.deserialize_loop2
  apply loop.spec_decr_nat (fun x => omega.val - x.start.val)
    (fun x => x.«end» = omega ∧ prev.val ≤ x.start.val ∧
      ∀ t, prev.val ≤ t → t < x.start.val → t < omega.val → bfun hs t = 0)
  · rintro ⟨j, e⟩ ⟨rfl, hpj, hinv⟩
    dsimp only at hpj hinv hlen ⊢
    simp only [encoding.signature.deserialize_loop2.body]
    by_cases hj : j.val < e.val
    · obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j e hj
      simp only [hn, bind_ok]
      change WP.spec (do let i ← hs.index_usize j; _) _
      step as ⟨b, hb⟩
      have hbv : b.val = bfun hs j.val := by
        rw [hb, bfun, getElem!_pos hs.val j.val (by simp only [Slice.length] at hlen; omega)]
      by_cases hz : b = 0#u8
      · have : (b != 0#u8) = false := by simp [hz]
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        show WP.spec (ok (cont ({ start := j', «end» := e } : core.ops.range.Range Usize))) _
        rw [WP.spec_ok]
        refine ⟨rfl, by simp only; omega, fun t h1 h2 h3 => ?_, by simp only; omega⟩
        rcases Nat.lt_or_ge t j.val with h | h
        · exact hinv t h1 h h3
        · rw [show t = j.val by simp only at h2; omega, ← hbv, hz]; rfl
      · have : (b != 0#u8) = true := by simpa using hz
        simp only [this, ↓reduceIte]
        rw [WP.spec_ok]
        simp only [Bool.true_eq_false, false_iff, not_and, not_forall]
        intro _
        refine ⟨j.val, hpj, hj, ?_⟩
        rw [← hbv]; intro h; exact hz (by rw [UScalar.eq_equiv]; simpa using h)
    · rw [Bridge.Refine.next_of_not_lt j e hj]
      simp only [bind_ok]
      show WP.spec (ok (done mal)) _
      rw [WP.spec_ok]
      constructor
      · intro h; exact ⟨h, fun t h1 h3 => hinv t h1 (by omega) h3⟩
      · intro h; exact h.1
  · exact ⟨rfl, le_refl _, fun t h1 h2 => absurd h2 (by dsimp only at h2; omega)⟩

/-- Unpacking `z` polynomial by polynomial with `γ1`. -/
theorem sig_z_unpack_spec (ge W cols : Usize) (hge : ge.val = 17 ∨ ge.val = 19)
    (hW : W.val = 32 * (ge.val + 1)) (out : Slice Poly) (srs : Slice Std.U8)
    (hcols : cols.val ≤ out.length) (hs : srs.length = W.val * cols.val) :
    encoding.signature.deserialize_loop0 portableOps { start := 0#usize, «end» := cols } ge W out
        srs
      ⦃ r => r.length = out.length ∧ ∀ i < cols.val, ∀ m < 256, coeffZ (r.val[i]!).simd_units m =
        2 ^ ge.val - bitsNat (ge.val + 1)
          (fun t => byteBit (window srs.val (W.val * i) W.val) ((ge.val + 1) * m + t)) ⦄ := by
  unfold encoding.signature.deserialize_loop0
  have hsv : srs.val.length = W.val * cols.val := hs
  refine Bridge.Refine.range_loop_spec _ cols (fun j o => o.length = out.length ∧ ∀ i < j, ∀ m <
      256,
    coeffZ (o.val[i]!).simd_units m = 2 ^ ge.val - bitsNat (ge.val + 1)
      (fun t => byteBit (window srs.val (W.val * i) W.val) ((ge.val + 1) * m + t))) _ ?_ ?_
    0#usize out (by simp) ⟨rfl, fun i hi => absurd hi (by simp)⟩
  · intro j o hj ⟨hlen, hinv⟩
    simp only [encoding.signature.deserialize_loop0.body]
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j cols hj
    simp only [hn, bind_ok]
    have hle : W.val * (j.val + 1) ≤ W.val * cols.val := Nat.mul_le_mul_left W.val (by omega)
    rw [Nat.mul_succ] at hle
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    on_goal 1 => (rw [hi3, Nat.mul_comm, Nat.mul_succ]; have := srs.property; omega)
    have e2 : i2.val = W.val * j.val := by rw [hi2]; ring
    have e4 : i4.val = W.val * j.val + W.val := by rw [hi4, hi3]; ring
    have hidx := Bridge.Refine.index_range srs i2 i4 (by omega) (by omega)
    simp only [core.slice.index.Slice.index] at hidx
    rw [hidx]
    simp only [bind_ok]
    step as ⟨pre, back, hpre, hback⟩
    have hsl : (List.slice i2.val i4.val srs.val).length = 32 * (ge.val + 1) := by
      simp [List.slice]; omega
    refine WP.spec_bind (poly_gamma1_deserialize_spec ge hge _ ?hl pre) (fun r hr => ?_)
    case hl => simpa [Slice.length] using hsl
    rw [WP.spec_ok]
    refine ⟨j', _, hj', ?_, fun i hi m hm => ?_, rfl⟩
    · simp [hback, Slice.length, hlen]
    · rw [hback]
      by_cases hij : i = j.val
      · subst hij
        rw [← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩, hr m hm]
        rw [Slice.from_val, slice_eq_window, e2, e4, show W.val * j.val + W.val - W.val * j.val =
            W.val by omega]
      · rw [← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
          Slice.getElem!_Nat_eq]
        exact hinv i (by omega) m hm
  · intro j o hj hinv
    simp only [encoding.signature.deserialize_loop0.body]
    rw [Bridge.Refine.next_of_not_lt j cols (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done o)) _
    rw [WP.spec_ok]
    exact ⟨o, rfl, by simpa using hinv⟩

/-- The well-formedness of a whole hint encoding: rows, then zeros up to `ω`. -/
def HintsOk (b : ℕ → ℕ) (ω k : ℕ) : Prop :=
  RowsOk b ω k ∧ ∀ t, hStart b ω k ≤ t → t < ω → b t = 0

/-- A window of a window. -/
theorem window_take_drop (l : List Std.U8) (a c off W : ℕ) (h : off + W ≤ a) :
    window ((l.drop c).take a) off W = window l (c + off) W := by
  simp only [window, List.drop_take, List.take_take, List.drop_drop]
  congr 1; omega

/-- Byte `t` of a list, as a number. -/
def lbyte (l : List Std.U8) (t : ℕ) : ℕ := (l[t]!).val

/-- **Signature unpacking**: `c̃`, the `z` polynomials, and the hints, which are accepted exactly
when their encoding is well formed. -/
theorem signature_deserialize_spec (cols rows chs ge W omega sigSize : Usize)
    (serialized och : Slice Std.U8) (ozs : Slice Poly) (ohint : Slice (Array Std.I32 256#usize))
    (hsz : sigSize.val = chs.val + W.val * cols.val + omega.val + rows.val)
    (hlen : serialized.length = sigSize.val) (hge : ge.val = 17 ∨ ge.val = 19)
    (hW : W.val = 32 * (ge.val + 1)) (hoch : och.length = chs.val) (hcols : cols.val ≤ ozs.length)
    (hrows : rows.val ≤ ohint.length)
    (hz : ∀ i < ohint.length, ∀ j < 256, hval ohint i j = 0#i32) :
    encoding.signature.deserialize portableOps cols rows chs ge W omega sigSize serialized och ozs
        ohint
      ⦃ r => r.2.1.length = och.length ∧ window r.2.1.val 0 chs.val = window serialized.val 0
          chs.val ∧
        r.2.2.1.length = ozs.length ∧
        (∀ i < cols.val, ∀ m < 256, coeffZ (r.2.2.1.val[i]!).simd_units m = 2 ^ ge.val -
          bitsNat (ge.val + 1) (fun t =>
            byteBit (window serialized.val (chs.val + W.val * i) W.val) ((ge.val + 1) * m + t))) ∧
        (r.1 = core.result.Result.Ok () ↔
          HintsOk (lbyte (serialized.val.drop (chs.val + W.val * cols.val))) omega.val rows.val) ∧
        (r.1 = core.result.Result.Ok () → r.2.2.2.length = ohint.length ∧
          ∀ i < ohint.length, ∀ j < 256, hval r.2.2.2 i j =
            if i < rows.val ∧ hintBit (lbyte (serialized.val.drop (chs.val + W.val * cols.val)))
              omega.val i j then 1#i32 else 0#i32) ⦄ := by
  unfold encoding.signature.deserialize
  have hsv : serialized.val.length = chs.val + W.val * cols.val + omega.val + rows.val := by
    rw [← hsz]; exact hlen
  have hl : Slice.len serialized = sigSize := by
    rw [UScalar.eq_equiv]; simp only [Slice.len_val]; exact hlen
  simp only [hl, massert, ↓reduceIte, bind_ok]
  step as ⟨ch, rest, hchl, hrestl, hch, hrest⟩
  step as ⟨s, back, hs, hsl, hback⟩
  rw [Bridge.Refine.copy_from_slice_eq _ _ _
      (by rw [hs, hch]; simp [List.slice, Slice.length] at hoch ⊢; omega)]
  simp only [bind_ok]
  step as ⟨i1, hi1⟩
  step as ⟨srs, hsr, hsrl, hhsl, hsrv, hhsv⟩
  have hbf : bfun hsr = lbyte (serialized.val.drop (chs.val + W.val * cols.val)) := by
    funext t; simp only [bfun, lbyte, hhsv, hrest, List.drop_drop, hi1]
  have hsrlen : hsr.length = omega.val + rows.val := by
    rw [hhsl, hrestl, hi1, hlen, hsz]; omega
  refine WP.spec_bind (sig_z_unpack_spec ge W cols hge hW ozs srs hcols (by rw [hsrl, hi1]))
    (fun zs ⟨hzl, hzv⟩ => ?_)
  refine WP.spec_bind (hint_unpack_rows_spec hsr rows omega ohint hrows hsrlen hz)
    (fun r1 ⟨hm1, hm2⟩ => ?_)
  obtain ⟨oh, prev, mal⟩ := r1
  dsimp only at hm1 hm2
  refine WP.spec_bind (hint_trailing_spec hsr prev omega mal (by omega)) (fun m2 hm3 => ?_)
  have hch' : window (back ch).val 0 chs.val = window serialized.val 0 chs.val := by
    rw [hback, Slice.setSlice!_val]
    have l1 : 0 + ch.val.length ≤ och.val.length := by
      simp only [Slice.length] at hchl hoch; omega
    have e := window_setSlice_self _ _ _ l1
    simp only [Slice.length] at hchl
    rw [hchl] at e
    rw [e, hch]; simp [window]
  have hchl' : (back ch).length = och.length := by
    rw [hback]; simp [Slice.length, List.length_setSlice!]
  have hzv' : ∀ i < cols.val, ∀ m < 256, coeffZ (zs.val[i]!).simd_units m = 2 ^ ge.val -
      bitsNat (ge.val + 1) (fun t =>
        byteBit (window serialized.val (chs.val + W.val * i) W.val) ((ge.val + 1) * m + t)) := by
    intro i hi m hm
    rw [hzv i hi m hm, hsrv, hrest, window_take_drop _ _ _ _ _ (by
      rw [hi1]; have : W.val * (i + 1) ≤ W.val * cols.val := Nat.mul_le_mul_left W.val (by omega)
      rw [Nat.mul_succ] at this; omega)]
  rw [hbf] at hm1 hm2 hm3
  cases m2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [WP.spec_ok]
    obtain ⟨hmal, htr⟩ := hm3.1 rfl
    obtain ⟨hrok, hprev, hohl, hoh⟩ := hm2 hmal
    refine ⟨hchl', hch', hzl, hzv', ⟨fun _ => ⟨hrok, fun t h1 h2 => htr t
        (by rw [hprev]; exact h1) h2⟩,
      fun _ => rfl⟩, fun _ => ⟨hohl, hoh⟩⟩
  · simp only [↓reduceIte]
    rw [WP.spec_ok]
    refine ⟨hchl', hch', hzl, hzv', ⟨fun h => absurd h (by simp), fun ⟨hrok, htr⟩ => ?_⟩,
      fun h => absurd h (by simp)⟩
    exfalso
    cases mal
    · obtain ⟨_, hprev, _, _⟩ := hm2 rfl
      have := hm3.2 ⟨rfl, fun t h1 h2 => htr t (by rw [← hprev]; exact h1) h2⟩
      simp at this
    · exact hm1 rfl hrok

/-! ## Unpacking the hints in the model -/

/-- The model's loop over the bytes of one hint row. -/
def unpackInner {α : Type} (b : ℕ → ℕ) (cursor j : ℕ) (st : Option (Option α) × Array Bool × ℕ) :
    Id (ForInStep (Option (Option α) × Array Bool × ℕ)) :=
  if b j ≥ ringDegree then pure (.done (some none, st.2.1, st.2.2))
  else if (decide (j > cursor) && decide (b j ≤ st.2.2)) = true then
    pure (.done (some none, st.2.1, st.2.2))
  else pure (.yield (none, st.2.1.set! (b j) true, b j))

/-- The model's loop over the hint rows. -/
def unpackOuter {α : Type} (b : ℕ → ℕ) (ω i : ℕ) (st : Option (Option α) × Array Hint × ℕ) :
    Id (ForInStep (Option (Option α) × Array Hint × ℕ)) :=
  if (decide (b (ω + i) < st.2.2) || decide (b (ω + i) > ω)) = true then
    pure (.done (some none, st.2.1, st.2.2))
  else do
    let s1 ← forIn (List.range' st.2.2 (b (ω + i) - st.2.2)) (none, Array.replicate ringDegree
        false, 0)
      (unpackInner b st.2.2)
    match s1.1 with
    | some r => pure (.done (some r, st.2.1, st.2.2))
    | none => pure (.yield (none, st.2.1.push (Vector.ofFn fun j => s1.2.1.getD j.val false), b (ω
        + i)))

/-- The model's check that the bytes after the hints are zero. -/
def unpackTrail {α : Type} (bytes : ByteArray) (j : ℕ) (_st : Option (Option α) × Unit) :
    Id (ForInStep (Option (Option α) × Unit)) :=
  if (getByteD bytes j != 0) = true then pure (.done (some none, ())) else pure (.yield (none, ()))

/-- The model's `HintBitUnpack` as its three loops. -/
theorem hintBitUnpack_eq_loops (p : Params) (bytes : ByteArray) :
    hintBitUnpack p bytes = Id.run (do
      let s ← forIn (List.range p.k) (none, Array.mkEmpty p.k, 0)
        (unpackOuter (fun t => (getByteD bytes t).toNat) p.omega)
      match s.1 with
      | some r => pure r
      | none => do
        let s1 ← forIn (List.range' s.2.2 (p.omega - s.2.2)) (none, ()) (unpackTrail bytes)
        match s1.1 with
        | some r => pure r
        | none => pure (some (Vector.ofFn fun i => s.2.1.getD i.val (Vector.ofFn fun _ => false))))
            := by
  unfold hintBitUnpack
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, ← List.range_eq_range',
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  unfold unpackOuter unpackInner unpackTrail
  simp only [Id.run]
  congr 1
  · congr 1
    funext i st
    split
    · exact rfl
    · congr 1
      funext x; split <;> split <;> simp_all
  · funext s
    rcases s with ⟨_ | r, a, c⟩
    · dsimp only
      congr 1
      funext x; split <;> split <;> simp_all
    · rfl


/-- The model's loop over one row: it fails exactly when the bytes do not increase. -/
theorem unpackInner_forIn {α : Type} (b : ℕ → ℕ) (hb : ∀ t, b t < ringDegree) (c0 : ℕ) (m : ℕ) :
    ∀ (c : ℕ) (coeffs : Array Bool) (prev : ℕ), c0 ≤ c → RowOk b c0 c →
      (∀ j < ringDegree, coeffs.getD j false = decide (∃ t, c0 ≤ t ∧ t < c ∧ b t = j)) →
      coeffs.size = ringDegree → (c0 < c → prev = b (c - 1)) →
      let r : Option (Option α) × Array Bool × ℕ :=
        Id.run (forIn (List.range' c m) (none, coeffs, prev) (unpackInner b c0))
      (r.1 = none ∧ RowOk b c0 (c + m) ∧ r.2.1.size = ringDegree ∧
        ∀ j < ringDegree, r.2.1.getD j false = decide (∃ t, c0 ≤ t ∧ t < c + m ∧ b t = j)) ∨
      (r.1 = some none ∧ ¬ RowOk b c0 (c + m)) := by
  induction m with
  | zero =>
    intro c coeffs prev _ hok hco hsz _
    left
    exact ⟨rfl, hok, hsz, by simpa using hco⟩
  | succ m ih =>
    intro c coeffs prev hc hok hco hsz hprev
    simp only [List.range'_succ, List.forIn_cons, Id.run]
    have hlt : ¬ b c ≥ ringDegree := by have := hb c; omega
    by_cases hbad : c0 < c ∧ b c ≤ prev
    · have hs : unpackInner (α := α) b c0 c (none, coeffs, prev) =
          pure (.done (some none, coeffs, prev)) := by
        simp [unpackInner, hlt, hbad.1, hbad.2]
      rw [hs]
      right
      refine ⟨rfl, fun h => ?_⟩
      have := h c hbad.1 (by omega)
      rw [← hprev hbad.1] at this
      omega
    · have hs : unpackInner (α := α) b c0 c (none, coeffs, prev) =
          pure (.yield (none, coeffs.set! (b c) true, b c)) := by
        have : ¬ (decide (c > c0) && decide (b c ≤ prev)) = true := by simpa using hbad
        simp only [unpackInner, hlt, ↓reduceIte, Bool.not_eq_true] at this ⊢
        simp [this]
      rw [hs]
      have h := ih (c + 1) (coeffs.set! (b c) true) (b c) (by omega)
        (fun t h1 h2 => by
          rcases Nat.lt_or_ge t c with h | h
          · exact hok t h1 h
          · rw [show t = c by omega, ← hprev (by omega)]
            by_contra h'; exact hbad ⟨by omega, by omega⟩)
        (fun j hj => by
          rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
              Array.getElem?_setIfInBounds]
          by_cases hjc : b c = j
          · subst hjc; simp only [hsz, hb c]; simp; exact ⟨c, hc, le_refl _, rfl⟩
          · have := hco j hj
            rw [Array.getD_eq_getD_getElem?] at this
            simp only [hjc, ↓reduceIte, this]
            congr 1
            apply propext
            constructor
            · rintro ⟨t, a, b', c'⟩; exact ⟨t, a, by omega, c'⟩
            · rintro ⟨t, a, b', c'⟩
              refine ⟨t, a, ?_, c'⟩
              rcases Nat.lt_or_ge t c with h | h
              · exact h
              · exact absurd (show t = c by omega ▸ c') hjc)
        (by simp [hsz]) (fun _ => by simp)
      simpa [Id.run, show c + 1 + m = c + (m + 1) by omega] using h

/-- The model's decoded hint row `i`. -/
noncomputable def hintRowVec (b : ℕ → ℕ) (ω i : ℕ) : Hint := Vector.ofFn fun j => decide (hintBit b
    ω i j.val)

/-- The model's loop over the rows: it fails exactly when a row is not well formed. -/
theorem unpackOuter_forIn {α : Type} (b : ℕ → ℕ) (hb : ∀ t, b t < ringDegree) (ω : ℕ) (n : ℕ) :
    ∀ (s : ℕ) (hints : Array Hint), RowsOk b ω s → hints.size = s →
      (∀ i < s, hints.getD i (Vector.ofFn fun _ => false) = hintRowVec b ω i) →
      let r : Option (Option α) × Array Hint × ℕ :=
        Id.run (forIn (List.range' s n) (none, hints, hStart b ω s) (unpackOuter b ω))
      (r.1 = none ∧ RowsOk b ω (s + n) ∧ r.2.2 = hStart b ω (s + n) ∧ r.2.1.size = s + n ∧
        ∀ i < s + n, r.2.1.getD i (Vector.ofFn fun _ => false) = hintRowVec b ω i) ∨
      (r.1 = some none ∧ ¬ RowsOk b ω (s + n)) := by
  induction n with
  | zero =>
    intro s hints hok hsz hrow
    left
    exact ⟨rfl, hok, rfl, hsz, hrow⟩
  | succ n ih =>
    intro s hints hok hsz hrow
    simp only [List.range'_succ, List.forIn_cons, Id.run_bind]
    by_cases hbad : b (ω + s) < hStart b ω s ∨ b (ω + s) > ω
    · have hs : unpackOuter (α := α) b ω s (none, hints, hStart b ω s) =
          pure (.done (some none, hints, hStart b ω s)) := by
        simp [unpackOuter, hbad]
      rw [hs]
      right
      refine ⟨rfl, fun h => ?_⟩
      have := h s (by omega)
      simp only [hEnd] at this
      omega
    · have hgood : hStart b ω s ≤ b (ω + s) ∧ b (ω + s) ≤ ω := by omega
      have hin := unpackInner_forIn (α := α) b hb (hStart b ω s) (b (ω + s) - hStart b ω s)
        (hStart b ω s) (Array.replicate ringDegree false) 0 (le_refl _) (fun t h1 h2 => absurd h2
            (by omega))
        (fun j hj => by
          rw [Array.getD_eq_getD_getElem?]; simp only [Array.getElem?_replicate, hj, ↓reduceIte,
              Option.getD_some]
          symm; rw [decide_eq_false_iff_not]; rintro ⟨t, h1, h2, _⟩; omega) (by simp) (fun h =>
              absurd h (by omega))
      simp only [Nat.add_sub_cancel' hgood.1] at hin
      have hnb : ¬ (decide (b (ω + s) < hStart b ω s) || decide (b (ω + s) > ω)) = true := by
        simpa using hbad
      simp only [unpackOuter, hnb, Bool.false_eq_true, ↓reduceIte, Id.run_bind]
      generalize Id.run (forIn (List.range' (hStart b ω s) (b (ω + s) - hStart b ω s))
        ((none : Option (Option α)), Array.replicate ringDegree false, 0)
        (unpackInner b (hStart b ω s))) = R at hin ⊢
      rcases hin with ⟨hR1, hrowok, hRsz, hRco⟩ | ⟨hR1, hrowok⟩
      · rw [hR1]
        have h := ih (s + 1) (hints.push (Vector.ofFn fun j => R.2.1.getD j.val false))
          (fun i hi => by
            rcases Nat.lt_or_ge i s with h | h
            · exact hok i h
            · rw [show i = s by omega]; exact ⟨hgood.1, hgood.2, hrowok⟩)
          (by simp [hsz])
          (fun i hi => by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
            by_cases his : i = s
            · subst his
              simp only [hsz, ↓reduceIte, Option.getD_some, hintRowVec]
              ext j hj
              simp only [Vector.getElem_ofFn, hRco j hj, hintBit, hEnd]
              congr
            · rw [ite_eq_right (by omega), ← Array.getD_eq_getD_getElem?]
              exact hrow i (by omega))
        have e : hStart b ω (s + 1) = b (ω + s) := rfl
        rw [e] at h
        rw [show s + 1 + n = s + (n + 1) by omega] at h
        exact h
      · rw [hR1]
        right
        refine ⟨rfl, fun h => ?_⟩
        exact hrowok (h s (by omega)).2.2

/-- The model's check that the bytes after the rows are zero. -/
theorem unpackTrail_forIn {α : Type} (bytes : ByteArray) (m : ℕ) : ∀ c : ℕ,
    let r : Option (Option α) × Unit := Id.run (forIn (List.range' c m) (none, ()) (unpackTrail
        bytes))
    (r.1 = none ∧ ∀ t, c ≤ t → t < c + m → (getByteD bytes t).toNat = 0) ∨
    (r.1 = some none ∧ ¬ ∀ t, c ≤ t → t < c + m → (getByteD bytes t).toNat = 0) := by
  induction m with
  | zero => intro c; left; exact ⟨rfl, fun t h1 h2 => absurd h2 (by omega)⟩
  | succ m ih =>
    intro c
    simp only [List.range'_succ, List.forIn_cons, Id.run_bind]
    by_cases hz : getByteD bytes c = 0
    · have hs : unpackTrail (α := α) bytes c (none, ()) = pure (.yield (none, ())) := by
        simp [unpackTrail, hz]
      rw [hs]
      have h := ih (c + 1)
      rw [show c + 1 + m = c + (m + 1) by omega] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨h1, fun t a b => ?_⟩
        rcases Nat.lt_or_ge t (c + 1) with h | h
        · rw [show t = c by omega, hz]; rfl
        · exact h2 t h b
      · right
        exact ⟨h1, fun h => h2 (fun t a b => h t (by omega) b)⟩
    · have hs : unpackTrail (α := α) bytes c (none, ()) = pure (.done (some none, ())) := by
        simp [unpackTrail, hz]
      rw [hs]
      right
      refine ⟨rfl, fun h => hz ?_⟩
      have := h c (le_refl _) (by omega)
      exact UInt8.toNat_inj.mp (by simpa using this)

/-- **The model's `HintBitUnpack`**: the hints exactly when the encoding is well formed. -/
theorem hintBitUnpack_eq (p : Params) (bytes : ByteArray) :
    hintBitUnpack p bytes =
      if HintsOk (fun t => (getByteD bytes t).toNat) p.omega p.k then
        some (Vector.ofFn fun i => hintRowVec (fun t => (getByteD bytes t).toNat) p.omega i.val)
      else none := by
  rw [hintBitUnpack_eq_loops]
  have hb : ∀ t, (fun t => (getByteD bytes t).toNat) t < ringDegree := fun t => by
    simp only [ringDegree]; exact (getByteD bytes t).toNat_lt
  have ho := unpackOuter_forIn (α := Vector Hint p.k) (fun t => (getByteD bytes t).toNat) hb
      p.omega p.k
    0 (Array.mkEmpty p.k) (fun i hi => absurd hi (by omega)) (by simp) (fun i hi => absurd hi
        (by omega))
  simp only [Nat.zero_add, List.range_eq_range'] at ho ⊢
  simp only [Id.run_bind]
  have h0 : hStart (fun t => (getByteD bytes t).toNat) p.omega 0 = 0 := rfl
  rw [h0] at ho
  generalize Id.run (forIn (List.range' 0 p.k) ((none : Option (Option (Vector Hint p.k))),
    Array.mkEmpty p.k, 0) (unpackOuter (fun t => (getByteD bytes t).toNat) p.omega)) = S at ho ⊢
  rcases ho with ⟨hS1, hrows, hS2, _, hSrows⟩ | ⟨hS1, hrows⟩
  · rw [hS1]
    simp only [Id.run_bind]
    have ht := unpackTrail_forIn (α := Vector Hint p.k) bytes (p.omega - S.2.2) S.2.2
    generalize Id.run (forIn (List.range' S.2.2 (p.omega - S.2.2))
      ((none : Option (Option (Vector Hint p.k))), ()) (unpackTrail bytes)) = T at ht ⊢
    rcases ht with ⟨hT1, htr⟩ | ⟨hT1, htr⟩
    · rw [hT1, ite_eq_left ⟨hrows, fun t h1 h2 => htr t (by rw [hS2]; exact h1) (by omega)⟩]
      refine congrArg some (Vector.ext fun i hi => ?_)
      simp only [Vector.getElem_ofFn]
      rw [hSrows i hi]
    · rw [hT1, ite_eq_right]
      · rfl
      · rintro ⟨_, h⟩
        exact htr (fun t h1 h2 => h t (by rw [← hS2]; exact h1) (by omega))
  · rw [hS1, ite_eq_right (fun h => hrows h.1)]
    rfl

/-! ## The commitment -/

/-- **The commitment `w1`, packed polynomial by polynomial.** -/
theorem commitment_serialize_vector_spec (w : ℕ) (hw : w = 4 ∨ w = 6) (rs : Usize)
    (hrs : rs.val = 32 * w) (vec : Slice Poly)
    (hv : ∀ i < vec.length, ∀ n < 256, 0 ≤ coeffZ (vec.val[i]!).simd_units n ∧
      coeffZ (vec.val[i]!).simd_units n < 2 ^ w)
    (out : Slice Std.U8) (hout : out.length = rs.val * vec.length) :
    encoding.commitment.serialize_vector portableOps rs vec out ⦃ r => r.length = out.length ∧
      ∀ i < vec.length, PackedBits w (fun n => (coeffZ (vec.val[i]!).simd_units n).toNat)
        ((window r.val (rs.val * i) rs.val).map toUInt8) ⦄ := by
  unfold encoding.commitment.serialize_vector encoding.commitment.serialize_vector_loop
  simp only [core.slice.Slice.iter, bind_ok]
  have hol : out.val.length = rs.val * vec.length := hout
  refine sliceIter_loop_spec _ vec (fun j (st : Slice Std.U8 × Usize) =>
      st.1.length = out.length ∧ st.2.val = rs.val * j ∧
      ∀ i < j, PackedBits w (fun n => (coeffZ (vec.val[i]!).simd_units n).toNat)
        ((window st.1.val (rs.val * i) rs.val).map toUInt8)) _ ?_ ?_ (out, 0#usize)
    ⟨rfl, by simp, fun i hi => absurd hi (by omega)⟩
  · rintro j ⟨o, of⟩ hj ⟨hlen, hof, hinv⟩
    simp only [encoding.commitment.serialize_vector_loop.body, sliceIter_next_lt vec j hj, bind_ok]
    have hle : rs.val * (j + 1) ≤ rs.val * vec.length := Nat.mul_le_mul_left rs.val (by omega)
    rw [Nat.mul_succ] at hle
    have hol' : o.val.length = out.length := hlen
    have hol2 : o.val.length = rs.val * vec.length := by rw [hol']; exact hout
    have hfit : of.val + rs.val ≤ o.val.length := by rw [hof, hol2]; omega
    step as ⟨i1, hi1⟩
    step as ⟨sl, back, hsl, hsll, hback⟩
    refine WP.spec_bind (poly_commitment_serialize_spec w hw _ sl ?hl (hv j hj))
      (fun r ⟨hr, hrb⟩ => ?_)
    case hl => rw [hsll, hi1, ← hrs]; omega
    rw [WP.spec_ok]
    have hrl : r.val.length = rs.val := by simp only [Slice.length] at hr; rw [hr, hrs]
    have hofs : of.val + r.val.length ≤ o.val.length := by rw [hrl]; exact hfit
    refine ⟨_, ?_, ?_, fun i hi => ?_, rfl⟩
    · simp [hback, Slice.length, hlen]
    · rw [hi1, hof]; ring
    · simp only [hback, Slice.setSlice!_val]
      by_cases hij : i = j
      · subst hij
        rw [← hof, ← hrl, window_setSlice_self _ _ _ hofs]
        exact hrb
      · rw [window_setSlice_disjoint _ _ _ _ _ hofs (by
          rw [hrl, hof]
          rcases Nat.lt_or_gt_of_ne hij with h | h <;> [left; right] <;> nlinarith)]
        exact hinv i (by omega)
  · rintro ⟨o, of⟩ hinv
    simp only [encoding.commitment.serialize_vector_loop.body, sliceIter_next_ge vec _ (le_refl _),
      bind_ok]
    show WP.spec (ok (done o)) _
    rw [WP.spec_ok]
    exact ⟨o, rfl, hinv.1, hinv.2.2⟩

end Bridge.MlDsa
