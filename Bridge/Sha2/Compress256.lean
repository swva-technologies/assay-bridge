module

public import Bridge.Sha2.Blocks256
public import Bridge.Refine.Loop
public import Bridge.Refine.Array
public import Bridge.Refine.Byte
public import Bridge.Refine.Checked
public import Bridge.Refine.Slice
public import Translated.LibcruxSha2.Funs
import Mathlib.Tactic.IntervalCases

/-!
# One block of `libcrux-sha2`'s SHA-256

The translated `sha256_update_portable` keeps the eight hash words in a slice, loads the 16 words
of a block into a window, runs four passes of 16 rounds (`sha256_rounds`) each followed by a
schedule step (`sha256_schedule`) that moves the window on, and adds the saved hash words back.
This file proves that it computes `block256`, the model's compression of the block
(`Bridge.Sha2.update_portable_eq`). `Bridge.Sha2.ShaNi` proves the same of the compression with
the SHA extensions, and of `sha256_update`, which calls one or the other.

The words of the translation are related to `UInt32` by `ofUInt32`, which keeps the bits. A round
state is the eight-word slice `encR`, and a window of the schedule is the array `encW`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms.Sha2

namespace Bridge.Sha2
open Bridge.Refine libcrux_sha2

/-- A `UInt32` as the translation's 32-bit word. -/
def ofUInt32 (x : UInt32) : U32 := ⟨x.toBitVec⟩

/-- Wrapping addition is `UInt32` addition. -/
theorem add_ofUInt32 (x y : UInt32) :
    core.num.U32.wrapping_add (ofUInt32 x) (ofUInt32 y) = ofUInt32 (x + y) := rfl
/-- Exclusive or is `UInt32`'s. -/
theorem xor_ofUInt32 (x y : UInt32) : ofUInt32 x ^^^ ofUInt32 y = ofUInt32 (x ^^^ y) := rfl
/-- Bitwise and is `UInt32`'s. -/
theorem and_ofUInt32 (x y : UInt32) : ofUInt32 x &&& ofUInt32 y = ofUInt32 (x &&& y) := rfl
/-- Bitwise or is `UInt32`'s. -/
theorem or_ofUInt32 (x y : UInt32) : ofUInt32 x ||| ofUInt32 y = ofUInt32 (x ||| y) := rfl
/-- Bitwise complement is `UInt32`'s. -/
theorem not_ofUInt32 (x : UInt32) : ~~~ofUInt32 x = ofUInt32 (~~~x) := rfl

/-- A wrapping right shift is `UInt32`'s. -/
theorem shr_ofUInt32 (x : UInt32) (n : U32) :
    core.num.U32.wrapping_shr (ofUInt32 x) n = ofUInt32 (x >>> UInt32.ofNat n.val) := by
  apply UScalar.eq_of_val_eq
  change (core.num.U32.wrapping_shr (ofUInt32 x) n).bv.toNat =
    (x >>> UInt32.ofNat n.val).toBitVec.toNat
  rw [core.num.U32.wrapping_shr_bv_eq]
  have hb : (ofUInt32 x).bv = x.toBitVec := rfl
  rw [hb, UInt32.toBitVec_shiftRight]
  have hn : ((UInt32.ofNat n.val).toBitVec % 32).toNat = n.val % 32 := by
    simp
  rw [BitVec.ushiftRight_eq', hn]
  rfl

/-- A wrapping left shift is `UInt32`'s. -/
theorem shl_ofUInt32 (x : UInt32) (n : U32) :
    core.num.U32.wrapping_shl (ofUInt32 x) n = ofUInt32 (x <<< UInt32.ofNat n.val) := by
  apply UScalar.eq_of_val_eq
  change (core.num.U32.wrapping_shl (ofUInt32 x) n).bv.toNat =
    (x <<< UInt32.ofNat n.val).toBitVec.toNat
  rw [core.num.U32.wrapping_shl_bv_eq]
  have hb : (ofUInt32 x).bv = x.toBitVec := rfl
  rw [hb, UInt32.toBitVec_shiftLeft]
  have hn : ((UInt32.ofNat n.val).toBitVec % 32).toNat = n.val % 32 := by
    simp
  rw [BitVec.shiftLeft_eq', hn]
  rfl

/-- The code's rotation, a left and a right shift joined by `|||`, is `rotr`. -/
theorem rot_ofUInt32 (x : UInt32) (l r : U32) (hl : l.val + r.val = 32) (hr : 0 < r.val)
    (hr' : r.val < 32) :
    (core.num.U32.wrapping_shl (ofUInt32 x) l ||| core.num.U32.wrapping_shr (ofUInt32 x) r) =
      ofUInt32 (rotr x (UInt32.ofNat r.val)) := by
  rw [shl_ofUInt32, shr_ofUInt32, or_ofUInt32, rotr, UInt32.or_comm]
  congr 3
  apply UInt32.toNat_inj.mp
  have h1 : (UInt32.ofNat r.val).toNat = r.val := by simp
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, h1]; simp; omega), h1]
  simp
  omega

/-- The eight registers of a round state, as the translation's words. -/
def encL (s : RoundState) : List U32 :=
  [ofUInt32 s.a, ofUInt32 s.b, ofUInt32 s.c, ofUInt32 s.d, ofUInt32 s.e, ofUInt32 s.f,
    ofUInt32 s.g, ofUInt32 s.h]

/-- A round state as the translation's eight-word slice. -/
def encR (s : RoundState) : Slice U32 := Slice.from (encL s) (by simp [encL]; scalar_tac)

/-- The code's round constants are the model's. -/
theorem k_val : hacl.k224_256.val = k.toList.map ofUInt32 := by rw [hacl.k224_256]; rfl
/-- The code's initial hash value is the model's. -/
theorem h256_val : hacl.h256.val = iv.toList.map ofUInt32 := by rw [hacl.h256]; rfl

/-- A window of 16 schedule words as the translation's array. -/
def encW (w : ℕ → UInt32) : Array U32 16#usize :=
  Array.from ((List.range 16).map fun p => ofUInt32 (w p)) (by simp)

/-- Reading a word of the window. -/
theorem index_encW (w : ℕ → UInt32) (j : ℕ) (hj : j < 16) :
    Array.index_usize (encW w) (usz j) = ok (ofUInt32 (w j)) := by
  rw [index_eq _ _ (ofUInt32 0) (by rw [usz_val (by omega)]; simpa using hj), usz_val (by omega)]
  simp [encW, hj]

/-- Reading a round constant. -/
theorem index_k (t : ℕ) (ht : t < 64) :
    Array.index_usize hacl.k224_256 (usz t) = ok (ofUInt32 k[t]!) := by
  rw [index_eq _ _ (ofUInt32 0) (by rw [usz_val (by omega)]; simpa using ht), usz_val (by omega),
    k_val]
  generalize t = n at ht
  interval_cases n <;> rfl

/-- Reading an entry of a slice built from a list. -/
theorem index_from {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Usize)
    (hi : i.val < l.length) : (Slice.from l h).index_usize i = ok l[i.val] := by
  simp [Slice.index_usize, hi]

/-- Writing an entry of a slice built from a list. -/
theorem update_from {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Usize) (x : α)
    (hi : i.val < l.length) :
    (Slice.from l h).update i x = ok (Slice.from (l.set i.val x) (by simpa using h)) := by
  simp [Slice.update, hi]

/-- `u32::wrapping_mul` on numbers. -/
theorem core_mul_u32 (a b : ℕ) : core.num.U32.wrapping_mul (u32 a) (u32 b) = u32 (a * b) :=
  u32_mul a b

/-- `u32::wrapping_add` on numbers. -/
theorem core_add_u32 (a b : ℕ) : core.num.U32.wrapping_add (u32 a) (u32 b) = u32 (a + b) :=
  u32_add a b

/-- Reading a register of the state slice. -/
theorem index_encR (s : RoundState) (i : Usize) (hi : i.val < 8) :
    (encR s).index_usize i = ok (encL s)[i.val] :=
  index_from _ _ _ (by simpa [encL] using hi)

/-- Reading register `a`. -/
theorem encR_index0 (s : RoundState) : (encR s).index_usize 0#usize = ok (ofUInt32 s.a) := by
  simp [encR, Slice.index_usize, encL]

/-- Reading register `b`. -/
theorem encR_index1 (s : RoundState) : (encR s).index_usize 1#usize = ok (ofUInt32 s.b) := by
  simp [encR, Slice.index_usize, encL]

/-- Reading register `c`. -/
theorem encR_index2 (s : RoundState) : (encR s).index_usize 2#usize = ok (ofUInt32 s.c) := by
  simp [encR, Slice.index_usize, encL]

/-- Reading register `d`. -/
theorem encR_index3 (s : RoundState) : (encR s).index_usize 3#usize = ok (ofUInt32 s.d) := by
  simp [encR, Slice.index_usize, encL]

/-- Reading register `e`. -/
theorem encR_index4 (s : RoundState) : (encR s).index_usize 4#usize = ok (ofUInt32 s.e) := by
  simp [encR, Slice.index_usize, encL]

/-- Reading register `f`. -/
theorem encR_index5 (s : RoundState) : (encR s).index_usize 5#usize = ok (ofUInt32 s.f) := by
  simp [encR, Slice.index_usize, encL]

/-- Reading register `g`. -/
theorem encR_index6 (s : RoundState) : (encR s).index_usize 6#usize = ok (ofUInt32 s.g) := by
  simp [encR, Slice.index_usize, encL]

/-- Reading register `h`. -/
theorem encR_index7 (s : RoundState) : (encR s).index_usize 7#usize = ok (ofUInt32 s.h) := by
  simp [encR, Slice.index_usize, encL]

/-- Writing the eight registers in turn gives the state slice of the new registers. -/
theorem encR_update (s : RoundState) (a b c d e f g h : UInt32) {β : Type}
    (k : Slice U32 → Result β) :
    (do
      let h1 ← (encR s).update 0#usize (ofUInt32 a)
      let h2 ← h1.update 1#usize (ofUInt32 b)
      let h3 ← h2.update 2#usize (ofUInt32 c)
      let h4 ← h3.update 3#usize (ofUInt32 d)
      let h5 ← h4.update 4#usize (ofUInt32 e)
      let h6 ← h5.update 5#usize (ofUInt32 f)
      let h7 ← h6.update 6#usize (ofUInt32 g)
      let h8 ← h7.update 7#usize (ofUInt32 h)
      k h8) = k (encR ⟨a, b, c, d, e, f, g, h⟩) := by
  simp [encR, Slice.update, encL]

/-- One pass of the round loop is one round of the model. -/
theorem round_body (w : ℕ → UInt32) (i j : ℕ) (hi : i < 4) (hj : j < 16) (s : RoundState) :
    hacl.sha256_rounds_loop.body (encW w) (u32 i) ⟨u32 j, u32 16⟩ (encR s) =
      ok (cont (⟨u32 (j + 1), u32 16⟩, encR (round256 s k[16 * i + j]! (w j)))) := by
  have h16 : (16#u32 : U32) = u32 16 := rfl
  have r : ∀ (l r : U32), l.val + r.val = 32 → 0 < r.val → r.val < 32 → ∀ x,
      (core.num.U32.wrapping_shl (ofUInt32 x) l ||| core.num.U32.wrapping_shr (ofUInt32 x) r) =
        ofUInt32 (rotr x (UInt32.ofNat r.val)) := fun l r h1 h2 h3 x => rot_ofUInt32 x l r h1 h2 h3
  simp only [hacl.sha256_rounds_loop.body, next_u32 hj (by omega), bind_ok, uncurry, lift, h16,
    cast_u32 (show j < 2 ^ 32 by omega), index_encW _ _ hj, core_mul_u32, core_add_u32,
    cast_u32 (show 16 * i + j < 2 ^ 32 by omega), index_k _ (show 16 * i + j < 64 by omega),
    encR_index0, encR_index1, encR_index2, encR_index3, encR_index4, encR_index5, encR_index6,
    encR_index7]
  simp (disch := decide) only [r, xor_ofUInt32, and_ofUInt32, not_ofUInt32, add_ofUInt32]
  rw [encR_update]
  simp only [round256, bsig0, bsig1, ch, maj, UInt32.xor_assoc]
  rfl

/-- A loop over a `u32` range that moves through given states ends in the last one. -/
theorem loop_u32 {σ : Type} (body : core.ops.range.Range U32 × σ →
      Result (ControlFlow (core.ops.range.Range U32 × σ) σ)) (f : ℕ → σ) (a n : ℕ)
    (han : a ≤ n)
    (hcont : ∀ j, a ≤ j → j < n →
      body (⟨u32 j, u32 n⟩, f j) = ok (cont (⟨u32 (j + 1), u32 n⟩, f (j + 1))))
    (hdone : body (⟨u32 n, u32 n⟩, f n) = ok (done (f n))) :
    loop body (⟨u32 a, u32 n⟩, f a) = ok (f n) := by
  have := loop_of_states body (fun j => (⟨u32 (a + j), u32 n⟩, f (a + j))) (n - a) (f n)
    (fun j hj => by
      have := hcont (a + j) (by omega) (by omega)
      simpa [Nat.add_assoc] using this)
    (by rw [show a + (n - a) = n by omega]; exact hdone)
  simpa using this

/-- Sixteen rounds of the code are sixteen rounds of the model. -/
theorem rounds_eq (w : ℕ → UInt32) (i : ℕ) (hi : i < 4) (s : RoundState) :
    hacl.sha256_rounds (encR s) (encW w) (u32 i) =
      ok (encR ((List.range' 0 16).foldl (fun s j => round256 s k[16 * i + j]! (w j)) s)) := by
  have h := loop_u32
    (fun (iter1, hash1) => hacl.sha256_rounds_loop.body (encW w) (u32 i) iter1 hash1)
    (fun j => encR ((List.range' 0 j).foldl (fun s j => round256 s k[16 * i + j]! (w j)) s))
    0 16 (by omega)
    (fun j _ hj => by
      simp only [round_body w i j hi hj, List.range'_1_concat, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Nat.zero_add])
    (by simp [hacl.sha256_rounds_loop.body, next_u32_done, uncurry])
  exact h

/-- `a % b` on `u32`. -/
theorem rem_u32 {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h0 : b ≠ 0) :
    core.num.U32.wrapping_rem (u32 a) (u32 b) = ok (u32 (a % b)) := by
  have hb' : (u32 b).val ≠ 0 := by rw [u32_val hb]; exact h0
  change UScalar.rem _ _ = _
  simp only [UScalar.rem, bne_iff_ne, ne_eq, hb', not_false_eq_true, ite_true]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [u32_val (Nat.lt_of_le_of_lt (Nat.mod_le a b) ha)]
  refine BitVec.toNat_umod.trans ?_
  exact congrArg₂ _ (u32_val ha) (u32_val hb)

/-- The window depends only on its 16 words. -/
theorem encW_congr {f g : ℕ → UInt32} (h : ∀ p < 16, f p = g p) : encW f = encW g := by
  apply Aeneas.Std.Array.ext
  simp only [encW, Array.from_val]
  exact List.map_congr_left fun p hp => by rw [h p (by simpa using hp)]

/-- Writing a word of the window. -/
theorem update_encW (f : ℕ → UInt32) (j : ℕ) (hj : j < 16) (x : UInt32) :
    Array.update (encW f) (usz j) (ofUInt32 x) = ok (encW fun p => if p = j then x else f p) := by
  have hj' : (usz j).val = j := usz_val (by omega)
  refine (update_eq _ _ _ (by rw [hj']; simpa using hj)).trans ?_
  refine congrArg ok (Aeneas.Std.Array.ext _ _ ?_)
  simp only [encW, Array.from_val, hj']
  apply List.ext_getElem (by simp)
  intro p h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  split <;> split <;> first | rfl | omega

/-- The window of 16 schedule words after `j` steps of the update from words `T` to `T + 15`. -/
def win (g : ℕ → UInt32) (T j : ℕ) (p : ℕ) : UInt32 :=
  if p < j then g (T + 16 + p) else g (T + p)

/-- One pass of the schedule loop computes the next schedule word. -/
theorem schedule_body (b : ℕ → UInt8) (T j : ℕ) (hj : j < 16) :
    hacl.sha256_schedule_loop.body ⟨u32 j, u32 16⟩ (encW (win (sched256 b) T j)) =
      ok (cont (⟨u32 (j + 1), u32 16⟩, encW (win (sched256 b) T (j + 1)))) := by
  have h16 : (16#u32 : U32) = u32 16 := rfl
  have h1 : (1#u32 : U32) = u32 1 := rfl
  have h9 : (9#u32 : U32) = u32 9 := rfl
  have h14 : (14#u32 : U32) = u32 14 := rfl
  have r : ∀ (l r : U32), l.val + r.val = 32 → 0 < r.val → r.val < 32 → ∀ x,
      (core.num.U32.wrapping_shl (ofUInt32 x) l ||| core.num.U32.wrapping_shr (ofUInt32 x) r) =
        ofUInt32 (rotr x (UInt32.ofNat r.val)) := fun l r h1 h2 h3 x => rot_ofUInt32 x l r h1 h2 h3
  have sr : ∀ (n : U32), n.val < 32 → ∀ x,
      core.num.U32.wrapping_shr (ofUInt32 x) n = ofUInt32 (x >>> UInt32.ofNat n.val) :=
    fun n _ x => shr_ofUInt32 x n
  simp only [hacl.sha256_schedule_loop.body, next_u32 hj (by omega), bind_ok, uncurry, lift, h16,
    h1, h9, h14, core_add_u32, rem_u32 (show j + 1 < 2 ^ 32 by omega) (show 16 < 2 ^ 32 by omega)
      (by omega),
    rem_u32 (show j + 9 < 2 ^ 32 by omega) (show 16 < 2 ^ 32 by omega) (by omega),
    rem_u32 (show j + 14 < 2 ^ 32 by omega) (show 16 < 2 ^ 32 by omega) (by omega),
    cast_u32 (show j < 2 ^ 32 by omega), cast_u32 (show (j + 1) % 16 < 2 ^ 32 by omega),
    cast_u32 (show (j + 9) % 16 < 2 ^ 32 by omega), cast_u32 (show (j + 14) % 16 < 2 ^ 32 by omega),
    index_encW _ _ hj, index_encW _ _ (Nat.mod_lt _ (show 0 < 16 by omega))]
  simp (disch := decide) only [r]
  simp (disch := decide) only [sr, xor_ofUInt32, add_ofUInt32, update_encW _ _ hj, bind_ok]
  refine congrArg (fun x => ok (cont (_, x))) (encW_congr fun p hp => ?_)
  simp only [win]
  by_cases hpj : p = j
  · subst p
    have look : ∀ c, 0 < c → c < 16 → (if (j + (16 - c)) % 16 < j then
        sched256 b (T + 16 + (j + (16 - c)) % 16) else sched256 b (T + (j + (16 - c)) % 16)) =
        sched256 b (T + 16 + j - c) := fun c hc0 hc => by
      split
      · congr 1; omega
      · congr 1; omega
    have l14 := look 2 (by omega) (by omega)
    have l9 := look 7 (by omega) (by omega)
    have l1 := look 15 (by omega) (by omega)
    simp only [show 16 - 2 = 14 from rfl, show 16 - 7 = 9 from rfl, show 16 - 15 = 1 from rfl]
      at l14 l9 l1
    rw [l14, l9, l1, ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_right_iff.mpr
      (fun h => absurd h (lt_irrefl j)), ite_eq_left_iff.mpr (fun h => absurd (by omega) h),
      sched256_of_ge _ (show 16 ≤ T + 16 + j by omega)]
    simp only [ssig0, ssig1, UInt32.xor_assoc, show T + 16 + j - 16 = T + j by omega]
    rfl
  · rw [ite_eq_right hpj]
    by_cases hp' : p < j
    · rw [ite_eq_left hp', ite_eq_left (by omega)]
    · rw [ite_eq_right hp', ite_eq_right (by omega)]

/-- The schedule step moves the window 16 words on. -/
theorem schedule_eq (b : ℕ → UInt8) (T : ℕ) :
    hacl.sha256_schedule (encW fun p => sched256 b (T + p)) =
      ok (encW fun p => sched256 b (T + 16 + p)) := by
  have h0 : (encW fun p => sched256 b (T + p)) = encW (win (sched256 b) T 0) :=
    encW_congr fun p _ => by simp [win]
  have h16 : (encW fun p => sched256 b (T + 16 + p)) = encW (win (sched256 b) T 16) :=
    encW_congr fun p hp => by simp [win, hp]
  rw [h0, h16]
  exact loop_u32 (fun (iter1, ws1) => hacl.sha256_schedule_loop.body iter1 ws1)
    (fun j => encW (win (sched256 b) T j)) 0 16 (by omega)
    (fun j _ hj => schedule_body b T j hj)
    (by simp [hacl.sha256_schedule_loop.body, next_u32_done, uncurry])

/-- A fold over `[a, a + n)` is a fold over `[0, n)` shifted by `a`. -/
theorem foldl_range'_shift {β : Type} (f : β → ℕ → β) (a n : ℕ) (x : β) :
    (List.range' a n).foldl f x = (List.range' 0 n).foldl (fun s j => f s (a + j)) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range'_1_concat, List.range'_1_concat, List.foldl_append,
      List.foldl_append, ih]; simp

/-- The state of the first loop of `sha256_update` before step `i`. -/
def updateState (b : ℕ → UInt8) (s : RoundState) (i : ℕ) : Slice U32 × Array U32 16#usize :=
  (encR (rounds256 b s 0 (16 * i)), encW fun p => sched256 b (16 * min i 3 + p))

/-- The four passes of rounds and schedule run the 64 rounds of a block. -/
theorem update_loop0_eq (b : ℕ → UInt8) (s : RoundState) :
    hacl.sha256_update_portable_loop0 ⟨u32 0, u32 4⟩ (encR s) (encW fun p => sched256 b p) =
      ok (encR (rounds256 b s 0 64), encW fun p => sched256 b (48 + p)) := by
  have h := loop_u32
    (fun (iter1, hash1, ws1) => hacl.sha256_update_portable_loop0.body iter1 hash1 ws1)
    (updateState b s) 0 4 (by omega) (fun i _ hi => by
      have hr : (List.range' 0 16).foldl (fun s j => round256 s k[16 * i + j]! (sched256 b
          (16 * min i 3 + j))) (rounds256 b s 0 (16 * i)) = rounds256 b s 0 (16 * (i + 1)) := by
        rw [rounds256, rounds256, show 16 * (i + 1) = 16 * i + 16 by omega,
          ← List.range'_append_1,
          List.foldl_append, Nat.zero_add, foldl_range'_shift _ (16 * i),
          show min i 3 = i by omega]
      simp only [hacl.sha256_update_portable_loop0.body, next_u32 hi (by omega), bind_ok, uncurry,
        updateState]
      rw [rounds_eq _ i hi, hr]
      simp only [bind_ok]
      by_cases h3 : i < 3
      · have hlt : (u32 i < 3#u32) := by
          change (u32 i).val < (u32 3).val
          rw [u32_val (by omega), u32_val (by omega)]; exact h3
        rw [ite_eq_left hlt, show 16 * min i 3 = 16 * i by omega, schedule_eq]
        simp only [bind_ok, show 16 * min (i + 1) 3 = 16 * i + 16 by omega]
      · have hlt : ¬ (u32 i < 3#u32) := by
          change ¬ (u32 i).val < (u32 3).val
          rw [u32_val (by omega), u32_val (by omega)]; exact h3
        rw [ite_eq_right hlt, show min (i + 1) 3 = min i 3 by omega])
    (by simp [hacl.sha256_update_portable_loop0.body, next_u32_done, uncurry])
  simpa [updateState, rounds256, hacl.sha256_update_portable_loop0] using h

/-- `u32::from_be_bytes` is the model's big-endian word. -/
theorem from_be_bytes_eq (l : List Std.U8) (h : l.length = (4#usize).val) :
    core.num.U32.from_be_bytes (Array.from l h) =
      ofUInt32 (word256 (fun i => toUInt8 (l.getD i 0#u8)) 0) := by
  have h4 : l.length = 4 := h
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, l = [a, b, c, d] := by
    match l, h4 with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  refine congrArg UScalar.mk ?_
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ j = 8 * q + r :=
    ⟨j / 8, j % 8, Nat.mod_lt _ (by omega), by omega⟩
  have hj' : 8 * q + r < 32 := hj
  have hq : q < 4 := by omega
  change (BitVec.fromBEBytes ([a, b, c, d].map U8.bv)).getLsbD _ = _
  have hl : (BitVec.fromBEBytes ([a, b, c, d].map U8.bv)).getLsbD (8 * q + r) =
      Byte.testBit ([d, c, b, a].map U8.bv)[q]! r := by
    rw [BitVec.getLsbD_eq_getElem (by simp; omega), ← BitVec.getElem!_eq_getElem]
    simp only [BitVec.fromBEBytes, BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!]
    rw [show (8 * q + r) / 8 = q by omega, show (8 * q + r) % 8 = r by omega]
    rfl
  rw [hl]
  simp only [word256, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.getLsbD_or]
  have hm : ∀ n i, i < 32 → (n % 4294967296).testBit i = n.testBit i := fun n i hi => by
    rw [show (4294967296 : ℕ) = 2 ^ 32 from rfl, Nat.testBit_mod_two_pow]
    simp [hi]
  have hb : ∀ x : U8, x.val < 4294967296 := fun x => by have := x.hBounds; simp at this; omega
  have hz : ∀ (x : U8) (i : ℕ), 8 ≤ i → x.val.testBit i = false := fun x i hi => by
    apply Nat.testBit_eq_false_of_lt
    have := x.hBounds
    have h8 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
    simp at this
    omega
  interval_cases q <;> interval_cases r <;>
    simp [toUInt8, Byte.testBit, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hm,
      Nat.mod_eq_of_lt (hb _), Nat.testBit_shiftLeft, hz]

/-- `load32_be` reads the model's big-endian word at the start of a slice. -/
theorem load32_be_eq (s : Slice U8) (h : 4 ≤ s.val.length) :
    libcrux_hacl_rs.lowstar.endianness.load32_be s =
      ok (ofUInt32 (word256 (fun i => toUInt8 (s.val.getD i 0#u8)) 0)) := by
  have hl : (s.val.slice 0 4).length = (4#usize).val := by simp [List.slice]; omega
  have ht : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8
      (Slice.from (s.val.slice 0 4) (by scalar_tac)) =
      ok (.Ok (Array.from (s.val.slice 0 4) hl)) := by
    simp [core.array.TryFromArrayCopySlice.try_from, h]
  simp only [libcrux_hacl_rs.lowstar.endianness.load32_be]
  rw [index_range _ _ _ (by simp) (by simpa using h)]
  simp only [bind_ok, show ((0#usize : Usize).val) = 0 from rfl,
    show ((4#usize : Usize).val) = 4 from rfl, ht, core.result.Result.unwrap, from_be_bytes_eq]
  refine congrArg (fun x => ok (ofUInt32 x)) ?_
  simp only [word256]
  have e : ∀ i, i < 4 → (s.val.slice 0 4).getD i 0#u8 = s.val.getD i 0#u8 := fun i hi => by
    simp [List.slice, List.getD_eq_getElem?_getD, hi]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]

/-- The registers of a round state, in order. -/
def regs (s : RoundState) (p : ℕ) : UInt32 := [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].getD p 0

/-- Eight words as the translation's slice. -/
def encV (v : ℕ → UInt32) : Slice U32 :=
  Slice.from ((List.range 8).map fun p => ofUInt32 (v p)) (by simp; scalar_tac)

/-- The state slice of a round state lists its registers. -/
theorem encR_eq (s : RoundState) : encR s = encV (regs s) := by
  simp [encR, encV, encL, regs, List.range_succ]

/-- Reading a word of an eight-word slice. -/
theorem index_encV (v : ℕ → UInt32) (i : ℕ) (hi : i < 8) :
    Slice.index_usize (encV v) (usz i) = ok (ofUInt32 (v i)) := by
  have : (usz i).val = i := usz_val (by omega)
  simp [encV, Slice.index_usize, this, hi]

/-- Writing a word of an eight-word slice. -/
theorem update_encV (v : ℕ → UInt32) (i : ℕ) (hi : i < 8) (x : UInt32) :
    Slice.update (encV v) (usz i) (ofUInt32 x) = ok (encV fun p => if p = i then x else v p) := by
  have : (usz i).val = i := usz_val (by omega)
  have hl : i < ((List.range 8).map fun p => ofUInt32 (v p)).length := by simpa using hi
  simp only [encV, Slice.update, Slice.from_val, this, List.getElem?_eq_getElem hl]
  refine congrArg ok (from_congr _ ?_)
  apply List.ext_getElem (by simp)
  intro p h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  split <;> split <;> first | rfl | omega

/-- An eight-word slice depends only on its eight words. -/
theorem encV_congr {v w : ℕ → UInt32} (h : ∀ p < 8, v p = w p) : encV v = encV w :=
  from_congr _ (List.map_congr_left fun p hp => by rw [h p (by simpa using hp)])

/-- Splitting at `0` leaves the slice whole, and joining back returns the new slice. -/
theorem split_at_mut_zero {α : Type} (t : Slice α) :
    ∃ e back, core.slice.Slice.split_at_mut t 0#usize = ok ((e, t), back) ∧
      ∀ s2 : Slice α, s2.val.length = t.val.length → back (e, s2) = s2 := by
  simp [core.slice.Slice.split_at_mut, Slice.val_from]
  exact fun _ h1 h2 => absurd h1 h2

/-- The feed-forward loop adds the saved state to the registers. -/
theorem update_loop1_eq (v v0 : ℕ → UInt32) (old : Array U32 8#usize)
    (hold : ∀ i < 8, Array.index_usize old (usz i) = ok (ofUInt32 (v0 i))) :
    hacl.sha256_update_portable_loop1 ⟨u32 0, u32 8⟩ (encV v) old =
      ok (encV fun p => v p + v0 p) := by
  have h := loop_u32 (fun (iter1, hash1) => hacl.sha256_update_portable_loop1.body old iter1 hash1)
    (fun i => encV fun p => if p < i then v p + v0 p else v p) 0 8 (by omega)
    (fun i _ hi => by
      simp only [hacl.sha256_update_portable_loop1.body, next_u32 hi (by omega), bind_ok, uncurry,
        lift, cast_u32 (show i < 2 ^ 32 by omega), index_encV _ _ hi, hold i hi, add_ofUInt32]
      obtain ⟨e, back, hs, hb⟩ :=
        split_at_mut_zero (encV fun p => if p < i then v p + v0 p else v p)
      simp only [hs, bind_ok, uncurry, update_encV _ _ hi]
      rw [hb _ (by simp [encV])]
      refine congrArg (fun x => ok (cont (_, x))) (encV_congr fun p hp => ?_)
      by_cases h : p = i
      · subst h; simp
      · have : p < i ↔ p < i + 1 := by omega
        simp only [h, this, ite_false])
    (by simp [hacl.sha256_update_portable_loop1.body, next_u32_done, uncurry])
  rw [hacl.sha256_update_portable_loop1,
    show (encV v) = encV fun p => if p < 0 then v p + v0 p else v p
      from encV_congr fun p _ => by simp, h]
  exact congrArg ok (encV_congr fun p hp => by simp [hp])

/-- Indexing a slice by `a..`. -/
theorem slice_index_from {α : Type} (s : Slice α) (a : Usize) (ha : a.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s ⟨a⟩ =
      ok (Slice.from (s.val.drop a.val) (by simp; scalar_tac)) := by
  have h : a ≤ s.length := by simpa using ha
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  rw [ite_eq_left_iff.mpr (fun h' => absurd h h')]
  exact congrArg ok (eq_from _ (by simp [Slice.drop]))

/-- `load32_be` at an offset of a slice. -/
theorem load_drop (b : Slice U8) (d : ℕ) (h : d + 4 ≤ b.val.length) (hd) :
    libcrux_hacl_rs.lowstar.endianness.load32_be (Slice.from (b.val.drop d) hd) =
      ok (ofUInt32 (word256 (fun i => toUInt8 (b.val.getD (d + i) 0#u8)) 0)) := by
  rw [load32_be_eq _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD]

/-- The bytes of a slice, reading `0` past the end. -/
def bytesOf (b : Slice U8) (i : ℕ) : UInt8 := toUInt8 (b.val.getD i 0#u8)

/-- The 16 words of a block, as the translation loads them. -/
def wordList (g : ℕ → UInt8) : List U32 := (List.range 16).map fun p => ofUInt32 (word256 g p)

/-- Loading word `j` of the block into the window. -/
theorem update_filled_word (b : Slice U8) (j : ℕ) (hj : j < 16) (i : Usize) (hi : i.val = j)
    (d : ℕ) (hd : d = 4 * j) :
    Array.update (filled 16#usize (wordList (bytesOf b)) 0#u32 j) i
      (ofUInt32 (word256 (fun k => toUInt8 (b.val.getD (d + k) 0#u8)) 0)) =
      ok (filled 16#usize (wordList (bytesOf b)) 0#u32 (j + 1)) := by
  subst hi hd
  have hw : word256 (fun k => toUInt8 (b.val.getD (4 * i.val + k) 0#u8)) 0 =
      word256 (bytesOf b) i.val := by
    simp only [word256, bytesOf, Nat.zero_mul, Nat.zero_add]
    rw [Nat.mul_comm 4 i.val, Nat.add_zero]
  rw [hw, show ofUInt32 (word256 (bytesOf b) i.val) = (wordList (bytesOf b)).getD i.val 0#u32 by
    simp [wordList, List.getD_eq_getElem?_getD, hj]]
  exact update_filled _ _ i (by simpa using hj)

/-- Zeroizing an array that is not used again does nothing to the result. -/
theorem bind_zeroize {T β : Type} {n : Usize} (inst : libcrux_secrets.zeroization.Zeroize T)
    (a : Array T n) (h : ∀ x, ∃ y, inst.zeroize x = ok y) (b : Result β) :
    (do
      let _ ← Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize inst a
      b) = b := by
  have hm := List.mapM_with_length_spec (post := fun _ _ => True) (f := inst.zeroize)
    (l := a.val) (fun i hi => by obtain ⟨y, hy⟩ := h a.val[i]; simp [hy])
  simp only [Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize]
  cases hr : List.mapM_with_length inst.zeroize a.val <;> simp_all

/-- `sha256_update_portable` compresses one block, as the model does. -/
theorem update_portable_eq (b : Slice U8) (hb : 64 ≤ b.val.length) (st : Array UInt32) :
    hacl.sha256_update_portable b (encR (initRound st)) =
      ok (encR (initRound (block256 st (bytesOf b)))) := by
  simp only [hacl.sha256_update_portable, encR_eq]
  rw [array_index_mut_range _ _ _ (by simp) (by simp)]
  rw [index_range _ _ _ (by simp) (by simp [encV])]
  simp only [bind_ok, uncurry]
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice, Array.repeat_val, encV])]
  simp only [bind_ok]
  simp (disch := first | omega | (simp; omega) | simp) only [slice_index_from, load_drop, bind_ok]
  rw [← filled_zero (n := 16#usize) (wordList (bytesOf b)) 0#u32]
  simp (disch := first | rfl | decide | omega) only [update_filled_word, bind_ok]
  have hw : filled 16#usize (wordList (bytesOf b)) 0#u32 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 + 1) = encW (sched256 (bytesOf b)) := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
      (by simp [wordList]) (by simp)]
    simp only [wordList, encW, Array.from_val]
    exact List.map_congr_left fun p hp => by
      rw [sched256_of_lt _ (by simpa using hp)]
  have h0 := update_loop0_eq (bytesOf b) (initRound st)
  rw [encR_eq, encR_eq] at h0
  rw [hw, show ({ start := 0#u32, «end» := 4#u32 } : core.ops.range.Range U32) =
    ⟨u32 0, u32 4⟩ from rfl, h0]
  simp only [bind_ok, uncurry]
  rw [show ({ start := 0#u32, «end» := 8#u32 } : core.ops.range.Range U32) =
    ⟨u32 0, u32 8⟩ from rfl, update_loop1_eq _ (regs (initRound st)) _ (fun i hi => ?_)]
  · simp only [bind_ok]
    rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩), bind_zeroize _ _ (fun _ => ⟨_, rfl⟩)]
    refine congrArg ok (encV_congr fun p hp => ?_)
    interval_cases p <;> simp [regs, initRound, block256, feedForward256, UInt32.add_comm]
  · rw [index_eq _ _ 0#u32 (by rw [usz_val (by omega)]; simpa using hi), usz_val (by omega)]
    simp [List.slice, encV, Array.repeat_val, List.setSlice!, List.getD_eq_getElem?_getD, hi]


end Bridge.Sha2
