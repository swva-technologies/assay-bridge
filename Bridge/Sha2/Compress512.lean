module

public import Bridge.Sha2.Compress256
public import Bridge.Sha2.Blocks512
import Mathlib.Tactic.IntervalCases

/-!
# One block of `libcrux-sha2`'s SHA-512

The SHA-512 counterpart of `Bridge.Sha2.Compress256`: the translated `sha512_update` loads 16
64-bit words, runs five passes of 16 rounds (`sha512_rounds`), the first four followed by a
schedule step (`sha512_schedule`), and adds the saved hash words back. It computes `block512`,
the model's compression of the block (`Bridge.Sha2.update_eq64`).

Words are related to `UInt64` by `Bridge.Refine.ofUInt64`; a round state is the slice `encR64` and
a window of the schedule the array `encW64`. The generic lemmas of `Bridge.Sha2.Compress256`
(loops over a `u32` range, zeroizing, `bytesOf`) are reused.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms.Sha2

namespace Bridge.Sha2
open Bridge.Refine libcrux_sha2


/-- Wrapping addition is `UInt64` addition. -/
theorem add_ofUInt64 (x y : UInt64) :
    core.num.U64.wrapping_add (ofUInt64 x) (ofUInt64 y) = ofUInt64 (x + y) := rfl
/-- Exclusive or is `UInt64`'s. -/
theorem xor_ofUInt64 (x y : UInt64) : ofUInt64 x ^^^ ofUInt64 y = ofUInt64 (x ^^^ y) := rfl
/-- Bitwise and is `UInt64`'s. -/
theorem and_ofUInt64 (x y : UInt64) : ofUInt64 x &&& ofUInt64 y = ofUInt64 (x &&& y) := rfl
/-- Bitwise or is `UInt64`'s. -/
theorem or_ofUInt64 (x y : UInt64) : ofUInt64 x ||| ofUInt64 y = ofUInt64 (x ||| y) := rfl
/-- Bitwise complement is `UInt64`'s. -/
theorem not_ofUInt64 (x : UInt64) : ~~~ofUInt64 x = ofUInt64 (~~~x) := rfl

/-- A wrapping right shift is `UInt64`'s. -/
theorem shr_ofUInt64 (x : UInt64) (n : U32) :
    core.num.U64.wrapping_shr (ofUInt64 x) n = ofUInt64 (x >>> UInt64.ofNat n.val) := by
  apply UScalar.eq_of_val_eq
  change (core.num.U64.wrapping_shr (ofUInt64 x) n).bv.toNat =
    (x >>> UInt64.ofNat n.val).toBitVec.toNat
  rw [core.num.U64.wrapping_shr_bv_eq]
  have hb : (ofUInt64 x).bv = x.toBitVec := rfl
  rw [hb, UInt64.toBitVec_shiftRight]
  have hn : ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val % 64 := by
    simp
  rw [BitVec.ushiftRight_eq', hn]
  rfl

/-- A wrapping left shift is `UInt64`'s. -/
theorem shl_ofUInt64 (x : UInt64) (n : U32) :
    core.num.U64.wrapping_shl (ofUInt64 x) n = ofUInt64 (x <<< UInt64.ofNat n.val) := by
  apply UScalar.eq_of_val_eq
  change (core.num.U64.wrapping_shl (ofUInt64 x) n).bv.toNat =
    (x <<< UInt64.ofNat n.val).toBitVec.toNat
  rw [core.num.U64.wrapping_shl_bv_eq]
  have hb : (ofUInt64 x).bv = x.toBitVec := rfl
  rw [hb, UInt64.toBitVec_shiftLeft]
  have hn : ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val % 64 := by
    simp
  rw [BitVec.shiftLeft_eq', hn]
  rfl

/-- The code's rotation, a left and a right shift joined by `|||`, is `rotr`. -/
theorem rot_ofUInt64 (x : UInt64) (l r : U32) (hl : l.val + r.val = 64) (hr : 0 < r.val)
    (hr' : r.val < 64) :
    (core.num.U64.wrapping_shl (ofUInt64 x) l ||| core.num.U64.wrapping_shr (ofUInt64 x) r) =
      ofUInt64 (rotr64 x (UInt64.ofNat r.val)) := by
  rw [shl_ofUInt64, shr_ofUInt64, or_ofUInt64, rotr64, UInt64.or_comm]
  congr 3
  apply UInt64.toNat_inj.mp
  have h1 : (UInt64.ofNat r.val).toNat = r.val := by simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; simp; omega), h1]
  simp
  omega

/-- The eight registers of a round state, as the translation's words. -/
def encL64 (s : RoundState512) : List U64 :=
  [ofUInt64 s.a, ofUInt64 s.b, ofUInt64 s.c, ofUInt64 s.d, ofUInt64 s.e, ofUInt64 s.f,
    ofUInt64 s.g, ofUInt64 s.h]

/-- A round state as the translation's eight-word slice. -/
def encR64 (s : RoundState512) : Slice U64 := Slice.from (encL64 s) (by simp [encL64]; scalar_tac)

/-- The code's round constants are the model's. -/
theorem k_val64 : hacl.k384_512.val = k512.toList.map ofUInt64 := by rw [hacl.k384_512]; rfl
/-- The code's initial hash value is the model's. -/
theorem h512_val : hacl.h512.val = iv512.toList.map ofUInt64 := by rw [hacl.h512]; rfl

/-- A window of 16 schedule words as the translation's array. -/
def encW64 (w : ℕ → UInt64) : Array U64 16#usize :=
  Array.from ((List.range 16).map fun p => ofUInt64 (w p)) (by simp)

/-- Reading a word of the window. -/
theorem index_encW64 (w : ℕ → UInt64) (j : ℕ) (hj : j < 16) :
    Array.index_usize (encW64 w) (usz j) = ok (ofUInt64 (w j)) := by
  rw [index_eq _ _ (ofUInt64 0) (by rw [usz_val (by omega)]; simpa using hj), usz_val (by omega)]
  simp [encW64, hj]

/-- Reading a round constant. -/
theorem index_k64 (t : ℕ) (ht : t < 80) :
    Array.index_usize hacl.k384_512 (usz t) = ok (ofUInt64 k512[t]!) := by
  rw [index_eq _ _ (ofUInt64 0) (by rw [usz_val (by omega)]; simpa using ht), usz_val (by omega),
    k_val64]
  generalize t = n at ht
  interval_cases n <;> rfl

/-- Reading a register of the state slice. -/
theorem index_encR64 (s : RoundState512) (i : Usize) (hi : i.val < 8) :
    (encR64 s).index_usize i = ok (encL64 s)[i.val] :=
  index_from _ _ _ (by simpa [encL64] using hi)

/-- Reading register `a`. -/
theorem encR64_index0 (s : RoundState512) :
    (encR64 s).index_usize 0#usize = ok (ofUInt64 s.a) := by
  simp [encR64, Slice.index_usize, encL64]

/-- Reading register `b`. -/
theorem encR64_index1 (s : RoundState512) :
    (encR64 s).index_usize 1#usize = ok (ofUInt64 s.b) := by
  simp [encR64, Slice.index_usize, encL64]

/-- Reading register `c`. -/
theorem encR64_index2 (s : RoundState512) :
    (encR64 s).index_usize 2#usize = ok (ofUInt64 s.c) := by
  simp [encR64, Slice.index_usize, encL64]

/-- Reading register `d`. -/
theorem encR64_index3 (s : RoundState512) :
    (encR64 s).index_usize 3#usize = ok (ofUInt64 s.d) := by
  simp [encR64, Slice.index_usize, encL64]

/-- Reading register `e`. -/
theorem encR64_index4 (s : RoundState512) :
    (encR64 s).index_usize 4#usize = ok (ofUInt64 s.e) := by
  simp [encR64, Slice.index_usize, encL64]

/-- Reading register `f`. -/
theorem encR64_index5 (s : RoundState512) :
    (encR64 s).index_usize 5#usize = ok (ofUInt64 s.f) := by
  simp [encR64, Slice.index_usize, encL64]

/-- Reading register `g`. -/
theorem encR64_index6 (s : RoundState512) :
    (encR64 s).index_usize 6#usize = ok (ofUInt64 s.g) := by
  simp [encR64, Slice.index_usize, encL64]

/-- Reading register `h`. -/
theorem encR64_index7 (s : RoundState512) :
    (encR64 s).index_usize 7#usize = ok (ofUInt64 s.h) := by
  simp [encR64, Slice.index_usize, encL64]

/-- Writing the eight registers in turn gives the state slice of the new registers. -/
theorem encR_update64 (s : RoundState512) (a b c d e f g h : UInt64) {β : Type}
    (k : Slice U64 → Result β) :
    (do
      let h1 ← (encR64 s).update 0#usize (ofUInt64 a)
      let h2 ← h1.update 1#usize (ofUInt64 b)
      let h3 ← h2.update 2#usize (ofUInt64 c)
      let h4 ← h3.update 3#usize (ofUInt64 d)
      let h5 ← h4.update 4#usize (ofUInt64 e)
      let h6 ← h5.update 5#usize (ofUInt64 f)
      let h7 ← h6.update 6#usize (ofUInt64 g)
      let h8 ← h7.update 7#usize (ofUInt64 h)
      k h8) = k (encR64 ⟨a, b, c, d, e, f, g, h⟩) := by
  simp [encR64, Slice.update, encL64]

/-- One pass of the round loop is one round of the model. -/
theorem round_body64 (w : ℕ → UInt64) (i j : ℕ) (hi : i < 5) (hj : j < 16)
    (s : RoundState512) :
    hacl.sha512_rounds_loop.body (encW64 w) (u32 i) ⟨u32 j, u32 16⟩ (encR64 s) =
      ok (cont (⟨u32 (j + 1), u32 16⟩, encR64 (round512 s k512[16 * i + j]! (w j)))) := by
  have h16 : (16#u32 : U32) = u32 16 := rfl
  have r : ∀ (l r : U32), l.val + r.val = 64 → 0 < r.val → r.val < 64 → ∀ x,
      (core.num.U64.wrapping_shl (ofUInt64 x) l ||| core.num.U64.wrapping_shr (ofUInt64 x) r) =
        ofUInt64 (rotr64 x (UInt64.ofNat r.val)) :=
          fun l r h1 h2 h3 x => rot_ofUInt64 x l r h1 h2 h3
  simp only [hacl.sha512_rounds_loop.body, next_u32 hj (by omega), bind_ok, uncurry, lift, h16,
    cast_u32 (show j < 2 ^ 32 by omega), index_encW64 _ _ hj, core_mul_u32, core_add_u32,
    cast_u32 (show 16 * i + j < 2 ^ 32 by omega), index_k64 _ (show 16 * i + j < 80 by omega),
    encR64_index0, encR64_index1, encR64_index2, encR64_index3, encR64_index4, encR64_index5,
    encR64_index6,    encR64_index7]
  simp (disch := decide) only [r, xor_ofUInt64, and_ofUInt64, not_ofUInt64, add_ofUInt64]
  rw [encR_update64]
  simp only [round512, bsig0Sha512, bsig1Sha512, ch64, maj64, UInt64.xor_assoc]
  rfl

/-- Sixteen rounds of the code are sixteen rounds of the model. -/
theorem rounds_eq64 (w : ℕ → UInt64) (i : ℕ) (hi : i < 5) (s : RoundState512) :
    hacl.sha512_rounds (encR64 s) (encW64 w) (u32 i) =
      ok (encR64 ((List.range' 0 16).foldl (fun s j => round512 s k512[16 * i + j]! (w j)) s)) := by
  have h := loop_u32
    (fun (iter1, hash1) => hacl.sha512_rounds_loop.body (encW64 w) (u32 i) iter1 hash1)
    (fun j => encR64 ((List.range' 0 j).foldl (fun s j => round512 s k512[16 * i + j]! (w j)) s))
    0 16 (by omega)
    (fun j _ hj => by
      simp only [round_body64 w i j hi hj, List.range'_1_concat, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Nat.zero_add])
    (by simp [hacl.sha512_rounds_loop.body, next_u32_done, uncurry])
  exact h

/-- The window depends only on its 16 words. -/
theorem encW_congr64 {f g : ℕ → UInt64} (h : ∀ p < 16, f p = g p) : encW64 f = encW64 g := by
  apply Aeneas.Std.Array.ext
  simp only [encW64, Array.from_val]
  exact List.map_congr_left fun p hp => by rw [h p (by simpa using hp)]

/-- Writing a word of the window. -/
theorem update_encW64 (f : ℕ → UInt64) (j : ℕ) (hj : j < 16) (x : UInt64) :
    Array.update (encW64 f) (usz j) (ofUInt64 x) =
      ok (encW64 fun p => if p = j then x else f p) := by
  have hj' : (usz j).val = j := usz_val (by omega)
  refine (Bridge.Refine.update_eq _ _ _ (by rw [hj']; simpa using hj)).trans ?_
  refine congrArg ok (Aeneas.Std.Array.ext _ _ ?_)
  simp only [encW64, Array.from_val, hj']
  apply List.ext_getElem (by simp)
  intro p h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  split <;> split <;> first | rfl | omega

/-- The window of 16 schedule words after `j` steps of the update from words `T` to `T + 15`. -/
def win64 (g : ℕ → UInt64) (T j : ℕ) (p : ℕ) : UInt64 :=
  if p < j then g (T + 16 + p) else g (T + p)

/-- One pass of the schedule loop computes the next schedule word. -/
theorem schedule_body64 (b : ℕ → UInt8) (T j : ℕ) (hj : j < 16) :
    hacl.sha512_schedule_loop.body ⟨u32 j, u32 16⟩ (encW64 (win64 (sched512 b) T j)) =
      ok (cont (⟨u32 (j + 1), u32 16⟩, encW64 (win64 (sched512 b) T (j + 1)))) := by
  have h16 : (16#u32 : U32) = u32 16 := rfl
  have h1 : (1#u32 : U32) = u32 1 := rfl
  have h9 : (9#u32 : U32) = u32 9 := rfl
  have h14 : (14#u32 : U32) = u32 14 := rfl
  have r : ∀ (l r : U32), l.val + r.val = 64 → 0 < r.val → r.val < 64 → ∀ x,
      (core.num.U64.wrapping_shl (ofUInt64 x) l ||| core.num.U64.wrapping_shr (ofUInt64 x) r) =
        ofUInt64 (rotr64 x (UInt64.ofNat r.val)) :=
          fun l r h1 h2 h3 x => rot_ofUInt64 x l r h1 h2 h3
  have sr : ∀ (n : U32), n.val < 64 → ∀ x,
      core.num.U64.wrapping_shr (ofUInt64 x) n = ofUInt64 (x >>> UInt64.ofNat n.val) :=
    fun n _ x => shr_ofUInt64 x n
  simp only [hacl.sha512_schedule_loop.body, next_u32 hj (by omega), bind_ok, uncurry, lift, h16,
    h1, h9, h14, core_add_u32, rem_u32 (show j + 1 < 2 ^ 32 by omega) (show 16 < 2 ^ 32 by omega)
      (by omega),
    rem_u32 (show j + 9 < 2 ^ 32 by omega) (show 16 < 2 ^ 32 by omega) (by omega),
    rem_u32 (show j + 14 < 2 ^ 32 by omega) (show 16 < 2 ^ 32 by omega) (by omega),
    cast_u32 (show j < 2 ^ 32 by omega), cast_u32 (show (j + 1) % 16 < 2 ^ 32 by omega),
    cast_u32 (show (j + 9) % 16 < 2 ^ 32 by omega), cast_u32 (show (j + 14) % 16 < 2 ^ 32 by omega),
    index_encW64 _ _ hj, index_encW64 _ _ (Nat.mod_lt _ (show 0 < 16 by omega))]
  simp (disch := decide) only [r]
  simp (disch := decide) only [sr, xor_ofUInt64, add_ofUInt64, update_encW64 _ _ hj, bind_ok]
  refine congrArg (fun x => ok (cont (_, x))) (encW_congr64 fun p hp => ?_)
  simp only [win64]
  by_cases hpj : p = j
  · subst p
    have look : ∀ c, 0 < c → c < 16 → (if (j + (16 - c)) % 16 < j then
        sched512 b (T + 16 + (j + (16 - c)) % 16) else sched512 b (T + (j + (16 - c)) % 16)) =
        sched512 b (T + 16 + j - c) := fun c hc0 hc => by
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
      sched512_of_ge _ (show 16 ≤ T + 16 + j by omega)]
    simp only [ssig0Sha512, ssig1Sha512, UInt64.xor_assoc, show T + 16 + j - 16 = T + j by omega]
    rfl
  · rw [ite_eq_right hpj]
    by_cases hp' : p < j
    · rw [ite_eq_left hp', ite_eq_left (by omega)]
    · rw [ite_eq_right hp', ite_eq_right (by omega)]

/-- The schedule step moves the window 16 words on. -/
theorem schedule_eq64 (b : ℕ → UInt8) (T : ℕ) :
    hacl.sha512_schedule (encW64 fun p => sched512 b (T + p)) =
      ok (encW64 fun p => sched512 b (T + 16 + p)) := by
  have h0 : (encW64 fun p => sched512 b (T + p)) = encW64 (win64 (sched512 b) T 0) :=
    encW_congr64 fun p _ => by simp [win64]
  have h16 : (encW64 fun p => sched512 b (T + 16 + p)) = encW64 (win64 (sched512 b) T 16) :=
    encW_congr64 fun p hp => by simp [win64, hp]
  rw [h0, h16]
  exact loop_u32 (fun (iter1, ws1) => hacl.sha512_schedule_loop.body iter1 ws1)
    (fun j => encW64 (win64 (sched512 b) T j)) 0 16 (by omega)
    (fun j _ hj => schedule_body64 b T j hj)
    (by simp [hacl.sha512_schedule_loop.body, next_u32_done, uncurry])

/-- The state of the first loop of `sha512_update` before step `i`. -/
def updateState64 (b : ℕ → UInt8) (s : RoundState512) (i : ℕ) :
    Slice U64 × Array U64 16#usize :=
  (encR64 (rounds512 b s 0 (16 * i)), encW64 fun p => sched512 b (16 * min i 4 + p))

/-- The five passes of rounds and schedule run the 80 rounds of a block. -/
theorem update_loop0_eq64 (b : ℕ → UInt8) (s : RoundState512) :
    hacl.sha512_update_loop0 ⟨u32 0, u32 5⟩ (encR64 s) (encW64 fun p => sched512 b p) =
      ok (encR64 (rounds512 b s 0 80), encW64 fun p => sched512 b (64 + p)) := by
  have h := loop_u32 (fun (iter1, hash1, ws1) => hacl.sha512_update_loop0.body iter1 hash1 ws1)
    (updateState64 b s) 0 5 (by omega) (fun i _ hi => by
      have hr : (List.range' 0 16).foldl (fun s j => round512 s k512[16 * i + j]! (sched512 b
          (16 * min i 4 + j))) (rounds512 b s 0 (16 * i)) = rounds512 b s 0 (16 * (i + 1)) := by
        rw [rounds512, rounds512, show 16 * (i + 1) = 16 * i + 16 by omega,
          ← List.range'_append_1,
          List.foldl_append, Nat.zero_add, foldl_range'_shift _ (16 * i),
          show min i 4 = i by omega]
      simp only [hacl.sha512_update_loop0.body, next_u32 hi (by omega), bind_ok, uncurry,
        updateState64]
      rw [rounds_eq64 _ i hi, hr]
      simp only [bind_ok]
      by_cases h3 : i < 4
      · have hlt : (u32 i < 4#u32) := by
          change (u32 i).val < (u32 4).val
          rw [u32_val (by omega), u32_val (by omega)]; exact h3
        rw [ite_eq_left hlt, show 16 * min i 4 = 16 * i by omega, schedule_eq64]
        simp only [bind_ok, show 16 * min (i + 1) 4 = 16 * i + 16 by omega]
      · have hlt : ¬ (u32 i < 4#u32) := by
          change ¬ (u32 i).val < (u32 4).val
          rw [u32_val (by omega), u32_val (by omega)]; exact h3
        rw [ite_eq_right hlt, show min (i + 1) 4 = min i 4 by omega])
    (by simp [hacl.sha512_update_loop0.body, next_u32_done, uncurry])
  simpa [updateState64, rounds512, hacl.sha512_update_loop0] using h

/-- `u64::from_be_bytes` is the model's big-endian word. -/
theorem from_be_bytes64_eq (l : List Std.U8) (h : l.length = (8#usize).val) :
    core.num.U64.from_be_bytes (Array.from l h) =
      ofUInt64 (word512 (fun i => toUInt8 (l.getD i 0#u8)) 0) := by
  have h8 : l.length = 8 := h
  obtain ⟨a, b, c, d, e, f, g, k, rfl⟩ : ∃ a b c d e f g k, l = [a, b, c, d, e, f, g, k] := by
    match l, h8 with
    | [a, b, c, d, e, f, g, k], _ => exact ⟨a, b, c, d, e, f, g, k, rfl⟩
  refine congrArg UScalar.mk ?_
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ j = 8 * q + r :=
    ⟨j / 8, j % 8, Nat.mod_lt _ (by omega), by omega⟩
  have hj' : 8 * q + r < 64 := hj
  have hq : q < 8 := by omega
  change (BitVec.fromBEBytes ([a, b, c, d, e, f, g, k].map U8.bv)).getLsbD _ = _
  have hl : (BitVec.fromBEBytes ([a, b, c, d, e, f, g, k].map U8.bv)).getLsbD (8 * q + r) =
      Byte.testBit ([k, g, f, e, d, c, b, a].map U8.bv)[q]! r := by
    rw [BitVec.getLsbD_eq_getElem (by simp; omega), ← BitVec.getElem!_eq_getElem]
    simp only [BitVec.fromBEBytes, BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!]
    rw [show (8 * q + r) / 8 = q by omega, show (8 * q + r) % 8 = r by omega]
    rfl
  rw [hl]
  simp only [word512, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt64, BitVec.getLsbD_or]
  have hm : ∀ n i, i < 64 → (n % 18446744073709551616).testBit i = n.testBit i :=
      fun n i hi => by
    rw [show (18446744073709551616 : ℕ) = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow]
    simp [hi]
  have hb : ∀ x : U8, x.val < 18446744073709551616 := fun x => by
    have := x.hBounds; simp at this; omega
  have hz : ∀ (x : U8) (i : ℕ), 8 ≤ i → x.val.testBit i = false := fun x i hi => by
    apply Nat.testBit_eq_false_of_lt
    have := x.hBounds
    have h8 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
    simp at this
    omega
  interval_cases q <;> interval_cases r <;>
    simp [toUInt8, Byte.testBit, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hm,
      Nat.mod_eq_of_lt (hb _), Nat.testBit_shiftLeft, hz]

/-- `load64_be` reads the model's big-endian word at the start of a slice. -/
theorem load64_be_eq (s : Slice U8) (h : 8 ≤ s.val.length) :
    libcrux_hacl_rs.lowstar.endianness.load64_be s =
      ok (ofUInt64 (word512 (fun i => toUInt8 (s.val.getD i 0#u8)) 0)) := by
  have hl : (s.val.slice 0 8).length = (8#usize).val := by simp [List.slice]; omega
  have ht : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8
      (Slice.from (s.val.slice 0 8) (by scalar_tac)) =
      ok (.Ok (Array.from (s.val.slice 0 8) hl)) := by
    simp [core.array.TryFromArrayCopySlice.try_from, h]
  simp only [libcrux_hacl_rs.lowstar.endianness.load64_be]
  rw [index_range _ _ _ (by simp) (by simpa using h)]
  simp only [bind_ok, show ((0#usize : Usize).val) = 0 from rfl,
    show ((8#usize : Usize).val) = 8 from rfl, ht, core.result.Result.unwrap, from_be_bytes64_eq]
  refine congrArg (fun x => ok (ofUInt64 x)) ?_
  simp only [word512]
  have e : ∀ i, i < 8 → (s.val.slice 0 8).getD i 0#u8 = s.val.getD i 0#u8 := fun i hi => by
    simp [List.slice, List.getD_eq_getElem?_getD, hi]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega)]

/-- The registers of a round state, in order. -/
def regs64 (s : RoundState512) (p : ℕ) : UInt64 :=
  [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].getD p 0

/-- Eight words as the translation's slice. -/
def encV64 (v : ℕ → UInt64) : Slice U64 :=
  Slice.from ((List.range 8).map fun p => ofUInt64 (v p)) (by simp; scalar_tac)

/-- The state slice of a round state lists its registers. -/
theorem encR_eq64 (s : RoundState512) : encR64 s = encV64 (regs64 s) := by
  simp [encR64, encV64, encL64, regs64, List.range_succ]

/-- Reading a word of an eight-word slice. -/
theorem index_encV64 (v : ℕ → UInt64) (i : ℕ) (hi : i < 8) :
    Slice.index_usize (encV64 v) (usz i) = ok (ofUInt64 (v i)) := by
  have : (usz i).val = i := usz_val (by omega)
  simp [encV64, Slice.index_usize, this, hi]

/-- Writing a word of an eight-word slice. -/
theorem update_encV64 (v : ℕ → UInt64) (i : ℕ) (hi : i < 8) (x : UInt64) :
    Slice.update (encV64 v) (usz i) (ofUInt64 x) =
      ok (encV64 fun p => if p = i then x else v p) := by
  have : (usz i).val = i := usz_val (by omega)
  have hl : i < ((List.range 8).map fun p => ofUInt64 (v p)).length := by simpa using hi
  simp only [encV64, Slice.update, Slice.from_val, this, List.getElem?_eq_getElem hl]
  refine congrArg ok (from_congr _ ?_)
  apply List.ext_getElem (by simp)
  intro p h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  split <;> split <;> first | rfl | omega

/-- An eight-word slice depends only on its eight words. -/
theorem encV_congr64 {v w : ℕ → UInt64} (h : ∀ p < 8, v p = w p) : encV64 v = encV64 w :=
  from_congr _ (List.map_congr_left fun p hp => by rw [h p (by simpa using hp)])

/-- The feed-forward loop adds the saved state to the registers. -/
theorem update_loop1_eq64 (v v0 : ℕ → UInt64) (old : Array U64 8#usize)
    (hold : ∀ i < 8, Array.index_usize old (usz i) = ok (ofUInt64 (v0 i))) :
    hacl.sha512_update_loop1 ⟨u32 0, u32 8⟩ (encV64 v) old =
      ok (encV64 fun p => v p + v0 p) := by
  have h := loop_u32 (fun (iter1, hash1) => hacl.sha512_update_loop1.body old iter1 hash1)
    (fun i => encV64 fun p => if p < i then v p + v0 p else v p) 0 8 (by omega)
    (fun i _ hi => by
      simp only [hacl.sha512_update_loop1.body, next_u32 hi (by omega), bind_ok, uncurry, lift,
        cast_u32 (show i < 2 ^ 32 by omega), index_encV64 _ _ hi, hold i hi, add_ofUInt64]
      obtain ⟨e, back, hs, hb⟩ :=
        split_at_mut_zero (encV64 fun p => if p < i then v p + v0 p else v p)
      simp only [hs, bind_ok, uncurry, update_encV64 _ _ hi]
      rw [hb _ (by simp [encV64])]
      refine congrArg (fun x => ok (cont (_, x))) (encV_congr64 fun p hp => ?_)
      by_cases h : p = i
      · subst h; simp
      · have : p < i ↔ p < i + 1 := by omega
        simp only [h, this, ite_false])
    (by simp [hacl.sha512_update_loop1.body, next_u32_done, uncurry])
  rw [hacl.sha512_update_loop1, show (encV64 v) = encV64 fun p => if p < 0 then v p + v0 p else v p
    from encV_congr64 fun p _ => by simp, h]
  exact congrArg ok (encV_congr64 fun p hp => by simp [hp])

/-- `load64_be` at an offset of a slice. -/
theorem load_drop64 (b : Slice U8) (d : ℕ) (h : d + 8 ≤ b.val.length) (hd) :
    libcrux_hacl_rs.lowstar.endianness.load64_be (Slice.from (b.val.drop d) hd) =
      ok (ofUInt64 (word512 (fun i => toUInt8 (b.val.getD (d + i) 0#u8)) 0)) := by
  rw [load64_be_eq _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD]

/-- The 16 words of a block, as the translation loads them. -/
def wordList64 (g : ℕ → UInt8) : List U64 := (List.range 16).map fun p => ofUInt64 (word512 g p)

/-- Loading word `j` of the block into the window. -/
theorem update_filled_word64 (b : Slice U8) (j : ℕ) (hj : j < 16) (i : Usize) (hi : i.val = j)
    (d : ℕ) (hd : d = 8 * j) :
    Array.update (filled 16#usize (wordList64 (bytesOf b)) 0#u64 j) i
      (ofUInt64 (word512 (fun k => toUInt8 (b.val.getD (d + k) 0#u8)) 0)) =
      ok (filled 16#usize (wordList64 (bytesOf b)) 0#u64 (j + 1)) := by
  subst hi hd
  have hw : word512 (fun k => toUInt8 (b.val.getD (8 * i.val + k) 0#u8)) 0 =
      word512 (bytesOf b) i.val := by
    simp only [word512, bytesOf, Nat.zero_mul, Nat.zero_add]
    rw [Nat.mul_comm 8 i.val, Nat.add_zero]
  rw [hw, show ofUInt64 (word512 (bytesOf b) i.val) = (wordList64 (bytesOf b)).getD i.val 0#u64 by
    simp [wordList64, List.getD_eq_getElem?_getD, hj]]
  exact update_filled _ _ i (by simpa using hj)

/-- `sha512_update` compresses one block, as the model does. -/
theorem update_eq64 (b : Slice U8) (hb : 128 ≤ b.val.length) (st : Array UInt64) :
    hacl.sha512_update b (encR64 (initRound512 st)) =
      ok (encR64 (initRound512 (block512 st (bytesOf b)))) := by
  simp only [hacl.sha512_update, encR_eq64]
  rw [array_index_mut_range _ _ _ (by simp) (by simp)]
  rw [index_range _ _ _ (by simp) (by simp [encV64])]
  simp only [bind_ok, uncurry]
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice, Array.repeat_val, encV64])]
  simp only [bind_ok]
  simp (disch := first | omega | (simp; omega) | simp) only [slice_index_from, load_drop64, bind_ok]
  rw [← filled_zero (n := 16#usize) (wordList64 (bytesOf b)) 0#u64]
  simp (disch := first | rfl | decide | omega) only [update_filled_word64, bind_ok]
  have hw : filled 16#usize (wordList64 (bytesOf b)) 0#u64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 + 1) = encW64 (sched512 (bytesOf b)) := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
      (by simp [wordList64]) (by simp)]
    simp only [wordList64, encW64, Array.from_val]
    exact List.map_congr_left fun p hp => by
      rw [sched512_of_lt _ (by simpa using hp)]
  have h0 := update_loop0_eq64 (bytesOf b) (initRound512 st)
  rw [encR_eq64, encR_eq64] at h0
  rw [hw, show ({ start := 0#u32, «end» := 5#u32 } : core.ops.range.Range U32) =
    ⟨u32 0, u32 5⟩ from rfl, h0]
  simp only [bind_ok, uncurry]
  rw [show ({ start := 0#u32, «end» := 8#u32 } : core.ops.range.Range U32) =
    ⟨u32 0, u32 8⟩ from rfl, update_loop1_eq64 _ (regs64 (initRound512 st)) _ (fun i hi => ?_)]
  · simp only [bind_ok]
    rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩), bind_zeroize _ _ (fun _ => ⟨_, rfl⟩)]
    refine congrArg ok (encV_congr64 fun p hp => ?_)
    interval_cases p <;> simp [regs64, initRound512, block512, feedForward512, UInt64.add_comm]
  · rw [index_eq _ _ 0#u64 (by rw [usz_val (by omega)]; simpa using hi), usz_val (by omega)]
    simp [List.slice, encV64, Array.repeat_val, List.setSlice!, List.getD_eq_getElem?_getD, hi]



end Bridge.Sha2
