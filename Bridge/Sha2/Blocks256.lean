module

public import Mathlib.Data.List.GetD
public import VCVio.Algorithms.Sha2

/-!
# VCVio's SHA-256, block by block

VCVio's `compress` fills a 64-word schedule array and runs 64 rounds over it, and `sha256Family`
pads the whole message before it compresses. The code keeps a window of 16 words and pads only the
last block. This file restates the model in a form that both share, without mentioning translated
code:

* `compress_eq`: a block is `block256`, the 64 rounds over the schedule `sched256` of the block's
  bytes, followed by the feed-forward;
* `sha256Family_eq`: hashing is compressing the full blocks of the message, then the one or two
  blocks of `tail256`, which holds what is left of the message and the padding.
-/

@[expose] public section

open VCVio.Algorithms.Sha2

namespace Bridge.Sha2

/-- An invariant of a loop that writes entry `t` of an array at step `t`. -/
theorem foldl_set_inv {α : Type} (F : Array α → ℕ → α) (P : ℕ → Array α → Prop)
    (a n : ℕ)
    (w : Array α) (h0 : P a w)
    (hstep : ∀ j w, a ≤ j → j < a + n → P j w → P (j + 1) (w.setIfInBounds j (F w j))) :
    P (a + n) ((List.range' a n).foldl (fun w t => w.setIfInBounds t (F w t)) w) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have h := hstep (a + n) _ (Nat.le_add_right _ _) (by omega)
      (ih fun j w h1 h2 => hstep j w h1 (by omega))
    simpa only [Nat.add_assoc] using h

/-- Reading an array after a write inside its bounds. -/
theorem getElem!_setIfInBounds {α : Type} [Inhabited α] (w : Array α) (j t : ℕ) (x : α)
    (hj : j < w.size) : (w.setIfInBounds j x)[t]! = if t = j then x else w[t]! := by
  rw [← Array.set!_eq_setIfInBounds]
  split
  · subst t; exact Array.getElem!_set!_self _ _ _ hj
  · exact Array.getElem!_set!_ne _ _ _ _ (Ne.symm ‹_›)

/-- Word `t` of a block, big-endian: bytes `4 t` to `4 t + 3`. -/
def word256 (b : ℕ → UInt8) (t : ℕ) : UInt32 :=
  (b (t * 4)).toUInt32 <<< 24 ||| (b (t * 4 + 1)).toUInt32 <<< 16 |||
    (b (t * 4 + 2)).toUInt32 <<< 8 ||| (b (t * 4 + 3)).toUInt32

/-- Word `t` of the message schedule of a block (FIPS 180-4, § 6.2.2, step 1). -/
def sched256 (b : ℕ → UInt8) (t : ℕ) : UInt32 :=
  if t < 16 then word256 b t else
    ssig1 (sched256 b (t - 2)) + sched256 b (t - 7) + ssig0 (sched256 b (t - 15)) +
      sched256 b (t - 16)
termination_by t
decreasing_by all_goals omega

/-- The first 16 words of the schedule are those of the block. -/
theorem sched256_of_lt (b : ℕ → UInt8) {t : ℕ} (h : t < 16) : sched256 b t = word256 b t := by
  rw [sched256, ite_eq_left_iff.mpr (fun h' => absurd h h')]

/-- The recurrence of the schedule. -/
theorem sched256_of_ge (b : ℕ → UInt8) {t : ℕ} (h : 16 ≤ t) : sched256 b t =
    ssig1 (sched256 b (t - 2)) + sched256 b (t - 7) + ssig0 (sched256 b (t - 15)) +
      sched256 b (t - 16) := by
  rw [sched256, ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]

/-- The working registers at the start of a block: the chaining state. -/
def initRound (st : Array UInt32) : RoundState :=
  ⟨st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!⟩

/-- Rounds `a` to `a + n - 1` of the compression of a block. -/
def rounds256 (b : ℕ → UInt8) (s : RoundState) (a n : ℕ) : RoundState :=
  (List.range' a n).foldl (fun s t => round256 s k[t]! (sched256 b t)) s

/-- The compression of one block, given by its bytes. -/
def block256 (st : Array UInt32) (b : ℕ → UInt8) : Array UInt32 :=
  feedForward256 st (rounds256 b (initRound st) 0 64)

/-- The model's first schedule loop reads the 16 words of the block. -/
theorem loadSchedule256_spec (m : ByteArray) (base : ℕ) :
    (loadSchedule256 m base).size = 64 ∧ ∀ t < 16,
      (loadSchedule256 m base)[t]! = word256 (fun i => m[base + i]!) t := by
  unfold loadSchedule256
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  have := foldl_set_inv (fun _ t => readWord256 m base t)
    (fun j w => w.size = 64 ∧ ∀ t < j, w[t]! = word256 (fun i => m[base + i]!) t) 0 16
    (Array.replicate 64 0) (by simp) (by
      rintro j w - hj ⟨hs, hw⟩
      refine ⟨by simp [hs], fun t ht => ?_⟩
      rw [getElem!_setIfInBounds _ _ _ _ (by omega)]
      split
      · subst t
        simp only [readWord256, word256]
        simp only [Nat.add_assoc]
      · exact hw t (by omega))
  exact this

/-- The model's schedule array holds `sched256`. -/
theorem expandSchedule256_spec (m : ByteArray) (base : ℕ) (t : ℕ) (ht : t < 64) :
    (expandSchedule256 (loadSchedule256 m base))[t]! = sched256 (fun i => m[base + i]!) t := by
  obtain ⟨hs, hw⟩ := loadSchedule256_spec m base
  unfold expandSchedule256
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.add_one_sub_one, Nat.div_one]
  have := foldl_set_inv
    (fun w t => ssig1 w[t - 2]! + w[t - 7]! + ssig0 w[t - 15]! + w[t - 16]!)
    (fun j w => w.size = 64 ∧ ∀ t < j, w[t]! = sched256 (fun i => m[base + i]!) t) 16 (64 - 16)
    (loadSchedule256 m base)
    ⟨hs, fun t ht => by rw [hw t ht, sched256_of_lt _ ht]⟩ (by
      rintro j w hj1 hj ⟨hs, hw⟩
      refine ⟨by simp [hs], fun t ht => ?_⟩
      rw [getElem!_setIfInBounds _ _ _ _ (by omega)]
      split
      · subst t
        rw [sched256_of_ge _ hj1, hw _ (by omega), hw _ (by omega), hw _ (by omega),
          hw _ (by omega)]
      · exact hw t (by omega))
  exact this.2 t ht

/-- **The model's compression is `block256`.** -/
theorem compress_eq (st : Array UInt32) (m : ByteArray) (base : ℕ) :
    compress st m base = block256 st (fun i => m[base + i]!) := by
  unfold compress block256 runRounds256 rounds256
  congr 1
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  refine List.foldl_ext _ _ _ fun s t ht => ?_
  rw [expandSchedule256_spec m base t (by simpa using ht)]

/-- The number of zero bytes in the padding of a message of `len` bytes. -/
def padZeros256 (len : ℕ) : ℕ := (56 + 64 - (len + 1) % 64) % 64

/-- Pushing the same byte `n` times. -/
theorem foldl_push_const (b : ByteArray) (x : UInt8) (n : ℕ) :
    ((List.range' 0 n).foldl (fun b _ => b.push x) b).data.toList =
      b.data.toList ++ List.replicate n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append]
    simp [ih, List.replicate_succ']

/-- The bytes of the model's padded message. -/
theorem pad_toList (l : List UInt8) :
    (pad ⟨l.toArray⟩).data.toList = l ++ 0x80 :: List.replicate (padZeros256 l.length) 0 ++
      (u64be (l.length.toUInt64 * 8)).data.toList := by
  unfold pad
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, pure_bind]
  change (List.foldl _ _ _ ++ _ : ByteArray).data.toList = _
  rw [ByteArray.data_append, Array.toList_append, foldl_push_const]
  simp [ByteArray.size, padZeros256]

/-- A byte of a `ByteArray` built from a list. -/
theorem getElem!_mk (l : List UInt8) (i : ℕ) :
    (ByteArray.mk l.toArray)[i]! = l.getD i 0 := by
  by_cases h : i < l.length
  · have h' : i < (ByteArray.mk l.toArray).size := by simpa [ByteArray.size] using h
    rw [getElem!_pos (ByteArray.mk l.toArray) i h']
    simp [h, ByteArray.getElem_eq_getElem_data]
  · have h' : ¬ i < (ByteArray.mk l.toArray).size := by simpa [ByteArray.size] using h
    rw [getElem!_neg (ByteArray.mk l.toArray) i h']
    simp [h]
    rfl

/-- The schedule depends only on the 64 bytes of the block. -/
theorem sched256_congr {f g : ℕ → UInt8} (h : ∀ i < 64, f i = g i) (t : ℕ) :
    sched256 f t = sched256 g t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 16
    · rw [sched256_of_lt _ ht, sched256_of_lt _ ht]
      simp only [word256, h _ (by omega : t * 4 < 64), h _ (by omega : t * 4 + 1 < 64),
        h _ (by omega : t * 4 + 2 < 64), h _ (by omega : t * 4 + 3 < 64)]
    · have e := sched256_of_ge f (t := t) (by omega)
      have e' := sched256_of_ge g (t := t) (by omega)
      rw [e, e', ih (t - 2) (by omega), ih (t - 7) (by omega), ih (t - 15) (by omega),
        ih (t - 16) (by omega)]

/-- The compression depends only on the 64 bytes of the block. -/
theorem block256_congr (st : Array UInt32) {f g : ℕ → UInt8} (h : ∀ i < 64, f i = g i) :
    block256 st f = block256 st g := by
  simp only [block256, rounds256, sched256_congr h]

/-- Compress blocks `0` to `n - 1` of the bytes `l` into the state `st`. -/
def absorb256 (st : Array UInt32) (l : List UInt8) (n : ℕ) : Array UInt32 :=
  (List.range' 0 n).foldl (fun s b => block256 s (fun i => l.getD (b * 64 + i) 0)) st

/-- The last one or two blocks of the padded message: the bytes after the last full block,
`0x80`, zeros, and the length in bits as a big-endian 64-bit word. -/
def tail256 (l : List UInt8) : List UInt8 :=
  l.drop (l.length / 64 * 64) ++ 0x80 :: List.replicate (padZeros256 l.length) 0 ++
    (u64be (l.length.toUInt64 * 8)).data.toList

/-- The tail is one block if the rest of the message and nine bytes fit in one, else two. -/
theorem length_tail256 (l : List UInt8) :
    (tail256 l).length = if l.length % 64 + 9 ≤ 64 then 64 else 128 := by
  have h1 := Nat.div_add_mod l.length 64
  have h2 := Nat.mod_lt l.length (by omega : 0 < 64)
  have hu : (u64be (l.length.toUInt64 * 8)).data.toList.length = 8 := by simp [u64be]
  simp only [tail256, List.length_append, List.length_drop, List.length_cons,
    List.length_replicate, hu, padZeros256]
  split <;> omega

/-- **The model's SHA-256 engine, block by block**: the full blocks of the message, then those of
the tail. -/
theorem sha256Family_eq (init : Array UInt32) (outLen : ℕ) (l : List UInt8) :
    sha256Family init outLen ⟨l.toArray⟩ = (stateBytes32 (absorb256
      (absorb256 init l (l.length / 64)) (tail256 l) ((tail256 l).length / 64))).extract 0
        outLen := by
  have hp : pad ⟨l.toArray⟩ = ⟨(l.take (l.length / 64 * 64) ++ tail256 l).toArray⟩ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [pad_toList]
    simp only [tail256, List.append_assoc, List.cons_append]
    rw [← List.append_assoc, List.take_append_drop]
  have hlen : (l.take (l.length / 64 * 64) ++ tail256 l).length =
      (l.length / 64 + (tail256 l).length / 64) * 64 := by
    have h1 := Nat.div_add_mod l.length 64
    rw [List.length_append, List.length_take, length_tail256]
    split <;> omega
  unfold sha256Family
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, hp]
  simp only [pure_bind]
  refine congrArg (fun st => (stateBytes32 st).extract 0 outLen) ?_
  have hn : l.length / 64 * 64 ≤ l.length := Nat.div_mul_le_self _ _
  have htake : (l.take (l.length / 64 * 64)).length = l.length / 64 * 64 := by
    rw [List.length_take]; omega
  rw [show (ByteArray.mk (l.take (l.length / 64 * 64) ++ tail256 l).toArray).size =
    (l.length / 64 + (tail256 l).length / 64) * 64 by simpa [ByteArray.size] using hlen,
    Nat.mul_div_cancel _ (by omega)]
  simp only [compress_eq]
  set P : ByteArray := ByteArray.mk (l.take (l.length / 64 * 64) ++ tail256 l).toArray with hP
  have hA : ∀ st, (List.range' 0 (l.length / 64)).foldl
      (fun b a => block256 b fun i => P[a * 64 + i]!) st = absorb256 st l (l.length / 64) := by
    intro st
    refine List.foldl_ext _ _ _ fun s b hb => block256_congr _ fun i hi => ?_
    have hb' : b < l.length / 64 := by simpa using hb
    have hlt : b * 64 + i < l.length / 64 * 64 := by
      have := Nat.mul_le_mul_right 64 (show b + 1 ≤ l.length / 64 by omega)
      rw [Nat.add_mul] at this; omega
    rw [hP, getElem!_mk, List.getD_append _ _ _ _ (by rw [htake]; exact hlt),
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
  have hB : ∀ st, (List.range' (l.length / 64) ((tail256 l).length / 64)).foldl
      (fun b a => block256 b fun i => P[a * 64 + i]!) st =
      absorb256 st (tail256 l) ((tail256 l).length / 64) := by
    intro st
    rw [absorb256, List.range'_eq_map_range, List.range'_eq_map_range, List.foldl_map,
      List.foldl_map]
    refine List.foldl_ext _ _ _ fun s b hb => block256_congr _ fun i hi => ?_
    rw [hP, getElem!_mk, List.getD_append_right _ _ _ _ (by rw [htake, Nat.add_mul]; omega),
      htake]
    congr 1
    rw [Nat.add_mul]
    omega
  rw [← List.range'_append_1, List.foldl_append, Nat.zero_add, hA, hB]

end Bridge.Sha2
