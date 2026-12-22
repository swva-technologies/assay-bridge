module

public import Bridge.Sha2.Blocks256
public import VCVio.Algorithms.Encoding

/-!
# VCVio's SHA-512, block by block

The same restatement as `Bridge.Sha2.Blocks256`, for SHA-512: 128-byte blocks, 64-bit words, 80
rounds, and a 128-bit length field.

* `compress512_eq`: the model's `compress512`, which keeps the eight registers in a nested pair, is
  `block512`, the 80 rounds over the schedule `sched512` followed by the feed-forward;
* `sha512Family_eq`: hashing is compressing the full blocks of the message, then the one or two
  blocks of `tail512`.
-/

@[expose] public section

open VCVio.Algorithms.Sha2

namespace Bridge.Sha2

/-- Eight working registers of one SHA-512 round. -/
structure RoundState512 where
  /-- Register `a`. -/
  a : UInt64
  /-- Register `b`. -/
  b : UInt64
  /-- Register `c`. -/
  c : UInt64
  /-- Register `d`. -/
  d : UInt64
  /-- Register `e`. -/
  e : UInt64
  /-- Register `f`. -/
  f : UInt64
  /-- Register `g`. -/
  g : UInt64
  /-- Register `h`. -/
  h : UInt64

/-- Word `t` of a block, big-endian: bytes `8 t` to `8 t + 7`. -/
def word512 (b : ℕ → UInt8) (t : ℕ) : UInt64 :=
  (b (t * 8)).toUInt64 <<< 56 ||| (b (t * 8 + 1)).toUInt64 <<< 48 |||
    (b (t * 8 + 2)).toUInt64 <<< 40 ||| (b (t * 8 + 3)).toUInt64 <<< 32 |||
    (b (t * 8 + 4)).toUInt64 <<< 24 ||| (b (t * 8 + 5)).toUInt64 <<< 16 |||
    (b (t * 8 + 6)).toUInt64 <<< 8 ||| (b (t * 8 + 7)).toUInt64

/-- Word `t` of the message schedule of a block (FIPS 180-4, § 6.2.2, step 1). -/
def sched512 (b : ℕ → UInt8) (t : ℕ) : UInt64 :=
  if t < 16 then word512 b t else
    ssig1Sha512 (sched512 b (t - 2)) + sched512 b (t - 7) + ssig0Sha512 (sched512 b (t - 15)) +
      sched512 b (t - 16)
termination_by t
decreasing_by all_goals omega

/-- The first 16 words of the schedule are those of the block. -/
theorem sched512_of_lt (b : ℕ → UInt8) {t : ℕ} (h : t < 16) : sched512 b t = word512 b t := by
  rw [sched512, ite_eq_left_iff.mpr (fun h' => absurd h h')]

/-- The recurrence of the schedule. -/
theorem sched512_of_ge (b : ℕ → UInt8) {t : ℕ} (h : 16 ≤ t) : sched512 b t =
    ssig1Sha512 (sched512 b (t - 2)) + sched512 b (t - 7) + ssig0Sha512 (sched512 b (t - 15)) +
      sched512 b (t - 16) := by
  rw [sched512, ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]

/-- One SHA-512 round, with its constant and schedule word (FIPS 180-4, § 6.4.2, step 3). -/
def round512 (s : RoundState512) (kt wt : UInt64) : RoundState512 :=
  let t1 := s.h + bsig1Sha512 s.e + ch64 s.e s.f s.g + kt + wt
  let t2 := bsig0Sha512 s.a + maj64 s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- The working registers at the start of a block: the chaining state. -/
def initRound512 (st : Array UInt64) : RoundState512 :=
  ⟨st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!⟩

/-- Rounds `a` to `a + n - 1` of the compression of a block. -/
def rounds512 (b : ℕ → UInt8) (s : RoundState512) (a n : ℕ) : RoundState512 :=
  (List.range' a n).foldl (fun s t => round512 s k512[t]! (sched512 b t)) s

/-- The feed-forward: the registers added to the chaining state. -/
def feedForward512 (st : Array UInt64) (s : RoundState512) : Array UInt64 :=
  #[st[0]! + s.a, st[1]! + s.b, st[2]! + s.c, st[3]! + s.d,
    st[4]! + s.e, st[5]! + s.f, st[6]! + s.g, st[7]! + s.h]

/-- The compression of one block, given by its bytes. -/
def block512 (st : Array UInt64) (b : ℕ → UInt8) : Array UInt64 :=
  feedForward512 st (rounds512 b (initRound512 st) 0 80)

/-- The registers as the model's loop keeps them, a nested pair. -/
def RoundState512.toTuple (s : RoundState512) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h)

/-- The model's load loop reads the 16 words of the block. -/
theorem load512_spec (m : ByteArray) (base : ℕ) :
    let w := (List.range' 0 16).foldl (fun w t => w.set! t
      ((m[base + t * 8]!).toUInt64 <<< 56 ||| (m[base + t * 8 + 1]!).toUInt64 <<< 48 |||
        (m[base + t * 8 + 2]!).toUInt64 <<< 40 ||| (m[base + t * 8 + 3]!).toUInt64 <<< 32 |||
        (m[base + t * 8 + 4]!).toUInt64 <<< 24 ||| (m[base + t * 8 + 5]!).toUInt64 <<< 16 |||
        (m[base + t * 8 + 6]!).toUInt64 <<< 8 ||| (m[base + t * 8 + 7]!).toUInt64))
      (Array.replicate 80 0)
    w.size = 80 ∧ ∀ t < 16, w[t]! = word512 (fun i => m[base + i]!) t := by
  intro w
  have := foldl_set_inv (fun _ t =>
      (m[base + t * 8]!).toUInt64 <<< 56 ||| (m[base + t * 8 + 1]!).toUInt64 <<< 48 |||
        (m[base + t * 8 + 2]!).toUInt64 <<< 40 ||| (m[base + t * 8 + 3]!).toUInt64 <<< 32 |||
        (m[base + t * 8 + 4]!).toUInt64 <<< 24 ||| (m[base + t * 8 + 5]!).toUInt64 <<< 16 |||
        (m[base + t * 8 + 6]!).toUInt64 <<< 8 ||| (m[base + t * 8 + 7]!).toUInt64)
    (fun j w => w.size = 80 ∧ ∀ t < j, w[t]! = word512 (fun i => m[base + i]!) t) 0 16
    (Array.replicate 80 0) (by simp) (by
      rintro j w - hj ⟨hs, hw⟩
      refine ⟨by simp [hs], fun t ht => ?_⟩
      rw [getElem!_setIfInBounds _ _ _ _ (by omega)]
      split
      · subst t
        simp only [word512, Nat.add_assoc]
      · exact hw t (by omega))
  simp only [w, Array.set!_eq_setIfInBounds]
  exact ⟨this.1, by simpa using this.2⟩

/-- The model's schedule array holds `sched512`. -/
theorem expand512_spec (w : Array UInt64) (b : ℕ → UInt8) (hs : w.size = 80)
    (hw : ∀ t < 16, w[t]! = word512 b t) (t : ℕ) (ht : t < 80) :
    ((List.range' 16 (80 - 16)).foldl (fun w t =>
      w.set! t (ssig1Sha512 w[t - 2]! + w[t - 7]! + ssig0Sha512 w[t - 15]! + w[t - 16]!)) w)[t]! =
      sched512 b t := by
  have := foldl_set_inv
    (fun w t => ssig1Sha512 w[t - 2]! + w[t - 7]! + ssig0Sha512 w[t - 15]! + w[t - 16]!)
    (fun j w => w.size = 80 ∧ ∀ t < j, w[t]! = sched512 b t) 16 (80 - 16) w
    ⟨hs, fun t ht => by rw [hw t ht, sched512_of_lt _ ht]⟩ (by
      rintro j w hj1 hj ⟨hs, hw⟩
      refine ⟨by simp [hs], fun t ht => ?_⟩
      rw [getElem!_setIfInBounds _ _ _ _ (by omega)]
      split
      · subst t
        rw [sched512_of_ge _ hj1, hw _ (by omega), hw _ (by omega), hw _ (by omega),
          hw _ (by omega)]
      · exact hw t (by omega))
  simp only [Array.set!_eq_setIfInBounds]
  exact this.2 t ht

/-- **The model's compression is `block512`.** -/
theorem compress512_eq (st : Array UInt64) (m : ByteArray) (base : ℕ) :
    compress512 st m base = block512 st (fun i => m[base + i]!) := by
  unfold compress512
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, pure_bind, bind_pure_comp]
  obtain ⟨hs, hw⟩ := load512_spec m base
  have hW := expand512_spec _ _ hs hw
  generalize (List.range' 16 (80 - 16)).foldl _ ((List.range' 0 16).foldl _ _) = W at hW
  have hr := List.foldl_hom (l := List.range' 0 80) (init := initRound512 st)
    RoundState512.toTuple (g₁ := fun s t => round512 s k512[t]! W[t]!) (g₂ := fun x t =>
      (x.2.2.2.2.2.2.2 + bsig1Sha512 x.2.2.2.2.1 + ch64 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 +
        k512[t]! + W[t]! + (bsig0Sha512 x.1 + maj64 x.1 x.2.1 x.2.2.1), x.1, x.2.1, x.2.2.1,
        x.2.2.2.1 + (x.2.2.2.2.2.2.2 + bsig1Sha512 x.2.2.2.2.1 +
          ch64 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 + k512[t]! + W[t]!),
        x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1)) (fun _ _ => rfl)
  have hR : (List.range' 0 80).foldl (fun s t => round512 s k512[t]! W[t]!) (initRound512 st) =
      rounds512 (fun i => m[base + i]!) (initRound512 st) 0 80 :=
    List.foldl_ext _ _ _ fun s t ht => by rw [hW t (by simpa using ht)]
  have hinit : (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!) =
      (initRound512 st).toTuple := rfl
  rw [hinit, hr, block512, ← hR]
  rfl

/-- The number of zero bytes in the padding of a message of `len` bytes. -/
def padZeros512 (len : ℕ) : ℕ := (112 + 128 - (len + 1) % 128) % 128

/-- The bytes of the model's padded message. -/
theorem pad512_toList (l : List UInt8) :
    (pad512 ⟨l.toArray⟩).data.toList = l ++ 0x80 :: List.replicate (padZeros512 l.length) 0 ++
      VCVio.Algorithms.Encoding.natToBytesBE (8 * l.length) 16 := by
  unfold pad512
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, pure_bind]
  change (List.foldl _ _ _ ++ _ : ByteArray).data.toList = _
  rw [ByteArray.data_append, Array.toList_append, foldl_push_const]
  simp [ByteArray.size, padZeros512]

/-- The schedule depends only on the 128 bytes of the block. -/
theorem sched512_congr {f g : ℕ → UInt8} (h : ∀ i < 128, f i = g i) (t : ℕ) :
    sched512 f t = sched512 g t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 16
    · rw [sched512_of_lt _ ht, sched512_of_lt _ ht]
      simp only [word512, h _ (by omega : t * 8 < 128), h _ (by omega : t * 8 + 1 < 128),
        h _ (by omega : t * 8 + 2 < 128), h _ (by omega : t * 8 + 3 < 128),
        h _ (by omega : t * 8 + 4 < 128), h _ (by omega : t * 8 + 5 < 128),
        h _ (by omega : t * 8 + 6 < 128), h _ (by omega : t * 8 + 7 < 128)]
    · have e := sched512_of_ge f (t := t) (by omega)
      have e' := sched512_of_ge g (t := t) (by omega)
      rw [e, e', ih (t - 2) (by omega), ih (t - 7) (by omega), ih (t - 15) (by omega),
        ih (t - 16) (by omega)]

/-- The compression depends only on the 128 bytes of the block. -/
theorem block512_congr (st : Array UInt64) {f g : ℕ → UInt8} (h : ∀ i < 128, f i = g i) :
    block512 st f = block512 st g := by
  simp only [block512, rounds512, sched512_congr h]

/-- Compress blocks `0` to `n - 1` of the bytes `l` into the state `st`. -/
def absorb512 (st : Array UInt64) (l : List UInt8) (n : ℕ) : Array UInt64 :=
  (List.range' 0 n).foldl (fun s b => block512 s (fun i => l.getD (b * 128 + i) 0)) st

/-- The last one or two blocks of the padded message: the bytes after the last full block,
`0x80`, zeros, and the length in bits as a big-endian 128-bit number. -/
def tail512 (l : List UInt8) : List UInt8 :=
  l.drop (l.length / 128 * 128) ++ 0x80 :: List.replicate (padZeros512 l.length) 0 ++
    VCVio.Algorithms.Encoding.natToBytesBE (8 * l.length) 16

/-- The tail is one block if the rest of the message and seventeen bytes fit in one, else two. -/
theorem length_tail512 (l : List UInt8) :
    (tail512 l).length = if l.length % 128 + 17 ≤ 128 then 128 else 256 := by
  have h1 := Nat.div_add_mod l.length 128
  have h2 := Nat.mod_lt l.length (by omega : 0 < 128)
  have hu : (VCVio.Algorithms.Encoding.natToBytesBE (8 * l.length) 16).length = 16 := by simp
  simp only [tail512, List.length_append, List.length_drop, List.length_cons,
    List.length_replicate, hu, padZeros512]
  split <;> omega

/-- **The model's SHA-512 engine, block by block**: the full blocks of the message, then those of
the tail. -/
theorem sha512Family_eq (init : Array UInt64) (outLen : ℕ) (l : List UInt8) :
    sha512Family init outLen ⟨l.toArray⟩ = (stateBytes64 (absorb512
      (absorb512 init l (l.length / 128)) (tail512 l) ((tail512 l).length / 128))).extract 0
        outLen := by
  have hp : pad512 ⟨l.toArray⟩ =
      ⟨(l.take (l.length / 128 * 128) ++ tail512 l).toArray⟩ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [pad512_toList]
    simp only [tail512, List.append_assoc, List.cons_append]
    rw [← List.append_assoc, List.take_append_drop]
  have hlen : (l.take (l.length / 128 * 128) ++ tail512 l).length =
      (l.length / 128 + (tail512 l).length / 128) * 128 := by
    have h1 := Nat.div_add_mod l.length 128
    rw [List.length_append, List.length_take, length_tail512]
    split <;> omega
  unfold sha512Family
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, hp]
  simp only [pure_bind]
  refine congrArg (fun st => (stateBytes64 st).extract 0 outLen) ?_
  have hn : l.length / 128 * 128 ≤ l.length := Nat.div_mul_le_self _ _
  have htake : (l.take (l.length / 128 * 128)).length = l.length / 128 * 128 := by
    rw [List.length_take]; omega
  rw [show (ByteArray.mk (l.take (l.length / 128 * 128) ++ tail512 l).toArray).size =
    (l.length / 128 + (tail512 l).length / 128) * 128 by simpa [ByteArray.size] using hlen,
    Nat.mul_div_cancel _ (by omega)]
  simp only [compress512_eq]
  set P : ByteArray := ByteArray.mk (l.take (l.length / 128 * 128) ++ tail512 l).toArray with hP
  have hA : ∀ st, (List.range' 0 (l.length / 128)).foldl
      (fun b a => block512 b fun i => P[a * 128 + i]!) st = absorb512 st l (l.length / 128) := by
    intro st
    refine List.foldl_ext _ _ _ fun s b hb => block512_congr _ fun i hi => ?_
    have hb' : b < l.length / 128 := by simpa using hb
    have hlt : b * 128 + i < l.length / 128 * 128 := by
      have := Nat.mul_le_mul_right 128 (show b + 1 ≤ l.length / 128 by omega)
      rw [Nat.add_mul] at this; omega
    rw [hP, getElem!_mk, List.getD_append _ _ _ _ (by rw [htake]; exact hlt),
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
  have hB : ∀ st, (List.range' (l.length / 128) ((tail512 l).length / 128)).foldl
      (fun b a => block512 b fun i => P[a * 128 + i]!) st =
      absorb512 st (tail512 l) ((tail512 l).length / 128) := by
    intro st
    rw [absorb512, List.range'_eq_map_range, List.range'_eq_map_range, List.foldl_map,
      List.foldl_map]
    refine List.foldl_ext _ _ _ fun s b hb => block512_congr _ fun i hi => ?_
    rw [hP, getElem!_mk, List.getD_append_right _ _ _ _ (by rw [htake, Nat.add_mul]; omega),
      htake]
    congr 1
    rw [Nat.add_mul]
    omega
  rw [← List.range'_append_1, List.foldl_append, Nat.zero_add, hA, hB]

end Bridge.Sha2
