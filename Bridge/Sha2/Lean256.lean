import Bridge.Sha2.Blocks256
import LeanSha256.Hash.Refinement

/-!
# The specification of Lean-sha256 is VCVio's SHA-256

Odo and lean-boot link a SHA-256 written and proved in Lean
(https://github.com/swva-technologies/lean-sha256). Its proof is against its own specification,
`LeanSha256.Spec.digest`, which other people wrote than VCVio's `sha256`. `sha256_eq_digest` says that
the two agree on every message.

No translated code is involved. This file has no `module` header because `LeanSha256` has none.
-/

open VCVio.Algorithms.Sha2

namespace Bridge.Sha2

open LeanSha256 (Spec.State Spec.schedule Spec.wordAt Spec.digest Spec.absorbed Spec.constants)

/-- The specification's hash value as the model holds it. -/
def stateArray (s : Spec.State) : Array UInt32 := s.words.toArray

/-- The specification's working variables as the model holds them. -/
def roundState (s : Spec.State) : RoundState := ⟨s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h⟩

/-- Four bytes put together by shifts are the number that they stand for. -/
theorem word_eq_ofNat (a b c d : UInt8) :
    a.toUInt32 <<< 24 ||| b.toUInt32 <<< 16 ||| c.toUInt32 <<< 8 ||| d.toUInt32 =
      UInt32.ofNat (a.toNat * 2 ^ 24 + b.toNat * 2 ^ 16 + c.toNat * 2 ^ 8 + d.toNat) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  have e24 : (24 : UInt32).toNat % 32 = 24 := rfl
  have e16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have e8 : (8 : UInt32).toNat % 32 = 8 := rfl
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, e24, e16, e8]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_assoc, Nat.or_assoc,
    ← Nat.shiftLeft_add_eq_or_of_lt (show d.toNat < 2 ^ 8 by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt
      (show c.toNat <<< 8 + d.toNat < 2 ^ 16 by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt
      (show b.toNat <<< 16 + (c.toNat <<< 8 + d.toNat) < 2 ^ 24 by
        simp only [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]
  omega

/-- A word of a block. -/
theorem word256_eq (l : List UInt8) (q t : ℕ) :
    word256 (fun i => l.getD (q + i) 0) t = Spec.wordAt l (q + 4 * t) := by
  unfold word256 Spec.wordAt
  rw [word_eq_ofNat, Nat.mul_comm t 4]
  simp only [Nat.add_assoc, Nat.add_zero]

/-- The schedule. -/
theorem sched256_eq (b : ℕ → UInt8) (blk : ℕ → UInt32) (h : ∀ t < 16, word256 b t = blk t)
    (t : ℕ) (ht : t < 64) : sched256 b t = (Spec.schedule blk 64).getD t 0 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [LeanSha256.Spec.schedule_word blk ht]
    by_cases h16 : t < 16
    · rw [sched256_of_lt b h16, h t h16]
      simp only [h16, ite_true]
    · rw [sched256_of_ge b (by omega), ih (t - 2) (by omega) (by omega),
        ih (t - 7) (by omega) (by omega), ih (t - 15) (by omega) (by omega),
        ih (t - 16) (by omega) (by omega)]
      simp only [h16, ite_false]
      rfl

/-- The round constants. -/
theorem k_eq (t : ℕ) (ht : t < 64) : k[t]! = Spec.constants.getD t 0 := by
  have : ∀ t : Fin 64, k[t.val]! = Spec.constants.getD t.val 0 := by decide
  exact this ⟨t, ht⟩

/-- One block. -/
theorem block256_eq (s : Spec.State) (b : ℕ → UInt8) (blk : ℕ → UInt32)
    (h : ∀ t < 16, word256 b t = blk t) :
    block256 (stateArray s) b = stateArray (LeanSha256.Spec.compress s blk) := by
  have rounds : ∀ n ≤ 64, rounds256 b (roundState s) 0 n = roundState
      ((List.range n).foldl (fun s t =>
        LeanSha256.Spec.round s (Spec.constants.getD t 0) ((Spec.schedule blk 64).getD t 0)) s) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have := ih (by omega)
      unfold rounds256 at this ⊢
      rw [List.range'_1_concat, List.foldl_append, this, List.range_succ, List.foldl_append,
        Nat.zero_add]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [k_eq n (by omega), sched256_eq b blk h n (by omega)]
      rfl
  unfold block256
  rw [show initRound (stateArray s) = roundState s from rfl, rounds 64 (Nat.le_refl _)]
  rw [show LeanSha256.Spec.compress s blk = LeanSha256.Spec.State.add ((List.range 64).foldl
    (fun s t => LeanSha256.Spec.round s (Spec.constants.getD t 0)
      ((Spec.schedule blk 64).getD t 0)) s) s from rfl]
  generalize (List.range 64).foldl _ s = r
  simp only [feedForward256, stateArray, roundState, LeanSha256.Spec.State.words,
    LeanSha256.Spec.State.add]
  simp [UInt32.add_comm]

/-- All blocks. -/
theorem blocks_eq (l : List UInt8) (n : ℕ) :
    (List.range' 0 n).foldl (fun s b => block256 s fun i => l.getD (b * 64 + i) 0) iv =
      stateArray (Spec.absorbed l n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Spec.absorbed at ih ⊢
    rw [List.range'_1_concat, List.foldl_append, ih, List.range_succ, List.foldl_append,
      Nat.zero_add]
    simp only [List.foldl_cons, List.foldl_nil]
    refine block256_eq _ _ _ fun t _ => ?_
    rw [word256_eq, Nat.mul_comm n 64]

/-- A byte of the length. -/
theorem u64be_eq (n : ℕ) :
    (u64be (n.toUInt64 * 8)).data.toList = (List.range 8).map (LeanSha256.Spec.lengthByte (8 * n)) := by
  have e : (n.toUInt64 * 8).toNat = 8 * n % 2 ^ 64 := by
    rw [UInt64.toNat_mul, show n.toUInt64.toNat = n % 2 ^ 64 from UInt64.toNat_ofNat',
      show (8 : UInt64).toNat = 8 from rfl]
    omega
  generalize n.toUInt64 * 8 = x at e
  have shifted : ∀ s : UInt64, (x >>> s).toUInt8.toNat = 8 * n % 2 ^ 64 / 2 ^ (s.toNat % 64) % 2 ^ 8 := by
    intro s
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, e]
  simp only [u64be, LeanSha256.Spec.lengthByte, List.range, List.range.loop, List.map,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [shifted, UInt64.toNat_toUInt8, e, UInt8.toNat_ofNat', UInt64.reduceToNat,
      Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.div_one] <;> omega

/-- The padded message. -/
theorem pad_eq (l : List UInt8) : pad ⟨l.toArray⟩ = ⟨(LeanSha256.Spec.pad l).toArray⟩ := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [pad_toList, u64be_eq]
  unfold LeanSha256.Spec.pad
  rw [show padZeros256 l.length = (119 - l.length % 64) % 64 by unfold padZeros256; omega]
  simp

/-- The hash as bytes. -/
theorem stateBytes32_eq (s : Spec.State) :
    (stateBytes32 (stateArray s)).data.toList = s.bytes := by
  have word : ∀ w : UInt32, (List.range 4).map (fun i => UInt8.ofNat (w.toNat / 2 ^ (8 * (3 - i)))) =
      [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8] := by
    intro w
    have hw := w.toNat_lt
    simp only [List.range, List.range.loop, List.map, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
      simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        UInt8.toNat_ofNat', UInt32.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul,
        Nat.reducePow, Nat.div_one]
  simp only [LeanSha256.Spec.State.bytes, LeanSha256.Spec.State.words, List.flatMap_cons,
    List.flatMap_nil, word, List.cons_append, List.nil_append]
  have each : ∀ a b c d e f g h : UInt32, ∀ i (hi : i < 32),
      (u32be #[a, b, c, d, e, f, g, h][i / 4]!)[i % 4]! =
        [(a >>> 24).toUInt8, (a >>> 16).toUInt8, (a >>> 8).toUInt8, a.toUInt8,
          (b >>> 24).toUInt8, (b >>> 16).toUInt8, (b >>> 8).toUInt8, b.toUInt8,
          (c >>> 24).toUInt8, (c >>> 16).toUInt8, (c >>> 8).toUInt8, c.toUInt8,
          (d >>> 24).toUInt8, (d >>> 16).toUInt8, (d >>> 8).toUInt8, d.toUInt8,
          (e >>> 24).toUInt8, (e >>> 16).toUInt8, (e >>> 8).toUInt8, e.toUInt8,
          (f >>> 24).toUInt8, (f >>> 16).toUInt8, (f >>> 8).toUInt8, f.toUInt8,
          (g >>> 24).toUInt8, (g >>> 16).toUInt8, (g >>> 8).toUInt8, g.toUInt8,
          (h >>> 24).toUInt8, (h >>> 16).toUInt8, (h >>> 8).toUInt8, h.toUInt8][i]'(by simpa using hi) := by
    intro a b c d e f g h i hi
    iterate 32 (rcases i with _ | i; · rfl)
    omega
  change (Array.ofFn _).toList = _
  rw [Array.toList_ofFn]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  exact each _ _ _ _ _ _ _ _ i (by simpa using h1)

/-- **Lean-sha256's specification and VCVio's SHA-256 are the same function.** -/
theorem sha256_eq_digest (message : List UInt8) :
    (sha256 ⟨message.toArray⟩).data.toList = (Spec.digest message).bytes := by
  unfold sha256 sha256Family
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, pad_eq, compress_eq, getElem!_mk]
  have size : (ByteArray.mk (LeanSha256.Spec.pad message).toArray).size =
      (LeanSha256.Spec.pad message).length := by simp [ByteArray.size]
  simp only [pure_bind, size, blocks_eq]
  change ((stateBytes32 (stateArray (Spec.digest message))).extract 0 32).data.toList = _
  rw [← stateBytes32_eq]
  have := stateBytes32_size (stateArray (Spec.digest message))
  generalize stateBytes32 _ = b at this
  rw [← this, ByteArray.extract_zero_size]

end Bridge.Sha2
