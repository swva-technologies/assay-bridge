module

public import Bridge.X86.Intrinsics
public import Bridge.Sha2.Blocks256
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-!
# The SHA-NI instructions compute FIPS 180-4's rounds

Lemmas on the models of `Bridge.X86.Intrinsics`, with no translated code: on registers written as
four words (`setEpi32`), the lane intrinsics move and add words, Intel's `Σ0`, `Σ1`, `σ0`, `σ1`,
`Ch` and `Maj` are FIPS 180-4's as VCVio writes them, and

* `rnds2_eq`: `SHA256RNDS2` on `CDGH` and `ABEF` runs two rounds (`round256`) and gives the new
  `ABEF`; after two rounds, `CDGH` holds the old `ABEF` (`cdgh_round2`);
* `msg1_eq`, `msg2_eq`: `SHA256MSG1` and `SHA256MSG2` compute the terms of the message schedule,
  and `schedule_eq` puts them together: from the registers of words `t` to `t + 15` of the
  schedule `sched256`, the code's three instructions give words `t + 16` to `t + 19`.
-/

@[expose] public section

namespace Bridge.Sha2.ShaNi
open Bridge.X86 VCVio.Algorithms.Sha2

/-- The bits of four words set as a register. -/
theorem getLsbD_setEpi32 (e3 e2 e1 e0 : BitVec 32) (j : ℕ) :
    (setEpi32 e3 e2 e1 e0).getLsbD j =
      if j < 32 then e0.getLsbD j else if j < 64 then e1.getLsbD (j - 32)
      else if j < 96 then e2.getLsbD (j - 64) else e3.getLsbD (j - 96) := by
  simp only [setEpi32]
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  split_ifs <;> first | (exfalso; omega) | rfl

/-- Lane 3 of four words set as a register. -/
@[simp] theorem lane3 (e3 e2 e1 e0 : BitVec 32) :
    (setEpi32 e3 e2 e1 e0).extractLsb 127 96 = e3 := by
  ext i hi
  simp only [Nat.reduceSub, Nat.reduceAdd, BitVec.getElem_extract, getLsbD_setEpi32] at hi ⊢
  simp [show ¬ 96 + i < 32 by omega, show ¬ 96 + i < 64 by omega, show ¬ 96 + i < 96 by omega,
    BitVec.getLsbD_eq_getElem hi]

/-- Lane 2 of four words set as a register. -/
@[simp] theorem lane2 (e3 e2 e1 e0 : BitVec 32) : (setEpi32 e3 e2 e1 e0).extractLsb 95 64 = e2 := by
  ext i hi
  simp only [Nat.reduceSub, Nat.reduceAdd, BitVec.getElem_extract, getLsbD_setEpi32] at hi ⊢
  simp [show ¬ 64 + i < 32 by omega, show ¬ 64 + i < 64 by omega, show 64 + i < 96 by omega,
    BitVec.getLsbD_eq_getElem hi]

/-- Lane 1 of four words set as a register. -/
@[simp] theorem lane1 (e3 e2 e1 e0 : BitVec 32) : (setEpi32 e3 e2 e1 e0).extractLsb 63 32 = e1 := by
  ext i hi
  simp only [Nat.reduceSub, Nat.reduceAdd, BitVec.getElem_extract, getLsbD_setEpi32] at hi ⊢
  simp [show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega, BitVec.getLsbD_eq_getElem hi]

/-- Lane 0 of four words set as a register. -/
@[simp] theorem lane0 (e3 e2 e1 e0 : BitVec 32) : (setEpi32 e3 e2 e1 e0).extractLsb 31 0 = e0 := by
  ext i hi
  simp only [Nat.reduceSub, Nat.reduceAdd, BitVec.getElem_extract, getLsbD_setEpi32] at hi ⊢
  simp [hi]

/-- `PALIGNR` by four bytes moves the words down by one lane. -/
theorem alignr_four (a3 a2 a1 a0 b3 b2 b1 b0 : BitVec 32) :
    alignrEpi8 (setEpi32 a3 a2 a1 a0) (setEpi32 b3 b2 b1 b0) 4 = setEpi32 a0 b3 b2 b1 := by
  ext i hi
  simp only [alignrEpi8, Nat.reduceAdd, BitVec.getElem_extract,
    BitVec.getLsbD_ushiftRight]
  rw [BitVec.getLsbD_append, ← BitVec.getLsbD_eq_getElem hi]
  simp only [show BitVec.toNat (4 : BitVec 8) = 4 from rfl, getLsbD_setEpi32,
    show 4 * 8 + (0 + i) = i + 32 by omega]
  split_ifs <;> first | (exfalso; omega) | rfl

/-- `PSHUFD` with `0x0E` moves lanes 2 and 3 to lanes 0 and 1. -/
theorem shuffle_0E (a3 a2 a1 a0 : BitVec 32) :
    shuffleEpi32 (setEpi32 a3 a2 a1 a0) 14 = setEpi32 a0 a0 a3 a2 := by
  simp [shuffleEpi32, select4, lane0, lane2, lane3]
  rfl

/-- `PEXTRD` reads a lane. -/
theorem extract_set (a3 a2 a1 a0 : BitVec 32) (k : ℕ) (hk : k < 4) :
    extractEpi32 (setEpi32 a3 a2 a1 a0) (BitVec.ofNat 8 k) = [a0, a1, a2, a3][k]! := by
  ext i hi
  simp only [extractEpi32, Nat.reduceSub, Nat.reduceAdd, BitVec.getElem_extract,
    BitVec.getLsbD_ushiftRight]
  rw [← BitVec.getLsbD_eq_getElem hi]
  interval_cases k <;> simp [getLsbD_setEpi32] <;> intros <;> split_ifs <;>
    first | (exfalso; omega) | rfl

/-- VCVio's rotation is Intel's `ROR`. -/
theorem rotr_eq (x : UInt32) (n : ℕ) (h0 : 0 < n) (h : n < 32) :
    (rotr x (UInt32.ofNat n)).toBitVec = ror x.toBitVec n := by
  have : (rotr x (UInt32.ofNat n)).toBitVec = x.toBitVec >>> n ||| x.toBitVec <<< (32 - n) := by
    simp only [rotr, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft]
    rw [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
    congr 2 <;> simp [BitVec.toNat_umod, BitVec.toNat_sub] <;> omega
  rw [this, ror, BitVec.rotateRight_def, Nat.mod_eq_of_lt h]

/-- `Σ0` is FIPS 180-4's. -/
theorem bsig0_eq (x : UInt32) : (bsig0 x).toBitVec = sum0 x.toBitVec := by
  simp only [bsig0, sum0, UInt32.toBitVec_xor]
  rw [← rotr_eq x 2 (by omega) (by omega), ← rotr_eq x 13 (by omega) (by omega),
    ← rotr_eq x 22 (by omega) (by omega)]
  rfl

/-- `σ0` is FIPS 180-4's. -/
theorem ssig0_eq (x : UInt32) : (ssig0 x).toBitVec = sigma0 x.toBitVec := by
  simp only [ssig0, sigma0, UInt32.toBitVec_xor]
  rw [← rotr_eq x 7 (by omega) (by omega), ← rotr_eq x 18 (by omega) (by omega)]
  simp [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq']

/-- `Ch` is FIPS 180-4's. -/
theorem ch_eq (x y z : UInt32) :
    (VCVio.Algorithms.Sha2.ch x y z).toBitVec = Bridge.X86.ch x.toBitVec y.toBitVec z.toBitVec :=
  rfl

/-- `Maj` is FIPS 180-4's. -/
theorem maj_eq (x y z : UInt32) :
    (VCVio.Algorithms.Sha2.maj x y z).toBitVec = Bridge.X86.maj x.toBitVec y.toBitVec z.toBitVec :=
  rfl

/-- `Σ1` is FIPS 180-4's. -/
theorem bsig1_eq (x : UInt32) : (bsig1 x).toBitVec = sum1 x.toBitVec := by
  simp only [bsig1, sum1, UInt32.toBitVec_xor]
  rw [← rotr_eq x 6 (by omega) (by omega), ← rotr_eq x 11 (by omega) (by omega),
    ← rotr_eq x 25 (by omega) (by omega)]
  rfl

/-- `σ1` is FIPS 180-4's. -/
theorem ssig1_eq (x : UInt32) : (ssig1 x).toBitVec = sigma1 x.toBitVec := by
  simp only [ssig1, sigma1, UInt32.toBitVec_xor]
  rw [← rotr_eq x 17 (by omega) (by omega), ← rotr_eq x 19 (by omega) (by omega)]
  simp [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq']

/-- The working registers as the tuple `(A, B, C, D, E, F, G, H)` of Intel's pseudocode. -/
def tup (s : RoundState) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
    BitVec 32 × BitVec 32 × BitVec 32 :=
  (s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec, s.e.toBitVec, s.f.toBitVec,
    s.g.toBitVec, s.h.toBitVec)

/-- One iteration of `SHA256RNDS2` is one round of FIPS 180-4, with `WK = W + K`. -/
theorem step_eq (s : RoundState) (kt wt : UInt32) :
    rnds2Step (tup s) (wt + kt).toBitVec = tup (round256 s kt wt) := by
  simp only [rnds2Step, tup, round256, UInt32.toBitVec_add, bsig0_eq, bsig1_eq, ch_eq, maj_eq]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))) <;> simp <;>
    abel

/-- The register that holds `a, b, e, f` in lanes 3 to 0. -/
def abef (s : RoundState) : M128 :=
  setEpi32 s.a.toBitVec s.b.toBitVec s.e.toBitVec s.f.toBitVec

/-- The register that holds `c, d, g, h` in lanes 3 to 0. -/
def cdgh (s : RoundState) : M128 :=
  setEpi32 s.c.toBitVec s.d.toBitVec s.g.toBitVec s.h.toBitVec

/-- `SHA256RNDS2` runs two rounds of FIPS 180-4 on `ABEF` and `CDGH`, taking `W + K` from
lanes 0 and 1. -/
theorem rnds2_eq (s : RoundState) (k0 w0 k1 w1 : UInt32) (x3 x2 : BitVec 32) :
    sha256rnds2 (cdgh s) (abef s) (setEpi32 x3 x2 (w1 + k1).toBitVec (w0 + k0).toBitVec) =
      abef (round256 (round256 s k0 w0) k1 w1) := by
  have h0 : (b : BitVec 128) → (a : BitVec 128) → b = abef s → a = cdgh s →
      ((b.extractLsb 127 96, b.extractLsb 95 64, a.extractLsb 127 96, a.extractLsb 95 64,
        b.extractLsb 63 32, b.extractLsb 31 0, a.extractLsb 63 32, a.extractLsb 31 0) :
        BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
          BitVec 32) = tup s := by
    rintro b a rfl rfl
    simp [abef, cdgh, tup, lane0, lane1, lane2, lane3]
  simp only [sha256rnds2, lane0, lane1]
  rw [h0 _ _ rfl rfl, step_eq, step_eq]
  rfl

/-- After two rounds, `CDGH` holds what `ABEF` held. -/
theorem cdgh_round2 (s : RoundState) (k0 w0 k1 w1 : UInt32) :
    cdgh (round256 (round256 s k0 w0) k1 w1) = abef s := rfl

/-- `SHA256MSG1` on four words set as registers. -/
theorem msg1_eq (a3 a2 a1 a0 b3 b2 b1 b0 : BitVec 32) :
    sha256msg1 (setEpi32 a3 a2 a1 a0) (setEpi32 b3 b2 b1 b0) =
      setEpi32 (a3 + sigma0 b0) (a2 + sigma0 a3) (a1 + sigma0 a2) (a0 + sigma0 a1) := by
  simp [sha256msg1, lane0, lane1, lane2, lane3]
  rfl

/-- `SHA256MSG2` on four words set as registers. -/
theorem msg2_eq (a3 a2 a1 a0 b3 b2 b1 b0 : BitVec 32) :
    sha256msg2 (setEpi32 a3 a2 a1 a0) (setEpi32 b3 b2 b1 b0) =
      setEpi32 (a3 + sigma1 (a1 + sigma1 b3)) (a2 + sigma1 (a0 + sigma1 b2)) (a1 + sigma1 b3)
        (a0 + sigma1 b2) := by
  simp [sha256msg2, lane0, lane1, lane2, lane3]
  rfl

/-- `PADDD` on four words set as registers. -/
theorem add_eq (a3 a2 a1 a0 b3 b2 b1 b0 : BitVec 32) :
    addEpi32 (setEpi32 a3 a2 a1 a0) (setEpi32 b3 b2 b1 b0) =
      setEpi32 (a3 + b3) (a2 + b2) (a1 + b1) (a0 + b0) := by
  simp [addEpi32, lane0, lane1, lane2, lane3]
  rfl

/-- Word `t` of the message schedule of a block, as bits. -/
def word (b : ℕ → UInt8) (t : ℕ) : BitVec 32 := (sched256 b t).toBitVec

/-- Words `t` to `t + 3` of the schedule as a register, word `t` in lane 0. -/
def quad (b : ℕ → UInt8) (t : ℕ) : M128 :=
  setEpi32 (word b (t + 3)) (word b (t + 2)) (word b (t + 1)) (word b t)

/-- The recurrence of the schedule, in bits, grouped as `SHA256MSG2` computes it. -/
theorem word_add16 (b : ℕ → UInt8) (t : ℕ) : word b (t + 16) =
    word b t + sigma0 (word b (t + 1)) + word b (t + 9) + sigma1 (word b (t + 14)) := by
  simp only [word]
  rw [sched256_of_ge b (by omega)]
  simp only [UInt32.toBitVec_add, ssig0_eq, ssig1_eq, show t + 16 - 2 = t + 14 by omega,
    show t + 16 - 7 = t + 9 by omega, show t + 16 - 15 = t + 1 by omega,
    show t + 16 - 16 = t by omega]
  abel

/-- The code's three instructions compute the next four words of the schedule. -/
theorem schedule_eq (b : ℕ → UInt8) (t : ℕ) :
    sha256msg2 (addEpi32 (sha256msg1 (quad b t) (quad b (t + 4)))
      (alignrEpi8 (quad b (t + 12)) (quad b (t + 8)) 4)) (quad b (t + 12)) = quad b (t + 16) := by
  simp only [quad, msg1_eq, alignr_four, add_eq, msg2_eq]
  have h16 := word_add16 b t
  have h17 := word_add16 b (t + 1)
  have h18 := word_add16 b (t + 2)
  have h19 := word_add16 b (t + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h16 h17 h18 h19 ⊢
  rw [h19, h18, h17, h16]

/-- Rounds `0` to `n` are rounds `0` to `n - 1` followed by round `n`. -/
theorem rounds256_succ (b : ℕ → UInt8) (s : RoundState) (n : ℕ) :
    rounds256 b s 0 (n + 1) = round256 (rounds256 b s 0 n) k[n]! (sched256 b n) := by
  simp [rounds256, List.range'_1_concat, List.foldl_append]

end Bridge.Sha2.ShaNi
