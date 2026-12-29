module

public import Bridge.MlDsa.SampleBall
public import Bridge.MlDsa.Model
import all LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# The crate's samplers are the model's

The model (`Bridge.MlDsa.Model`) runs each sampler of FIPS 204 as a machine fed one byte of
SHAKE output at a time (`rejNTTStep`, `rejBoundedStep`, `ballStep`), and `runWithin` stops it
after `n` bytes. The crate's samplers were described on their own terms: `accD` (matrix
entries), `etaAcc` (`s₁` and `s₂`), `ballFeed` (the challenge) and the bits of the mask. This
file shows that the machines compute the same:

* `rejNTTPolyWithin_eq`: `RejNTTPoly` on `n` bytes gives the first 256 values of `accD` on the
  `n / 3` whole groups, if there are 256;
* `rejBoundedPolyWithin_eq`: `RejBoundedPoly` on `n` bytes gives the first 256 values of
  `etaAcc`, if there are 256;
* `sampleInBallWithin_eq`: `SampleInBall` on `n ≥ 8` bytes gives the crate's shuffle on the
  bytes after the eight bytes of signs, if it fills every position;
* `polyZUnpack_get`: the coefficients of the model's `z` unpacking are those the crate's
  unpacker computes, which gives the mask.

`feedM` runs a machine on a list of bytes from a state or a returned value; `consume` is its
result.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa

open libcrux_ml_dsa Bridge.Refine Bridge.Keccak MLDSA MLDSA.Concrete VCVio.Algorithms

/-- A state machine fed bytes until it returns, from a state or a returned value. -/
def feedM {σ α : Type} (step : σ → UInt8 → σ ⊕ α) : σ ⊕ α → List UInt8 → σ ⊕ α
  | .inr a, _ => .inr a
  | .inl s, [] => .inl s
  | .inl s, b :: l => feedM step (step s b) l

/-- Feeding two runs of bytes is feeding one after the other. -/
theorem feedM_append {σ α : Type} (step : σ → UInt8 → σ ⊕ α) (x : σ ⊕ α) (l r : List UInt8) :
    feedM step x (l ++ r) = feedM step (feedM step x l) r := by
  induction l generalizing x with
  | nil => cases x <;> rfl
  | cons b l ih =>
    cases x with
    | inl s => exact ih (step s b)
    | inr a => cases r <;> rfl

/-- Feeding no bytes changes nothing. -/
@[simp] theorem feedM_nil {σ α : Type} (step : σ → UInt8 → σ ⊕ α) (x : σ ⊕ α) :
    feedM step x [] = x := by cases x <;> rfl

/-- A machine that has returned stays returned. -/
theorem feedM_inr {σ α : Type} (step : σ → UInt8 → σ ⊕ α) (a : α) (l : List UInt8) :
    feedM step (.inr a) l = .inr a := by cases l <;> rfl

/-- The model's `consume` is the value `feedM` returns, if any. -/
theorem consume_eq_feedM {σ α : Type} (step : σ → UInt8 → σ ⊕ α) (s : σ) (l : List UInt8) :
    consume step s l = (feedM step (.inl s) l).getRight? := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    simp only [consume, feedM]
    cases h : step s b with
    | inl s' => exact ih s'
    | inr a => simp [feedM_inr]

/-- SHAKE128's first `n` bytes are those of the unbounded output. -/
theorem shake128_toList (data : List Std.U8) (n : ℕ) :
    (Keccak.shake128 (toByteArray data) n).data.toList =
      (List.range n).map (fun k => toUInt8 (xofOut (shake128State data) 168 k)) := by
  have hlen : (Keccak.shake128 (toByteArray data) n).data.toList.length = n := by
    simp only [Keccak.shake128]
    rw [toList_squeezeXof _ _ _ (by decide)]; simp
  apply List.ext_getElem (by rw [hlen]; simp)
  intro k h1 h2
  rw [hlen] at h1
  rw [List.getElem_map, List.getElem_range, xofOut_shake128 data n k h1]
  simp [Array.getD_eq_getD_getElem?, h1, Array.getElem_toList]

/-- `polyOf` reads only the first 256 entries. -/
theorem polyOf_congr {a b : Array Coeff} (h : ∀ i < 256, a.getD i 0 = b.getD i 0) :
    polyOf a = polyOf b := by
  unfold polyOf
  congr 1
  funext i
  exact h i.val i.isLt

/-- The numbers of `accD` as coefficients. -/
def nttCoeffs (str : List Std.U8) (t : ℕ) : Array Coeff :=
  ((accD str t).map (Nat.cast : ℕ → Coeff)).toArray

/-- Entries of `nttCoeffs` do not change as more groups are read. -/
theorem nttCoeffs_getD (str : List Std.U8) {t t' : ℕ} (h : t ≤ t') (i : ℕ)
    (hi : i < (accD str t).length) : (nttCoeffs str t').getD i 0 = (nttCoeffs str t).getD i 0 := by
  have hi' : i < (accD str t').length := lt_of_lt_of_le hi (length_accD_mono str h)
  have := accD_prefix str h i hi
  rw [getElem!_pos (accD str t') i hi', getElem!_pos (accD str t) i hi] at this
  unfold nttCoeffs
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_toArray, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', this]

/-- **`RejNTTPoly` group by group**: after `t` groups of three bytes the machine holds the numbers
of `accD`, or has returned them once there are 256. -/
theorem feedM_rejNTT (str : List Std.U8) (bs : List UInt8)
    (hbs : ∀ i < bs.length, bs[i]! = toUInt8 str[i]!) (t : ℕ) (ht : 3 * t ≤ bs.length) :
    feedM rejNTTStep (.inl (#[], [])) (bs.take (3 * t)) =
      if (accD str t).length < 256 then .inl (nttCoeffs str t, [])
      else .inr ⟨polyOf (nttCoeffs str t)⟩ := by
  induction t with
  | zero => simp [accD, nttCoeffs]
  | succ t ih =>
    have e : bs.take (3 * (t + 1)) = bs.take (3 * t) ++ [bs[3 * t]!, bs[3 * t + 1]!, bs[3 * t + 2]!] := by
      rw [show 3 * (t + 1) = 3 * t + 1 + 1 + 1 by ring,
        List.take_succ_eq_append_getElem (show 3 * t + 1 + 1 < bs.length by omega),
        List.take_succ_eq_append_getElem (show 3 * t + 1 < bs.length by omega),
        List.take_succ_eq_append_getElem (show 3 * t < bs.length by omega),
        getElem!_pos bs (3 * t) (by omega), getElem!_pos bs (3 * t + 1) (by omega),
        getElem!_pos bs (3 * t + 2) (by omega)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [e, feedM_append, ih (by omega)]
    have hsucc := accD_succ str t
    have hcl : (candD str t).length ≤ 1 := by unfold candD; split <;> simp
    by_cases hlt : (accD str t).length < 256
    · rw [ite_eq_left hlt]
      have hz : (bs[3 * t]!).toNat + 256 * (bs[3 * t + 1]!).toNat +
          65536 * ((bs[3 * t + 2]!).toNat % 128) = coeff3 str t := by
        rw [hbs _ (by omega), hbs _ (by omega), hbs _ (by omega)]; rfl
      simp only [feedM, rejNTTStep, List.nil_append, List.cons_append, hz]
      have hnc : nttCoeffs str (t + 1) = if coeff3 str t < modulus then
          (nttCoeffs str t).push (coeff3 str t : Coeff) else nttCoeffs str t := by
        simp only [nttCoeffs, hsucc, candD, modulus]
        split <;> simp [*]
      rw [← hnc]
      have hsz : (nttCoeffs str (t + 1)).size = (accD str (t + 1)).length := by simp [nttCoeffs]
      by_cases h256 : (accD str (t + 1)).length = 256
      · rw [ite_eq_left (by rw [hsz, h256]; rfl), ite_eq_right (by omega)]
        rfl
      · rw [ite_eq_right (by rw [hsz]; exact h256), ite_eq_left (by rw [hsucc, List.length_append] at h256 ⊢; omega)]
        rfl
    · rw [ite_eq_right hlt]
      rw [ite_eq_right (by rw [hsucc, List.length_append]; omega), feedM_inr]
      have hp : polyOf (nttCoeffs str t) = polyOf (nttCoeffs str (t + 1)) :=
        polyOf_congr fun i hi => (nttCoeffs_getD str (by omega) i (by omega)).symm
      rw [hp]

/-- **`RejNTTPoly` on `n` bytes** returns the first 256 numbers of `accD` on the stream, if the
`n / 3` whole groups give 256. -/
theorem rejNTTPolyWithin_eq (data str : List Std.U8) (n : ℕ)
    (hstr : ∀ i < n, str[i]! = xofOut (shake128State data) 168 i) :
    rejNTTPolyWithin n (toByteArray data) =
      if 256 ≤ (accD str (n / 3)).length then some ⟨polyOf (nttCoeffs str (n / 3))⟩ else none := by
  unfold rejNTTPolyWithin runWithin
  rw [consume_eq_feedM, shake128_toList]
  set bs := (List.range n).map (fun k => toUInt8 (xofOut (shake128State data) 168 k)) with hbs_def
  have hbl : bs.length = n := by simp [bs]
  have hbs : ∀ i < bs.length, bs[i]! = toUInt8 str[i]! := by
    intro i hi
    rw [hbl] at hi
    rw [hstr i hi, getElem!_pos bs i (by omega)]; simp [bs]
  rw [← List.take_append_drop (3 * (n / 3)) bs, feedM_append,
    feedM_rejNTT str bs hbs (n / 3) (by omega)]
  have hdl : (bs.drop (3 * (n / 3))).length < 3 := by simp; omega
  split
  · rename_i h
    rw [ite_eq_right (by omega)]
    generalize bs.drop (3 * (n / 3)) = r at hdl
    match r, hdl with
    | [], _ => rfl
    | [b0], _ => rfl
    | [b0, b1], _ => rfl
  · rename_i h
    rw [ite_eq_left (by omega), feedM_inr]
    rfl

/-- SHAKE256's first `n` bytes are those of the unbounded output. -/
theorem shake256_toList (data : List Std.U8) (n : ℕ) :
    (Keccak.shake256 (toByteArray data) n).data.toList =
      (List.range n).map (fun k => toUInt8 (xofOut (shake256State data) 136 k)) := by
  have hlen : (Keccak.shake256 (toByteArray data) n).data.toList.length = n := by
    simp only [Keccak.shake256]
    rw [toList_squeezeXof _ _ _ (by decide)]; simp
  apply List.ext_getElem (by rw [hlen]; simp)
  intro k h1 h2
  rw [hlen] at h1
  rw [List.getElem_map, List.getElem_range, xofOut_shake256 data n k h1]
  simp [Array.getD_eq_getD_getElem?, h1, Array.getElem_toList]

/-- The coefficients of `etaAcc` in `Z_q`. -/
def etaCoeffs (eta : ℕ) (str : List Std.U8) (t : ℕ) : Array Coeff :=
  ((etaAcc eta str t).map (Int.cast : ℤ → Coeff)).toArray

/-- The model's half-byte step appends `etaCand` (in `Z_q`). -/
theorem pushHalfByte_eq (eta : ℕ) (heta : eta = 2 ∨ eta = 4) (c : Array Coeff) (z : ℕ) :
    pushHalfByte eta c z = c ++ ((etaCand eta z).map (Int.cast : ℤ → Coeff)).toArray := by
  unfold pushHalfByte coeffFromHalfByte etaCand
  rcases heta with rfl | rfl <;> split_ifs <;> simp_all

/-- `getD` inside the left part of an append. -/
theorem getD_append_left (a b : Array Coeff) (i : ℕ) (hi : i < a.size) :
    (a ++ b).getD i 0 = a.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left hi]

/-- **`RejBoundedPoly` byte by byte**: after `t` bytes the machine holds the coefficients of
`etaAcc`, or has returned them once there are 256. -/
theorem feedM_rejBounded (eta : ℕ) (heta : eta = 2 ∨ eta = 4) (str : List Std.U8) (bs : List UInt8)
    (hbs : ∀ i < bs.length, bs[i]! = toUInt8 str[i]!) (t : ℕ) (ht : t ≤ bs.length) :
    feedM (rejBoundedStep eta) (.inl #[]) (bs.take t) =
      if (etaAcc eta str t).length < 256 then .inl (etaCoeffs eta str t)
      else .inr (polyOf (etaCoeffs eta str t)) := by
  induction t with
  | zero => simp [etaAcc, etaCoeffs]
  | succ t ih =>
    rw [List.take_succ_eq_append_getElem (by omega), feedM_append, ih (by omega),
      ← getElem!_pos bs t (by omega), hbs t (by omega)]
    have hsucc := etaAcc_succ eta str t
    have hl1 := length_etaCand_le eta (str[t]!.val % 16)
    have hl2 := length_etaCand_le eta (str[t]!.val / 16)
    have he : etaCoeffs eta str (t + 1) = etaCoeffs eta str t ++
        ((etaCand eta (str[t]!.val % 16)).map (Int.cast : ℤ → Coeff)).toArray ++
        ((etaCand eta (str[t]!.val / 16)).map (Int.cast : ℤ → Coeff)).toArray := by
      simp [etaCoeffs, hsucc]
    by_cases hlt : (etaAcc eta str t).length < 256
    · rw [ite_eq_left hlt]
      have htn : (toUInt8 str[t]!).toNat = str[t]!.val := rfl
      simp only [feedM, feedM_nil, rejBoundedStep, htn, pushHalfByte_eq eta heta]
      set c1 := etaCoeffs eta str t ++
        ((etaCand eta (str[t]!.val % 16)).map (Int.cast : ℤ → Coeff)).toArray with hc1
      have hc1s : c1.size = (etaAcc eta str t).length + (etaCand eta (str[t]!.val % 16)).length := by
        simp [c1, etaCoeffs]
      have hsz : (etaCoeffs eta str (t + 1)).size = (etaAcc eta str (t + 1)).length := by
        simp [etaCoeffs]
      by_cases h1 : c1.size = ringDegree
      · rw [ite_eq_left h1]
        have hge : ¬ (etaAcc eta str (t + 1)).length < 256 := by
          rw [hsucc]; simp only [List.length_append]; simp only [ringDegree] at h1; omega
        rw [ite_eq_right hge]
        have hp : polyOf c1 = polyOf (etaCoeffs eta str (t + 1)) := polyOf_congr fun i hi => by
          rw [he, getD_append_left c1 _ i (by rw [h1]; exact hi)]
        rw [hp]
      · rw [ite_eq_right h1, ← he]
        by_cases h2 : (etaCoeffs eta str (t + 1)).size = ringDegree
        · rw [ite_eq_left h2, ite_eq_right (by rw [← hsz, h2]; simp [ringDegree])]
        · rw [ite_eq_right h2, ite_eq_left (by
            rw [← hsz]; rw [hsz, hsucc] at h2 ⊢; simp only [List.length_append, ringDegree] at h2 hc1s h1 ⊢
            omega)]
    · rw [ite_eq_right hlt, ite_eq_right (by rw [hsucc]; simp only [List.length_append]; omega),
        feedM_inr]
      have hp : polyOf (etaCoeffs eta str t) = polyOf (etaCoeffs eta str (t + 1)) :=
        polyOf_congr fun i hi => by
          rw [he, Array.append_assoc, getD_append_left _ _ _ (by simp [etaCoeffs]; omega)]
      rw [hp]

/-- **`RejBoundedPoly` on `n` bytes** returns the first 256 values of `etaAcc` on the stream, if
`n` bytes give 256. -/
theorem rejBoundedPolyWithin_eq (eta : ℕ) (heta : eta = 2 ∨ eta = 4) (data str : List Std.U8)
    (n : ℕ) (hstr : ∀ i < n, str[i]! = xofOut (shake256State data) 136 i) :
    rejBoundedPolyWithin eta n (toByteArray data) =
      if 256 ≤ (etaAcc eta str n).length then some (polyOf (etaCoeffs eta str n)) else none := by
  unfold rejBoundedPolyWithin runWithin
  rw [consume_eq_feedM, shake256_toList]
  set bs := (List.range n).map (fun k => toUInt8 (xofOut (shake256State data) 136 k)) with hbs_def
  have hbl : bs.length = n := by simp [bs]
  have hbs : ∀ i < bs.length, bs[i]! = toUInt8 str[i]! := by
    intro i hi
    rw [hbl] at hi
    rw [hstr i hi, getElem!_pos bs i (by omega)]; simp [bs]
  have := feedM_rejBounded eta heta str bs hbs n (by omega)
  rw [List.take_of_length_le (by omega)] at this
  rw [this]
  split
  · rename_i h; rw [ite_eq_right (by omega)]; rfl
  · rename_i h; rw [ite_eq_left (by omega)]; rfl

/-! ## `SampleInBall` -/

/-- The crate's coefficients as an array of `Z_q`. -/
def ballArr (cs : List ℤ) : Array Coeff := (cs.map (Int.cast : ℤ → Coeff)).toArray

/-- `set!` on `ballArr` is `List.set` on the crate's coefficients. -/
theorem ballArr_set (cs : List ℤ) (i : ℕ) (x : ℤ) :
    (ballArr cs).set! i (x : Coeff) = ballArr (cs.set i x) := by
  simp [ballArr, Array.set!, List.map_set]

/-- Entries of `ballArr` are the crate's coefficients in `Z_q`. -/
theorem ballArr_getD (cs : List ℤ) (j : ℕ) (hj : j < cs.length) :
    (ballArr cs).getD j 0 = ((cs[j]! : ℤ) : Coeff) := by
  simp [ballArr, Array.getD_eq_getD_getElem?, hj]

/-- **Placing coefficients**: from position `i < 256` with the crate's signs `s`, the model's
machine follows the crate's shuffle. -/
theorem feedM_ball_place (tau sg : ℕ) (l : List Std.U8) (i s : ℕ) (cs : List ℤ)
    (hi : i < 256) (hti : 256 ≤ i + tau) (hs : s = sg / 2 ^ (i + tau - 256)) (hcs : cs.length = 256) :
    feedM (ballStep tau) (.inl (.place sg i (ballArr cs))) (l.map toUInt8) =
      if (ballFeed (i, s, cs) l).1 < 256 then
        .inl (.place sg (ballFeed (i, s, cs) l).1 (ballArr (ballFeed (i, s, cs) l).2.2))
      else .inr (polyOf (ballArr (ballFeed (i, s, cs) l).2.2)) := by
  induction l generalizing i s cs with
  | nil => simp [ballFeed, hi]
  | cons b l ih =>
    have hb : b.val < 256 := b.hBounds
    have htn : (toUInt8 b).toNat = b.val := rfl
    simp only [List.map_cons, feedM, ballStep, htn]
    have hfeed : ballFeed (i, s, cs) (b :: l) = ballFeed (ballByte (i, s, cs) b.val) l := rfl
    rw [hfeed]
    by_cases hj : b.val ≤ i
    · rw [ite_eq_left hj]
      have hbb : ballByte (i, s, cs) b.val =
          (i + 1, s / 2, (cs.set i cs[b.val]!).set b.val (1 - 2 * ((s % 2 : ℕ) : ℤ))) := by
        simp [ballByte, show i ≠ 256 by omega, hj]
      have hsign : ((if sg / 2 ^ (i + tau - ringDegree) % 2 = 0 then 1 else -1 : Coeff)) =
          (((1 - 2 * ((s % 2 : ℕ) : ℤ)) : ℤ) : Coeff) := by
        simp only [ringDegree, ← hs]
        rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
      rw [hbb, ballArr_getD cs _ (by omega), ballArr_set, hsign, ballArr_set]
      have hlen : ((cs.set i cs[b.val]!).set b.val (1 - 2 * ((s % 2 : ℕ) : ℤ))).length = 256 := by
        simp [hcs]
      by_cases h1 : i + 1 < ringDegree
      · rw [ite_eq_left h1]
        exact ih (i + 1) (s / 2) _ (by simp only [ringDegree] at h1; omega) (by omega)
          (by rw [hs, Nat.div_div_eq_div_mul, ← pow_succ, show i + 1 + tau - 256 = i + tau - 256 + 1 by omega]) hlen
      · rw [ite_eq_right h1, feedM_inr, ballFeed_done _ (by simp only [ringDegree] at h1; simp; omega)]
        rw [ite_eq_right (by simp only [ringDegree] at h1; simp; omega)]
    · rw [ite_eq_right hj]
      have hbb : ballByte (i, s, cs) b.val = (i, s, cs) := by
        simp [ballByte, show i ≠ 256 by omega, hj]
      rw [hbb]
      exact ih i s cs hi hti hs hcs

/-- The model's starting coefficients are the crate's zeros. -/
theorem ballArr_zero : ballArr (List.replicate 256 0) = Array.replicate ringDegree 0 := by
  rw [ballArr, List.map_replicate, Int.cast_zero]; rfl

/-- **The eight bytes of signs** are read as the little-endian number `leVal`. -/
theorem feedM_ball_signs (tau : ℕ) (htau : 0 < tau ∧ tau ≤ 256) (r : List Std.U8) :
    ∀ (l : List Std.U8) (c s : ℕ), c < 8 → l.length = 8 - c →
    feedM (ballStep tau) (.inl (.signs c s)) ((l ++ r).map toUInt8) =
      feedM (ballStep tau) (.inl (.place (s + 256 ^ c * leVal l) (256 - tau)
        (ballArr (List.replicate 256 0)))) (r.map toUInt8)
  | [], c, s, hc, hl => by simp at hl; omega
  | b :: l, c, s, hc, hl => by
    have htn : (toUInt8 b).toNat = b.val := rfl
    simp only [List.cons_append, List.map_cons, feedM, ballStep, htn]
    by_cases h8 : c + 1 < 8
    · rw [ite_eq_left h8, feedM_ball_signs tau htau r l (c + 1) _ h8 (by simp at hl; omega)]
      have : s + b.val * 256 ^ c + 256 ^ (c + 1) * leVal l = s + 256 ^ c * leVal (b :: l) := by
        simp only [leVal, pow_succ]; ring
      rw [this]
    · rw [ite_eq_right h8, ite_eq_left (by simp only [ringDegree]; omega), ballArr_zero]
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
      subst hl0
      have hc7 : c = 7 := by omega
      subst hc7
      simp [leVal, mul_comm]
      rfl

/-- The shuffle's position never passes 256. -/
theorem ballFeed_le (st : BallC) (l : List Std.U8) (h : st.1 ≤ 256) : (ballFeed st l).1 ≤ 256 := by
  induction l generalizing st with
  | nil => exact h
  | cons b l ih =>
    refine ih _ ?_
    show (ballByte st b.val).1 ≤ 256
    unfold ballByte; split_ifs <;> omega

/-- **`SampleInBall` on `n ≥ 8` bytes** returns the crate's shuffle on the bytes after the
signs, if it fills position 255 within them. -/
theorem sampleInBallWithin_eq (tau : ℕ) (htau : 0 < tau ∧ tau ≤ 256) (seed : List Std.U8) (n : ℕ)
    (hn : 8 ≤ n) :
    sampleInBallWithin tau n (toByteArray seed) =
      if (ballFeed (ballInit tau (leVal (ballStr seed 8))) ((ballStr seed n).drop 8)).1 = 256 then
        some (polyOf (ballArr
          (ballFeed (ballInit tau (leVal (ballStr seed 8))) ((ballStr seed n).drop 8)).2.2))
      else none := by
  unfold sampleInBallWithin runWithin
  rw [consume_eq_feedM, shake256_toList]
  have hl : (List.range n).map (fun k => toUInt8 (xofOut (shake256State seed) 136 k)) =
      ((ballStr seed n).take 8 ++ (ballStr seed n).drop 8).map toUInt8 := by
    rw [List.take_append_drop]; simp [ballStr]
  have h8 : (ballStr seed n).take 8 = ballStr seed 8 := by
    simp only [ballStr, ← List.map_take, List.take_range, Nat.min_eq_left hn]
  rw [hl, h8, feedM_ball_signs tau htau _ _ 0 0 (by omega) (by simp [length_ballStr]),
    pow_zero, one_mul, zero_add]
  rw [feedM_ball_place tau _ _ (256 - tau) (leVal (ballStr seed 8)) _ (by omega) (by omega)
    (by simp [show 256 - tau + tau - 256 = 0 by omega]) (List.length_replicate ..)]
  rw [show ((256 - tau, leVal (ballStr seed 8), List.replicate 256 0) : BallC) =
    ballInit tau (leVal (ballStr seed 8)) from rfl]
  split
  · rename_i h; rw [ite_eq_right (Nat.ne_of_lt h)]; rfl
  · rename_i h
    have h256 := ballFeed_le (ballInit tau (leVal (ballStr seed 8)))
      ((ballStr seed n).drop 8) (by simp only [ballInit]; omega)
    rw [ite_eq_left (by omega)]; rfl

/-! ## The mask -/

theorem byteBit_bytesU8 (B : ByteArray) (k : ℕ) :
    byteBit (bytesU8 B) k = (getByteD B (k / 8)).toNat.testBit (k % 8) := by
  unfold byteBit getByteD
  by_cases h : k / 8 < B.size
  · have hl : k / 8 < (bytesU8 B).length := by simp [bytesU8, h]
    rw [getElem!_pos (bytesU8 B) (k / 8) hl, getElem?_pos B (k / 8) h, Option.getD_some,
      ← toUInt8_ofUInt8 B[k / 8], u8_testBit]
    simp [bytesU8]; rfl
  · have hl : ¬ k / 8 < (bytesU8 B).length := by simp [bytesU8]; omega
    rw [getElem!_neg (bytesU8 B) (k / 8) hl, getElem?_neg B (k / 8) h]
    simp

/-- `z` is packed with `ge + 1` bits per coefficient when `γ₁ = 2^ge`. -/
theorem rangeWidth_gamma1 (ge : ℕ) (hge : ge = 17 ∨ ge = 19) :
    rangeWidth (-(2 ^ ge : ℤ) + 1) (2 ^ ge) = ge + 1 := by
  rcases hge with rfl | rfl <;> decide

/-- **Coefficient `n` of `z` unpacked** with `γ₁ = 2^ge`: `2^ge` minus the `ge + 1` bits at
`(ge + 1) n`, as the crate's unpacker computes it. -/
theorem polyZUnpack_get (p : Params) (ge : ℕ) (hge : ge = 17 ∨ ge = 19) (hg : p.gamma1 = 2 ^ ge)
    (B : ByteArray) (n : ℕ) (hn : n < 256) :
    (polyZUnpack p B).get ⟨n, hn⟩ = (((2 ^ ge : ℤ) - (bitsNat (ge + 1) fun t =>
      byteBit (bytesU8 B) ((ge + 1) * n + t) : ℕ) : ℤ) : Coeff) := by
  have hw := rangeWidth_gamma1 ge hge
  unfold polyZUnpack
  rw [hg, Nat.cast_pow, Nat.cast_ofNat]
  refine bitUnpackPoly_get_eq B _ _ n hn _ (by rw [hw]; exact bitsNat_lt _ _) fun t ht => ?_
  rw [hw] at ht ⊢
  rw [bitsNat_testBit, decide_eq_true ht, Bool.true_and, byteBit_bytesU8]

end Bridge.MlDsa
