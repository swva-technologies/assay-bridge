module

public import Bridge.MlDsa.Vector
public import Bridge.MlDsa.NttModel
import Mathlib.Tactic.IntervalCases
import all LatticeCrypto.MLDSA.Concrete.NTT

/-!
# The forward NTT of `libcrux-ml-dsa`

A polynomial of the portable code holds 256 coefficients in 32 units of eight `i32` lanes:
coefficient `n` is lane `n % 8` of unit `n / 8` (`coeffZ`). The NTT runs FIPS 204's eight layers
(the model's `fwdLayer 0` to `fwdLayer 7`), the first five across units (`outer_3_plus`, one
group of butterflies at a time) and the last three inside units, with every twiddle an inline
literal: `ζ^brv(k) · 2^32` modulo `q` (`zetaList`, checked by the kernel). A Montgomery product
with such a twiddle is the product with `ζ^brv(k)` modulo `q`, and adds at most `6285312` to the
bound, so eight layers keep inputs in `[-B, B]` with `B + 8 · 6285312 < 2^31` from overflowing.

`Part s P J B re0 re` says how far layer `s` has got: the coefficients `Done s P J` are the
layer's output, and the others still hold their input. Each round moves it on, and `ntt_spec`
composes the layers into the model's `nttZ`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLDSA MLDSA.Concrete

namespace Bridge.MlDsa
open libcrux_ml_dsa

/-- The twiddles in Montgomery form: entry `k` is `ζ^brv(k) · 2^32` modulo `q`, centred. -/
def zetaList : List ℤ := [
  -4186625, 25847, -2608894, -518909, 237124, -777960, -876248, 466468, 1826347, 2353451, 
  -359251, -2091905, 3119733, -2884855, 3111497, 2680103, 2725464, 1024112, -1079900, 3585928, 
  -549488, -1119584, 2619752, -2108549, -2118186, -3859737, -1399561, -3277672, 1757237, -19422, 
  4010497, 280005, 2706023, 95776, 3077325, 3530437, -1661693, -3592148, -2537516, 3915439, 
  -3861115, -3043716, 3574422, -2867647, 3539968, -300467, 2348700, -539299, -1699267, -1643818, 
  3505694, -3821735, 3507263, -2140649, -1600420, 3699596, 811944, 531354, 954230, 3881043, 
  3900724, -2556880, 2071892, -2797779, -3930395, -1528703, -3677745, -3041255, -1452451, 
  3475950, 2176455, -1585221, -1257611, 1939314, -4083598, -1000202, -3190144, -3157330, 
  -3632928, 126922, 3412210, -983419, 2147896, 2715295, -2967645, -3693493, -411027, -2477047, 
  -671102, -1228525, -22981, -1308169, -381987, 1349076, 1852771, -1430430, -3343383, 264944, 
  508951, 3097992, 44288, -1100098, 904516, 3958618, -3724342, -8578, 1653064, -3249728, 2389356, 
  -210977, 759969, -1316856, 189548, -3553272, 3159746, -1851402, -2409325, -177440, 1315589, 
  1341330, 1285669, -1584928, -812732, -1439742, -3019102, -3881060, -3628969, 3839961, 2091667, 
  3407706, 2316500, 3817976, -3342478, 2244091, -2446433, -3562462, 266997, 2434439, -1235728, 
  3513181, -3520352, -3759364, -1197226, -3193378, 900702, 1859098, 909542, 819034, 495491, 
  -1613174, -43260, -522500, -655327, -3122442, 2031748, 3207046, -3556995, -525098, -768622, 
  -3595838, 342297, 286988, -2437823, 4108315, 3437287, -3342277, 1735879, 203044, 2842341, 
  2691481, -2590150, 1265009, 4055324, 1247620, 2486353, 1595974, -3767016, 1250494, 2635921, 
  -3548272, -2994039, 1869119, 1903435, -1050970, -1333058, 1237275, -3318210, -1430225, -451100, 
  1312455, 3306115, -1962642, -1279661, 1917081, -2546312, -1374803, 1500165, 777191, 2235880, 
  3406031, -542412, -2831860, -1671176, -1846953, -2584293, -3724270, 594136, -3776993, -2013608, 
  2432395, 2454455, -164721, 1957272, 3369112, 185531, -1207385, -3183426, 162844, 1616392, 
  3014001, 810149, 1652634, -3694233, -1799107, -3038916, 3523897, 3866901, 269760, 2213111, 
  -975884, 1717735, 472078, -426683, 1723600, -1803090, 1910376, -1667432, -1104333, -260646, 
  -3833893, -2939036, -2235985, -420899, -2286327, 183443, -976891, 1612842, -3545687, -554416, 
  3919660, -48306, -1362209, 3937738, 1400424, -846154, 1976782]

/-- `zetaList` has an entry for every twiddle index. -/
theorem zetaList_length : zetaList.length = 256 := by decide +kernel

/-- Each entry of `zetaList` is `ζ^brv(k) · 2^32` modulo `q`, in `[-(q-1)/2, (q-1)/2]`. -/
theorem zetaList_facts : ∀ k < 256,
    ((zetaList.getD k 0 : ℤ) * 8265825 - (1753 ^ bitRev8 k : ℕ)) % 8380417 = 0 ∧
      -4190208 ≤ zetaList.getD k 0 ∧ zetaList.getD k 0 ≤ 4190208 := by decide +kernel

/-- Twiddle `k` in Montgomery form, as an integer. -/
def zetaZ (k : ℕ) : ℤ := zetaList.getD k 0

/-- Every twiddle lies in `[-(q-1)/2, (q-1)/2]`. -/
theorem zetaZ_bound {k : ℕ} (hk : k < 256) : -4190208 ≤ zetaZ k ∧ zetaZ k ≤ 4190208 :=
  (zetaList_facts k hk).2

/-- Twiddle `k` times `2^-32` is `ζ^brv(k)` modulo `q`. -/
theorem zetaZ_zmod {k : ℕ} (hk : k < 256) :
    (zetaZ k : Coeff) * 8265825 = zeta ^ bitRev8 k := by
  have h := (zetaList_facts k hk).1
  have : ((zetaZ k * 8265825 - (1753 ^ bitRev8 k : ℕ) : ℤ) : Coeff) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero h
  push_cast at this
  rw [sub_eq_zero] at this
  rw [this]; rfl

/-- A Montgomery product with twiddle `k` is the product with `ζ^brv(k)` modulo `q`. -/
theorem MontOf.twiddle {t x : ℤ} {k : ℕ} (hk : k < 256) (h : MontOf t (x * zetaZ k)) :
    (t : Coeff) = zeta ^ bitRev8 k * x := by
  have h1 : ((t : ℤ) : Coeff) = ((x * zetaZ k : ℤ) : Coeff) * 8265825 := h.zmod
  push_cast at h1
  rw [h1, ← zetaZ_zmod hk]; ring

instance : Inhabited SU := ⟨⟨Std.Array.repeat 8#usize 0#i32⟩⟩

/-- A polynomial of the portable code: 32 units of eight coefficients. -/
abbrev Units := Std.Array SU 32#usize

/-- Lane `l` of unit `u`, as an integer. -/
def lane (re : Units) (u l : ℕ) : ℤ := ((re[u]!).values[l]!).val

/-- Coefficient `n` of a polynomial, as an integer: lane `n % 8` of unit `n / 8`. -/
def coeffZ (re : Units) (n : ℕ) : ℤ := lane re (n / 8) (n % 8)

/-- Coefficient `n` of a polynomial, modulo `q`. -/
def coeffQ (re : Units) (n : ℕ) : Coeff := (coeffZ re n : Coeff)

/-- Every coefficient lies in `[-B, B]`. -/
def Bounded (re : Units) (B : ℤ) : Prop := ∀ n < 256, -B ≤ coeffZ re n ∧ coeffZ re n ≤ B

/-- Reading back the unit just written. -/
theorem units_set_self (a : Units) (i : Std.Usize) (x : SU) (h : i.val < 32) :
    (a.set i x)[i.val]! = x := by simp [h]

/-- Writing one unit leaves the others. -/
theorem units_set_ne (a : Units) (i : Std.Usize) (x : SU) (u : ℕ) (h : i.val ≠ u) :
    (a.set i x)[u]! = a[u]! := by simp [h]

/-- The value of an `i32`. -/
theorem i32_bounds (x : Std.I32) : -2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31 := by
  have := x.hBounds; simp only [IScalarTy.numBits] at this; norm_num at this; exact this

/-- **One round of a layer across units** (`outer_3_plus::round`): unit `j + step` becomes unit
`j` minus the Montgomery product of unit `j + step` with the twiddle, unit `j` the sum. -/
theorem outer_round_spec (re : Units) (j step : Std.Usize) (zeta : Std.I32)
    (hj : j.val + step.val < 32) (hs : 0 < step.val)
    (hz1 : -4190208 ≤ zeta.val) (hz2 : zeta.val ≤ 4190208)
    (ha : ∀ l < 8, -2 ^ 31 + 6285312 ≤ lane re j.val l ∧ lane re j.val l < 2 ^ 31 - 6285312) :
    simd.portable.ntt.outer_3_plus.round re j step zeta ⦃ r =>
      (∀ l < 8, ∃ t, MontOf t (lane re (j.val + step.val) l * zeta.val) ∧
        lane r j.val l = lane re j.val l + t ∧ lane r (j.val + step.val) l = lane re j.val l - t) ∧
      ∀ u, u ≠ j.val → u ≠ j.val + step.val → r[u]! = re[u]! ⦄ := by
  unfold simd.portable.ntt.outer_3_plus.round
  step as ⟨i, hi⟩
  step as ⟨tmp, htmp⟩
  step with montgomery_multiply_by_constant_spec as ⟨tmp1, htmp1⟩
  step as ⟨c, hc⟩
  step as ⟨re1, hre1⟩
  step as ⟨c1, back, hc1, hback⟩
  have hl : (↑re : List SU).length = 32 := re.property
  have hne : j.val ≠ i.val := by omega
  have ec1 : c1 = re[j.val]! := by
    rw [hc1, hre1, hc]; simp [hi, show j.val < 32 by omega]
  have etmp : tmp = re[j.val + step.val]! := by
    rw [htmp, ← hi]; simp [show i.val < 32 by omega]
  have tb : ∀ l < 8, -6285312 ≤ (tmp1.values[l]!).val ∧ (tmp1.values[l]!).val ≤ 6285312 := by
    intro l hl8
    have := i32_bounds (tmp.values[l]!)
    exact (htmp1 l hl8).bound this.1 this.2 hz1 hz2
  step with subtract_spec as ⟨c2, hc2⟩
  · intro l hl8
    have h1 := ha l hl8; have h2 := tb l hl8
    simp only [lane] at h1
    rw [ec1, i32_min, i32_max]; omega
  step as ⟨c3, back1, hc3, hback1⟩
  have ec3 : c3 = re[j.val]! := by
    rw [hc3, hback, hre1]; simp [Ne.symm hne, show j.val < 32 by omega]
  step with add_spec as ⟨c4, hc4⟩
  · intro l hl8
    have h1 := ha l hl8; have h2 := tb l hl8
    simp only [lane] at h1
    rw [ec3, i32_min, i32_max]; omega
  refine ⟨fun l hl8 => ⟨(tmp1.values[l]!).val, by rw [lane, ← etmp]; exact htmp1 l hl8, ?_, ?_⟩, ?_⟩
  · rw [lane, hback1, units_set_self _ _ _ (by omega), hc4 l hl8, ec3, lane]
  · rw [lane, hback1, ← hi, units_set_ne _ _ _ _ hne, hback, units_set_self _ _ _ (by omega),
      hc2 l hl8, ec1, lane]
  · intro u h1 h2
    rw [hback1, units_set_ne _ _ _ _ (Ne.symm h1), hback, units_set_ne _ _ _ _ (by omega), hre1,
      units_set_ne _ _ _ _ (by omega)]

/-! ## Layers across units -/

/-- Coefficient `n` lies in a part of layer `s` that is done: below `P`, or in `[P, J)`, or in
`[P + len, J + len)`, with `len = 2^(7-s)`. -/
def Done (s P J n : ℕ) : Prop := n < P ∨ (P ≤ n ∧ n < J) ∨ (P + 2 ^ (7 - s) ≤ n ∧ n < J + 2 ^ (7 - s))

/-- Layer `s` of the NTT is done on the coefficients `Done s P J`, which grew by at most
`6285312`, and the others are as in `re0`. -/
def Part (s P J : ℕ) (B : ℤ) (re0 re : Units) : Prop := ∀ n < 256,
  (Done s P J n → coeffQ re n = fwdLayer s (coeffQ re0) n ∧
    -(B + 6285312) ≤ coeffZ re n ∧ coeffZ re n ≤ B + 6285312) ∧
  (¬ Done s P J n → coeffZ re n = coeffZ re0 n)

/-- Group and position of a coefficient in a group of `2L` coefficients starting at `P`. -/
theorem div_mod_of_group {n P L g : ℕ} (hP : P = g * (2 * L)) (h1 : P ≤ n)
    (h2 : n < P + 2 * L) : n / (2 * L) = g ∧ n % (2 * L) = n - P := by
  have hd : n / (2 * L) = g := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, one_mul]; omega
  refine ⟨hd, ?_⟩
  have := Nat.div_add_mod n (2 * L)
  rw [hd, mul_comm, ← hP] at this
  omega

/-- Lane `n % 8` of unit `n / 8` is coefficient `n`. -/
theorem lane_eq_coeffZ (re : Units) (n : ℕ) : lane re (n / 8) (n % 8) = coeffZ re n := rfl

/-- **One round of a layer across units**, on coefficients. -/
theorem outer_round_part (s g P : ℕ) (B : ℤ) (re0 re : Units) (j step : Std.Usize) (zeta : Std.I32)
    (hs : s < 5) (hg : g < 2 ^ s) (hP : P = g * (2 * 2 ^ (7 - s)))
    (hstep : step.val * 8 = 2 ^ (7 - s)) (hj1 : P ≤ j.val * 8) (hj2 : j.val * 8 < P + 2 ^ (7 - s))
    (hz : zeta.val = zetaZ (2 ^ s + g)) (hB0 : Bounded re0 B) (hB : B < 2 ^ 31 - 6285312)
    (h : Part s P (j.val * 8) B re0 re) :
    simd.portable.ntt.outer_3_plus.round re j step zeta ⦃ r =>
      Part s P ((j.val + 1) * 8) B re0 r ⦄ := by
  have hL : 0 < 2 ^ (7 - s) := by positivity
  have hk : 2 ^ s + g < 256 := by
    have : 2 ^ s ≤ 16 := by interval_cases s <;> norm_num
    omega
  have hP256 : P + 2 * 2 ^ (7 - s) ≤ 256 := by
    have : (g + 1) * (2 * 2 ^ (7 - s)) ≤ 2 ^ s * (2 * 2 ^ (7 - s)) := Nat.mul_le_mul_right _ hg
    have e : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by interval_cases s <;> norm_num
    rw [Nat.add_mul, one_mul, e, ← hP] at this; exact this
  obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
  set L := 2 ^ (7 - s) with hLdef
  have hP8 : 8 ∣ P := ⟨g * 2 * step.val, by rw [hP, ← hstep]; ring⟩
  -- the coefficients of units `j` and `j + step` are not done yet
  have hfresh : ∀ l < 8, coeffZ re (j.val * 8 + l) = coeffZ re0 (j.val * 8 + l) ∧
      coeffZ re (j.val * 8 + l + L) = coeffZ re0 (j.val * 8 + l + L) := by
    intro l hl
    refine ⟨(h _ (by omega)).2 ?_, (h _ (by omega)).2 ?_⟩ <;> (unfold Done; omega)
  have hlane : ∀ l < 8, lane re j.val l = coeffZ re0 (j.val * 8 + l) ∧
      lane re (j.val + step.val) l = coeffZ re0 (j.val * 8 + l + L) := by
    intro l hl
    rw [← (hfresh l hl).1, ← (hfresh l hl).2, coeffZ, coeffZ]
    constructor <;> congr 2 <;> omega
  have ha : ∀ l < 8, -2 ^ 31 + 6285312 ≤ lane re j.val l ∧ lane re j.val l < 2 ^ 31 - 6285312 := by
    intro l hl
    rw [(hlane l hl).1]
    have := hB0 (j.val * 8 + l) (by omega)
    omega
  step with outer_round_spec re j step zeta (by omega) (by omega) (by omega) (by omega) ha
    as ⟨r, hr1, hr2⟩
  intro n hn
  have hn8 := Nat.div_add_mod n 8
  have hl8 := Nat.mod_lt n (show 8 > 0 by norm_num)
  by_cases hu1 : n / 8 = j.val
  · -- the first half of the butterfly
    obtain ⟨t, ht, ht1, -⟩ := hr1 (n % 8) hl8
    obtain ⟨e1, e2⟩ := hlane (n % 8) hl8
    have en : j.val * 8 + n % 8 = n := by omega
    rw [en] at e1 e2
    have hc : coeffZ r n = coeffZ re0 n + t := by
      rw [← lane_eq_coeffZ, hu1, ht1, e1]
    obtain ⟨hdiv, hmod⟩ := div_mod_of_group (n := n) hP (by omega) (by omega)
    rw [e2, hz] at ht
    have tb := ht.bound (by have := hB0 _ (show n + L < 256 by omega); omega)
      (by have := hB0 _ (show n + L < 256 by omega); omega) hz1 hz2
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun hnd => absurd (by unfold Done; omega) hnd⟩
    · rw [coeffQ, hc, fwdLayer, ite_eq_left (by rw [hmod]; omega), hdiv]
      push_cast
      rw [ht.twiddle hk, twiddle, coeffQ, coeffQ]
    · have := hB0 n hn; omega
    · have := hB0 n hn; omega
  by_cases hu2 : n / 8 = j.val + step.val
  · -- the second half of the butterfly
    obtain ⟨t, ht, -, ht2⟩ := hr1 (n % 8) hl8
    obtain ⟨e1, e2⟩ := hlane (n % 8) hl8
    have en : j.val * 8 + n % 8 + L = n := by omega
    have en' : j.val * 8 + n % 8 = n - L := by omega
    rw [en] at e2; rw [en'] at e1
    have hc : coeffZ r n = coeffZ re0 (n - L) - t := by
      rw [← lane_eq_coeffZ, hu2, ht2, e1]
    obtain ⟨hdiv, hmod⟩ := div_mod_of_group (n := n) hP (by omega) (by omega)
    rw [e2, hz] at ht
    have tb := ht.bound (by have := hB0 n hn; omega) (by have := hB0 n hn; omega) hz1 hz2
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun hnd => absurd (by unfold Done; omega) hnd⟩
    · rw [coeffQ, hc, fwdLayer, ite_eq_right (by rw [hmod]; omega), hdiv]
      push_cast
      rw [ht.twiddle hk, twiddle, coeffQ, coeffQ]
    · have := hB0 (n - L) (by omega); omega
    · have := hB0 (n - L) (by omega); omega
  · -- every other unit is unchanged
    have hsame : coeffZ r n = coeffZ re n := by
      rw [coeffZ, coeffZ, lane, lane, hr2 _ hu1 hu2]
    have hiff : Done s P ((j.val + 1) * 8) n ↔ Done s P (j.val * 8) n := by
      unfold Done; omega
    rw [coeffQ, hsame, hiff, ← coeffQ]
    exact h n hn

/-- `Part` depends on `P` and `J` only through the coefficients that are done. -/
theorem Part.congr {s P J P' J' : ℕ} {B : ℤ} {re0 re : Units}
    (hiff : ∀ n, Done s P J n ↔ Done s P' J' n) (h : Part s P J B re0 re) : Part s P' J' B re0 re := by
  intro n hn
  rw [← hiff n]
  exact h n hn

/-- **A group of a layer across units** (`outer_3_plus`): group `g` of layer `s`, from unit
`OFFSET` with `STEP` units in each half. -/
theorem outer_3_plus_part (s g : ℕ) (B : ℤ) (re0 re : Units) (OFFSET STEP : Std.Usize)
    (ZETA : Std.I32) (hs : s < 5) (hg : g < 2 ^ s)
    (hO : OFFSET.val * 8 = g * (2 * 2 ^ (7 - s))) (hstep : STEP.val * 8 = 2 ^ (7 - s))
    (hz : ZETA.val = zetaZ (2 ^ s + g)) (hB0 : Bounded re0 B) (hB : B < 2 ^ 31 - 6285312)
    (h : Part s (g * (2 * 2 ^ (7 - s))) (g * (2 * 2 ^ (7 - s))) B re0 re) :
    simd.portable.ntt.outer_3_plus OFFSET STEP ZETA re ⦃ r =>
      Part s ((g + 1) * (2 * 2 ^ (7 - s))) ((g + 1) * (2 * 2 ^ (7 - s))) B re0 r ⦄ := by
  unfold simd.portable.ntt.outer_3_plus simd.portable.ntt.outer_3_plus_loop
  have hP256 : (g + 1) * (2 * 2 ^ (7 - s)) ≤ 256 := by
    have : (g + 1) * (2 * 2 ^ (7 - s)) ≤ 2 ^ s * (2 * 2 ^ (7 - s)) := Nat.mul_le_mul_right _ hg
    have e : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by interval_cases s <;> norm_num
    omega
  step as ⟨e, he⟩
  apply Bridge.Refine.range_loop_spec _ e (fun i re => OFFSET.val ≤ i ∧ Part s (g * (2 * 2 ^ (7 - s))) (i * 8) B re0 re)
  · rintro i x hi ⟨hlo, hx⟩
    simp only [simd.portable.ntt.outer_3_plus_loop.body]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ _ hi
    simp only [hn]
    step with outer_round_part s g (g * (2 * 2 ^ (7 - s))) B re0 x i STEP ZETA hs hg rfl hstep
      (by omega) (by omega) hz hB0 hB hx as ⟨r, hr⟩
    exact ⟨i', r, hi', by omega, hr, rfl⟩
  · rintro i x hi ⟨-, hx⟩
    simp only [simd.portable.ntt.outer_3_plus_loop.body, Bridge.Refine.next_of_not_lt i e (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done x)) _
    rw [WP.spec_ok]
    refine ⟨x, rfl, hx.congr fun n => ?_⟩
    have e1 : (g + 1) * (2 * 2 ^ (7 - s)) = g * (2 * 2 ^ (7 - s)) + 2 * 2 ^ (7 - s) := by ring
    unfold Done; rw [he]; constructor <;> intro h <;> omega
  · omega
  · exact ⟨le_rfl, by rw [hO]; exact h⟩

/-- Before a layer starts, nothing is done. -/
theorem Part.start (s : ℕ) (B : ℤ) (re : Units) : Part s 0 0 B re re := by
  intro n _
  refine ⟨fun h => absurd h (by unfold Done; omega), fun _ => rfl⟩

/-- One group of a layer across units, in a chain of groups. -/
macro "outer_group " s:num g:num o:term:max st:term:max z:term:max : tactic => `(tactic| (
  step with outer_3_plus_part $s $g _ _ _ $o $st $z (by decide) (by decide) (by simp) (by simp)
    (by rfl) ‹_› ‹_› ‹_›))

/-- **Layer 7 of the NTT** (the model's layer 0), across units. -/
theorem ntt_at_layer_7_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB : B < 2 ^ 31 - 6285312) :
    simd.portable.ntt.ntt_at_layer_7 re ⦃ r => Part 0 256 256 B re r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_7
  have h0 := Part.start 0 B re
  outer_group 0 0 0#usize 16#usize 25847#i32
  assumption

/-- **Layer 6 of the NTT** (the model's layer 1), across units. -/
theorem ntt_at_layer_6_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB : B < 2 ^ 31 - 6285312) :
    simd.portable.ntt.ntt_at_layer_6 re ⦃ r => Part 1 256 256 B re r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_6
  have h0 := Part.start 1 B re
  outer_group 1 0 0#usize 8#usize (-2608894)#i32
  outer_group 1 1 16#usize 8#usize (-518909)#i32
  assumption

/-- **Layer 5 of the NTT** (the model's layer 2), across units. -/
theorem ntt_at_layer_5_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB : B < 2 ^ 31 - 6285312) :
    simd.portable.ntt.ntt_at_layer_5 re ⦃ r => Part 2 256 256 B re r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_5
  have h0 := Part.start 2 B re
  outer_group 2 0 0#usize 4#usize 237124#i32
  outer_group 2 1 8#usize 4#usize (-777960)#i32
  outer_group 2 2 16#usize 4#usize (-876248)#i32
  outer_group 2 3 24#usize 4#usize 466468#i32
  assumption

/-- **Layer 4 of the NTT** (the model's layer 3), across units. -/
theorem ntt_at_layer_4_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB : B < 2 ^ 31 - 6285312) :
    simd.portable.ntt.ntt_at_layer_4 re ⦃ r => Part 3 256 256 B re r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_4
  have h0 := Part.start 3 B re
  outer_group 3 0 0#usize 2#usize 1826347#i32
  outer_group 3 1 4#usize 2#usize 2353451#i32
  outer_group 3 2 8#usize 2#usize (-359251)#i32
  outer_group 3 3 12#usize 2#usize (-2091905)#i32
  outer_group 3 4 16#usize 2#usize 3119733#i32
  outer_group 3 5 20#usize 2#usize (-2884855)#i32
  outer_group 3 6 24#usize 2#usize 3111497#i32
  outer_group 3 7 28#usize 2#usize 2680103#i32
  assumption

/-- **Layer 3 of the NTT** (the model's layer 4), across units. -/
theorem ntt_at_layer_3_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB : B < 2 ^ 31 - 6285312) :
    simd.portable.ntt.ntt_at_layer_3 re ⦃ r => Part 4 256 256 B re r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_3
  have h0 := Part.start 4 B re
  outer_group 4 0 0#usize 1#usize 2725464#i32
  outer_group 4 1 2#usize 1#usize 1024112#i32
  outer_group 4 2 4#usize 1#usize (-1079900)#i32
  outer_group 4 3 6#usize 1#usize 3585928#i32
  outer_group 4 4 8#usize 1#usize (-549488)#i32
  outer_group 4 5 10#usize 1#usize (-1119584)#i32
  outer_group 4 6 12#usize 1#usize 2619752#i32
  outer_group 4 7 14#usize 1#usize (-2108549)#i32
  outer_group 4 8 16#usize 1#usize (-2118186)#i32
  outer_group 4 9 18#usize 1#usize (-3859737)#i32
  outer_group 4 10 20#usize 1#usize (-1399561)#i32
  outer_group 4 11 22#usize 1#usize (-3277672)#i32
  outer_group 4 12 24#usize 1#usize 1757237#i32
  outer_group 4 13 26#usize 1#usize (-19422)#i32
  outer_group 4 14 28#usize 1#usize 4010497#i32
  outer_group 4 15 30#usize 1#usize 280005#i32
  assumption

/-! ## Layers inside units -/

/-- Lane `l` of a unit, as an integer. -/
abbrev su (v : SU) (l : ℕ) : ℤ := (v.values[l]!).val

/-- The butterflies of length `L` inside a unit, lane `l` paired with `l + L`, with twiddle
`zf (l / (2L))`. -/
def UnitLayer (L : ℕ) (zf : ℕ → ℤ) (v r : SU) : Prop :=
  ∀ l < 8, l % (2 * L) < L → ∃ t, MontOf t (su v (l + L) * zf (l / (2 * L))) ∧
    su r l = su v l + t ∧ su r (l + L) = su v l - t

/-- `simd_unit_ntt_step_spec` with the lane indices as numbers. -/
theorem ntt_step_at (u : SU) (zeta : Std.I32) (index step : Std.Usize) (i k : ℕ)
    (hi : index.val = i) (hk : step.val = k) (hk0 : 0 < k) (hik : i + k < 8)
    (hz1 : -4190208 ≤ zeta.val) (hz2 : zeta.val ≤ 4190208)
    (ha1 : -2 ^ 31 + 6285312 ≤ su u i) (ha2 : su u i < 2 ^ 31 - 6285312) :
    simd.portable.ntt.simd_unit_ntt_step u zeta index step ⦃ r => ∃ t : ℤ,
      MontOf t (su u (i + k) * zeta.val) ∧ su r i = su u i + t ∧ su r (i + k) = su u i - t ∧
      ∀ j, j ≠ i → j ≠ i + k → su r j = su u j ⦄ := by
  subst hi hk
  apply WP.spec_mono (simd_unit_ntt_step_spec u zeta index step hk0 hik hz1 hz2 ha1 ha2)
  rintro r ⟨t, h1, h2, h3, h4⟩
  exact ⟨t, h1, h2, h3, fun j hj1 hj2 => by rw [su, h4 j hj1 hj2]⟩

/-- **Layer 2 of the NTT inside a unit**: butterflies four lanes apart. -/
theorem simd_unit_ntt_at_layer_2_spec (v : SU) (z : Std.I32)
    (hz1 : -4190208 ≤ z.val) (hz2 : z.val ≤ 4190208)
    (hv : ∀ l < 8, -2 ^ 31 + 6285312 ≤ su v l ∧ su v l < 2 ^ 31 - 6285312) :
    simd.portable.ntt.simd_unit_ntt_at_layer_2 v z ⦃ r => UnitLayer 4 (fun _ => z.val) v r ⦄ := by
  unfold simd.portable.ntt.simd_unit_ntt_at_layer_2
  step with ntt_step_at v z 0#usize 4#usize 0 4 rfl rfl (by norm_num) (by norm_num) hz1 hz2
    (by exact (hv 0 (by norm_num)).1) (by exact (hv 0 (by norm_num)).2)
    as ⟨u1, t0, m0, a0, b0, c0⟩
  step with ntt_step_at u1 z 1#usize 4#usize 1 4 rfl rfl (by norm_num) (by norm_num) hz1 hz2
    (by simpa [c0] using (hv 1 (by norm_num)).1) (by simpa [c0] using (hv 1 (by norm_num)).2)
    as ⟨u2, t1, m1, a1, b1, c1⟩
  step with ntt_step_at u2 z 2#usize 4#usize 2 4 rfl rfl (by norm_num) (by norm_num) hz1 hz2
    (by simpa [c0, c1] using (hv 2 (by norm_num)).1) (by simpa [c0, c1] using (hv 2 (by norm_num)).2)
    as ⟨u3, t2, m2, a2, b2, c2⟩
  step with ntt_step_at u3 z 3#usize 4#usize 3 4 rfl rfl (by norm_num) (by norm_num) hz1 hz2
    (by simpa [c0, c1, c2] using (hv 3 (by norm_num)).1) (by simpa [c0, c1, c2] using (hv 3 (by norm_num)).2)
    as ⟨r, t3, m3, a3, b3, c3⟩
  intro l hl hlt
  interval_cases l <;> norm_num at hlt
  · exact ⟨t0, by simpa using m0, by simp [c1, c2, c3, a0], by simp [c1, c2, c3, b0]⟩
  · exact ⟨t1, by simpa [c0] using m1, by simp [c0, c2, c3, a1], by simp [c0, c2, c3, b1]⟩
  · exact ⟨t2, by simpa [c0, c1] using m2, by simp [c0, c1, c3, a2], by simp [c0, c1, c3, b2]⟩
  · exact ⟨t3, by simpa [c0, c1, c2] using m3, by simp [c0, c1, c2, a3], by simp [c0, c1, c2, b3]⟩

/-- **Layer 1 of the NTT inside a unit**: butterflies two lanes apart, with a twiddle for each half. -/
theorem simd_unit_ntt_at_layer_1_spec (v : SU) (z1 z2 : Std.I32)
    (hz11 : -4190208 ≤ z1.val) (hz12 : z1.val ≤ 4190208)
    (hz21 : -4190208 ≤ z2.val) (hz22 : z2.val ≤ 4190208)
    (hv : ∀ l < 8, -2 ^ 31 + 6285312 ≤ su v l ∧ su v l < 2 ^ 31 - 6285312) :
    simd.portable.ntt.simd_unit_ntt_at_layer_1 v z1 z2 ⦃ r => UnitLayer 2 (fun g => if g = 0 then z1.val else z2.val) v r ⦄ := by
  unfold simd.portable.ntt.simd_unit_ntt_at_layer_1
  step with ntt_step_at v z1 0#usize 2#usize 0 2 rfl rfl (by norm_num) (by norm_num) hz11 hz12
    (by exact (hv 0 (by norm_num)).1) (by exact (hv 0 (by norm_num)).2)
    as ⟨u1, t0, m0, a0, b0, c0⟩
  step with ntt_step_at u1 z1 1#usize 2#usize 1 2 rfl rfl (by norm_num) (by norm_num) hz11 hz12
    (by simpa [c0] using (hv 1 (by norm_num)).1) (by simpa [c0] using (hv 1 (by norm_num)).2)
    as ⟨u2, t1, m1, a1, b1, c1⟩
  step with ntt_step_at u2 z2 4#usize 2#usize 4 2 rfl rfl (by norm_num) (by norm_num) hz21 hz22
    (by simpa [c0, c1] using (hv 4 (by norm_num)).1) (by simpa [c0, c1] using (hv 4 (by norm_num)).2)
    as ⟨u3, t2, m2, a2, b2, c2⟩
  step with ntt_step_at u3 z2 5#usize 2#usize 5 2 rfl rfl (by norm_num) (by norm_num) hz21 hz22
    (by simpa [c0, c1, c2] using (hv 5 (by norm_num)).1) (by simpa [c0, c1, c2] using (hv 5 (by norm_num)).2)
    as ⟨r, t3, m3, a3, b3, c3⟩
  intro l hl hlt
  interval_cases l <;> norm_num at hlt
  · exact ⟨t0, by simpa using m0, by simp [c1, c2, c3, a0], by simp [c1, c2, c3, b0]⟩
  · exact ⟨t1, by simpa [c0] using m1, by simp [c0, c2, c3, a1], by simp [c0, c2, c3, b1]⟩
  · exact ⟨t2, by simpa [c0, c1] using m2, by simp [c0, c1, c3, a2], by simp [c0, c1, c3, b2]⟩
  · exact ⟨t3, by simpa [c0, c1, c2] using m3, by simp [c0, c1, c2, a3], by simp [c0, c1, c2, b3]⟩

/-- **Layer 0 of the NTT inside a unit**: neighbouring lanes, with a twiddle for each pair. -/
theorem simd_unit_ntt_at_layer_0_spec (v : SU) (z0 z1 z2 z3 : Std.I32)
    (hz01 : -4190208 ≤ z0.val) (hz02 : z0.val ≤ 4190208)
    (hz11 : -4190208 ≤ z1.val) (hz12 : z1.val ≤ 4190208)
    (hz21 : -4190208 ≤ z2.val) (hz22 : z2.val ≤ 4190208)
    (hz31 : -4190208 ≤ z3.val) (hz32 : z3.val ≤ 4190208)
    (hv : ∀ l < 8, -2 ^ 31 + 6285312 ≤ su v l ∧ su v l < 2 ^ 31 - 6285312) :
    simd.portable.ntt.simd_unit_ntt_at_layer_0 v z0 z1 z2 z3 ⦃ r => UnitLayer 1 (fun g => if g = 0 then z0.val else if g = 1 then z1.val else if g = 2 then z2.val else z3.val) v r ⦄ := by
  unfold simd.portable.ntt.simd_unit_ntt_at_layer_0
  step with ntt_step_at v z0 0#usize 1#usize 0 1 rfl rfl (by norm_num) (by norm_num) hz01 hz02
    (by exact (hv 0 (by norm_num)).1) (by exact (hv 0 (by norm_num)).2)
    as ⟨u1, t0, m0, a0, b0, c0⟩
  step with ntt_step_at u1 z1 2#usize 1#usize 2 1 rfl rfl (by norm_num) (by norm_num) hz11 hz12
    (by simpa [c0] using (hv 2 (by norm_num)).1) (by simpa [c0] using (hv 2 (by norm_num)).2)
    as ⟨u2, t1, m1, a1, b1, c1⟩
  step with ntt_step_at u2 z2 4#usize 1#usize 4 1 rfl rfl (by norm_num) (by norm_num) hz21 hz22
    (by simpa [c0, c1] using (hv 4 (by norm_num)).1) (by simpa [c0, c1] using (hv 4 (by norm_num)).2)
    as ⟨u3, t2, m2, a2, b2, c2⟩
  step with ntt_step_at u3 z3 6#usize 1#usize 6 1 rfl rfl (by norm_num) (by norm_num) hz31 hz32
    (by simpa [c0, c1, c2] using (hv 6 (by norm_num)).1) (by simpa [c0, c1, c2] using (hv 6 (by norm_num)).2)
    as ⟨r, t3, m3, a3, b3, c3⟩
  intro l hl hlt
  interval_cases l <;> norm_num at hlt
  · exact ⟨t0, by simpa using m0, by simp [c1, c2, c3, a0], by simp [c1, c2, c3, b0]⟩
  · exact ⟨t1, by simpa [c0] using m1, by simp [c0, c2, c3, a1], by simp [c0, c2, c3, b1]⟩
  · exact ⟨t2, by simpa [c0, c1] using m2, by simp [c0, c1, c3, a2], by simp [c0, c1, c3, b2]⟩
  · exact ⟨t3, by simpa [c0, c1, c2] using m3, by simp [c0, c1, c2, a3], by simp [c0, c1, c2, b3]⟩

/-- **One unit of layer 5 inside units**, on coefficients: if unit `U` went through the
butterflies 4 lanes apart with the model's twiddles and the other units are unchanged, layer 5
is done one unit further. -/
theorem inner_part_5 (U : ℕ) (B : ℤ) (re0 re r : Units) (zf : ℕ → ℤ)
    (hzf : ∀ g < 1, zf g = zetaZ (32 + 1 * U + g))
    (hunit : UnitLayer 4 zf (re[U]!) (r[U]!)) (hsame : ∀ u, u ≠ U → r[u]! = re[u]!)
    (hB0 : Bounded re0 B) (h : Part 5 (8 * U) (8 * U) B re0 re) :
    Part 5 (8 * U + 8) (8 * U + 8) B re0 r := by
  intro n hn
  have hn8 := Nat.div_add_mod n 8
  have hl8 := Nat.mod_lt n (show 8 > 0 by norm_num)
  by_cases hu : n / 8 = U
  swap
  · have hs : coeffZ r n = coeffZ re n := by rw [coeffZ, coeffZ, lane, lane, hsame _ hu]
    have hiff : Done 5 (8 * U + 8) (8 * U + 8) n ↔ Done 5 (8 * U) (8 * U) n := by
      unfold Done; norm_num; omega
    rw [coeffQ, hs, hiff, ← coeffQ]
    exact h n hn
  have hfresh : ∀ m < 256, m / 8 = U → coeffZ re m = coeffZ re0 m := by
    intro m hm hmu
    exact (h m hm).2 (by unfold Done; norm_num; omega)
  refine ⟨fun _ => ?_, fun hnd => absurd (by unfold Done; norm_num; omega) hnd⟩
  have hsu : ∀ (x : Units) (m : ℕ), m / 8 = U → su (x[U]!) (m % 8) = coeffZ x m := by
    intro x m hm; rw [← hm]; rfl
  by_cases hh : n % 8 % 8 < 4
  · obtain ⟨t, ht, h1, h2⟩ := hunit (n % 8) hl8 hh
    have e3 : su (re[U]!) (n % 8 + 4) = coeffZ re0 (n + 4) := by
      rw [← hfresh (n + 4) (by omega) (by omega), show n % 8 + 4 = (n + 4) % 8 by omega,
        hsu re (n + 4) (by omega)]
    rw [hsu r n hu, hsu re n hu, hfresh n hn hu] at h1
    have hk : 32 + 1 * U + n % 8 / 8 < 256 := by omega
    rw [e3, hzf _ (by omega)] at ht
    obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
    have tb := ht.bound (i32_bounds _).1 (i32_bounds _).2 hz1 hz2
    have hidx : 32 + 1 * U + n % 8 / 8 = 2 ^ 5 + n / (2 * 2 ^ (7 - 5)) := by norm_num; omega
    refine ⟨?_, by have := hB0 n hn; omega, by have := hB0 n hn; omega⟩
    rw [coeffQ, h1, fwdLayer, ite_eq_left (by norm_num; omega)]
    push_cast
    rw [ht.twiddle hk, hidx, twiddle, coeffQ, coeffQ]
    norm_num
  · obtain ⟨t, ht, h1, h2⟩ := hunit (n % 8 - 4) (by omega) (by omega)
    have e3 : su (re[U]!) (n % 8 - 4 + 4) = coeffZ re0 n := by
      rw [show n % 8 - 4 + 4 = n % 8 by omega, hsu re n hu, hfresh n hn hu]
    have e4 : su (re[U]!) (n % 8 - 4) = coeffZ re0 (n - 4) := by
      rw [← hfresh (n - 4) (by omega) (by omega), show n % 8 - 4 = (n - 4) % 8 by omega,
        hsu re (n - 4) (by omega)]
    rw [show n % 8 - 4 + 4 = n % 8 by omega, hsu r n hu, e4] at h2
    have hk : 32 + 1 * U + (n % 8 - 4) / 8 < 256 := by omega
    rw [e3, hzf _ (by omega)] at ht
    obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
    have tb := ht.bound (i32_bounds _).1 (i32_bounds _).2 hz1 hz2
    have hidx : 32 + 1 * U + (n % 8 - 4) / 8 = 2 ^ 5 + n / (2 * 2 ^ (7 - 5)) := by
      norm_num; omega
    refine ⟨?_, by have := hB0 (n - 4) (by omega); omega, by have := hB0 (n - 4) (by omega); omega⟩
    rw [coeffQ, h2, fwdLayer, ite_eq_right (by norm_num; omega)]
    push_cast
    rw [ht.twiddle hk, hidx, twiddle, coeffQ, coeffQ]
    norm_num

/-- **One unit of layer 6 inside units**, on coefficients: if unit `U` went through the
butterflies 2 lanes apart with the model's twiddles and the other units are unchanged, layer 6
is done one unit further. -/
theorem inner_part_6 (U : ℕ) (B : ℤ) (re0 re r : Units) (zf : ℕ → ℤ)
    (hzf : ∀ g < 2, zf g = zetaZ (64 + 2 * U + g))
    (hunit : UnitLayer 2 zf (re[U]!) (r[U]!)) (hsame : ∀ u, u ≠ U → r[u]! = re[u]!)
    (hB0 : Bounded re0 B) (h : Part 6 (8 * U) (8 * U) B re0 re) :
    Part 6 (8 * U + 8) (8 * U + 8) B re0 r := by
  intro n hn
  have hn8 := Nat.div_add_mod n 8
  have hl8 := Nat.mod_lt n (show 8 > 0 by norm_num)
  by_cases hu : n / 8 = U
  swap
  · have hs : coeffZ r n = coeffZ re n := by rw [coeffZ, coeffZ, lane, lane, hsame _ hu]
    have hiff : Done 6 (8 * U + 8) (8 * U + 8) n ↔ Done 6 (8 * U) (8 * U) n := by
      unfold Done; norm_num; omega
    rw [coeffQ, hs, hiff, ← coeffQ]
    exact h n hn
  have hfresh : ∀ m < 256, m / 8 = U → coeffZ re m = coeffZ re0 m := by
    intro m hm hmu
    exact (h m hm).2 (by unfold Done; norm_num; omega)
  refine ⟨fun _ => ?_, fun hnd => absurd (by unfold Done; norm_num; omega) hnd⟩
  have hsu : ∀ (x : Units) (m : ℕ), m / 8 = U → su (x[U]!) (m % 8) = coeffZ x m := by
    intro x m hm; rw [← hm]; rfl
  by_cases hh : n % 8 % 4 < 2
  · obtain ⟨t, ht, h1, h2⟩ := hunit (n % 8) hl8 hh
    have e3 : su (re[U]!) (n % 8 + 2) = coeffZ re0 (n + 2) := by
      rw [← hfresh (n + 2) (by omega) (by omega), show n % 8 + 2 = (n + 2) % 8 by omega,
        hsu re (n + 2) (by omega)]
    rw [hsu r n hu, hsu re n hu, hfresh n hn hu] at h1
    have hk : 64 + 2 * U + n % 8 / 4 < 256 := by omega
    rw [e3, hzf _ (by omega)] at ht
    obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
    have tb := ht.bound (i32_bounds _).1 (i32_bounds _).2 hz1 hz2
    have hidx : 64 + 2 * U + n % 8 / 4 = 2 ^ 6 + n / (2 * 2 ^ (7 - 6)) := by norm_num; omega
    refine ⟨?_, by have := hB0 n hn; omega, by have := hB0 n hn; omega⟩
    rw [coeffQ, h1, fwdLayer, ite_eq_left (by norm_num; omega)]
    push_cast
    rw [ht.twiddle hk, hidx, twiddle, coeffQ, coeffQ]
    norm_num
  · obtain ⟨t, ht, h1, h2⟩ := hunit (n % 8 - 2) (by omega) (by omega)
    have e3 : su (re[U]!) (n % 8 - 2 + 2) = coeffZ re0 n := by
      rw [show n % 8 - 2 + 2 = n % 8 by omega, hsu re n hu, hfresh n hn hu]
    have e4 : su (re[U]!) (n % 8 - 2) = coeffZ re0 (n - 2) := by
      rw [← hfresh (n - 2) (by omega) (by omega), show n % 8 - 2 = (n - 2) % 8 by omega,
        hsu re (n - 2) (by omega)]
    rw [show n % 8 - 2 + 2 = n % 8 by omega, hsu r n hu, e4] at h2
    have hk : 64 + 2 * U + (n % 8 - 2) / 4 < 256 := by omega
    rw [e3, hzf _ (by omega)] at ht
    obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
    have tb := ht.bound (i32_bounds _).1 (i32_bounds _).2 hz1 hz2
    have hidx : 64 + 2 * U + (n % 8 - 2) / 4 = 2 ^ 6 + n / (2 * 2 ^ (7 - 6)) := by
      norm_num; omega
    refine ⟨?_, by have := hB0 (n - 2) (by omega); omega, by have := hB0 (n - 2) (by omega); omega⟩
    rw [coeffQ, h2, fwdLayer, ite_eq_right (by norm_num; omega)]
    push_cast
    rw [ht.twiddle hk, hidx, twiddle, coeffQ, coeffQ]
    norm_num

/-- **One unit of layer 7 inside units**, on coefficients: if unit `U` went through the
butterflies 1 lanes apart with the model's twiddles and the other units are unchanged, layer 7
is done one unit further. -/
theorem inner_part_7 (U : ℕ) (B : ℤ) (re0 re r : Units) (zf : ℕ → ℤ)
    (hzf : ∀ g < 4, zf g = zetaZ (128 + 4 * U + g))
    (hunit : UnitLayer 1 zf (re[U]!) (r[U]!)) (hsame : ∀ u, u ≠ U → r[u]! = re[u]!)
    (hB0 : Bounded re0 B) (h : Part 7 (8 * U) (8 * U) B re0 re) :
    Part 7 (8 * U + 8) (8 * U + 8) B re0 r := by
  intro n hn
  have hn8 := Nat.div_add_mod n 8
  have hl8 := Nat.mod_lt n (show 8 > 0 by norm_num)
  by_cases hu : n / 8 = U
  swap
  · have hs : coeffZ r n = coeffZ re n := by rw [coeffZ, coeffZ, lane, lane, hsame _ hu]
    have hiff : Done 7 (8 * U + 8) (8 * U + 8) n ↔ Done 7 (8 * U) (8 * U) n := by
      unfold Done; norm_num; omega
    rw [coeffQ, hs, hiff, ← coeffQ]
    exact h n hn
  have hfresh : ∀ m < 256, m / 8 = U → coeffZ re m = coeffZ re0 m := by
    intro m hm hmu
    exact (h m hm).2 (by unfold Done; norm_num; omega)
  refine ⟨fun _ => ?_, fun hnd => absurd (by unfold Done; norm_num; omega) hnd⟩
  have hsu : ∀ (x : Units) (m : ℕ), m / 8 = U → su (x[U]!) (m % 8) = coeffZ x m := by
    intro x m hm; rw [← hm]; rfl
  by_cases hh : n % 8 % 2 < 1
  · obtain ⟨t, ht, h1, h2⟩ := hunit (n % 8) hl8 hh
    have e3 : su (re[U]!) (n % 8 + 1) = coeffZ re0 (n + 1) := by
      rw [← hfresh (n + 1) (by omega) (by omega), show n % 8 + 1 = (n + 1) % 8 by omega,
        hsu re (n + 1) (by omega)]
    rw [hsu r n hu, hsu re n hu, hfresh n hn hu] at h1
    have hk : 128 + 4 * U + n % 8 / 2 < 256 := by omega
    rw [e3, hzf _ (by omega)] at ht
    obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
    have tb := ht.bound (i32_bounds _).1 (i32_bounds _).2 hz1 hz2
    have hidx : 128 + 4 * U + n % 8 / 2 = 2 ^ 7 + n / (2 * 2 ^ (7 - 7)) := by norm_num; omega
    refine ⟨?_, by have := hB0 n hn; omega, by have := hB0 n hn; omega⟩
    rw [coeffQ, h1, fwdLayer, ite_eq_left (by norm_num; omega)]
    push_cast
    rw [ht.twiddle hk, hidx, twiddle, coeffQ, coeffQ]
    norm_num
  · obtain ⟨t, ht, h1, h2⟩ := hunit (n % 8 - 1) (by omega) (by omega)
    have e3 : su (re[U]!) (n % 8 - 1 + 1) = coeffZ re0 n := by
      rw [show n % 8 - 1 + 1 = n % 8 by omega, hsu re n hu, hfresh n hn hu]
    have e4 : su (re[U]!) (n % 8 - 1) = coeffZ re0 (n - 1) := by
      rw [← hfresh (n - 1) (by omega) (by omega), show n % 8 - 1 = (n - 1) % 8 by omega,
        hsu re (n - 1) (by omega)]
    rw [show n % 8 - 1 + 1 = n % 8 by omega, hsu r n hu, e4] at h2
    have hk : 128 + 4 * U + (n % 8 - 1) / 2 < 256 := by omega
    rw [e3, hzf _ (by omega)] at ht
    obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
    have tb := ht.bound (i32_bounds _).1 (i32_bounds _).2 hz1 hz2
    have hidx : 128 + 4 * U + (n % 8 - 1) / 2 = 2 ^ 7 + n / (2 * 2 ^ (7 - 7)) := by
      norm_num; omega
    refine ⟨?_, by have := hB0 (n - 1) (by omega); omega, by have := hB0 (n - 1) (by omega); omega⟩
    rw [coeffQ, h2, fwdLayer, ite_eq_right (by norm_num; omega)]
    push_cast
    rw [ht.twiddle hk, hidx, twiddle, coeffQ, coeffQ]
    norm_num


/-- **One round of layer 2** (the model's layer 5) on unit `U`. -/
theorem ntt_at_layer_2_round_spec (B : ℤ) (re0 re : Units) (U : Std.Usize) (zeta : Std.I32)
    (hU : U.val < 32) (hzeta : zeta.val = zetaZ (32 + 1 * U.val + 0))
    (hB0 : Bounded re0 B) (hB : B < 2 ^ 31 - 6285312) (h : Part 5 (8 * U.val) (8 * U.val) B re0 re) :
    simd.portable.ntt.ntt_at_layer_2.round re U zeta ⦃ r =>
      Part 5 (8 * U.val + 8) (8 * U.val + 8) B re0 r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_2.round
  step as ⟨c, back, hc, hback⟩
  obtain ⟨hzeta1, hzeta2⟩ := zetaZ_bound (show 32 + 1 * U.val + 0 < 256 by omega)
  have hcU : c = re[U.val]! := by rw [hc]; simp [hU]
  have hv : ∀ l < 8, -2 ^ 31 + 6285312 ≤ su c l ∧ su c l < 2 ^ 31 - 6285312 := by
    intro l hl
    have e : su c l = coeffZ re0 (8 * U.val + l) := by
      rw [← (h _ (by omega)).2 (by unfold Done; norm_num), hcU]
      simp only [su, coeffZ, lane]
      rw [show (8 * U.val + l) / 8 = U.val by omega, show (8 * U.val + l) % 8 = l by omega]
    have := hB0 (8 * U.val + l) (by omega)
    rw [e]; omega
  step with simd_unit_ntt_at_layer_2_spec c zeta (hzeta ▸ hzeta1) (hzeta ▸ hzeta2) hv as ⟨c1, hc1⟩
  rw [hback]
  apply inner_part_5 U.val B re0 re _ (fun _ => zeta.val)
  · intro g hg
    simp [hzeta, show g = 0 by omega]
  · rw [units_set_self _ _ _ hU, ← hcU]; exact hc1
  · intro u hu; exact units_set_ne _ _ _ _ (Ne.symm hu)
  · exact hB0
  · exact h

/-- **One round of layer 1** (the model's layer 6) on unit `U`. -/
theorem ntt_at_layer_1_round_spec (B : ℤ) (re0 re : Units) (U : Std.Usize) (zeta_0 zeta_1 : Std.I32)
    (hU : U.val < 32) (hzeta_0 : zeta_0.val = zetaZ (64 + 2 * U.val + 0)) (hzeta_1 : zeta_1.val = zetaZ (64 + 2 * U.val + 1))
    (hB0 : Bounded re0 B) (hB : B < 2 ^ 31 - 6285312) (h : Part 6 (8 * U.val) (8 * U.val) B re0 re) :
    simd.portable.ntt.ntt_at_layer_1.round re U zeta_0 zeta_1 ⦃ r =>
      Part 6 (8 * U.val + 8) (8 * U.val + 8) B re0 r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_1.round
  step as ⟨c, back, hc, hback⟩
  obtain ⟨hzeta_01, hzeta_02⟩ := zetaZ_bound (show 64 + 2 * U.val + 0 < 256 by omega)
  obtain ⟨hzeta_11, hzeta_12⟩ := zetaZ_bound (show 64 + 2 * U.val + 1 < 256 by omega)
  have hcU : c = re[U.val]! := by rw [hc]; simp [hU]
  have hv : ∀ l < 8, -2 ^ 31 + 6285312 ≤ su c l ∧ su c l < 2 ^ 31 - 6285312 := by
    intro l hl
    have e : su c l = coeffZ re0 (8 * U.val + l) := by
      rw [← (h _ (by omega)).2 (by unfold Done; norm_num; omega), hcU]
      simp only [su, coeffZ, lane]
      rw [show (8 * U.val + l) / 8 = U.val by omega, show (8 * U.val + l) % 8 = l by omega]
    have := hB0 (8 * U.val + l) (by omega)
    rw [e]; omega
  step with simd_unit_ntt_at_layer_1_spec c zeta_0 zeta_1 (hzeta_0 ▸ hzeta_01) (hzeta_0 ▸ hzeta_02) (hzeta_1 ▸ hzeta_11) (hzeta_1 ▸ hzeta_12) hv as ⟨c1, hc1⟩
  rw [hback]
  apply inner_part_6 U.val B re0 re _ (fun g => if g = 0 then zeta_0.val else zeta_1.val)
  · intro g hg
    interval_cases g
    · simp [hzeta_0]
    · simp [hzeta_1]
  · rw [units_set_self _ _ _ hU, ← hcU]; exact hc1
  · intro u hu; exact units_set_ne _ _ _ _ (Ne.symm hu)
  · exact hB0
  · exact h

/-- **One round of layer 0** (the model's layer 7) on unit `U`. -/
theorem ntt_at_layer_0_round_spec (B : ℤ) (re0 re : Units) (U : Std.Usize) (zeta_0 zeta_1 zeta_2 zeta_3 : Std.I32)
    (hU : U.val < 32) (hzeta_0 : zeta_0.val = zetaZ (128 + 4 * U.val + 0)) (hzeta_1 : zeta_1.val = zetaZ (128 + 4 * U.val + 1)) (hzeta_2 : zeta_2.val = zetaZ (128 + 4 * U.val + 2)) (hzeta_3 : zeta_3.val = zetaZ (128 + 4 * U.val + 3))
    (hB0 : Bounded re0 B) (hB : B < 2 ^ 31 - 6285312) (h : Part 7 (8 * U.val) (8 * U.val) B re0 re) :
    simd.portable.ntt.ntt_at_layer_0.round re U zeta_0 zeta_1 zeta_2 zeta_3 ⦃ r =>
      Part 7 (8 * U.val + 8) (8 * U.val + 8) B re0 r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_0.round
  step as ⟨c, back, hc, hback⟩
  obtain ⟨hzeta_01, hzeta_02⟩ := zetaZ_bound (show 128 + 4 * U.val + 0 < 256 by omega)
  obtain ⟨hzeta_11, hzeta_12⟩ := zetaZ_bound (show 128 + 4 * U.val + 1 < 256 by omega)
  obtain ⟨hzeta_21, hzeta_22⟩ := zetaZ_bound (show 128 + 4 * U.val + 2 < 256 by omega)
  obtain ⟨hzeta_31, hzeta_32⟩ := zetaZ_bound (show 128 + 4 * U.val + 3 < 256 by omega)
  have hcU : c = re[U.val]! := by rw [hc]; simp [hU]
  have hv : ∀ l < 8, -2 ^ 31 + 6285312 ≤ su c l ∧ su c l < 2 ^ 31 - 6285312 := by
    intro l hl
    have e : su c l = coeffZ re0 (8 * U.val + l) := by
      rw [← (h _ (by omega)).2 (by unfold Done; norm_num; omega), hcU]
      simp only [su, coeffZ, lane]
      rw [show (8 * U.val + l) / 8 = U.val by omega, show (8 * U.val + l) % 8 = l by omega]
    have := hB0 (8 * U.val + l) (by omega)
    rw [e]; omega
  step with simd_unit_ntt_at_layer_0_spec c zeta_0 zeta_1 zeta_2 zeta_3 (hzeta_0 ▸ hzeta_01) (hzeta_0 ▸ hzeta_02) (hzeta_1 ▸ hzeta_11) (hzeta_1 ▸ hzeta_12) (hzeta_2 ▸ hzeta_21) (hzeta_2 ▸ hzeta_22) (hzeta_3 ▸ hzeta_31) (hzeta_3 ▸ hzeta_32) hv as ⟨c1, hc1⟩
  rw [hback]
  apply inner_part_7 U.val B re0 re _ (fun g => if g = 0 then zeta_0.val else if g = 1 then zeta_1.val else if g = 2 then zeta_2.val else zeta_3.val)
  · intro g hg
    interval_cases g
    · simp [hzeta_0]
    · simp [hzeta_1]
    · simp [hzeta_2]
    · simp [hzeta_3]
  · rw [units_set_self _ _ _ hU, ← hcU]; exact hc1
  · intro u hu; exact units_set_ne _ _ _ _ (Ne.symm hu)
  · exact hB0
  · exact h


/-- **Layer 2 of the NTT** (the model's layer 5), inside units. -/
theorem ntt_at_layer_2_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB : B < 2 ^ 31 - 6285312) :
    simd.portable.ntt.ntt_at_layer_2 re ⦃ r => Part 5 256 256 B re r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_2
  have h0 : Part 5 (8 * (0#usize : Std.Usize).val) (8 * (0#usize : Std.Usize).val) B re re :=
    Part.start 5 B re
  step with ntt_at_layer_2_round_spec B re _ 0#usize 2706023#i32 (by decide) (by rfl) hB0 hB h0
    as ⟨r0, h1⟩
  step with ntt_at_layer_2_round_spec B re _ 1#usize 95776#i32 (by decide) (by rfl) hB0 hB h1
    as ⟨r1, h2⟩
  step with ntt_at_layer_2_round_spec B re _ 2#usize 3077325#i32 (by decide) (by rfl) hB0 hB h2
    as ⟨r2, h3⟩
  step with ntt_at_layer_2_round_spec B re _ 3#usize 3530437#i32 (by decide) (by rfl) hB0 hB h3
    as ⟨r3, h4⟩
  step with ntt_at_layer_2_round_spec B re _ 4#usize (-1661693)#i32 (by decide) (by rfl) hB0 hB h4
    as ⟨r4, h5⟩
  step with ntt_at_layer_2_round_spec B re _ 5#usize (-3592148)#i32 (by decide) (by rfl) hB0 hB h5
    as ⟨r5, h6⟩
  step with ntt_at_layer_2_round_spec B re _ 6#usize (-2537516)#i32 (by decide) (by rfl) hB0 hB h6
    as ⟨r6, h7⟩
  step with ntt_at_layer_2_round_spec B re _ 7#usize 3915439#i32 (by decide) (by rfl) hB0 hB h7
    as ⟨r7, h8⟩
  step with ntt_at_layer_2_round_spec B re _ 8#usize (-3861115)#i32 (by decide) (by rfl) hB0 hB h8
    as ⟨r8, h9⟩
  step with ntt_at_layer_2_round_spec B re _ 9#usize (-3043716)#i32 (by decide) (by rfl) hB0 hB h9
    as ⟨r9, h10⟩
  step with ntt_at_layer_2_round_spec B re _ 10#usize 3574422#i32 (by decide) (by rfl) hB0 hB h10
    as ⟨r10, h11⟩
  step with ntt_at_layer_2_round_spec B re _ 11#usize (-2867647)#i32 (by decide) (by rfl) hB0 hB h11
    as ⟨r11, h12⟩
  step with ntt_at_layer_2_round_spec B re _ 12#usize 3539968#i32 (by decide) (by rfl) hB0 hB h12
    as ⟨r12, h13⟩
  step with ntt_at_layer_2_round_spec B re _ 13#usize (-300467)#i32 (by decide) (by rfl) hB0 hB h13
    as ⟨r13, h14⟩
  step with ntt_at_layer_2_round_spec B re _ 14#usize 2348700#i32 (by decide) (by rfl) hB0 hB h14
    as ⟨r14, h15⟩
  step with ntt_at_layer_2_round_spec B re _ 15#usize (-539299)#i32 (by decide) (by rfl) hB0 hB h15
    as ⟨r15, h16⟩
  step with ntt_at_layer_2_round_spec B re _ 16#usize (-1699267)#i32 (by decide) (by rfl) hB0 hB h16
    as ⟨r16, h17⟩
  step with ntt_at_layer_2_round_spec B re _ 17#usize (-1643818)#i32 (by decide) (by rfl) hB0 hB h17
    as ⟨r17, h18⟩
  step with ntt_at_layer_2_round_spec B re _ 18#usize 3505694#i32 (by decide) (by rfl) hB0 hB h18
    as ⟨r18, h19⟩
  step with ntt_at_layer_2_round_spec B re _ 19#usize (-3821735)#i32 (by decide) (by rfl) hB0 hB h19
    as ⟨r19, h20⟩
  step with ntt_at_layer_2_round_spec B re _ 20#usize 3507263#i32 (by decide) (by rfl) hB0 hB h20
    as ⟨r20, h21⟩
  step with ntt_at_layer_2_round_spec B re _ 21#usize (-2140649)#i32 (by decide) (by rfl) hB0 hB h21
    as ⟨r21, h22⟩
  step with ntt_at_layer_2_round_spec B re _ 22#usize (-1600420)#i32 (by decide) (by rfl) hB0 hB h22
    as ⟨r22, h23⟩
  step with ntt_at_layer_2_round_spec B re _ 23#usize 3699596#i32 (by decide) (by rfl) hB0 hB h23
    as ⟨r23, h24⟩
  step with ntt_at_layer_2_round_spec B re _ 24#usize 811944#i32 (by decide) (by rfl) hB0 hB h24
    as ⟨r24, h25⟩
  step with ntt_at_layer_2_round_spec B re _ 25#usize 531354#i32 (by decide) (by rfl) hB0 hB h25
    as ⟨r25, h26⟩
  step with ntt_at_layer_2_round_spec B re _ 26#usize 954230#i32 (by decide) (by rfl) hB0 hB h26
    as ⟨r26, h27⟩
  step with ntt_at_layer_2_round_spec B re _ 27#usize 3881043#i32 (by decide) (by rfl) hB0 hB h27
    as ⟨r27, h28⟩
  step with ntt_at_layer_2_round_spec B re _ 28#usize 3900724#i32 (by decide) (by rfl) hB0 hB h28
    as ⟨r28, h29⟩
  step with ntt_at_layer_2_round_spec B re _ 29#usize (-2556880)#i32 (by decide) (by rfl) hB0 hB h29
    as ⟨r29, h30⟩
  step with ntt_at_layer_2_round_spec B re _ 30#usize 2071892#i32 (by decide) (by rfl) hB0 hB h30
    as ⟨r30, h31⟩
  step with ntt_at_layer_2_round_spec B re _ 31#usize (-2797779)#i32 (by decide) (by rfl) hB0 hB h31
    as ⟨r31, h32⟩
  exact h32

/-- **Layer 1 of the NTT** (the model's layer 6), inside units. -/
theorem ntt_at_layer_1_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB : B < 2 ^ 31 - 6285312) :
    simd.portable.ntt.ntt_at_layer_1 re ⦃ r => Part 6 256 256 B re r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_1
  have h0 : Part 6 (8 * (0#usize : Std.Usize).val) (8 * (0#usize : Std.Usize).val) B re re :=
    Part.start 6 B re
  step with ntt_at_layer_1_round_spec B re _ 0#usize (-3930395)#i32 (-1528703)#i32 (by decide) (by rfl) (by rfl) hB0 hB h0
    as ⟨r0, h1⟩
  step with ntt_at_layer_1_round_spec B re _ 1#usize (-3677745)#i32 (-3041255)#i32 (by decide) (by rfl) (by rfl) hB0 hB h1
    as ⟨r1, h2⟩
  step with ntt_at_layer_1_round_spec B re _ 2#usize (-1452451)#i32 3475950#i32 (by decide) (by rfl) (by rfl) hB0 hB h2
    as ⟨r2, h3⟩
  step with ntt_at_layer_1_round_spec B re _ 3#usize 2176455#i32 (-1585221)#i32 (by decide) (by rfl) (by rfl) hB0 hB h3
    as ⟨r3, h4⟩
  step with ntt_at_layer_1_round_spec B re _ 4#usize (-1257611)#i32 1939314#i32 (by decide) (by rfl) (by rfl) hB0 hB h4
    as ⟨r4, h5⟩
  step with ntt_at_layer_1_round_spec B re _ 5#usize (-4083598)#i32 (-1000202)#i32 (by decide) (by rfl) (by rfl) hB0 hB h5
    as ⟨r5, h6⟩
  step with ntt_at_layer_1_round_spec B re _ 6#usize (-3190144)#i32 (-3157330)#i32 (by decide) (by rfl) (by rfl) hB0 hB h6
    as ⟨r6, h7⟩
  step with ntt_at_layer_1_round_spec B re _ 7#usize (-3632928)#i32 126922#i32 (by decide) (by rfl) (by rfl) hB0 hB h7
    as ⟨r7, h8⟩
  step with ntt_at_layer_1_round_spec B re _ 8#usize 3412210#i32 (-983419)#i32 (by decide) (by rfl) (by rfl) hB0 hB h8
    as ⟨r8, h9⟩
  step with ntt_at_layer_1_round_spec B re _ 9#usize 2147896#i32 2715295#i32 (by decide) (by rfl) (by rfl) hB0 hB h9
    as ⟨r9, h10⟩
  step with ntt_at_layer_1_round_spec B re _ 10#usize (-2967645)#i32 (-3693493)#i32 (by decide) (by rfl) (by rfl) hB0 hB h10
    as ⟨r10, h11⟩
  step with ntt_at_layer_1_round_spec B re _ 11#usize (-411027)#i32 (-2477047)#i32 (by decide) (by rfl) (by rfl) hB0 hB h11
    as ⟨r11, h12⟩
  step with ntt_at_layer_1_round_spec B re _ 12#usize (-671102)#i32 (-1228525)#i32 (by decide) (by rfl) (by rfl) hB0 hB h12
    as ⟨r12, h13⟩
  step with ntt_at_layer_1_round_spec B re _ 13#usize (-22981)#i32 (-1308169)#i32 (by decide) (by rfl) (by rfl) hB0 hB h13
    as ⟨r13, h14⟩
  step with ntt_at_layer_1_round_spec B re _ 14#usize (-381987)#i32 1349076#i32 (by decide) (by rfl) (by rfl) hB0 hB h14
    as ⟨r14, h15⟩
  step with ntt_at_layer_1_round_spec B re _ 15#usize 1852771#i32 (-1430430)#i32 (by decide) (by rfl) (by rfl) hB0 hB h15
    as ⟨r15, h16⟩
  step with ntt_at_layer_1_round_spec B re _ 16#usize (-3343383)#i32 264944#i32 (by decide) (by rfl) (by rfl) hB0 hB h16
    as ⟨r16, h17⟩
  step with ntt_at_layer_1_round_spec B re _ 17#usize 508951#i32 3097992#i32 (by decide) (by rfl) (by rfl) hB0 hB h17
    as ⟨r17, h18⟩
  step with ntt_at_layer_1_round_spec B re _ 18#usize 44288#i32 (-1100098)#i32 (by decide) (by rfl) (by rfl) hB0 hB h18
    as ⟨r18, h19⟩
  step with ntt_at_layer_1_round_spec B re _ 19#usize 904516#i32 3958618#i32 (by decide) (by rfl) (by rfl) hB0 hB h19
    as ⟨r19, h20⟩
  step with ntt_at_layer_1_round_spec B re _ 20#usize (-3724342)#i32 (-8578)#i32 (by decide) (by rfl) (by rfl) hB0 hB h20
    as ⟨r20, h21⟩
  step with ntt_at_layer_1_round_spec B re _ 21#usize 1653064#i32 (-3249728)#i32 (by decide) (by rfl) (by rfl) hB0 hB h21
    as ⟨r21, h22⟩
  step with ntt_at_layer_1_round_spec B re _ 22#usize 2389356#i32 (-210977)#i32 (by decide) (by rfl) (by rfl) hB0 hB h22
    as ⟨r22, h23⟩
  step with ntt_at_layer_1_round_spec B re _ 23#usize 759969#i32 (-1316856)#i32 (by decide) (by rfl) (by rfl) hB0 hB h23
    as ⟨r23, h24⟩
  step with ntt_at_layer_1_round_spec B re _ 24#usize 189548#i32 (-3553272)#i32 (by decide) (by rfl) (by rfl) hB0 hB h24
    as ⟨r24, h25⟩
  step with ntt_at_layer_1_round_spec B re _ 25#usize 3159746#i32 (-1851402)#i32 (by decide) (by rfl) (by rfl) hB0 hB h25
    as ⟨r25, h26⟩
  step with ntt_at_layer_1_round_spec B re _ 26#usize (-2409325)#i32 (-177440)#i32 (by decide) (by rfl) (by rfl) hB0 hB h26
    as ⟨r26, h27⟩
  step with ntt_at_layer_1_round_spec B re _ 27#usize 1315589#i32 1341330#i32 (by decide) (by rfl) (by rfl) hB0 hB h27
    as ⟨r27, h28⟩
  step with ntt_at_layer_1_round_spec B re _ 28#usize 1285669#i32 (-1584928)#i32 (by decide) (by rfl) (by rfl) hB0 hB h28
    as ⟨r28, h29⟩
  step with ntt_at_layer_1_round_spec B re _ 29#usize (-812732)#i32 (-1439742)#i32 (by decide) (by rfl) (by rfl) hB0 hB h29
    as ⟨r29, h30⟩
  step with ntt_at_layer_1_round_spec B re _ 30#usize (-3019102)#i32 (-3881060)#i32 (by decide) (by rfl) (by rfl) hB0 hB h30
    as ⟨r30, h31⟩
  step with ntt_at_layer_1_round_spec B re _ 31#usize (-3628969)#i32 3839961#i32 (by decide) (by rfl) (by rfl) hB0 hB h31
    as ⟨r31, h32⟩
  exact h32

/-- **Layer 0 of the NTT** (the model's layer 7), inside units. -/
theorem ntt_at_layer_0_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB : B < 2 ^ 31 - 6285312) :
    simd.portable.ntt.ntt_at_layer_0 re ⦃ r => Part 7 256 256 B re r ⦄ := by
  unfold simd.portable.ntt.ntt_at_layer_0
  have h0 : Part 7 (8 * (0#usize : Std.Usize).val) (8 * (0#usize : Std.Usize).val) B re re :=
    Part.start 7 B re
  step with ntt_at_layer_0_round_spec B re _ 0#usize 2091667#i32 3407706#i32 2316500#i32 3817976#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h0
    as ⟨r0, h1⟩
  step with ntt_at_layer_0_round_spec B re _ 1#usize (-3342478)#i32 2244091#i32 (-2446433)#i32 (-3562462)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h1
    as ⟨r1, h2⟩
  step with ntt_at_layer_0_round_spec B re _ 2#usize 266997#i32 2434439#i32 (-1235728)#i32 3513181#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h2
    as ⟨r2, h3⟩
  step with ntt_at_layer_0_round_spec B re _ 3#usize (-3520352)#i32 (-3759364)#i32 (-1197226)#i32 (-3193378)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h3
    as ⟨r3, h4⟩
  step with ntt_at_layer_0_round_spec B re _ 4#usize 900702#i32 1859098#i32 909542#i32 819034#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h4
    as ⟨r4, h5⟩
  step with ntt_at_layer_0_round_spec B re _ 5#usize 495491#i32 (-1613174)#i32 (-43260)#i32 (-522500)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h5
    as ⟨r5, h6⟩
  step with ntt_at_layer_0_round_spec B re _ 6#usize (-655327)#i32 (-3122442)#i32 2031748#i32 3207046#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h6
    as ⟨r6, h7⟩
  step with ntt_at_layer_0_round_spec B re _ 7#usize (-3556995)#i32 (-525098)#i32 (-768622)#i32 (-3595838)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h7
    as ⟨r7, h8⟩
  step with ntt_at_layer_0_round_spec B re _ 8#usize 342297#i32 286988#i32 (-2437823)#i32 4108315#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h8
    as ⟨r8, h9⟩
  step with ntt_at_layer_0_round_spec B re _ 9#usize 3437287#i32 (-3342277)#i32 1735879#i32 203044#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h9
    as ⟨r9, h10⟩
  step with ntt_at_layer_0_round_spec B re _ 10#usize 2842341#i32 2691481#i32 (-2590150)#i32 1265009#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h10
    as ⟨r10, h11⟩
  step with ntt_at_layer_0_round_spec B re _ 11#usize 4055324#i32 1247620#i32 2486353#i32 1595974#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h11
    as ⟨r11, h12⟩
  step with ntt_at_layer_0_round_spec B re _ 12#usize (-3767016)#i32 1250494#i32 2635921#i32 (-3548272)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h12
    as ⟨r12, h13⟩
  step with ntt_at_layer_0_round_spec B re _ 13#usize (-2994039)#i32 1869119#i32 1903435#i32 (-1050970)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h13
    as ⟨r13, h14⟩
  step with ntt_at_layer_0_round_spec B re _ 14#usize (-1333058)#i32 1237275#i32 (-3318210)#i32 (-1430225)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h14
    as ⟨r14, h15⟩
  step with ntt_at_layer_0_round_spec B re _ 15#usize (-451100)#i32 1312455#i32 3306115#i32 (-1962642)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h15
    as ⟨r15, h16⟩
  step with ntt_at_layer_0_round_spec B re _ 16#usize (-1279661)#i32 1917081#i32 (-2546312)#i32 (-1374803)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h16
    as ⟨r16, h17⟩
  step with ntt_at_layer_0_round_spec B re _ 17#usize 1500165#i32 777191#i32 2235880#i32 3406031#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h17
    as ⟨r17, h18⟩
  step with ntt_at_layer_0_round_spec B re _ 18#usize (-542412)#i32 (-2831860)#i32 (-1671176)#i32 (-1846953)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h18
    as ⟨r18, h19⟩
  step with ntt_at_layer_0_round_spec B re _ 19#usize (-2584293)#i32 (-3724270)#i32 594136#i32 (-3776993)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h19
    as ⟨r19, h20⟩
  step with ntt_at_layer_0_round_spec B re _ 20#usize (-2013608)#i32 2432395#i32 2454455#i32 (-164721)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h20
    as ⟨r20, h21⟩
  step with ntt_at_layer_0_round_spec B re _ 21#usize 1957272#i32 3369112#i32 185531#i32 (-1207385)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h21
    as ⟨r21, h22⟩
  step with ntt_at_layer_0_round_spec B re _ 22#usize (-3183426)#i32 162844#i32 1616392#i32 3014001#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h22
    as ⟨r22, h23⟩
  step with ntt_at_layer_0_round_spec B re _ 23#usize 810149#i32 1652634#i32 (-3694233)#i32 (-1799107)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h23
    as ⟨r23, h24⟩
  step with ntt_at_layer_0_round_spec B re _ 24#usize (-3038916)#i32 3523897#i32 3866901#i32 269760#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h24
    as ⟨r24, h25⟩
  step with ntt_at_layer_0_round_spec B re _ 25#usize 2213111#i32 (-975884)#i32 1717735#i32 472078#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h25
    as ⟨r25, h26⟩
  step with ntt_at_layer_0_round_spec B re _ 26#usize (-426683)#i32 1723600#i32 (-1803090)#i32 1910376#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h26
    as ⟨r26, h27⟩
  step with ntt_at_layer_0_round_spec B re _ 27#usize (-1667432)#i32 (-1104333)#i32 (-260646)#i32 (-3833893)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h27
    as ⟨r27, h28⟩
  step with ntt_at_layer_0_round_spec B re _ 28#usize (-2939036)#i32 (-2235985)#i32 (-420899)#i32 (-2286327)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h28
    as ⟨r28, h29⟩
  step with ntt_at_layer_0_round_spec B re _ 29#usize 183443#i32 (-976891)#i32 1612842#i32 (-3545687)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h29
    as ⟨r29, h30⟩
  step with ntt_at_layer_0_round_spec B re _ 30#usize (-554416)#i32 3919660#i32 (-48306)#i32 (-1362209)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h30
    as ⟨r30, h31⟩
  step with ntt_at_layer_0_round_spec B re _ 31#usize 3937738#i32 1400424#i32 (-846154)#i32 1976782#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB h31
    as ⟨r31, h32⟩
  exact h32


/-! ## The whole NTT -/

theorem Part.done {s : ℕ} {B : ℤ} {re0 re : Units} (h : Part s 256 256 B re0 re) :
    (∀ n < 256, coeffQ re n = fwdLayer s (coeffQ re0) n) ∧ Bounded re (B + 6285312) :=
  ⟨fun n hn => ((h n hn).1 (Or.inl hn)).1,
    fun n hn => ⟨((h n hn).1 (Or.inl hn)).2.1, ((h n hn).1 (Or.inl hn)).2.2⟩⟩

/-- **The NTT of the portable code** (`simd::portable::ntt::ntt`) is the model's NTT (`nttZ`)
modulo `q`, coefficient by coefficient, for inputs in `[-B, B]` with `B + 8 · 6285312 < 2^31`;
the output lies in `[-(B + 8 · 6285312), B + 8 · 6285312]`. -/
theorem ntt_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB : B + 8 * 6285312 < 2 ^ 31) :
    simd.portable.ntt.ntt re ⦃ r =>
      (∀ n < 256, coeffQ r n = nttZ (coeffQ re) n) ∧ Bounded r (B + 8 * 6285312) ⦄ := by
  unfold simd.portable.ntt.ntt
  step with ntt_at_layer_7_spec B re hB0 (by omega) as ⟨r1, h1⟩
  obtain ⟨q1, b1⟩ := h1.done
  step with ntt_at_layer_6_spec _ r1 b1 (by omega) as ⟨r2, h2⟩
  obtain ⟨q2, b2⟩ := h2.done
  step with ntt_at_layer_5_spec _ r2 b2 (by omega) as ⟨r3, h3⟩
  obtain ⟨q3, b3⟩ := h3.done
  step with ntt_at_layer_4_spec _ r3 b3 (by omega) as ⟨r4, h4⟩
  obtain ⟨q4, b4⟩ := h4.done
  step with ntt_at_layer_3_spec _ r4 b4 (by omega) as ⟨r5, h5⟩
  obtain ⟨q5, b5⟩ := h5.done
  step with ntt_at_layer_2_spec _ r5 b5 (by omega) as ⟨r6, h6⟩
  obtain ⟨q6, b6⟩ := h6.done
  step with ntt_at_layer_1_spec _ r6 b6 (by omega) as ⟨r7, h7⟩
  obtain ⟨q7, b7⟩ := h7.done
  step with ntt_at_layer_0_spec _ r7 b7 (by omega) as ⟨r8, h8⟩
  obtain ⟨q8, b8⟩ := h8.done
  refine ⟨fun n hn => ?_, fun n hn => by have := b8 n hn; constructor <;> linarith [this.1, this.2]⟩
  have c1 : ∀ m < 256, coeffQ r1 m = fwdLayer 0 (coeffQ re) m := q1
  have c2 : ∀ m < 256, coeffQ r2 m = fwdLayer 1 (fwdLayer 0 (coeffQ re)) m := fun m hm => by
    rw [q2 m hm]; exact fwdLayer_congr 1 (by norm_num) c1 hm
  have c3 : ∀ m < 256, coeffQ r3 m = fwdLayer 2 (fwdLayer 1 (fwdLayer 0 (coeffQ re))) m :=
    fun m hm => by rw [q3 m hm]; exact fwdLayer_congr 2 (by norm_num) c2 hm
  have c4 : ∀ m < 256, coeffQ r4 m =
      fwdLayer 3 (fwdLayer 2 (fwdLayer 1 (fwdLayer 0 (coeffQ re)))) m :=
    fun m hm => by rw [q4 m hm]; exact fwdLayer_congr 3 (by norm_num) c3 hm
  have c5 : ∀ m < 256, coeffQ r5 m =
      fwdLayer 4 (fwdLayer 3 (fwdLayer 2 (fwdLayer 1 (fwdLayer 0 (coeffQ re))))) m :=
    fun m hm => by rw [q5 m hm]; exact fwdLayer_congr 4 (by norm_num) c4 hm
  have c6 : ∀ m < 256, coeffQ r6 m =
      fwdLayer 5 (fwdLayer 4 (fwdLayer 3 (fwdLayer 2 (fwdLayer 1 (fwdLayer 0 (coeffQ re)))))) m :=
    fun m hm => by rw [q6 m hm]; exact fwdLayer_congr 5 (by norm_num) c5 hm
  have c7 : ∀ m < 256, coeffQ r7 m = fwdLayer 6 (fwdLayer 5 (fwdLayer 4 (fwdLayer 3
      (fwdLayer 2 (fwdLayer 1 (fwdLayer 0 (coeffQ re))))))) m :=
    fun m hm => by rw [q7 m hm]; exact fwdLayer_congr 6 (by norm_num) c6 hm
  rw [q8 n hn]
  exact fwdLayer_congr 7 (by norm_num) c7 hn

end Bridge.MlDsa
