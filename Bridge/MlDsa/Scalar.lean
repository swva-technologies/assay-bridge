module

public import Translated.LibcruxMlDsa.Funs
import Mathlib.Tactic.LinearCombination

/-!
# The scalar arithmetic of `libcrux-ml-dsa`

The portable code keeps every coefficient in an `i32`. This file gives the value of each function
on one coefficient, as integers:

* `montgomery_reduce_element` takes an `i64` value `v` with `|v| ≤ 2^62` and returns `r` with
  `r · 2^32 = v - k · q` for some `|k| ≤ 2^31`, so `r ≡ v · 2^-32 (mod q)`;
* `power2round_element` takes `t` with `|t| < q` and returns FIPS 204's `Power2Round` of
  `t mod q`, as integers;
* `decompose_element` and `use_one_hint` take `r` with `|r| < q` and return `Decompose` and
  `UseHint` of `r mod q` (`decomposeHigh`, `decomposeLow`, `useOneHint`), for both values of `γ₂`.
  Division by `2γ₂` is a multiplication by a constant and a shift; `omega` checks that it rounds as
  `Decompose` does for every `r`;
* `compute_one_hint` returns `oneHint` of its arguments.

The build with overflow checks panics if an intermediate value does not fit in its type; the
bounds in the hypotheses are what rule that out.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Bridge.MlDsa
open libcrux_ml_dsa

/-- The bounds of `i32`, as numbers. -/
theorem i32_min : I32.min = -2147483648 := by simp [I32.min, I32.numBits]
theorem i32_max : I32.max = 2147483647 := by simp [I32.max, I32.numBits]

/-- `Int.bmod x 2^32` is `x - 2^32 t` for some `t`, in the range of an `i32`. -/
theorem bmod32_eq (x : ℤ) : ∃ t, Int.bmod x (2 ^ 32) = x - 2 ^ 32 * t ∧
    -2 ^ 31 ≤ x - 2 ^ 32 * t ∧ x - 2 ^ 32 * t < 2 ^ 31 := by
  have h1 := Int.le_bmod (x := x) (m := 2 ^ 32) (by norm_num)
  have h2 := Int.bmod_lt (x := x) (m := 2 ^ 32) (by norm_num)
  refine ⟨x / 2 ^ 32 + (if x % 2 ^ 32 < (2 ^ 32 + 1) / 2 then 0 else 1), ?_⟩
  have : Int.bmod x (2 ^ 32) =
      x - 2 ^ 32 * (x / 2 ^ 32 + (if x % 2 ^ 32 < (2 ^ 32 + 1) / 2 then 0 else 1)) := by
    rw [Int.bmod]; split <;> omega
  exact ⟨this, by omega, by omega⟩

/-- A value in the range of an `i32` is its own `Int.bmod`. -/
theorem bmod32_of_le {x : ℤ} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : Int.bmod x (2 ^ 32) = x := by
  obtain ⟨t, ht, h3, h4⟩ := bmod32_eq x
  have : t = 0 := by omega
  rw [ht, this]; ring

/-! ## Bit masks -/

theorem and_of_neg_one {x : Std.I32} (y : Std.I32) (hx : x.val = -1) : (x &&& y).val = y.val := by
  have : x.bv = BitVec.allOnes 32 := by
    apply BitVec.eq_of_toInt_eq
    rw [show x.bv.toInt = x.val from rfl, hx]; decide
  show (x.bv &&& y.bv).toInt = y.bv.toInt
  rw [this, BitVec.allOnes_and]

/-- `0 & y = 0`. -/
theorem and_of_zero {x : Std.I32} (y : Std.I32) (hx : x.val = 0) : (x &&& y).val = 0 := by
  have : x.bv = 0#32 := by
    apply BitVec.eq_of_toInt_eq
    rw [show x.bv.toInt = x.val from rfl, hx]; decide
  show (x.bv &&& y.bv).toInt = 0
  rw [this, BitVec.zero_and]; decide
/-- The sign mask `x >> 31` of an `i32`, and with it `(x >> 31) & m`: `m` if `x` is negative, else
`0`. -/
theorem sign_mask_and {x i : Std.I32} (m : Std.I32) (hi : i.val = x.val >>> 31) :
    (i &&& m).val = if x.val < 0 then m.val else 0 := by
  have b1 : -2147483648 ≤ x.val := by have := x.hmin; simpa [IScalarTy.numBits] using this
  have b2 : x.val < 2147483648 := by have := x.hmax; simpa [IScalarTy.numBits] using this
  rw [Int.shiftRight_eq_div_pow] at hi
  split
  · exact and_of_neg_one m (by rw [hi]; omega)
  · exact and_of_zero m (by rw [hi]; omega)

/-! ## Montgomery reduction -/

/-- The low `n` bits of a `u64`. -/
theorem get_n_least_significant_bits_spec (n : Std.U8) (v : Std.U64) (hn : n.val < 64) :
    simd.portable.arithmetic.get_n_least_significant_bits n v ⦃ r => r.val = v.val % 2 ^ n.val ⦄ := by
  unfold simd.portable.arithmetic.get_n_least_significant_bits
  step as ⟨i, i_post1, i_post⟩
  have hi : i.val = 2 ^ n.val := by
    rw [i_post1, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
    have : 2 ^ n.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hn
    simpa [U64.size, U64.numBits] using this
  step*
  · simp [hi]
  · rw [UScalar.val_and, i1_post, hi, Nat.and_two_pow_sub_one_eq_mod]

/-- The arithmetic of `montgomery_reduce_element`: with `k` the signed low 32 bits of
`(v mod 2^32) · 58728449`, where `58728449 = q⁻¹ mod 2^32`, the high halves of `v` and `k · q`
differ by `(v - k · q) / 2^32`. -/
theorem montgomery_arith (v k : ℤ) (h1 : -(2 ^ 62) ≤ v) (h2 : v ≤ 2 ^ 62)
    (hk : k = Int.bmod ((v % 2 ^ 32) * 58728449 % 2 ^ 32) (2 ^ 32)) :
    -2 ^ 31 ≤ k ∧ k < 2 ^ 31 ∧
    -(2 ^ 31) ≤ v / 2 ^ 32 - k * 8380417 / 2 ^ 32 ∧ v / 2 ^ 32 - k * 8380417 / 2 ^ 32 < 2 ^ 31 ∧
    (v / 2 ^ 32 - k * 8380417 / 2 ^ 32) * 2 ^ 32 = v - k * 8380417 ∧
    -(2 ^ 62) ≤ k * 8380417 ∧ k * 8380417 < 2 ^ 62 ∧
    -2 ^ 31 ≤ k * 8380417 / 2 ^ 32 ∧ k * 8380417 / 2 ^ 32 < 2 ^ 31 ∧
    -2 ^ 31 ≤ v / 2 ^ 32 ∧ v / 2 ^ 32 < 2 ^ 31 := by
  obtain ⟨n, hn, hn1, hn2⟩ := bmod32_eq ((v % 2 ^ 32) * 58728449 % 2 ^ 32)
  rw [hn] at hk
  have hm := Int.emod_add_mul_ediv ((v % 2 ^ 32) * 58728449) (2 ^ 32)
  have hv := Int.emod_add_mul_ediv v (2 ^ 32)
  have hdiff : v - k * 8380417 = 2 ^ 32 *
      (v / 2 ^ 32 - 114592 * (v % 2 ^ 32) + 8380417 * ((v % 2 ^ 32) * 58728449 / 2 ^ 32)
        + 8380417 * n) := by
    rw [hk]; linear_combination (-8380417 : ℤ) * hm - hv
  have hkb1 : -2 ^ 31 ≤ k := by omega
  have hkb2 : k < 2 ^ 31 := by omega
  have hP1 : -(2 ^ 31 * 8380417) ≤ k * 8380417 := by omega
  have hP2 : k * 8380417 < 2 ^ 31 * 8380417 := by omega
  obtain ⟨M, hM⟩ : ∃ M, v - k * 8380417 = 2 ^ 32 * M := ⟨_, hdiff⟩
  have hq := Int.emod_add_mul_ediv (k * 8380417) (2 ^ 32)
  have hq1 := Int.emod_nonneg (k * 8380417) (b := 2 ^ 32) (by norm_num)
  have hq2 := Int.emod_lt_of_pos (k * 8380417) (b := 2 ^ 32) (by norm_num)
  have hv1 := Int.emod_nonneg v (b := 2 ^ 32) (by norm_num)
  have hv2 := Int.emod_lt_of_pos v (b := 2 ^ 32) (by norm_num)
  clear hn hk hm hdiff hn1 hn2
  generalize k * 8380417 = P at *
  generalize v / 2 ^ 32 = H at *
  generalize v % 2 ^ 32 = R at *
  generalize P / 2 ^ 32 = D at *
  generalize P % 2 ^ 32 = E at *
  omega
/-- **Montgomery reduction.** For `|v| ≤ 2^62`, `montgomery_reduce_element v` returns `r` with
`r · 2^32 = v - k · q` for some `|k| ≤ 2^31`. -/
theorem montgomery_reduce_spec (v : Std.I64) (h1 : -(2 ^ 62) ≤ v.val) (h2 : v.val ≤ 2 ^ 62) :
    simd.portable.arithmetic.montgomery_reduce_element v ⦃ r =>
      ∃ k : ℤ, r.val * 2 ^ 32 = v.val - k * 8380417 ∧ -2 ^ 31 ≤ k ∧ k < 2 ^ 31 ⦄ := by
  unfold simd.portable.arithmetic.montgomery_reduce_element
  simp only [simd.portable.arithmetic.MONTGOMERY_SHIFT, simd.traits.FIELD_MODULUS,
    simd.traits.INVERSE_OF_MODULUS_MOD_MONTGOMERY_R]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
    montgomery_arith v.val _ h1 h2 rfl
  step as ⟨i, hi⟩
  step with get_n_least_significant_bits_spec as ⟨i1, hi1⟩
  step as ⟨t, ht⟩
  step with get_n_least_significant_bits_spec as ⟨i2, hi2⟩
  have e1 : (i1.val : ℤ) = v.val % 2 ^ 32 := by
    rw [hi1, hi, IScalar.hcast_val_eq]
    simp only [UScalarTy.numBits]
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    exact Int.emod_emod_of_dvd _ (by norm_num)
  have e2 : (i2.val : ℤ) = v.val % 2 ^ 32 * 58728449 % 2 ^ 32 := by
    rw [hi2, ht]; push_cast; rw [e1]; norm_num
  step*
  all_goals
    have ek : k.val = Int.bmod (v.val % 2 ^ 32 * 58728449 % 2 ^ 32) (2 ^ 32) := by
      rw [k_post, UScalar.hcast_val_eq, e2]; rfl
    have ekq : k_times_modulus.val = k.val * 8380417 := by
      rw [k_times_modulus_post, i3_post, i4_post, IScalar.val_mod_pow_greater_numBits _ _ (by simp),
        IScalar.val_mod_pow_greater_numBits _ _ (by simp)]; rfl
    have ec : c.val = k.val * 8380417 / 2 ^ 32 := by
      rw [c_post, IScalar.cast_val_eq, i5_post, ekq, Int.shiftRight_eq_div_pow]
      simp only [IScalarTy.numBits]
      exact bmod32_of_le (by rw [ek]; exact a8) (by rw [ek]; exact a9)
    have evh : value_high.val = v.val / 2 ^ 32 := by
      rw [value_high_post, IScalar.cast_val_eq, i6_post, Int.shiftRight_eq_div_pow]
      simp only [IScalarTy.numBits]
      exact bmod32_of_le a10 a11
    rw [← ek] at a1 a2 a3 a4 a5 a6 a7 a8 a9
  · rw [ec, evh, i32_min]; omega
  · rw [ec, evh, i32_max]; omega
  · exact ⟨k.val, by rw [r_post, ec, evh, a5], a1, a2⟩

/-! ## Power2Round -/

/-- **Power2Round** on one coefficient `t` with `|t| < q`: with `r = t mod q`, the high part is
`⌊(r + 4095) / 2^13⌋` and the low part `r - 2^13` times it. -/
theorem power2round_element_spec (t : Std.I32) (h1 : -8380417 < t.val) (h2 : t.val < 8380417) :
    simd.portable.arithmetic.power2round_element t ⦃ r =>
      r.2.val = (t.val % 8380417 + 4095) / 8192 ∧
      r.1.val = t.val % 8380417 - 8192 * ((t.val % 8380417 + 4095) / 8192) ⦄ := by
  unfold simd.portable.arithmetic.power2round_element
  simp only [simd.traits.FIELD_MODULUS, constants.BITS_IN_LOWER_PART_OF_T]
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  rw [sign_mask_and _ hi] at hi1
  have hm : (8380417#i32).val = 8380417 := rfl
  have e : i1.val = t.val % 8380417 - t.val := by
    rw [hi1, hm]; split <;> omega
  have hb := Int.emod_nonneg t.val (b := 8380417) (by norm_num)
  have hb' := Int.emod_lt_of_pos t.val (b := 8380417) (by norm_num)
  step as ⟨t1, ht1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3, _⟩
  step as ⟨i4, hi4x, hi4⟩
  have e4 : i4.val = 4096 := by
    rw [hi4x, hi3]; norm_num [I32.size, I32.numBits, Int.shiftLeft_eq]
  step as ⟨i5, hi5⟩
  step as ⟨t11, ht11, _⟩
  have e11 : t11.val = (t.val % 8380417 + 4095) / 8192 := by
    rw [ht11, Int.shiftRight_eq_div_pow, hi5, e4, hi2, ht1, e]; norm_num; omega
  step as ⟨i6, hi6, _⟩
  have e6 : i6.val = t11.val * 8192 := by
    rw [hi6, Int.shiftLeft_eq, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits]]
    exact bmod32_of_le (by omega) (by omega)
  step*

/-! ## Decompose and the hints -/

theorem toInt_of_toNat_lt {b : BitVec 32} (h : b.toNat < 2 ^ 31) : b.toInt = b.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; simp; omega

/-- A 32-bit vector with a nonnegative signed value has it as its unsigned value. -/
theorem toNat_of_toInt_nonneg {b : BitVec 32} (h : 0 ≤ b.toInt) : (b.toNat : ℤ) = b.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at *
  split at * <;> omega

/-- `x & 15` of a nonnegative `i32` is `x mod 16`. -/
theorem and_15 (x : Std.I32) (h : 0 ≤ x.val) : (x &&& 15#i32).val = x.val % 16 := by
  have hx : (x.bv.toNat : ℤ) = x.val := toNat_of_toInt_nonneg h
  change (x.bv &&& (15#32 : BitVec 32)).toInt = x.val % 16
  have e : (x.bv &&& (15#32 : BitVec 32)).toNat = x.bv.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [toInt_of_toNat_lt (by rw [e]; omega), e]
  push_cast; rw [hx]

/-- `(x ^ 0) & x = x`. -/
theorem xor_zero_and (x y : Std.I32) (hy : y.val = 0) : ((x ^^^ y) &&& x).val = x.val := by
  have : y.bv = 0#32 := BitVec.eq_of_toInt_eq (by rw [show y.bv.toInt = y.val from rfl, hy]; decide)
  show ((x.bv ^^^ y.bv) &&& x.bv).toInt = x.bv.toInt
  rw [this, BitVec.xor_zero, BitVec.and_self]

/-- `(x ^ -1) & x = 0`. -/
theorem xor_neg_one_and (x y : Std.I32) (hy : y.val = -1) : ((x ^^^ y) &&& x).val = 0 := by
  have : y.bv = BitVec.allOnes 32 :=
    BitVec.eq_of_toInt_eq (by rw [show y.bv.toInt = y.val from rfl, hy]; decide)
  show ((x.bv ^^^ y.bv) &&& x.bv).toInt = 0
  rw [this, BitVec.xor_allOnes, BitVec.and_comm, BitVec.and_not_self]; decide



/-- The high part of FIPS 204's `Decompose` of `R ∈ [0, q)` with `γ₂ = g`, as an integer. -/
def decomposeHigh (g R : ℤ) : ℤ :=
  if 2 * g * (if R % (2 * g) ≤ g then R / (2 * g) else R / (2 * g) + 1) = 8380416 then 0
  else if R % (2 * g) ≤ g then R / (2 * g) else R / (2 * g) + 1

/-- The low part of FIPS 204's `Decompose` of `R ∈ [0, q)` with `γ₂ = g`, as an integer. -/
def decomposeLow (g R : ℤ) : ℤ :=
  if R - decomposeHigh g R * (2 * g) > 4190208 then R - decomposeHigh g R * (2 * g) - 8380417
  else R - decomposeHigh g R * (2 * g)

/-- The bounds of `decomposeHigh` that keep `decompose_element` from overflowing. -/
theorem decomposeHigh_bounds {g R : ℤ} (hg : g = 95232 ∨ g = 261888) (h0 : 0 ≤ R)
    (h1 : R < 8380417) :
    0 ≤ decomposeHigh g R ∧ 2 * g * decomposeHigh g R ≤ 8380416 - 2 * g ∧
      -g ≤ R - decomposeHigh g R * (2 * g) ∧ R - decomposeHigh g R * (2 * g) < 8380417 := by
  unfold decomposeHigh
  rcases hg with rfl | rfl <;> split_ifs <;> omega

/-- **Decompose** on one coefficient `r` with `|r| < q`, for both values of `γ₂`. -/
theorem decompose_element_spec (gamma2 r : Std.I32)
    (hg : gamma2.val = 95232 ∨ gamma2.val = 261888)
    (h1 : -8380417 < r.val) (h2 : r.val < 8380417) :
    simd.portable.arithmetic.decompose_element gamma2 r ⦃ p =>
      p.2.val = decomposeHigh gamma2.val (r.val % 8380417) ∧
      p.1.val = decomposeLow gamma2.val (r.val % 8380417) ⦄ := by
  unfold simd.portable.arithmetic.decompose_element
  simp only [simd.traits.FIELD_MODULUS]
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  rw [sign_mask_and _ hi] at hi1
  have hm : (8380417#i32).val = 8380417 := rfl
  have e : i1.val = r.val % 8380417 - r.val := by
    rw [hi1, hm]; split <;> omega
  have hb := Int.emod_nonneg r.val (b := 8380417) (by norm_num)
  have hb' := Int.emod_lt_of_pos r.val (b := 8380417) (by norm_num)
  step as ⟨r1, hr1⟩
  step as ⟨i2, hi2⟩
  step as ⟨c, hc, _⟩
  have ec : c.val = (r.val % 8380417 + 127) / 128 := by
    rw [hc, Int.shiftRight_eq_div_pow, hi2, hr1, e]; norm_num
  rcases hg with hg | hg
  · have : gamma2 = 95232#i32 := by rw [IScalar.eq_equiv]; exact hg
    subst this
    split
    · simp only [core.hint.black_box]
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4, _⟩
      step as ⟨i5, hi5⟩
      step as ⟨res, hres, _⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7, _⟩
      step as ⟨i9, _, hi9⟩
      have e9 : i9 = res ^^^ i7 := by rw [IScalar.eq_equiv_bv_eq, hi9]; rfl
      subst e9
      have e4 : i4.val = 2 ^ 23 := by rw [hi4]; norm_num [I32.size, I32.numBits, Int.shiftLeft_eq]
      have eres : res.val = if r.val % 8380417 % 190464 ≤ 95232 then r.val % 8380417 / 190464
          else r.val % 8380417 / 190464 + 1 := by
        rw [hres, Int.shiftRight_eq_div_pow, hi5, hi3, e4, ec]
        generalize r.val % 8380417 = R at *
        split <;> omega
      have e11 : ((res ^^^ i7) &&& res).val = decomposeHigh 95232 (r.val % 8380417) := by
        have : 0 ≤ res.val ∧ res.val ≤ 44 := by
          rw [eres]; generalize r.val % 8380417 = R at *; split <;> omega
        rw [Int.shiftRight_eq_div_pow, hi6] at hi7
        unfold decomposeHigh
        by_cases h44 : res.val = 44
        · rw [xor_neg_one_and _ _ (by rw [hi7, h44]; norm_num)]
          rw [eres] at h44; generalize r.val % 8380417 = R at *
          split <;> split at h44 <;> omega
        · rw [xor_zero_and _ _ (by rw [hi7]; omega), eres]
          rw [eres] at h44; generalize r.val % 8380417 = R at *
          split <;> split <;> omega
      have hH := decomposeHigh_bounds (Or.inl rfl) hb hb'
      step*
      all_goals
        have : (95232#i32).val = 95232 := rfl
        simp only [e11, this, i32_min, i32_max] at *
        rw [sign_mask_and _ i7_post] at i8_post
        simp only [i4_post] at i5_post
        norm_num at i5_post
        rw [hm] at i8_post
        rw [alpha_post] at i3_post
        try simp only [true_and]
        try unfold decomposeLow
        generalize decomposeHigh 95232 (r.val % 8380417) = H at *
      all_goals
        by_cases h6 : i6.val < 0 <;> simp only [h6, ite_true, ite_false] at i8_post
        all_goals (try split_ifs) <;> omega
    · rename_i h; exact absurd h (by decide)
    · rename_i h1 h2; exact absurd rfl h1
  · have : gamma2 = 261888#i32 := by rw [IScalar.eq_equiv]; exact hg
    subst this
    split
    · rename_i h; exact absurd h (by decide)
    · step as ⟨i3, hi3⟩
      step as ⟨i4, hi4, _⟩
      step as ⟨i5, hi5⟩
      step as ⟨res, hres, _⟩
      have e4 : i4.val = 2 ^ 21 := by rw [hi4]; norm_num [I32.size, I32.numBits, Int.shiftLeft_eq]
      have eres : res.val = if r.val % 8380417 % 523776 ≤ 261888 then r.val % 8380417 / 523776
          else r.val % 8380417 / 523776 + 1 := by
        rw [hres, Int.shiftRight_eq_div_pow, hi5, hi3, e4, ec]
        generalize r.val % 8380417 = R at *
        split <;> omega
      have e11 : (res &&& 15#i32).val = decomposeHigh 261888 (r.val % 8380417) := by
        have : 0 ≤ res.val := by
          rw [eres]; generalize r.val % 8380417 = R at *; split <;> omega
        rw [and_15 _ this, eres]
        unfold decomposeHigh
        generalize r.val % 8380417 = R at *
        split_ifs <;> omega
      have hH := decomposeHigh_bounds (Or.inr rfl) hb hb'
      step*
      all_goals
        have : (261888#i32).val = 261888 := rfl
        simp only [e11, this, i32_min, i32_max] at *
        rw [sign_mask_and _ i7_post] at i8_post
        simp only [i4_post] at i5_post
        norm_num at i5_post
        rw [hm] at i8_post
        rw [alpha_post] at i3_post
        try simp only [true_and]
        try unfold decomposeLow
        generalize decomposeHigh 261888 (r.val % 8380417) = H at *
      all_goals
        by_cases h6 : i6.val < 0 <;> simp only [h6, ite_true, ite_false] at i8_post
        all_goals (try split_ifs) <;> omega
    · rename_i h1 h2; exact absurd rfl h2

/-- The hint bit of a coefficient, as `compute_one_hint` computes it from the low part `low` of the
commitment minus `c·s₂` and the high part of the next one. -/
def oneHint (low high g : ℤ) : ℤ :=
  if low > g ∨ low < -g ∨ (low = -g ∧ high ≠ 0) then 1 else 0

/-- The hint bit of one coefficient. -/
theorem compute_one_hint_spec (low high gamma2 : Std.I32) (hg : 0 ≤ gamma2.val) :
    simd.portable.arithmetic.compute_one_hint low high gamma2 ⦃ r =>
      r.val = oneHint low.val high.val gamma2.val ⦄ := by
  unfold simd.portable.arithmetic.compute_one_hint oneHint
  step*
  all_goals (split_ifs <;> simp_all)
  scalar_tac

/-- `UseHint` on one coefficient (FIPS 204, Algorithm 40), as integers. -/
def useOneHint (g R h : ℤ) : ℤ :=
  if h = 0 then decomposeHigh g R
  else if decomposeLow g R > 0 then
    (decomposeHigh g R + 1) % (8380416 / (2 * g))
  else (decomposeHigh g R - 1) % (8380416 / (2 * g))

/-- **UseHint** on one coefficient `r` with `|r| < q` and a hint bit, for both values of `γ₂`. -/
theorem use_one_hint_spec (gamma2 r hint : Std.I32)
    (hg : gamma2.val = 95232 ∨ gamma2.val = 261888)
    (h1 : -8380417 < r.val) (h2 : r.val < 8380417) (hh : hint.val = 0 ∨ hint.val = 1) :
    simd.portable.arithmetic.use_one_hint gamma2 r hint ⦃ x =>
      x.val = useOneHint gamma2.val (r.val % 8380417) hint.val ⦄ := by
  unfold simd.portable.arithmetic.use_one_hint
  step with decompose_element_spec as ⟨r0, r1, hr1, hr0⟩
  have hb := Int.emod_nonneg r.val (b := 8380417) (by norm_num)
  have hb' := Int.emod_lt_of_pos r.val (b := 8380417) (by norm_num)
  have hH := decomposeHigh_bounds hg hb hb'
  unfold useOneHint
  rw [← hr1, ← hr0]
  by_cases hz : hint = 0#i32
  · have : hint.val = 0 := by rw [hz]; rfl
    simp only [hz, ↓reduceIte]
    step*
  have hz' : hint.val = 1 := by
    rcases hh with hh | hh
    · exact absurd (by rw [IScalar.eq_equiv]; exact hh) hz
    · exact hh
  simp only [hz, ↓reduceIte, hz']
  rcases hg with hg | hg
  · have : gamma2 = 95232#i32 := by rw [IScalar.eq_equiv]; exact hg
    subst this
    split
    · rw [hg] at hH
      split_ifs <;> step*
    · rename_i h; exact absurd h (by decide)
    · rename_i h1 h2; exact absurd rfl h1
  · have : gamma2 = 261888#i32 := by rw [IScalar.eq_equiv]; exact hg
    subst this
    split
    · rename_i h; exact absurd h (by decide)
    · rw [hg] at hH hr0 hr1
      have hp : (r0 > 0#i32) ↔ r0.val > 0 := by
        constructor <;> intro h <;> scalar_tac
      by_cases hpos : r0.val > 0
      · simp only [hp.2 hpos, ↓reduceIte, hpos, hg]
        step as ⟨i, hi⟩
        norm_num
        rw [and_15 _ (by omega), hi, hz']
      · simp only [mt hp.1 hpos, ↓reduceIte, hpos, hg]
        step as ⟨i, hi⟩
        norm_num
        by_cases h0 : r1.val = 0
        · rw [and_of_neg_one _ (by omega), h0]; rfl
        · rw [and_15 _ (by omega), hi, hz']
    · rename_i h1 h2; exact absurd rfl h2

end Bridge.MlDsa
