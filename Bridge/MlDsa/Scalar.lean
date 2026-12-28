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
  `t mod q`, as integers.

The build with overflow checks panics if an intermediate value does not fit in its type; the
bounds in the hypotheses are what rule that out.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Bridge.MlDsa
open libcrux_ml_dsa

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

end Bridge.MlDsa
