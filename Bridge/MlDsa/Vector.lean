module

public import Bridge.MlDsa.Scalar
public import Bridge.Refine.Loop

/-!
# The SIMD units of `libcrux-ml-dsa`

The portable code keeps a polynomial in 32 units of eight `i32` coefficients. The operations on a
unit loop over its eight lanes; `lanes8_spec` turns such a loop into a statement about every lane,
from one about a single iteration. A Montgomery product is described by `MontOf`, which gives it
modulo `q` (`MontOf.zmod`) and bounds it for a twiddle in `[-(q-1)/2, (q-1)/2]` (`MontOf.bound`).
`simd_unit_ntt_step_spec` is one butterfly of the NTT inside a unit.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa
open libcrux_ml_dsa

/-- The portable SIMD unit: eight coefficients as `i32` values. -/
abbrev SU := simd.portable.vector_type.Coefficients

/-- **Loop rule for the eight lanes of a unit.** -/
theorem lanes8_spec (body : core.ops.range.Range Usize × Array Std.I32 8#usize →
      Result (ControlFlow (core.ops.range.Range Usize × Array Std.I32 8#usize) (Array Std.I32 8#usize)))
    (P : ℕ → Std.I32 → Std.I32 → Prop) (v0 : Array Std.I32 8#usize)
    (hdone : ∀ (i : Usize) (v : Array Std.I32 8#usize), ¬ i.val < 8 → body (⟨i, 8#usize⟩, v) = ok (done v))
    (hstep : ∀ (i : Usize) (v : Array Std.I32 8#usize), i.val < 8 → v[i.val]! = v0[i.val]! →
      body (⟨i, 8#usize⟩, v) ⦃ r =>
      ∃ (i' : Usize) (y : Std.I32), i'.val = i.val + 1 ∧ P i.val (v[i.val]!) y ∧
        r = cont (⟨i', 8#usize⟩, v.set i y) ⦄) :
    loop body (⟨0#usize, 8#usize⟩, v0) ⦃ w => ∀ j < 8, P j (v0[j]!) (w[j]!) ⦄ := by
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.«end» = 8#usize ∧ x.1.start.val ≤ 8 ∧
      (∀ j < x.1.start.val, P j (v0[j]!) (x.2[j]!)) ∧
      (∀ j, x.1.start.val ≤ j → x.2[j]! = v0[j]!))
  · rintro ⟨⟨i, e'⟩, v⟩ ⟨rfl, hi, hP, hsame⟩
    dsimp only at hi hP hsame ⊢
    by_cases h : i.val < 8
    · apply WP.spec_mono (hstep i v h (hsame _ le_rfl))
      rintro r ⟨i', y, hi', hy, rfl⟩
      dsimp only
      refine ⟨⟨rfl, by omega, ?_, ?_⟩, by omega⟩
      · intro j hj
        by_cases hji : j = i.val
        · subst hji
          rw [hsame _ le_rfl] at hy
          simpa [Array.getElem!_Nat_set_eq, h] using hy
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hji)]
          exact hP j (by omega)
      · intro j hj
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
        exact hsame j (by omega)
    · rw [hdone i v h, WP.spec_ok]
      intro j hj; exact hP j (by omega)
  · exact ⟨rfl, by simp, by simp, by simp⟩

/-- The slice of a unit's array has length 8. -/
theorem len_to_slice8 (a : Array Std.I32 8#usize) : Slice.len (Array.to_slice a) = 8#usize := by
  simp [Slice.len, Array.to_slice]; rfl

/-- One iteration of a lane loop: rewrite the iterator, then run the body. -/
macro "lane_step" h:term : tactic => `(tactic| (
  obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 8#usize (by simpa using $h)
  simp only [hn]
  step*
  all_goals first
    | (subst_vars; refine ⟨_, _, hi', ?_, rfl⟩; simp_all)
    | simp_all))

/-- Lane-wise addition. -/
theorem add_spec (a b : SU) (h : ∀ j < 8, I32.min ≤ (a.values[j]!).val + (b.values[j]!).val ∧
      (a.values[j]!).val + (b.values[j]!).val ≤ I32.max) :
    simd.portable.arithmetic.add a b ⦃ c => ∀ j < 8,
      (c.values[j]!).val = (a.values[j]!).val + (b.values[j]!).val ⦄ := by
  unfold simd.portable.arithmetic.add simd.portable.arithmetic.add_loop
  simp only [lift, bind_ok, len_to_slice8]
  refine WP.spec_bind (lanes8_spec (fun x => simd.portable.arithmetic.add_loop.body b x.1 x.2)
    (fun j x y => y.val = x.val + (b.values[j]!).val) a.values ?_ ?_)
    (fun w hw => by simpa using hw)
  · intro i v hi
    simp [simd.portable.arithmetic.add_loop.body, Bridge.Refine.next_of_not_lt i 8#usize (by simpa using hi)]
  · intro i v hi hv
    have := h i.val hi
    simp only [simd.portable.arithmetic.add_loop.body]
    lane_step hi

/-- Lane-wise subtraction. -/
theorem subtract_spec (a b : SU) (h : ∀ j < 8, I32.min ≤ (a.values[j]!).val - (b.values[j]!).val ∧
      (a.values[j]!).val - (b.values[j]!).val ≤ I32.max) :
    simd.portable.arithmetic.subtract a b ⦃ c => ∀ j < 8,
      (c.values[j]!).val = (a.values[j]!).val - (b.values[j]!).val ⦄ := by
  unfold simd.portable.arithmetic.subtract simd.portable.arithmetic.subtract_loop
  simp only [lift, bind_ok, len_to_slice8]
  refine WP.spec_bind (lanes8_spec (fun x => simd.portable.arithmetic.subtract_loop.body b x.1 x.2)
    (fun j x y => y.val = x.val - (b.values[j]!).val) a.values ?_ ?_)
    (fun w hw => by simpa using hw)
  · intro i v hi
    simp [simd.portable.arithmetic.subtract_loop.body, Bridge.Refine.next_of_not_lt i 8#usize (by simpa using hi)]
  · intro i v hi hv
    have := h i.val hi
    simp only [simd.portable.arithmetic.subtract_loop.body]
    lane_step hi

/-- `y` is a Montgomery reduction of `x`: `y · 2^32 = x - k q` with `|k| ≤ 2^31`. -/
def MontOf (y x : ℤ) : Prop := ∃ k : ℤ, y * 2 ^ 32 = x - k * 8380417 ∧ -2 ^ 31 ≤ k ∧ k < 2 ^ 31

/-- A Montgomery reduction is `x · 2^-32` modulo `q`. -/
theorem MontOf.zmod {y x : ℤ} (h : MontOf y x) : (y : ZMod 8380417) = x * 8265825 := by
  obtain ⟨k, hk, -, -⟩ := h
  have : ((y * 2 ^ 32 : ℤ) : ZMod 8380417) = ((x - k * 8380417 : ℤ) : ZMod 8380417) := by rw [hk]
  push_cast at this
  have hq : ((8380417 : ℤ) : ZMod 8380417) = 0 := by decide
  push_cast at hq
  rw [hq, mul_zero, sub_zero] at this
  have h1 : (4193792 : ZMod 8380417) * 8265825 = 1 := by decide
  rw [← this, mul_assoc, h1, mul_one]

/-- The product of two `i32` values, Montgomery-reduced. -/
theorem montgomery_multiply_fe_by_fer_spec (fe fer : Std.I32) :
    simd.portable.arithmetic.montgomery_multiply_fe_by_fer fe fer ⦃ r =>
      MontOf r.val (fe.val * fer.val) ⦄ := by
  unfold simd.portable.arithmetic.montgomery_multiply_fe_by_fer
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e1 : i.val = fe.val := by rw [hi, IScalar.val_mod_pow_greater_numBits _ _ (by simp)]
  have e2 : i1.val = fer.val := by rw [hi1, IScalar.val_mod_pow_greater_numBits _ _ (by simp)]
  have b1 := fe.hBounds; have b2 := fer.hBounds
  simp only [IScalarTy.numBits] at b1 b2
  norm_num at b1 b2
  obtain ⟨b1l, b1h⟩ := b1; obtain ⟨b2l, b2h⟩ := b2
  have hp1 : -(2 ^ 31) * 2 ^ 31 ≤ fe.val * fer.val := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ fe.val + 2 ^ 31 by omega) (show (0:ℤ) ≤ 2 ^ 31 - fer.val by omega),
      mul_nonneg (show (0:ℤ) ≤ 2 ^ 31 - fe.val by omega) (show (0:ℤ) ≤ fer.val + 2 ^ 31 by omega)]
  have hp2 : fe.val * fer.val ≤ 2 ^ 31 * 2 ^ 31 := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ fe.val + 2 ^ 31 by omega) (show (0:ℤ) ≤ fer.val + 2 ^ 31 by omega),
      mul_nonneg (show (0:ℤ) ≤ 2 ^ 31 - fe.val by omega) (show (0:ℤ) ≤ 2 ^ 31 - fer.val by omega)]
  step as ⟨i2, hi2⟩
  have e3 : i2.val = fe.val * fer.val := by rw [hi2, e1, e2]
  step with montgomery_reduce_spec i2 (by omega) (by omega) as ⟨r, k, hk, hk1, hk2⟩
  rw [e3] at hk
  exact ⟨k, hk, hk1, hk2⟩

/-- A Montgomery product with a twiddle `|ζ| ≤ (q-1)/2` stays within `6285312`. -/
theorem MontOf.bound {t b z : ℤ} (h : MontOf t (b * z)) (hb1 : -2 ^ 31 ≤ b) (hb2 : b < 2 ^ 31)
    (hz1 : -4190208 ≤ z) (hz2 : z ≤ 4190208) : -6285312 ≤ t ∧ t ≤ 6285312 := by
  obtain ⟨k, hk, hk1, hk2⟩ := h
  have p1 : b * z ≤ 2 ^ 31 * 4190208 := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ b + 2 ^ 31 by omega) (show (0:ℤ) ≤ 4190208 - z by omega),
      mul_nonneg (show (0:ℤ) ≤ 2 ^ 31 - b by omega) (show (0:ℤ) ≤ z + 4190208 by omega)]
  have p2 : -(2 ^ 31 * 4190208) ≤ b * z := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ b + 2 ^ 31 by omega) (show (0:ℤ) ≤ z + 4190208 by omega),
      mul_nonneg (show (0:ℤ) ≤ 2 ^ 31 - b by omega) (show (0:ℤ) ≤ 4190208 - z by omega)]
  omega

/-- The inlined form of `montgomery_multiply_fe_by_fer` inside a bind. -/
theorem montgomery_multiply_fe_by_fer_bind {β : Type} (x c : Std.I32) (k : Std.I32 → Result β) :
    Std.bind (lift (IScalar.cast IScalarTy.I64 x)) (fun i2 =>
      Std.bind (lift (IScalar.cast IScalarTy.I64 c)) (fun i3 =>
      Std.bind (i2 * i3) (fun i4 =>
      Std.bind (simd.portable.arithmetic.montgomery_reduce_element i4) k))) =
    Std.bind (simd.portable.arithmetic.montgomery_multiply_fe_by_fer x c) k := by
  simp only [simd.portable.arithmetic.montgomery_multiply_fe_by_fer, Std.bind_assoc]

/-- Lane-wise Montgomery product with a constant. -/
theorem montgomery_multiply_by_constant_spec (a : SU) (c : Std.I32) :
    simd.portable.arithmetic.montgomery_multiply_by_constant a c ⦃ r => ∀ j < 8,
      MontOf (r.values[j]!).val ((a.values[j]!).val * c.val) ⦄ := by
  unfold simd.portable.arithmetic.montgomery_multiply_by_constant
    simd.portable.arithmetic.montgomery_multiply_by_constant_loop
  simp only [lift, bind_ok, len_to_slice8]
  refine WP.spec_bind (lanes8_spec
    (fun x => simd.portable.arithmetic.montgomery_multiply_by_constant_loop.body c x.1 x.2)
    (fun _ x y => MontOf y.val (x.val * c.val)) a.values ?_ ?_)
    (fun w hw => by simpa using hw)
  · intro i v hi
    simp [simd.portable.arithmetic.montgomery_multiply_by_constant_loop.body,
      Bridge.Refine.next_of_not_lt i 8#usize (by simpa using hi)]
  · intro i v hi _
    simp only [simd.portable.arithmetic.montgomery_multiply_by_constant_loop.body]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 8#usize (by simpa using hi)
    simp only [hn]
    step as ⟨x, hx⟩
    rw [montgomery_multiply_fe_by_fer_bind]
    step with montgomery_multiply_fe_by_fer_spec as ⟨y, hy⟩
    step*
    subst_vars
    refine ⟨_, _, hi', ?_, rfl⟩
    have hl : (↑v : List Std.I32).length = 8 := v.property
    simpa [List.getElem?_eq_getElem (show i.val < (↑v : List Std.I32).length by omega)] using hy

/-- **One butterfly inside a unit**, lanes `index` and `index + step`. -/
theorem simd_unit_ntt_step_spec (u : SU) (zeta : Std.I32) (index step : Std.Usize)
    (hs : 0 < step.val) (hi : index.val + step.val < 8)
    (hz1 : -4190208 ≤ zeta.val) (hz2 : zeta.val ≤ 4190208)
    (ha1 : -2 ^ 31 + 6285312 ≤ (u.values[index.val]!).val)
    (ha2 : (u.values[index.val]!).val < 2 ^ 31 - 6285312) :
    simd.portable.ntt.simd_unit_ntt_step u zeta index step ⦃ r => ∃ t : ℤ,
      MontOf t ((u.values[index.val + step.val]!).val * zeta.val) ∧
      (r.values[index.val]!).val = (u.values[index.val]!).val + t ∧
      (r.values[index.val + step.val]!).val = (u.values[index.val]!).val - t ∧
      ∀ j, j ≠ index.val → j ≠ index.val + step.val → r.values[j]! = u.values[j]! ⦄ := by
  unfold simd.portable.ntt.simd_unit_ntt_step
  have hl : (↑u.values : List Std.I32).length = 8 := u.values.property
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  step with montgomery_multiply_fe_by_fer_spec as ⟨t, ht⟩
  have tb := ht.bound (by have := b.hBounds; simp only [IScalarTy.numBits] at this; norm_num at this; omega)
    (by have := b.hBounds; simp only [IScalarTy.numBits] at this; norm_num at this; omega) hz1 hz2
  step as ⟨a, ha⟩
  have ea : a.val = (u.values[index.val]!).val := by
    rw [ha]; simp [List.getElem?_eq_getElem (show index.val < (↑u.values : List Std.I32).length by omega)]
  have eb : b.val = (u.values[index.val + step.val]!).val := by
    rw [hb, ← hi]; simp [List.getElem?_eq_getElem (show i.val < (↑u.values : List Std.I32).length by omega)]
  have hne : index.val ≠ i.val := by omega
  step as ⟨i3, hi3⟩
  step as ⟨w, hw⟩
  step as ⟨i4, hi4⟩
  have e4 : i4 = a := by
    rw [hi4, hw, ha]
    simp [Std.Array.set_val_eq, List.getElem_set_ne (Ne.symm hne)]
  subst e4
  step*
  refine ⟨t.val, by rw [← eb]; exact ht, ?_, ?_, ?_⟩
  · simp [a1_post, i5_post, ea, show index.val < 8 by omega]
  · rw [← hi]; simp [a1_post, hw, hne, hi3, ea, show i.val < 8 by omega]
  · intro j h1 h2
    simp [a1_post, hw, Ne.symm h1, show i.val ≠ j by omega]

end Bridge.MlDsa
