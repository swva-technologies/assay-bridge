module

public import Bridge.MlDsa.Forward
import Mathlib.Tactic.IntervalCases
import all LatticeCrypto.MLDSA.Concrete.NTT

/-!
# The inverse NTT of `libcrux-ml-dsa`

The inverse NTT runs the model's eight inverse layers (`invLayer 7` down to `invLayer 0`), the first
three inside units and the last five across units, then multiplies every coefficient by `41978` in
Montgomery form. An inverse butterfly puts the sum in the lower lane and the Montgomery product of
the difference with a twiddle in the upper one, so the bound at most doubles per layer: inputs in
`[-B, B]` with `3142656 ≤ B < 2^23` never overflow. The result is `2^32` times the model's inverse
NTT modulo `q` (`16382 = 2^32 · 256⁻¹`); ML-DSA applies it to Montgomery products, whose factor
`2^-32` it cancels.

`InvPart s P J B re0 re` says how far inverse layer `s` has got, as `Part` does for the forward
layers.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLDSA MLDSA.Concrete

namespace Bridge.MlDsa
open libcrux_ml_dsa

/-- **One inverse butterfly inside a unit**, lanes `i` and `i + k`: lane `i` becomes the sum, lane
`i + k` the Montgomery product of the difference with the twiddle. -/
theorem inv_step_at (u : SU) (zeta : Std.I32) (index step : Std.Usize) (i k : ℕ)
    (hi : index.val = i) (hk : step.val = k) (hk0 : 0 < k) (hik : i + k < 8)
    (ha1 : -2 ^ 30 ≤ su u i) (ha2 : su u i < 2 ^ 30)
    (hb1 : -2 ^ 30 ≤ su u (i + k)) (hb2 : su u (i + k) < 2 ^ 30) :
    simd.portable.invntt.simd_unit_inv_ntt_step u zeta index step ⦃ r => ∃ t : ℤ,
      MontOf t ((su u (i + k) - su u i) * zeta.val) ∧ su r i = su u i + su u (i + k) ∧
      su r (i + k) = t ∧ ∀ j, j ≠ i → j ≠ i + k → su r j = su u j ⦄ := by
  subst hi hk
  unfold simd.portable.invntt.simd_unit_inv_ntt_step
  have hl : (↑u.values : List Std.I32).length = 8 := u.values.property
  step as ⟨i', hi'⟩
  step as ⟨b, hb⟩
  step as ⟨a, ha⟩
  have ea : a.val = su u index.val := by
    rw [ha]; simp [su, List.getElem?_eq_getElem (show index.val < (↑u.values : List Std.I32).length by omega)]
  have eb : b.val = su u (index.val + step.val) := by
    rw [hb, ← hi']; simp [su, List.getElem?_eq_getElem (show i'.val < (↑u.values : List Std.I32).length by omega)]
  step*
  step with montgomery_multiply_fe_by_fer_spec as ⟨t, ht⟩
  step*
  have ei3 : i3 = b := by rw [i3_post, hb]
  subst ei3
  have hne : index.val ≠ i'.val := by omega
  refine ⟨t.val, by rw [a_minus_b_post, eb, ea] at ht; exact ht, ?_, ?_, ?_⟩
  · simp only [su] at ea eb ⊢
    simp [a1_post, a_post, hne, i4_post, show index.val < 8 by omega]
    rw [ha, i3_post, ← hi']
    simp [List.getElem?_eq_getElem (show i'.val < (↑u.values : List Std.I32).length by omega)]
  · rw [← hi']; simp [su, a1_post, show i'.val < 8 by omega]
  · intro j h1 h2
    simp [su, a1_post, a_post, Ne.symm h1, show i'.val ≠ j by omega]


/-- The inverse butterflies of length `L` inside a unit, lane `l` paired with `l + L`, with
twiddle `zf (l / (2L))`. -/
def UnitInvLayer (L : ℕ) (zf : ℕ → ℤ) (v r : SU) : Prop :=
  ∀ l < 8, l % (2 * L) < L → ∃ t, MontOf t ((su v (l + L) - su v l) * zf (l / (2 * L))) ∧
    su r l = su v l + su v (l + L) ∧ su r (l + L) = t

/-- **Inverse layer 2 inside a unit**: butterflies four lanes apart. -/
theorem simd_unit_invert_ntt_at_layer_2_spec (v : SU) (z : Std.I32)
    (hv : ∀ l < 8, -2 ^ 30 ≤ su v l ∧ su v l < 2 ^ 30) :
    simd.portable.invntt.simd_unit_invert_ntt_at_layer_2 v z ⦃ r =>
      UnitInvLayer 4 (fun _ => z.val) v r ⦄ := by
  unfold simd.portable.invntt.simd_unit_invert_ntt_at_layer_2
  step with inv_step_at v z 0#usize 4#usize 0 4 rfl rfl (by norm_num) (by norm_num)
    (by exact (hv 0 (by norm_num)).1) (by exact (hv 0 (by norm_num)).2)
    (by exact (hv 4 (by norm_num)).1) (by exact (hv 4 (by norm_num)).2)
    as ⟨u1, t0, m0, a0, b0, c0⟩
  step with inv_step_at u1 z 1#usize 4#usize 1 4 rfl rfl (by norm_num) (by norm_num)
    (by simpa [c0] using (hv 1 (by norm_num)).1) (by simpa [c0] using (hv 1 (by norm_num)).2)
    (by simpa [c0] using (hv 5 (by norm_num)).1) (by simpa [c0] using (hv 5 (by norm_num)).2)
    as ⟨u2, t1, m1, a1, b1, c1⟩
  step with inv_step_at u2 z 2#usize 4#usize 2 4 rfl rfl (by norm_num) (by norm_num)
    (by simpa [c0, c1] using (hv 2 (by norm_num)).1) (by simpa [c0, c1] using (hv 2 (by norm_num)).2)
    (by simpa [c0, c1] using (hv 6 (by norm_num)).1) (by simpa [c0, c1] using (hv 6 (by norm_num)).2)
    as ⟨u3, t2, m2, a2, b2, c2⟩
  step with inv_step_at u3 z 3#usize 4#usize 3 4 rfl rfl (by norm_num) (by norm_num)
    (by simpa [c0, c1, c2] using (hv 3 (by norm_num)).1) (by simpa [c0, c1, c2] using (hv 3 (by norm_num)).2)
    (by simpa [c0, c1, c2] using (hv 7 (by norm_num)).1) (by simpa [c0, c1, c2] using (hv 7 (by norm_num)).2)
    as ⟨r, t3, m3, a3, b3, c3⟩
  intro l hl hlt
  interval_cases l <;> norm_num at hlt
  · exact ⟨t0, by simpa using m0, by simp [c1, c2, c3, a0], by simp [c1, c2, c3, b0]⟩
  · exact ⟨t1, by simpa [c0] using m1, by simp [c0, c2, c3, a1], by simp [c2, c3, b1]⟩
  · exact ⟨t2, by simpa [c0, c1] using m2, by simp [c0, c1, c3, a2], by simp [c3, b2]⟩
  · exact ⟨t3, by simpa [c0, c1, c2] using m3, by simp [c0, c1, c2, a3], by simp [b3]⟩

/-- **Inverse layer 1 inside a unit**: butterflies two lanes apart, with a twiddle for each half. -/
theorem simd_unit_invert_ntt_at_layer_1_spec (v : SU) (z1 z2 : Std.I32)
    (hv : ∀ l < 8, -2 ^ 30 ≤ su v l ∧ su v l < 2 ^ 30) :
    simd.portable.invntt.simd_unit_invert_ntt_at_layer_1 v z1 z2 ⦃ r =>
      UnitInvLayer 2 (fun g => if g = 0 then z1.val else z2.val) v r ⦄ := by
  unfold simd.portable.invntt.simd_unit_invert_ntt_at_layer_1
  step with inv_step_at v z1 0#usize 2#usize 0 2 rfl rfl (by norm_num) (by norm_num)
    (by exact (hv 0 (by norm_num)).1) (by exact (hv 0 (by norm_num)).2)
    (by exact (hv 2 (by norm_num)).1) (by exact (hv 2 (by norm_num)).2)
    as ⟨u1, t0, m0, a0, b0, c0⟩
  step with inv_step_at u1 z1 1#usize 2#usize 1 2 rfl rfl (by norm_num) (by norm_num)
    (by simpa [c0] using (hv 1 (by norm_num)).1) (by simpa [c0] using (hv 1 (by norm_num)).2)
    (by simpa [c0] using (hv 3 (by norm_num)).1) (by simpa [c0] using (hv 3 (by norm_num)).2)
    as ⟨u2, t1, m1, a1, b1, c1⟩
  step with inv_step_at u2 z2 4#usize 2#usize 4 2 rfl rfl (by norm_num) (by norm_num)
    (by simpa [c0, c1] using (hv 4 (by norm_num)).1) (by simpa [c0, c1] using (hv 4 (by norm_num)).2)
    (by simpa [c0, c1] using (hv 6 (by norm_num)).1) (by simpa [c0, c1] using (hv 6 (by norm_num)).2)
    as ⟨u3, t2, m2, a2, b2, c2⟩
  step with inv_step_at u3 z2 5#usize 2#usize 5 2 rfl rfl (by norm_num) (by norm_num)
    (by simpa [c0, c1, c2] using (hv 5 (by norm_num)).1) (by simpa [c0, c1, c2] using (hv 5 (by norm_num)).2)
    (by simpa [c0, c1, c2] using (hv 7 (by norm_num)).1) (by simpa [c0, c1, c2] using (hv 7 (by norm_num)).2)
    as ⟨r, t3, m3, a3, b3, c3⟩
  intro l hl hlt
  interval_cases l <;> norm_num at hlt
  · exact ⟨t0, by simpa using m0, by simp [c1, c2, c3, a0], by simp [c1, c2, c3, b0]⟩
  · exact ⟨t1, by simpa [c0] using m1, by simp [c0, c2, c3, a1], by simp [c2, c3, b1]⟩
  · exact ⟨t2, by simpa [c0, c1] using m2, by simp [c0, c1, c3, a2], by simp [c3, b2]⟩
  · exact ⟨t3, by simpa [c0, c1, c2] using m3, by simp [c0, c1, c2, a3], by simp [b3]⟩

/-- **Inverse layer 0 inside a unit**: neighbouring lanes, with a twiddle for each pair. -/
theorem simd_unit_invert_ntt_at_layer_0_spec (v : SU) (z0 z1 z2 z3 : Std.I32)
    (hv : ∀ l < 8, -2 ^ 30 ≤ su v l ∧ su v l < 2 ^ 30) :
    simd.portable.invntt.simd_unit_invert_ntt_at_layer_0 v z0 z1 z2 z3 ⦃ r =>
      UnitInvLayer 1 (fun g => if g = 0 then z0.val else if g = 1 then z1.val else if g = 2 then z2.val else z3.val) v r ⦄ := by
  unfold simd.portable.invntt.simd_unit_invert_ntt_at_layer_0
  step with inv_step_at v z0 0#usize 1#usize 0 1 rfl rfl (by norm_num) (by norm_num)
    (by exact (hv 0 (by norm_num)).1) (by exact (hv 0 (by norm_num)).2)
    (by exact (hv 1 (by norm_num)).1) (by exact (hv 1 (by norm_num)).2)
    as ⟨u1, t0, m0, a0, b0, c0⟩
  step with inv_step_at u1 z1 2#usize 1#usize 2 1 rfl rfl (by norm_num) (by norm_num)
    (by simpa [c0] using (hv 2 (by norm_num)).1) (by simpa [c0] using (hv 2 (by norm_num)).2)
    (by simpa [c0] using (hv 3 (by norm_num)).1) (by simpa [c0] using (hv 3 (by norm_num)).2)
    as ⟨u2, t1, m1, a1, b1, c1⟩
  step with inv_step_at u2 z2 4#usize 1#usize 4 1 rfl rfl (by norm_num) (by norm_num)
    (by simpa [c0, c1] using (hv 4 (by norm_num)).1) (by simpa [c0, c1] using (hv 4 (by norm_num)).2)
    (by simpa [c0, c1] using (hv 5 (by norm_num)).1) (by simpa [c0, c1] using (hv 5 (by norm_num)).2)
    as ⟨u3, t2, m2, a2, b2, c2⟩
  step with inv_step_at u3 z3 6#usize 1#usize 6 1 rfl rfl (by norm_num) (by norm_num)
    (by simpa [c0, c1, c2] using (hv 6 (by norm_num)).1) (by simpa [c0, c1, c2] using (hv 6 (by norm_num)).2)
    (by simpa [c0, c1, c2] using (hv 7 (by norm_num)).1) (by simpa [c0, c1, c2] using (hv 7 (by norm_num)).2)
    as ⟨r, t3, m3, a3, b3, c3⟩
  intro l hl hlt
  interval_cases l <;> norm_num at hlt
  · exact ⟨t0, by simpa using m0, by simp [c1, c2, c3, a0], by simp [c1, c2, c3, b0]⟩
  · exact ⟨t1, by simpa [c0] using m1, by simp [c0, c2, c3, a1], by simp [c2, c3, b1]⟩
  · exact ⟨t2, by simpa [c0, c1] using m2, by simp [c0, c1, c3, a2], by simp [c3, b2]⟩
  · exact ⟨t3, by simpa [c0, c1, c2] using m3, by simp [c0, c1, c2, a3], by simp [b3]⟩


/-! ## Inverse layers -/

/-- Inverse layer `s` is done on the coefficients `Done s P J`, which lie in `[-2B, 2B]`, and the
others are as in `re0`. -/
def InvPart (s P J : ℕ) (B : ℤ) (re0 re : Units) : Prop := ∀ n < 256,
  (Done s P J n → coeffQ re n = invLayer s (coeffQ re0) n ∧
    -(2 * B) ≤ coeffZ re n ∧ coeffZ re n ≤ 2 * B) ∧
  (¬ Done s P J n → coeffZ re n = coeffZ re0 n)

/-- A Montgomery product with inverse twiddle `k` is `-invTwiddle` times the difference. -/
theorem MontOf.inv_twiddle {t x : ℤ} {s g : ℕ} (hk : 2 ^ (s + 1) - 1 - g < 256)
    (h : MontOf t (x * zetaZ (2 ^ (s + 1) - 1 - g))) : (t : Coeff) = -invTwiddle s g * x := by
  rw [h.twiddle hk, Bridge.MlDsa.invTwiddle, neg_neg]

/-- **One unit of inverse layer 7 inside units**, on coefficients. -/
theorem inner_inv_part_7 (U : ℕ) (B : ℤ) (re0 re r : Units) (zf : ℕ → ℤ)
    (hzf : ∀ g < 4, zf g = zetaZ (2 ^ (7 + 1) - 1 - (4 * U + g)))
    (hunit : UnitInvLayer 1 zf (re[U]!) (r[U]!)) (hsame : ∀ u, u ≠ U → r[u]! = re[u]!)
    (hB0 : Bounded re0 B) (hB1 : 3142656 ≤ B) (hB2 : B < 2 ^ 30)
    (h : InvPart 7 (8 * U) (8 * U) B re0 re) :
    InvPart 7 (8 * U + 8) (8 * U + 8) B re0 r := by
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
  · obtain ⟨t, -, h1, -⟩ := hunit (n % 8) hl8 hh
    have e3 : su (re[U]!) (n % 8 + 1) = coeffZ re0 (n + 1) := by
      rw [← hfresh (n + 1) (by omega) (by omega), show n % 8 + 1 = (n + 1) % 8 by omega,
        hsu re (n + 1) (by omega)]
    rw [hsu r n hu, hsu re n hu, hfresh n hn hu, e3] at h1
    refine ⟨?_, by have := hB0 n hn; have := hB0 (n + 1) (by omega); omega,
      by have := hB0 n hn; have := hB0 (n + 1) (by omega); omega⟩
    rw [coeffQ, h1, invLayer, ite_eq_left (by norm_num; omega)]
    push_cast
    rw [coeffQ, coeffQ]
  · obtain ⟨t, ht, -, h2⟩ := hunit (n % 8 - 1) (by omega) (by omega)
    have e3 : su (re[U]!) (n % 8 - 1 + 1) = coeffZ re0 n := by
      rw [show n % 8 - 1 + 1 = n % 8 by omega, hsu re n hu, hfresh n hn hu]
    have e4 : su (re[U]!) (n % 8 - 1) = coeffZ re0 (n - 1) := by
      rw [← hfresh (n - 1) (by omega) (by omega), show n % 8 - 1 = (n - 1) % 8 by omega,
        hsu re (n - 1) (by omega)]
    rw [show n % 8 - 1 + 1 = n % 8 by omega, hsu r n hu] at h2
    have hg : 4 * U + (n % 8 - 1) / 2 = n / (2 * 2 ^ (7 - 7)) := by norm_num; omega
    have hk : 2 ^ (7 + 1) - 1 - (4 * U + (n % 8 - 1) / 2) < 256 := by omega
    rw [e3, e4, hzf _ (by omega)] at ht
    obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
    have tb := ht.bound (by have := hB0 n hn; have := hB0 (n - 1) (by omega); omega)
      (by have := hB0 n hn; have := hB0 (n - 1) (by omega); omega) hz1 hz2
    refine ⟨?_, by omega, by omega⟩
    rw [coeffQ, h2, invLayer, ite_eq_right (by norm_num; omega), ht.inv_twiddle hk, hg, coeffQ, coeffQ]
    push_cast
    ring_nf

/-- **One unit of inverse layer 6 inside units**, on coefficients. -/
theorem inner_inv_part_6 (U : ℕ) (B : ℤ) (re0 re r : Units) (zf : ℕ → ℤ)
    (hzf : ∀ g < 2, zf g = zetaZ (2 ^ (6 + 1) - 1 - (2 * U + g)))
    (hunit : UnitInvLayer 2 zf (re[U]!) (r[U]!)) (hsame : ∀ u, u ≠ U → r[u]! = re[u]!)
    (hB0 : Bounded re0 B) (hB1 : 3142656 ≤ B) (hB2 : B < 2 ^ 30)
    (h : InvPart 6 (8 * U) (8 * U) B re0 re) :
    InvPart 6 (8 * U + 8) (8 * U + 8) B re0 r := by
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
  · obtain ⟨t, -, h1, -⟩ := hunit (n % 8) hl8 hh
    have e3 : su (re[U]!) (n % 8 + 2) = coeffZ re0 (n + 2) := by
      rw [← hfresh (n + 2) (by omega) (by omega), show n % 8 + 2 = (n + 2) % 8 by omega,
        hsu re (n + 2) (by omega)]
    rw [hsu r n hu, hsu re n hu, hfresh n hn hu, e3] at h1
    refine ⟨?_, by have := hB0 n hn; have := hB0 (n + 2) (by omega); omega,
      by have := hB0 n hn; have := hB0 (n + 2) (by omega); omega⟩
    rw [coeffQ, h1, invLayer, ite_eq_left (by norm_num; omega)]
    push_cast
    rw [coeffQ, coeffQ]
  · obtain ⟨t, ht, -, h2⟩ := hunit (n % 8 - 2) (by omega) (by omega)
    have e3 : su (re[U]!) (n % 8 - 2 + 2) = coeffZ re0 n := by
      rw [show n % 8 - 2 + 2 = n % 8 by omega, hsu re n hu, hfresh n hn hu]
    have e4 : su (re[U]!) (n % 8 - 2) = coeffZ re0 (n - 2) := by
      rw [← hfresh (n - 2) (by omega) (by omega), show n % 8 - 2 = (n - 2) % 8 by omega,
        hsu re (n - 2) (by omega)]
    rw [show n % 8 - 2 + 2 = n % 8 by omega, hsu r n hu] at h2
    have hg : 2 * U + (n % 8 - 2) / 4 = n / (2 * 2 ^ (7 - 6)) := by norm_num; omega
    have hk : 2 ^ (6 + 1) - 1 - (2 * U + (n % 8 - 2) / 4) < 256 := by omega
    rw [e3, e4, hzf _ (by omega)] at ht
    obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
    have tb := ht.bound (by have := hB0 n hn; have := hB0 (n - 2) (by omega); omega)
      (by have := hB0 n hn; have := hB0 (n - 2) (by omega); omega) hz1 hz2
    refine ⟨?_, by omega, by omega⟩
    rw [coeffQ, h2, invLayer, ite_eq_right (by norm_num; omega), ht.inv_twiddle hk, hg, coeffQ, coeffQ]
    push_cast
    ring_nf

/-- **One unit of inverse layer 5 inside units**, on coefficients. -/
theorem inner_inv_part_5 (U : ℕ) (B : ℤ) (re0 re r : Units) (zf : ℕ → ℤ)
    (hzf : ∀ g < 1, zf g = zetaZ (2 ^ (5 + 1) - 1 - (1 * U + g)))
    (hunit : UnitInvLayer 4 zf (re[U]!) (r[U]!)) (hsame : ∀ u, u ≠ U → r[u]! = re[u]!)
    (hB0 : Bounded re0 B) (hB1 : 3142656 ≤ B) (hB2 : B < 2 ^ 30)
    (h : InvPart 5 (8 * U) (8 * U) B re0 re) :
    InvPart 5 (8 * U + 8) (8 * U + 8) B re0 r := by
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
  · obtain ⟨t, -, h1, -⟩ := hunit (n % 8) hl8 hh
    have e3 : su (re[U]!) (n % 8 + 4) = coeffZ re0 (n + 4) := by
      rw [← hfresh (n + 4) (by omega) (by omega), show n % 8 + 4 = (n + 4) % 8 by omega,
        hsu re (n + 4) (by omega)]
    rw [hsu r n hu, hsu re n hu, hfresh n hn hu, e3] at h1
    refine ⟨?_, by have := hB0 n hn; have := hB0 (n + 4) (by omega); omega,
      by have := hB0 n hn; have := hB0 (n + 4) (by omega); omega⟩
    rw [coeffQ, h1, invLayer, ite_eq_left (by norm_num; omega)]
    push_cast
    rw [coeffQ, coeffQ]
  · obtain ⟨t, ht, -, h2⟩ := hunit (n % 8 - 4) (by omega) (by omega)
    have e3 : su (re[U]!) (n % 8 - 4 + 4) = coeffZ re0 n := by
      rw [show n % 8 - 4 + 4 = n % 8 by omega, hsu re n hu, hfresh n hn hu]
    have e4 : su (re[U]!) (n % 8 - 4) = coeffZ re0 (n - 4) := by
      rw [← hfresh (n - 4) (by omega) (by omega), show n % 8 - 4 = (n - 4) % 8 by omega,
        hsu re (n - 4) (by omega)]
    rw [show n % 8 - 4 + 4 = n % 8 by omega, hsu r n hu] at h2
    have hg : 1 * U + (n % 8 - 4) / 8 = n / (2 * 2 ^ (7 - 5)) := by norm_num; omega
    have hk : 2 ^ (5 + 1) - 1 - (1 * U + (n % 8 - 4) / 8) < 256 := by omega
    rw [e3, e4, hzf _ (by omega)] at ht
    obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
    have tb := ht.bound (by have := hB0 n hn; have := hB0 (n - 4) (by omega); omega)
      (by have := hB0 n hn; have := hB0 (n - 4) (by omega); omega) hz1 hz2
    refine ⟨?_, by omega, by omega⟩
    rw [coeffQ, h2, invLayer, ite_eq_right (by norm_num; omega), ht.inv_twiddle hk, hg, coeffQ, coeffQ]
    push_cast
    ring_nf


/-- **One round of inverse layer 2** (the model's inverse layer 5) on unit `U`. -/
theorem invert_ntt_at_layer_2_round_spec (B : ℤ) (re0 re : Units) (U : Std.Usize) (zeta1 : Std.I32)
    (hU : U.val < 32) (hzeta1 : zeta1.val = zetaZ (2 ^ (5 + 1) - 1 - (1 * U.val + 0)))
    (hB0 : Bounded re0 B) (hB1 : 3142656 ≤ B) (hB2 : B < 2 ^ 30)
    (h : InvPart 5 (8 * U.val) (8 * U.val) B re0 re) :
    simd.portable.invntt.invert_ntt_at_layer_2.round re U zeta1 ⦃ r =>
      InvPart 5 (8 * U.val + 8) (8 * U.val + 8) B re0 r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_2.round
  step as ⟨c, back, hc, hback⟩
  have hcU : c = re[U.val]! := by rw [hc]; simp [hU]
  have hv : ∀ l < 8, -2 ^ 30 ≤ su c l ∧ su c l < 2 ^ 30 := by
    intro l hl
    have e : su c l = coeffZ re0 (8 * U.val + l) := by
      rw [← (h _ (by omega)).2 (by unfold Done; norm_num), hcU]
      simp only [su, coeffZ, lane]
      rw [show (8 * U.val + l) / 8 = U.val by omega, show (8 * U.val + l) % 8 = l by omega]
    have := hB0 (8 * U.val + l) (by omega)
    rw [e]; omega
  step with simd_unit_invert_ntt_at_layer_2_spec c zeta1 hv as ⟨c1, hc1⟩
  rw [hback]
  apply inner_inv_part_5 U.val B re0 re _ (fun _ => zeta1.val)
  · intro g hg
    simp [hzeta1, show g = 0 by omega]
  · rw [units_set_self _ _ _ hU, ← hcU]; exact hc1
  · intro u hu; exact units_set_ne _ _ _ _ (Ne.symm hu)
  · exact hB0
  · exact hB1
  · exact hB2
  · exact h

/-- **One round of inverse layer 1** (the model's inverse layer 6) on unit `U`. -/
theorem invert_ntt_at_layer_1_round_spec (B : ℤ) (re0 re : Units) (U : Std.Usize) (zeta_00 zeta_01 : Std.I32)
    (hU : U.val < 32) (hzeta_00 : zeta_00.val = zetaZ (2 ^ (6 + 1) - 1 - (2 * U.val + 0))) (hzeta_01 : zeta_01.val = zetaZ (2 ^ (6 + 1) - 1 - (2 * U.val + 1)))
    (hB0 : Bounded re0 B) (hB1 : 3142656 ≤ B) (hB2 : B < 2 ^ 30)
    (h : InvPart 6 (8 * U.val) (8 * U.val) B re0 re) :
    simd.portable.invntt.invert_ntt_at_layer_1.round re U zeta_00 zeta_01 ⦃ r =>
      InvPart 6 (8 * U.val + 8) (8 * U.val + 8) B re0 r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_1.round
  step as ⟨c, back, hc, hback⟩
  have hcU : c = re[U.val]! := by rw [hc]; simp [hU]
  have hv : ∀ l < 8, -2 ^ 30 ≤ su c l ∧ su c l < 2 ^ 30 := by
    intro l hl
    have e : su c l = coeffZ re0 (8 * U.val + l) := by
      rw [← (h _ (by omega)).2 (by unfold Done; norm_num; omega), hcU]
      simp only [su, coeffZ, lane]
      rw [show (8 * U.val + l) / 8 = U.val by omega, show (8 * U.val + l) % 8 = l by omega]
    have := hB0 (8 * U.val + l) (by omega)
    rw [e]; omega
  step with simd_unit_invert_ntt_at_layer_1_spec c zeta_00 zeta_01 hv as ⟨c1, hc1⟩
  rw [hback]
  apply inner_inv_part_6 U.val B re0 re _ (fun g => if g = 0 then zeta_00.val else zeta_01.val)
  · intro g hg
    interval_cases g
    · simp [hzeta_00]
    · simp [hzeta_01]
  · rw [units_set_self _ _ _ hU, ← hcU]; exact hc1
  · intro u hu; exact units_set_ne _ _ _ _ (Ne.symm hu)
  · exact hB0
  · exact hB1
  · exact hB2
  · exact h

/-- **One round of inverse layer 0** (the model's inverse layer 7) on unit `U`. -/
theorem invert_ntt_at_layer_0_round_spec (B : ℤ) (re0 re : Units) (U : Std.Usize) (zeta0 zeta1 zeta2 zeta3 : Std.I32)
    (hU : U.val < 32) (hzeta0 : zeta0.val = zetaZ (2 ^ (7 + 1) - 1 - (4 * U.val + 0))) (hzeta1 : zeta1.val = zetaZ (2 ^ (7 + 1) - 1 - (4 * U.val + 1))) (hzeta2 : zeta2.val = zetaZ (2 ^ (7 + 1) - 1 - (4 * U.val + 2))) (hzeta3 : zeta3.val = zetaZ (2 ^ (7 + 1) - 1 - (4 * U.val + 3)))
    (hB0 : Bounded re0 B) (hB1 : 3142656 ≤ B) (hB2 : B < 2 ^ 30)
    (h : InvPart 7 (8 * U.val) (8 * U.val) B re0 re) :
    simd.portable.invntt.invert_ntt_at_layer_0.round re U zeta0 zeta1 zeta2 zeta3 ⦃ r =>
      InvPart 7 (8 * U.val + 8) (8 * U.val + 8) B re0 r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_0.round
  step as ⟨c, back, hc, hback⟩
  have hcU : c = re[U.val]! := by rw [hc]; simp [hU]
  have hv : ∀ l < 8, -2 ^ 30 ≤ su c l ∧ su c l < 2 ^ 30 := by
    intro l hl
    have e : su c l = coeffZ re0 (8 * U.val + l) := by
      rw [← (h _ (by omega)).2 (by unfold Done; norm_num; omega), hcU]
      simp only [su, coeffZ, lane]
      rw [show (8 * U.val + l) / 8 = U.val by omega, show (8 * U.val + l) % 8 = l by omega]
    have := hB0 (8 * U.val + l) (by omega)
    rw [e]; omega
  step with simd_unit_invert_ntt_at_layer_0_spec c zeta0 zeta1 zeta2 zeta3 hv as ⟨c1, hc1⟩
  rw [hback]
  apply inner_inv_part_7 U.val B re0 re _ (fun g => if g = 0 then zeta0.val else if g = 1 then zeta1.val else if g = 2 then zeta2.val else zeta3.val)
  · intro g hg
    interval_cases g
    · simp [hzeta0]
    · simp [hzeta1]
    · simp [hzeta2]
    · simp [hzeta3]
  · rw [units_set_self _ _ _ hU, ← hcU]; exact hc1
  · intro u hu; exact units_set_ne _ _ _ _ (Ne.symm hu)
  · exact hB0
  · exact hB1
  · exact hB2
  · exact h

/-- **Inverse layer 0** (the model's inverse layer 7), inside units. -/
theorem invert_ntt_at_layer_0_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 30) :
    simd.portable.invntt.invert_ntt_at_layer_0 re ⦃ r => InvPart 7 256 256 B re r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_0
  have h0 : InvPart 7 (8 * (0#usize : Std.Usize).val) (8 * (0#usize : Std.Usize).val) B re re := by
    intro n _
    exact ⟨fun h => absurd h (by unfold Done; simp; omega), fun _ => rfl⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 0#usize 1976782#i32 (-846154)#i32 1400424#i32 3937738#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h0
    as ⟨r0, h1⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 1#usize (-1362209)#i32 (-48306)#i32 3919660#i32 (-554416)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h1
    as ⟨r1, h2⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 2#usize (-3545687)#i32 1612842#i32 (-976891)#i32 183443#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h2
    as ⟨r2, h3⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 3#usize (-2286327)#i32 (-420899)#i32 (-2235985)#i32 (-2939036)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h3
    as ⟨r3, h4⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 4#usize (-3833893)#i32 (-260646)#i32 (-1104333)#i32 (-1667432)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h4
    as ⟨r4, h5⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 5#usize 1910376#i32 (-1803090)#i32 1723600#i32 (-426683)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h5
    as ⟨r5, h6⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 6#usize 472078#i32 1717735#i32 (-975884)#i32 2213111#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h6
    as ⟨r6, h7⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 7#usize 269760#i32 3866901#i32 3523897#i32 (-3038916)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h7
    as ⟨r7, h8⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 8#usize (-1799107)#i32 (-3694233)#i32 1652634#i32 810149#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h8
    as ⟨r8, h9⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 9#usize 3014001#i32 1616392#i32 162844#i32 (-3183426)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h9
    as ⟨r9, h10⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 10#usize (-1207385)#i32 185531#i32 3369112#i32 1957272#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h10
    as ⟨r10, h11⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 11#usize (-164721)#i32 2454455#i32 2432395#i32 (-2013608)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h11
    as ⟨r11, h12⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 12#usize (-3776993)#i32 594136#i32 (-3724270)#i32 (-2584293)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h12
    as ⟨r12, h13⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 13#usize (-1846953)#i32 (-1671176)#i32 (-2831860)#i32 (-542412)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h13
    as ⟨r13, h14⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 14#usize 3406031#i32 2235880#i32 777191#i32 1500165#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h14
    as ⟨r14, h15⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 15#usize (-1374803)#i32 (-2546312)#i32 1917081#i32 (-1279661)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h15
    as ⟨r15, h16⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 16#usize (-1962642)#i32 3306115#i32 1312455#i32 (-451100)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h16
    as ⟨r16, h17⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 17#usize (-1430225)#i32 (-3318210)#i32 1237275#i32 (-1333058)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h17
    as ⟨r17, h18⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 18#usize (-1050970)#i32 1903435#i32 1869119#i32 (-2994039)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h18
    as ⟨r18, h19⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 19#usize (-3548272)#i32 2635921#i32 1250494#i32 (-3767016)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h19
    as ⟨r19, h20⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 20#usize 1595974#i32 2486353#i32 1247620#i32 4055324#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h20
    as ⟨r20, h21⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 21#usize 1265009#i32 (-2590150)#i32 2691481#i32 2842341#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h21
    as ⟨r21, h22⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 22#usize 203044#i32 1735879#i32 (-3342277)#i32 3437287#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h22
    as ⟨r22, h23⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 23#usize 4108315#i32 (-2437823)#i32 286988#i32 342297#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h23
    as ⟨r23, h24⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 24#usize (-3595838)#i32 (-768622)#i32 (-525098)#i32 (-3556995)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h24
    as ⟨r24, h25⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 25#usize 3207046#i32 2031748#i32 (-3122442)#i32 (-655327)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h25
    as ⟨r25, h26⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 26#usize (-522500)#i32 (-43260)#i32 (-1613174)#i32 495491#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h26
    as ⟨r26, h27⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 27#usize 819034#i32 909542#i32 1859098#i32 900702#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h27
    as ⟨r27, h28⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 28#usize (-3193378)#i32 (-1197226)#i32 (-3759364)#i32 (-3520352)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h28
    as ⟨r28, h29⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 29#usize 3513181#i32 (-1235728)#i32 2434439#i32 266997#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h29
    as ⟨r29, h30⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 30#usize (-3562462)#i32 (-2446433)#i32 2244091#i32 (-3342478)#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h30
    as ⟨r30, h31⟩
  step with invert_ntt_at_layer_0_round_spec B re _ 31#usize 3817976#i32 2316500#i32 3407706#i32 2091667#i32 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hB0 hB1 hB2 h31
    as ⟨r31, h32⟩
  exact h32

/-- **Inverse layer 1** (the model's inverse layer 6), inside units. -/
theorem invert_ntt_at_layer_1_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 30) :
    simd.portable.invntt.invert_ntt_at_layer_1 re ⦃ r => InvPart 6 256 256 B re r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_1
  have h0 : InvPart 6 (8 * (0#usize : Std.Usize).val) (8 * (0#usize : Std.Usize).val) B re re := by
    intro n _
    exact ⟨fun h => absurd h (by unfold Done; simp; omega), fun _ => rfl⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 0#usize 3839961#i32 (-3628969)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h0
    as ⟨r0, h1⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 1#usize (-3881060)#i32 (-3019102)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h1
    as ⟨r1, h2⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 2#usize (-1439742)#i32 (-812732)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h2
    as ⟨r2, h3⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 3#usize (-1584928)#i32 1285669#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h3
    as ⟨r3, h4⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 4#usize 1341330#i32 1315589#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h4
    as ⟨r4, h5⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 5#usize (-177440)#i32 (-2409325)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h5
    as ⟨r5, h6⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 6#usize (-1851402)#i32 3159746#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h6
    as ⟨r6, h7⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 7#usize (-3553272)#i32 189548#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h7
    as ⟨r7, h8⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 8#usize (-1316856)#i32 759969#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h8
    as ⟨r8, h9⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 9#usize (-210977)#i32 2389356#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h9
    as ⟨r9, h10⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 10#usize (-3249728)#i32 1653064#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h10
    as ⟨r10, h11⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 11#usize (-8578)#i32 (-3724342)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h11
    as ⟨r11, h12⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 12#usize 3958618#i32 904516#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h12
    as ⟨r12, h13⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 13#usize (-1100098)#i32 44288#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h13
    as ⟨r13, h14⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 14#usize 3097992#i32 508951#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h14
    as ⟨r14, h15⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 15#usize 264944#i32 (-3343383)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h15
    as ⟨r15, h16⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 16#usize (-1430430)#i32 1852771#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h16
    as ⟨r16, h17⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 17#usize 1349076#i32 (-381987)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h17
    as ⟨r17, h18⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 18#usize (-1308169)#i32 (-22981)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h18
    as ⟨r18, h19⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 19#usize (-1228525)#i32 (-671102)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h19
    as ⟨r19, h20⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 20#usize (-2477047)#i32 (-411027)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h20
    as ⟨r20, h21⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 21#usize (-3693493)#i32 (-2967645)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h21
    as ⟨r21, h22⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 22#usize 2715295#i32 2147896#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h22
    as ⟨r22, h23⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 23#usize (-983419)#i32 3412210#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h23
    as ⟨r23, h24⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 24#usize 126922#i32 (-3632928)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h24
    as ⟨r24, h25⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 25#usize (-3157330)#i32 (-3190144)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h25
    as ⟨r25, h26⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 26#usize (-1000202)#i32 (-4083598)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h26
    as ⟨r26, h27⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 27#usize 1939314#i32 (-1257611)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h27
    as ⟨r27, h28⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 28#usize (-1585221)#i32 2176455#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h28
    as ⟨r28, h29⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 29#usize 3475950#i32 (-1452451)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h29
    as ⟨r29, h30⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 30#usize (-3041255)#i32 (-3677745)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h30
    as ⟨r30, h31⟩
  step with invert_ntt_at_layer_1_round_spec B re _ 31#usize (-1528703)#i32 (-3930395)#i32 (by decide) (by rfl) (by rfl) hB0 hB1 hB2 h31
    as ⟨r31, h32⟩
  exact h32

/-- **Inverse layer 2** (the model's inverse layer 5), inside units. -/
theorem invert_ntt_at_layer_2_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 30) :
    simd.portable.invntt.invert_ntt_at_layer_2 re ⦃ r => InvPart 5 256 256 B re r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_2
  have h0 : InvPart 5 (8 * (0#usize : Std.Usize).val) (8 * (0#usize : Std.Usize).val) B re re := by
    intro n _
    exact ⟨fun h => absurd h (by unfold Done; simp), fun _ => rfl⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 0#usize (-2797779)#i32 (by decide) (by rfl) hB0 hB1 hB2 h0
    as ⟨r0, h1⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 1#usize 2071892#i32 (by decide) (by rfl) hB0 hB1 hB2 h1
    as ⟨r1, h2⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 2#usize (-2556880)#i32 (by decide) (by rfl) hB0 hB1 hB2 h2
    as ⟨r2, h3⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 3#usize 3900724#i32 (by decide) (by rfl) hB0 hB1 hB2 h3
    as ⟨r3, h4⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 4#usize 3881043#i32 (by decide) (by rfl) hB0 hB1 hB2 h4
    as ⟨r4, h5⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 5#usize 954230#i32 (by decide) (by rfl) hB0 hB1 hB2 h5
    as ⟨r5, h6⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 6#usize 531354#i32 (by decide) (by rfl) hB0 hB1 hB2 h6
    as ⟨r6, h7⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 7#usize 811944#i32 (by decide) (by rfl) hB0 hB1 hB2 h7
    as ⟨r7, h8⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 8#usize 3699596#i32 (by decide) (by rfl) hB0 hB1 hB2 h8
    as ⟨r8, h9⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 9#usize (-1600420)#i32 (by decide) (by rfl) hB0 hB1 hB2 h9
    as ⟨r9, h10⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 10#usize (-2140649)#i32 (by decide) (by rfl) hB0 hB1 hB2 h10
    as ⟨r10, h11⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 11#usize 3507263#i32 (by decide) (by rfl) hB0 hB1 hB2 h11
    as ⟨r11, h12⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 12#usize (-3821735)#i32 (by decide) (by rfl) hB0 hB1 hB2 h12
    as ⟨r12, h13⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 13#usize 3505694#i32 (by decide) (by rfl) hB0 hB1 hB2 h13
    as ⟨r13, h14⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 14#usize (-1643818)#i32 (by decide) (by rfl) hB0 hB1 hB2 h14
    as ⟨r14, h15⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 15#usize (-1699267)#i32 (by decide) (by rfl) hB0 hB1 hB2 h15
    as ⟨r15, h16⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 16#usize (-539299)#i32 (by decide) (by rfl) hB0 hB1 hB2 h16
    as ⟨r16, h17⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 17#usize 2348700#i32 (by decide) (by rfl) hB0 hB1 hB2 h17
    as ⟨r17, h18⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 18#usize (-300467)#i32 (by decide) (by rfl) hB0 hB1 hB2 h18
    as ⟨r18, h19⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 19#usize 3539968#i32 (by decide) (by rfl) hB0 hB1 hB2 h19
    as ⟨r19, h20⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 20#usize (-2867647)#i32 (by decide) (by rfl) hB0 hB1 hB2 h20
    as ⟨r20, h21⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 21#usize 3574422#i32 (by decide) (by rfl) hB0 hB1 hB2 h21
    as ⟨r21, h22⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 22#usize (-3043716)#i32 (by decide) (by rfl) hB0 hB1 hB2 h22
    as ⟨r22, h23⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 23#usize (-3861115)#i32 (by decide) (by rfl) hB0 hB1 hB2 h23
    as ⟨r23, h24⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 24#usize 3915439#i32 (by decide) (by rfl) hB0 hB1 hB2 h24
    as ⟨r24, h25⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 25#usize (-2537516)#i32 (by decide) (by rfl) hB0 hB1 hB2 h25
    as ⟨r25, h26⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 26#usize (-3592148)#i32 (by decide) (by rfl) hB0 hB1 hB2 h26
    as ⟨r26, h27⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 27#usize (-1661693)#i32 (by decide) (by rfl) hB0 hB1 hB2 h27
    as ⟨r27, h28⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 28#usize 3530437#i32 (by decide) (by rfl) hB0 hB1 hB2 h28
    as ⟨r28, h29⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 29#usize 3077325#i32 (by decide) (by rfl) hB0 hB1 hB2 h29
    as ⟨r29, h30⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 30#usize 95776#i32 (by decide) (by rfl) hB0 hB1 hB2 h30
    as ⟨r30, h31⟩
  step with invert_ntt_at_layer_2_round_spec B re _ 31#usize 2706023#i32 (by decide) (by rfl) hB0 hB1 hB2 h31
    as ⟨r31, h32⟩
  exact h32


/-! ## Inverse layers across units -/

/-- **One iteration of an inverse layer across units**, on units: unit `j` becomes the sum of
units `j` and `j + step`, unit `j + step` the Montgomery product of their difference with the
twiddle. -/
theorem inv_outer_iter_spec (re : Units) (j step e : Std.Usize) (zeta : Std.I32)
    (hje : j.val < e.val) (hj : j.val + step.val < 32) (hs : 0 < step.val)
    (ha : ∀ l < 8, -2 ^ 30 ≤ lane re j.val l ∧ lane re j.val l < 2 ^ 30 ∧
      -2 ^ 30 ≤ lane re (j.val + step.val) l ∧ lane re (j.val + step.val) l < 2 ^ 30) :
    simd.portable.invntt.outer_3_plus_loop.body step zeta ⟨j, e⟩ re ⦃ x => ∃ (j' : Std.Usize) (r : Units),
      j'.val = j.val + 1 ∧ x = cont (⟨j', e⟩, r) ∧
      (∀ l < 8, ∃ t, MontOf t ((lane re (j.val + step.val) l - lane re j.val l) * zeta.val) ∧
        lane r j.val l = lane re j.val l + lane re (j.val + step.val) l ∧
        lane r (j.val + step.val) l = t) ∧
      ∀ u, u ≠ j.val → u ≠ j.val + step.val → r[u]! = re[u]! ⦄ := by
  unfold simd.portable.invntt.outer_3_plus_loop.body
  obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ _ hje
  simp only [hn]
  have hl : (↑re : List SU).length = 32 := re.property
  step as ⟨rej, hrej⟩
  step as ⟨i, hi⟩
  step as ⟨rejs, hrejs⟩
  step as ⟨c, back, hc, hback⟩
  have hne : j.val ≠ i.val := by omega
  have ec : c = re[j.val]! := by rw [hc]; simp [show j.val < 32 by omega]
  have erej : rej = re[j.val]! := by rw [hrej]; simp [show j.val < 32 by omega]
  have erejs : rejs = re[j.val + step.val]! := by rw [hrejs, ← hi]; simp [show i.val < 32 by omega]
  step with add_spec as ⟨c1, hc1⟩
  · intro l hl8
    have := ha l hl8
    simp only [lane] at this
    rw [ec, erejs, i32_min, i32_max]; omega
  step as ⟨c2, back1, hc2, hback1⟩
  have ec2 : c2 = re[j.val + step.val]! := by
    rw [hc2, hback, ← hi]; simp [hne, show i.val < 32 by omega]
  step with subtract_spec as ⟨c3, hc3⟩
  · intro l hl8
    have := ha l hl8
    simp only [lane] at this
    rw [ec2, erej, i32_min, i32_max]; omega
  step as ⟨c4, back2, hc4, hback2⟩
  have ec4 : c4 = c3 := by
    rw [hc4, hback1]; simp []
  subst ec4
  step with montgomery_multiply_by_constant_spec as ⟨c5, hc5⟩
  refine ⟨j', _, hj', rfl, fun l hl8 => ⟨(c5.values[l]!).val, ?_, ?_, ?_⟩, ?_⟩
  · have := hc5 l hl8
    rw [hc3 l hl8, ec2, erej] at this
    exact this
  · rw [lane, hback2, units_set_ne _ _ _ _ (Ne.symm hne), hback1, units_set_ne _ _ _ _ (Ne.symm hne), hback,
      units_set_self _ _ _ (by omega), hc1 l hl8, ec, erejs, lane, lane]
  · rw [lane, hback2, ← hi, units_set_self _ _ _ (by omega)]
  · intro u h1 h2
    rw [hback2, units_set_ne _ _ _ _ (by omega), hback1, units_set_ne _ _ _ _ (by omega), hback,
      units_set_ne _ _ _ _ (Ne.symm h1)]


/-- **One iteration of an inverse layer across units**, on coefficients. -/
theorem inv_outer_trans (s g P : ℕ) (B : ℤ) (re0 re r : Units) (j step : ℕ) (zeta : ℤ)
    (hs : s < 5) (hg : g < 2 ^ s) (hP : P = g * (2 * 2 ^ (7 - s)))
    (hstep : step * 8 = 2 ^ (7 - s)) (hj1 : P ≤ j * 8) (hj2 : j * 8 < P + 2 ^ (7 - s))
    (hz : zeta = zetaZ (2 ^ (s + 1) - 1 - g)) (hB0 : Bounded re0 B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 30)
    (hunit : ∀ l < 8, ∃ t, MontOf t ((lane re (j + step) l - lane re j l) * zeta) ∧
      lane r j l = lane re j l + lane re (j + step) l ∧ lane r (j + step) l = t)
    (hsame : ∀ u, u ≠ j → u ≠ j + step → r[u]! = re[u]!)
    (h : InvPart s P (j * 8) B re0 re) : InvPart s P ((j + 1) * 8) B re0 r := by
  have hL : 0 < 2 ^ (7 - s) := by positivity
  have hk : 2 ^ (s + 1) - 1 - g < 256 := by
    have : 2 ^ (s + 1) ≤ 32 := by interval_cases s <;> norm_num
    omega
  have hP256 : P + 2 * 2 ^ (7 - s) ≤ 256 := by
    have : (g + 1) * (2 * 2 ^ (7 - s)) ≤ 2 ^ s * (2 * 2 ^ (7 - s)) := Nat.mul_le_mul_right _ hg
    have e : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by interval_cases s <;> norm_num
    rw [Nat.add_mul, one_mul, e, ← hP] at this; exact this
  obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
  set L := 2 ^ (7 - s) with hLdef
  have hP8 : 8 ∣ P := ⟨g * 2 * step, by rw [hP, ← hstep]; ring⟩
  have hlane : ∀ l < 8, lane re j l = coeffZ re0 (j * 8 + l) ∧
      lane re (j + step) l = coeffZ re0 (j * 8 + l + L) := by
    intro l hl
    rw [← (h _ (by omega)).2 (by unfold Done; omega), ← (h _ (by omega)).2 (by unfold Done; omega),
      coeffZ, coeffZ]
    constructor <;> congr 2 <;> omega
  intro n hn
  have hn8 := Nat.div_add_mod n 8
  have hl8 := Nat.mod_lt n (show 8 > 0 by norm_num)
  by_cases hu1 : n / 8 = j
  · obtain ⟨t, -, ht1, -⟩ := hunit (n % 8) hl8
    obtain ⟨e1, e2⟩ := hlane (n % 8) hl8
    have en : j * 8 + n % 8 = n := by omega
    rw [en] at e1 e2
    have hc : coeffZ r n = coeffZ re0 n + coeffZ re0 (n + L) := by
      rw [← lane_eq_coeffZ, hu1, ht1, e1, e2]
    obtain ⟨-, hmod⟩ := div_mod_of_group (n := n) hP (by omega) (by omega)
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun hnd => absurd (by unfold Done; omega) hnd⟩
    · rw [coeffQ, hc, invLayer, ite_eq_left (by rw [hmod]; omega)]
      push_cast
      rw [coeffQ, coeffQ]
    · have := hB0 n hn; have := hB0 (n + L) (by omega); omega
    · have := hB0 n hn; have := hB0 (n + L) (by omega); omega
  by_cases hu2 : n / 8 = j + step
  · obtain ⟨t, ht, -, ht2⟩ := hunit (n % 8) hl8
    obtain ⟨e1, e2⟩ := hlane (n % 8) hl8
    have en : j * 8 + n % 8 + L = n := by omega
    have en' : j * 8 + n % 8 = n - L := by omega
    rw [en] at e2; rw [en'] at e1
    have hc : coeffZ r n = t := by rw [← lane_eq_coeffZ, hu2, ht2]
    obtain ⟨hdiv, hmod⟩ := div_mod_of_group (n := n) hP (by omega) (by omega)
    rw [e1, e2, hz] at ht
    have tb := ht.bound (by have := hB0 n hn; have := hB0 (n - L) (by omega); omega)
      (by have := hB0 n hn; have := hB0 (n - L) (by omega); omega) hz1 hz2
    refine ⟨fun _ => ⟨?_, by omega, by omega⟩, fun hnd => absurd (by unfold Done; omega) hnd⟩
    rw [coeffQ, hc, invLayer, ite_eq_right (by rw [hmod]; omega), hdiv, ht.inv_twiddle hk,
      coeffQ, coeffQ]
    push_cast
    ring
  · have hsame' : coeffZ r n = coeffZ re n := by
      rw [coeffZ, coeffZ, lane, lane, hsame _ hu1 hu2]
    have hiff : Done s P ((j + 1) * 8) n ↔ Done s P (j * 8) n := by
      unfold Done; omega
    rw [coeffQ, hsame', hiff, ← coeffQ]
    exact h n hn

/-- **A group of an inverse layer across units** (`invntt::outer_3_plus`). -/
theorem inv_outer_3_plus_part (s g : ℕ) (B : ℤ) (re0 re : Units) (OFFSET STEP : Std.Usize)
    (ZETA : Std.I32) (hs : s < 5) (hg : g < 2 ^ s)
    (hO : OFFSET.val * 8 = g * (2 * 2 ^ (7 - s))) (hstep : STEP.val * 8 = 2 ^ (7 - s))
    (hz : ZETA.val = zetaZ (2 ^ (s + 1) - 1 - g)) (hB0 : Bounded re0 B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 30)
    (h : InvPart s (g * (2 * 2 ^ (7 - s))) (g * (2 * 2 ^ (7 - s))) B re0 re) :
    simd.portable.invntt.outer_3_plus OFFSET STEP ZETA re ⦃ r =>
      InvPart s ((g + 1) * (2 * 2 ^ (7 - s))) ((g + 1) * (2 * 2 ^ (7 - s))) B re0 r ⦄ := by
  unfold simd.portable.invntt.outer_3_plus simd.portable.invntt.outer_3_plus_loop
  have hP256 : (g + 1) * (2 * 2 ^ (7 - s)) ≤ 256 := by
    have : (g + 1) * (2 * 2 ^ (7 - s)) ≤ 2 ^ s * (2 * 2 ^ (7 - s)) := Nat.mul_le_mul_right _ hg
    have e : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by interval_cases s <;> norm_num
    omega
  have e1 : (g + 1) * (2 * 2 ^ (7 - s)) = g * (2 * 2 ^ (7 - s)) + 2 * 2 ^ (7 - s) := by ring
  step as ⟨e, he⟩
  apply Bridge.Refine.range_loop_spec _ e
    (fun i re => OFFSET.val ≤ i ∧ InvPart s (g * (2 * 2 ^ (7 - s))) (i * 8) B re0 re)
  · rintro i x hi ⟨hlo, hx⟩
    have ha : ∀ l < 8, -2 ^ 30 ≤ lane x i.val l ∧ lane x i.val l < 2 ^ 30 ∧
        -2 ^ 30 ≤ lane x (i.val + STEP.val) l ∧ lane x (i.val + STEP.val) l < 2 ^ 30 := by
      intro l hl
      have q1 := (hx (i.val * 8 + l) (by omega)).2 (by unfold Done; omega)
      have q2 := (hx (i.val * 8 + l + 2 ^ (7 - s)) (by omega)).2 (by unfold Done; omega)
      have r1 := hB0 (i.val * 8 + l) (by omega)
      have r2 := hB0 (i.val * 8 + l + 2 ^ (7 - s)) (by omega)
      have l1 : lane x i.val l = coeffZ x (i.val * 8 + l) := by
        rw [coeffZ]; congr 2 <;> omega
      have l2 : lane x (i.val + STEP.val) l = coeffZ x (i.val * 8 + l + 2 ^ (7 - s)) := by
        rw [coeffZ]; congr 2 <;> omega
      rw [l1, l2, q1, q2]; omega
    apply WP.spec_mono (inv_outer_iter_spec x i STEP e ZETA hi (by omega) (by omega) ha)
    rintro _ ⟨i', r, hi', rfl, hunit, hsame⟩
    refine ⟨i', r, hi', ⟨by omega, ?_⟩, rfl⟩
    exact inv_outer_trans s g _ B re0 x r i.val STEP.val ZETA.val hs hg rfl
      hstep (by omega) (by omega) hz hB0 hB1 hB2 hunit hsame hx
  · rintro i x hi ⟨-, hx⟩
    simp only [simd.portable.invntt.outer_3_plus_loop.body, Bridge.Refine.next_of_not_lt i e (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done x)) _
    rw [WP.spec_ok]
    refine ⟨x, rfl, fun n hn => ?_⟩
    have hiff : Done s (g * (2 * 2 ^ (7 - s))) (e.val * 8) n ↔
        Done s ((g + 1) * (2 * 2 ^ (7 - s))) ((g + 1) * (2 * 2 ^ (7 - s))) n := by
      unfold Done; rw [he]; constructor <;> intro h <;> omega
    rw [← hiff]; exact hx n hn
  · omega
  · exact ⟨le_rfl, by rw [hO]; exact h⟩


/-- Before an inverse layer starts, nothing is done. -/
theorem InvPart.start (s : ℕ) (B : ℤ) (re : Units) : InvPart s 0 0 B re re := by
  intro n _
  refine ⟨fun h => absurd h (by unfold Done; omega), fun _ => rfl⟩

/-- A finished inverse layer gives the model's layer, with the bound doubled. -/
theorem InvPart.done {s : ℕ} {B : ℤ} {re0 re : Units} (h : InvPart s 256 256 B re0 re) :
    (∀ n < 256, coeffQ re n = invLayer s (coeffQ re0) n) ∧ Bounded re (2 * B) :=
  ⟨fun n hn => ((h n hn).1 (Or.inl hn)).1,
    fun n hn => ⟨((h n hn).1 (Or.inl hn)).2.1, ((h n hn).1 (Or.inl hn)).2.2⟩⟩

/-- One group of an inverse layer across units, in a chain of groups. -/
macro "inv_group " s:num g:num o:term:max st:term:max z:term:max : tactic => `(tactic| (
  step with inv_outer_3_plus_part $s $g _ _ _ $o $st $z (by decide) (by decide) (by simp) (by simp)
    (by rfl) ‹_› ‹_› ‹_› ‹_›))

/-- **Inverse layer 7** (the model's inverse layer 0), across units. -/
theorem invert_ntt_at_layer_7_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 30) :
    simd.portable.invntt.invert_ntt_at_layer_7 re ⦃ r => InvPart 0 256 256 B re r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_7
  have h0 := InvPart.start 0 B re
  inv_group 0 0 0#usize 16#usize 25847#i32
  assumption

/-- **Inverse layer 6** (the model's inverse layer 1), across units. -/
theorem invert_ntt_at_layer_6_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 30) :
    simd.portable.invntt.invert_ntt_at_layer_6 re ⦃ r => InvPart 1 256 256 B re r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_6
  have h0 := InvPart.start 1 B re
  inv_group 1 0 0#usize 8#usize (-518909)#i32
  inv_group 1 1 16#usize 8#usize (-2608894)#i32
  assumption

/-- **Inverse layer 5** (the model's inverse layer 2), across units. -/
theorem invert_ntt_at_layer_5_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 30) :
    simd.portable.invntt.invert_ntt_at_layer_5 re ⦃ r => InvPart 2 256 256 B re r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_5
  have h0 := InvPart.start 2 B re
  inv_group 2 0 0#usize 4#usize 466468#i32
  inv_group 2 1 8#usize 4#usize (-876248)#i32
  inv_group 2 2 16#usize 4#usize (-777960)#i32
  inv_group 2 3 24#usize 4#usize 237124#i32
  assumption

/-- **Inverse layer 4** (the model's inverse layer 3), across units. -/
theorem invert_ntt_at_layer_4_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 30) :
    simd.portable.invntt.invert_ntt_at_layer_4 re ⦃ r => InvPart 3 256 256 B re r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_4
  have h0 := InvPart.start 3 B re
  inv_group 3 0 0#usize 2#usize 2680103#i32
  inv_group 3 1 4#usize 2#usize 3111497#i32
  inv_group 3 2 8#usize 2#usize (-2884855)#i32
  inv_group 3 3 12#usize 2#usize 3119733#i32
  inv_group 3 4 16#usize 2#usize (-2091905)#i32
  inv_group 3 5 20#usize 2#usize (-359251)#i32
  inv_group 3 6 24#usize 2#usize 2353451#i32
  inv_group 3 7 28#usize 2#usize 1826347#i32
  assumption

/-- **Inverse layer 3** (the model's inverse layer 4), across units. -/
theorem invert_ntt_at_layer_3_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 30) :
    simd.portable.invntt.invert_ntt_at_layer_3 re ⦃ r => InvPart 4 256 256 B re r ⦄ := by
  unfold simd.portable.invntt.invert_ntt_at_layer_3
  have h0 := InvPart.start 4 B re
  inv_group 4 0 0#usize 1#usize 280005#i32
  inv_group 4 1 2#usize 1#usize 4010497#i32
  inv_group 4 2 4#usize 1#usize (-19422)#i32
  inv_group 4 3 6#usize 1#usize 1757237#i32
  inv_group 4 4 8#usize 1#usize (-3277672)#i32
  inv_group 4 5 10#usize 1#usize (-1399561)#i32
  inv_group 4 6 12#usize 1#usize (-3859737)#i32
  inv_group 4 7 14#usize 1#usize (-2118186)#i32
  inv_group 4 8 16#usize 1#usize (-2108549)#i32
  inv_group 4 9 18#usize 1#usize 2619752#i32
  inv_group 4 10 20#usize 1#usize (-1119584)#i32
  inv_group 4 11 22#usize 1#usize (-549488)#i32
  inv_group 4 12 24#usize 1#usize 3585928#i32
  inv_group 4 13 26#usize 1#usize (-1079900)#i32
  inv_group 4 14 28#usize 1#usize 1024112#i32
  inv_group 4 15 30#usize 1#usize 2725464#i32
  assumption


/-! ## The whole inverse NTT -/

/-- The slice of a polynomial's units has length 32. -/
theorem len_to_slice32 (a : Units) : Slice.len (Array.to_slice a) = 32#usize := by
  simp [Slice.len, Array.to_slice]; rfl

/-- The final loop of the inverse NTT multiplies every lane by `41978` in Montgomery form. -/
theorem invert_ntt_montgomery_loop_spec (x : Units) :
    simd.portable.invntt.invert_ntt_montgomery_loop ⟨0#usize, 32#usize⟩ x ⦃ r =>
      ∀ u < 32, ∀ l < 8, MontOf (lane r u l) (lane x u l * 41978) ⦄ := by
  unfold simd.portable.invntt.invert_ntt_montgomery_loop
  apply Bridge.Refine.range_loop_spec _ 32#usize (fun i re => ∀ u < 32,
    (u < i → ∀ l < 8, MontOf (lane re u l) (lane x u l * 41978)) ∧ (i ≤ u → re[u]! = x[u]!))
  · intro i re hi hinv
    simp only [simd.portable.invntt.invert_ntt_montgomery_loop.body]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ _ hi
    simp only [hn]
    step as ⟨c, back, hc, hback⟩
    step with montgomery_multiply_by_constant_spec as ⟨c1, hc1⟩
    have hi32 : i.val < 32 := by simpa using hi
    have hcx : c = x[i.val]! := by
      rw [hc, ← (hinv i.val hi32).2 le_rfl]; simp [hi32]
    refine ⟨i', back c1, hi', fun u hu => ⟨fun hlt l hl => ?_, fun hle => ?_⟩, rfl⟩
    · by_cases hui : u = i.val
      · subst hui
        rw [lane, hback, units_set_self _ _ _ hi32, lane, ← hcx]
        exact hc1 l hl
      · rw [lane, hback, units_set_ne _ _ _ _ (Ne.symm hui), ← lane]
        exact (hinv u hu).1 (by omega) l hl
    · rw [hback, units_set_ne _ _ _ _ (by omega)]
      exact (hinv u hu).2 (by omega)
  · intro i re hi hinv
    simp only [simd.portable.invntt.invert_ntt_montgomery_loop.body,
      Bridge.Refine.next_of_not_lt i 32#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done re)) _
    rw [WP.spec_ok]
    exact ⟨re, rfl, fun u hu => (hinv u hu).1 (by simpa using hu)⟩
  · simp
  · intro u hu; exact ⟨fun h => absurd h (by simp), fun _ => rfl⟩

/-- **The inverse NTT of the portable code** (`invert_ntt_montgomery`) is `2^32` times the model's
inverse NTT modulo `q` (`16382 = 2^32 · 256⁻¹`, and `invZ` is the model's inverse before the scaling
by `256⁻¹`), for inputs in `[-B, B]` with `3142656 ≤ B < 2^23`. The output lies in
`[-4211198, 4211198]`. -/
theorem invert_ntt_montgomery_spec (B : ℤ) (re : Units) (hB0 : Bounded re B) (hB1 : 3142656 ≤ B)
    (hB2 : B < 2 ^ 23) :
    simd.portable.invntt.invert_ntt_montgomery re ⦃ r =>
      (∀ n < 256, coeffQ r n = 16382 * invZ (coeffQ re) n) ∧ Bounded r 4211198 ⦄ := by
  unfold simd.portable.invntt.invert_ntt_montgomery
  step with invert_ntt_at_layer_0_spec B re hB0 hB1 (by omega) as ⟨r1, h1⟩
  obtain ⟨q1, b1⟩ := h1.done
  step with invert_ntt_at_layer_1_spec _ r1 b1 (by omega) (by omega) as ⟨r2, h2⟩
  obtain ⟨q2, b2⟩ := h2.done
  step with invert_ntt_at_layer_2_spec _ r2 b2 (by omega) (by omega) as ⟨r3, h3⟩
  obtain ⟨q3, b3⟩ := h3.done
  step with invert_ntt_at_layer_3_spec _ r3 b3 (by omega) (by omega) as ⟨r4, h4⟩
  obtain ⟨q4, b4⟩ := h4.done
  step with invert_ntt_at_layer_4_spec _ r4 b4 (by omega) (by omega) as ⟨r5, h5⟩
  obtain ⟨q5, b5⟩ := h5.done
  step with invert_ntt_at_layer_5_spec _ r5 b5 (by omega) (by omega) as ⟨r6, h6⟩
  obtain ⟨q6, b6⟩ := h6.done
  step with invert_ntt_at_layer_6_spec _ r6 b6 (by omega) (by omega) as ⟨r7, h7⟩
  obtain ⟨q7, b7⟩ := h7.done
  step with invert_ntt_at_layer_7_spec _ r7 b7 (by omega) (by omega) as ⟨r8, h8⟩
  obtain ⟨q8, b8⟩ := h8.done
  simp only [lift, bind_ok, len_to_slice32]
  step with invert_ntt_montgomery_loop_spec r8 as ⟨r, hr⟩
  have hm : ∀ n < 256, MontOf (coeffZ r n) (coeffZ r8 n * 41978) := fun n hn =>
    hr (n / 8) (by omega) (n % 8) (Nat.mod_lt _ (by norm_num))
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have c1 : ∀ m < 256, coeffQ r1 m = invLayer 7 (coeffQ re) m := q1
    have c2 : ∀ m < 256, coeffQ r2 m = invLayer 6 (invLayer 7 (coeffQ re)) m := fun m hm => by
      rw [q2 m hm]; exact invLayer_congr 6 (by norm_num) c1 hm
    have c3 : ∀ m < 256, coeffQ r3 m = invLayer 5 (invLayer 6 (invLayer 7 (coeffQ re))) m :=
      fun m hm => by rw [q3 m hm]; exact invLayer_congr 5 (by norm_num) c2 hm
    have c4 : ∀ m < 256, coeffQ r4 m =
        invLayer 4 (invLayer 5 (invLayer 6 (invLayer 7 (coeffQ re)))) m :=
      fun m hm => by rw [q4 m hm]; exact invLayer_congr 4 (by norm_num) c3 hm
    have c5 : ∀ m < 256, coeffQ r5 m =
        invLayer 3 (invLayer 4 (invLayer 5 (invLayer 6 (invLayer 7 (coeffQ re))))) m :=
      fun m hm => by rw [q5 m hm]; exact invLayer_congr 3 (by norm_num) c4 hm
    have c6 : ∀ m < 256, coeffQ r6 m =
        invLayer 2 (invLayer 3 (invLayer 4 (invLayer 5 (invLayer 6 (invLayer 7 (coeffQ re)))))) m :=
      fun m hm => by rw [q6 m hm]; exact invLayer_congr 2 (by norm_num) c5 hm
    have c7 : ∀ m < 256, coeffQ r7 m = invLayer 1 (invLayer 2 (invLayer 3 (invLayer 4
        (invLayer 5 (invLayer 6 (invLayer 7 (coeffQ re))))))) m :=
      fun m hm => by rw [q7 m hm]; exact invLayer_congr 1 (by norm_num) c6 hm
    have c8 : coeffQ r8 n = invZ (coeffQ re) n := by
      rw [q8 n hn]; exact invLayer_congr 0 (by norm_num) c7 hn
    have hz : ((coeffZ r n : ℤ) : Coeff) = ((coeffZ r8 n * 41978 : ℤ) : Coeff) * 8265825 :=
      (hm n hn).zmod
    rw [coeffQ, hz, ← c8, coeffQ]
    push_cast
    have : (41978 : Coeff) * 8265825 = 16382 := by decide
    rw [mul_assoc, this, mul_comm]
  · obtain ⟨k, hk, hk1, hk2⟩ := hm n hn
    have := b8 n hn
    constructor <;> omega

end Bridge.MlDsa
