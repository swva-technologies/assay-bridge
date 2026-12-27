module

public import Bridge.MlKem.Multiply

/-!
# Additions and reductions of polynomials in `libcrux-ml-kem`

Coefficient-wise sums, differences and Montgomery scalings of polynomials, as the matrix and
vector products of the scheme use them, against their values modulo `q`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLKEM MLKEM.Concrete

namespace Bridge.MlKem
open libcrux_ml_kem

/-- The vectors of a polynomial. -/
abbrev Vecs := Std.Array PV 16#usize

/-- **Loop rule for a map over the 16 vectors of an array.** If iteration `i` replaces vector
`i`, still the original one, by a vector related to it by `P i`, the loop relates each vector of
the result to the original one. -/
theorem arr_vecs_spec (body : core.ops.range.Range Usize × Vecs →
      Result (ControlFlow (core.ops.range.Range Usize × Vecs) Vecs))
    (P : ℕ → PV → PV → Prop) (re0 : Vecs)
    (hdone : ∀ (i : Usize) (p : Vecs), ¬ i.val < 16 → body (⟨i, 16#usize⟩, p) = ok (done p))
    (hstep : ∀ (i : Usize) (p : Vecs), i.val < 16 → p[i.val]! = re0[i.val]! →
      body (⟨i, 16#usize⟩, p) ⦃ r =>
      ∃ (i' : Usize) (y : PV), i'.val = i.val + 1 ∧ P i.val (p[i.val]!) y ∧
        r = cont (⟨i', 16#usize⟩, p.set i y) ⦄) :
    loop body (⟨0#usize, 16#usize⟩, re0) ⦃ w =>
      ∀ j < 16, P j (re0[j]!) (w[j]!) ⦄ := by
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => x.1.«end» = 16#usize ∧ x.1.start.val ≤ 16 ∧
      (∀ j < x.1.start.val, P j (re0[j]!) (x.2[j]!)) ∧
      (∀ j, x.1.start.val ≤ j → x.2[j]! = re0[j]!))
  · rintro ⟨⟨i, e⟩, v⟩ ⟨rfl, hi, hP, hsame⟩
    dsimp only at hi hP hsame ⊢
    by_cases h : i.val < 16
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

/-- Lane-wise Montgomery multiplication by a constant, as an equation. -/
theorem mont_const_eq (a : PV) (c : Std.I16) :
    vector.portable.arithmetic.montgomery_multiply_by_constant a c ⦃ r => ∀ l < 16,
      laneZ r l = montRed (laneZ a l * c.val) ⦄ := by
  refine WP.spec_mono (montgomery_multiply_by_constant_spec a c) ?_
  intro r h l hl
  obtain ⟨k, hk, hk1, hk2⟩ := h l hl
  exact eq_montRed hk hk1 hk2 (i16_mul_bound _ _).1 (i16_mul_bound _ _).2

/-- Coefficient-wise sum, without reduction. -/
theorem add_to_ring_element_spec (K : Usize) (a b : Poly)
    (h : ∀ r < 16, ∀ l < 16, -32768 ≤ vecZ a r l + vecZ b r l ∧ vecZ a r l + vecZ b r l ≤ 32767) :
    polynomial.PolynomialRingElement.add_to_ring_element K portableOps a b ⦃ res =>
      ∀ r < 16, ∀ l < 16, vecZ res r l = vecZ a r l + vecZ b r l ⦄ := by
  unfold polynomial.PolynomialRingElement.add_to_ring_element polynomial.add_to_ring_element
    polynomial.add_to_ring_element_loop
  step*
  have hs : s.len = 16#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, s_post, Array.length_to_slice]
  rw [hs]
  step with arr_vecs_spec (P := fun r v w => ∀ l < 16, laneZ w l = laneZ v l + vecZ b r l) as ⟨c, hc⟩
  · intro i p hi
    simp [polynomial.add_to_ring_element_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by simpa using hi)]
  · intro i p hi hp
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [polynomial.add_to_ring_element_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.add]
    step as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    have e : t = p[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi)]
    have e1 : laneZ t1 = vecZ b i.val := by rw [ht1, vecZ, getElem!_eq_list _ _ (by simpa using hi)]
    step with add_spec as ⟨t2, ht2⟩
    · intro l hl
      have := h i.val hi l hl
      have := congrFun e1 l
      simp only [laneZ, vecZ] at *
      rw [e, hp, this, i16_min, i16_max]; omega
    step as ⟨a1, ha1⟩
    refine ⟨i', t2, hi', fun l hl => ?_, by rw [ha1]⟩
    have := congrFun e1 l
    simp only [laneZ] at *
    rw [ht2 l hl, ← e, this]
  intro r hr l hl
  exact hc r hr l hl

theorem laneZ_i16 (v : PV) (l : ℕ) : -32768 ≤ laneZ v l ∧ laneZ v l ≤ 32767 := by
  have h1 := (v.elements[l]!).hmin; have h2 := (v.elements[l]!).hmax
  simp only [IScalarTy.numBits] at h1 h2
  simp only [laneZ]; omega

/-- A Montgomery product with a constant of size at most 1664 lies in `[-2497, 2497]`. -/
theorem montRed_const_bound (v : PV) (l : ℕ) {c : ℤ} (hc1 : -1664 ≤ c) (hc2 : c ≤ 1664) :
    -2497 ≤ montRed (laneZ v l * c) ∧ montRed (laneZ v l * c) ≤ 2497 := by
  have := laneZ_i16 v l
  exact montRed_mul_bound (by omega) (by omega) hc1 hc2

/-- `add_error_reduce`: `barRed (montRed (m · 1441) + e)` coefficient-wise. -/
theorem add_error_reduce_spec (m e : Poly) (he : VBound e 29128) :
    polynomial.PolynomialRingElement.add_error_reduce portableOps m e ⦃ res =>
      ∀ r < 16, ∀ l < 16, vecZ res r l = barRed (montRed (vecZ m r l * 1441) + vecZ e r l) ⦄ := by
  unfold polynomial.PolynomialRingElement.add_error_reduce polynomial.add_error_reduce
    polynomial.add_error_reduce_loop
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  refine WP.spec_mono (vecs_spec _ (fun r v w => ∀ l < 16, laneZ w l =
    barRed (montRed (laneZ v l * 1441) + vecZ e r l)) m ?_ ?_) (fun _ h r hr l hl => h r hr l hl)
  · intro i p hi
    simp [polynomial.add_error_reduce_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by simpa using hi)]
  · intro i p hi hp
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [polynomial.add_error_reduce_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.montgomery_multiply_by_constant,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.add,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.barrett_reduce,
      libcrux_secrets.traits.Classify.Blanket.classify, bind_ok]
    step as ⟨t, ht⟩
    have e0 : t = p.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi)]
    step with mont_const_eq as ⟨c, hc⟩
    step as ⟨t1, ht1⟩
    have e1 : laneZ t1 = vecZ e i.val := by rw [ht1, vecZ, getElem!_eq_list _ _ (by simpa using hi)]
    have hcb : ∀ l < 16, -2497 ≤ laneZ c l ∧ laneZ c l ≤ 2497 := by
      intro l hl; rw [hc l hl]; exact montRed_const_bound _ _ (by norm_num) (by norm_num)
    step with add_spec as ⟨s, hs⟩
    · intro l hl
      have := hcb l hl; have := he i.val hi l hl; have := congrFun e1 l
      simp only [laneZ, vecZ] at *
      rw [this, i16_min, i16_max]; omega
    step with barrett_reduce_vec_spec as ⟨red, hred⟩
    · intro l hl
      have := hcb l hl; have := he i.val hi l hl; have := congrFun e1 l
      simp only [laneZ, vecZ] at *
      rw [hs l hl, this]; omega
    step as ⟨a, ha⟩
    refine ⟨i', red, hi', fun l hl => ?_, by rw [ha]⟩
    have := hcb l hl; have := he i.val hi l hl; have h1 := congrFun e1 l
    obtain ⟨Q, hQ, q1, q2⟩ := hred l hl
    simp only [laneZ, vecZ] at *
    rw [hs l hl, h1, hc l hl, e0] at hQ
    rw [← e0, ← hc l hl] at *
    exact eq_barRed (by omega) (by omega) hQ q1 q2

/-- `add_standard_error_reduce`: `barRed (montRed (m · 1353) + e)` coefficient-wise, where
`1353 = 2^32 mod q` moves `m` out of the Montgomery domain. -/
theorem add_standard_error_reduce_spec (m e : Poly) (he : VBound e 29128) :
    polynomial.PolynomialRingElement.add_standard_error_reduce portableOps m e ⦃ res =>
      ∀ r < 16, ∀ l < 16, vecZ res r l = barRed (montRed (vecZ m r l * 1353) + vecZ e r l) ⦄ := by
  unfold polynomial.PolynomialRingElement.add_standard_error_reduce polynomial.add_standard_error_reduce
    polynomial.add_standard_error_reduce_loop
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  refine WP.spec_mono (vecs_spec _ (fun r v w => ∀ l < 16, laneZ w l =
    barRed (montRed (laneZ v l * 1353) + vecZ e r l)) m ?_ ?_) (fun _ h r hr l hl => h r hr l hl)
  · intro i p hi
    simp [polynomial.add_standard_error_reduce_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by simpa using hi)]
  · intro i p hi hp
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [polynomial.add_standard_error_reduce_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.montgomery_multiply_by_constant,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.add,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.barrett_reduce,
      libcrux_secrets.traits.Classify.Blanket.classify, bind_ok, polynomial.to_standard_domain,
      vector.traits.MONTGOMERY_R_SQUARED_MOD_FIELD_MODULUS]
    step as ⟨t, ht⟩
    have e0 : t = p.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi)]
    step with mont_const_eq as ⟨c, hc⟩
    step as ⟨t1, ht1⟩
    have e1 : laneZ t1 = vecZ e i.val := by rw [ht1, vecZ, getElem!_eq_list _ _ (by simpa using hi)]
    have hcb : ∀ l < 16, -2497 ≤ laneZ c l ∧ laneZ c l ≤ 2497 := by
      intro l hl; rw [hc l hl]; exact montRed_const_bound _ _ (by norm_num) (by norm_num)
    step with add_spec as ⟨s, hs⟩
    · intro l hl
      have := hcb l hl; have := he i.val hi l hl; have := congrFun e1 l
      simp only [laneZ, vecZ] at *
      rw [this, i16_min, i16_max]; omega
    step with barrett_reduce_vec_spec as ⟨red, hred⟩
    · intro l hl
      have := hcb l hl; have := he i.val hi l hl; have := congrFun e1 l
      simp only [laneZ, vecZ] at *
      rw [hs l hl, this]; omega
    step as ⟨a, ha⟩
    refine ⟨i', red, hi', fun l hl => ?_, by rw [ha]⟩
    have := hcb l hl; have := he i.val hi l hl; have h1 := congrFun e1 l
    obtain ⟨Q, hQ, q1, q2⟩ := hred l hl
    simp only [laneZ, vecZ] at *
    rw [hs l hl, h1, hc l hl, e0] at hQ
    rw [← e0, ← hc l hl] at *
    exact eq_barRed (by omega) (by omega) hQ q1 q2

/-- `subtract_reduce`: `barRed (v - montRed (m · 1441))` coefficient-wise. -/
theorem subtract_reduce_spec (v m : Poly) (he : VBound v 29128) :
    polynomial.PolynomialRingElement.subtract_reduce portableOps v m ⦃ res =>
      ∀ r < 16, ∀ l < 16, vecZ res r l = barRed (vecZ v r l - montRed (vecZ m r l * 1441)) ⦄ := by
  unfold polynomial.PolynomialRingElement.subtract_reduce polynomial.subtract_reduce
    polynomial.subtract_reduce_loop
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  refine WP.spec_mono (vecs_spec _ (fun r w0 w => ∀ l < 16, laneZ w l =
    barRed (vecZ v r l - montRed (laneZ w0 l * 1441))) m ?_ ?_) (fun _ h r hr l hl => h r hr l hl)
  · intro i p hi
    simp [polynomial.subtract_reduce_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by simpa using hi)]
  · intro i p hi hp
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [polynomial.subtract_reduce_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.montgomery_multiply_by_constant,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.sub,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.barrett_reduce,
      libcrux_secrets.traits.Classify.Blanket.classify, bind_ok]
    step as ⟨t, ht⟩
    have e0 : t = p.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi)]
    step with mont_const_eq as ⟨c, hc⟩
    step as ⟨t1, ht1⟩
    have e1 : laneZ t1 = vecZ v i.val := by rw [ht1, vecZ, getElem!_eq_list _ _ (by simpa using hi)]
    have hcb : ∀ l < 16, -2497 ≤ laneZ c l ∧ laneZ c l ≤ 2497 := by
      intro l hl; rw [hc l hl]; exact montRed_const_bound _ _ (by norm_num) (by norm_num)
    step with sub_spec as ⟨s, hs⟩
    · intro l hl
      have := hcb l hl; have := he i.val hi l hl; have := congrFun e1 l
      simp only [laneZ, vecZ] at *
      rw [this, i16_min, i16_max]; omega
    step with barrett_reduce_vec_spec as ⟨red, hred⟩
    · intro l hl
      have := hcb l hl; have := he i.val hi l hl; have := congrFun e1 l
      simp only [laneZ, vecZ] at *
      rw [hs l hl, this]; omega
    step as ⟨a, ha⟩
    refine ⟨i', red, hi', fun l hl => ?_, by rw [ha]⟩
    have := hcb l hl; have := he i.val hi l hl; have h1 := congrFun e1 l
    obtain ⟨Q, hQ, q1, q2⟩ := hred l hl
    simp only [laneZ, vecZ] at *
    rw [hs l hl, h1, hc l hl, e0] at hQ
    rw [← e0, ← hc l hl] at *
    exact eq_barRed (by omega) (by omega) hQ q1 q2

/-- `add_message_error_reduce`: `barRed (montRed (x · 1441) + (e + m))` coefficient-wise. -/
theorem add_message_error_reduce_spec (e m x : Poly)
    (hem : ∀ r < 16, ∀ l < 16, -29128 ≤ vecZ e r l + vecZ m r l ∧ vecZ e r l + vecZ m r l ≤ 29128) :
    polynomial.PolynomialRingElement.add_message_error_reduce portableOps e m x ⦃ res =>
      ∀ r < 16, ∀ l < 16, vecZ res r l =
        barRed (montRed (vecZ x r l * 1441) + (vecZ e r l + vecZ m r l)) ⦄ := by
  unfold polynomial.PolynomialRingElement.add_message_error_reduce
    polynomial.add_message_error_reduce polynomial.add_message_error_reduce_loop
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  refine WP.spec_mono (vecs_spec _ (fun r v w => ∀ l < 16, laneZ w l =
    barRed (montRed (laneZ v l * 1441) + (vecZ e r l + vecZ m r l))) x ?_ ?_)
    (fun _ h r hr l hl => h r hr l hl)
  · intro i p hi
    simp [polynomial.add_message_error_reduce_loop.body,
      Bridge.Refine.next_of_not_lt i 16#usize (by simpa using hi)]
  · intro i p hi hp
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [polynomial.add_message_error_reduce_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.montgomery_multiply_by_constant,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.add,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.barrett_reduce,
      libcrux_secrets.traits.Classify.Blanket.classify, bind_ok]
    step as ⟨t, ht⟩
    have e0 : t = p.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi)]
    step with mont_const_eq as ⟨c, hc⟩
    step as ⟨t1, ht1⟩
    have e1 : laneZ t1 = vecZ e i.val := by rw [ht1, vecZ, getElem!_eq_list _ _ (by simpa using hi)]
    step as ⟨t2, ht2⟩
    have e2 : laneZ t2 = vecZ m i.val := by rw [ht2, vecZ, getElem!_eq_list _ _ (by simpa using hi)]
    have hcb : ∀ l < 16, -2497 ≤ laneZ c l ∧ laneZ c l ≤ 2497 := by
      intro l hl; rw [hc l hl]; exact montRed_const_bound _ _ (by norm_num) (by norm_num)
    step with add_spec as ⟨s1, hs1⟩
    · intro l hl
      have := hem i.val hi l hl; have := congrFun e1 l; have := congrFun e2 l
      simp only [laneZ, vecZ] at *
      rw [i16_min, i16_max]; omega
    step with add_spec as ⟨s2, hs2⟩
    · intro l hl
      have := hcb l hl; have := hem i.val hi l hl; have := congrFun e1 l; have := congrFun e2 l
      simp only [laneZ, vecZ] at *
      rw [hs1 l hl, i16_min, i16_max]; omega
    step with barrett_reduce_vec_spec as ⟨red, hred⟩
    · intro l hl
      have := hcb l hl; have := hem i.val hi l hl; have := congrFun e1 l; have := congrFun e2 l
      simp only [laneZ, vecZ] at *
      rw [hs2 l hl, hs1 l hl]; omega
    step as ⟨a, ha⟩
    refine ⟨i', red, hi', fun l hl => ?_, by rw [ha]⟩
    have := hcb l hl; have := hem i.val hi l hl; have h1 := congrFun e1 l; have h2 := congrFun e2 l
    obtain ⟨Q, hQ, q1, q2⟩ := hred l hl
    simp only [laneZ, vecZ] at *
    rw [hs2 l hl, hs1 l hl, h1, h2, hc l hl, e0] at hQ
    rw [← e0, ← hc l hl] at *
    exact eq_barRed (by omega) (by omega) hQ q1 q2
