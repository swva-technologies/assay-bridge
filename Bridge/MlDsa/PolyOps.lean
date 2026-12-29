module

public import Bridge.MlDsa.Inverse

/-!
# Polynomial operations of `libcrux-ml-dsa`

The operations on a polynomial map one operation on a SIMD unit over its 32 units (`map1_spec`,
`map2_spec`). This file proves each unit operation lane by lane: Barrett reduction, the Montgomery
product, the shift of `t₁` by `d = 13` bits, Power2Round, Decompose, MakeHint (with the number of
ones), UseHint and the norm check; and from them the polynomial sum, difference, product in the
NTT domain, Barrett reduction, shift, NTT and inverse NTT, coefficient by coefficient.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa
open libcrux_ml_dsa

/-- The portable implementation of the SIMD operations. -/
abbrev portableOps : simd.traits.Operations SU :=
  simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations

/-- A polynomial of the portable code. -/
abbrev Poly := polynomial.PolynomialRingElement SU

/-- The body of a loop that replaces each unit `i` by `op` of it. -/
def map1Body (op : SU → Result SU) (x : core.ops.range.Range Usize × Units) :
    Result (ControlFlow (core.ops.range.Range Usize × Units) Units) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize x.1
  match o with
  | none => ok (done x.2)
  | some i =>
    let (t, index_mut_back) ← Array.index_mut_usize x.2 i
    let t1 ← op t
    ok (cont (iter1, index_mut_back t1))

/-- The body of a loop that replaces each unit `i` by `op` of it and unit `i` of `rhs`. -/
def map2Body (op : SU → SU → Result SU) (rhs : Units)
    (x : core.ops.range.Range Usize × Units) :
    Result (ControlFlow (core.ops.range.Range Usize × Units) Units) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize x.1
  match o with
  | none => ok (done x.2)
  | some i =>
    let (t, index_mut_back) ← Array.index_mut_usize x.2 i
    let t1 ← Array.index_usize rhs i
    let t2 ← op t t1
    ok (cont (iter1, index_mut_back t2))

/-- **Loop rule for a map over the 32 units.** -/
theorem units_loop_spec (body : core.ops.range.Range Usize × Units →
      Result (ControlFlow (core.ops.range.Range Usize × Units) Units))
    (P : ℕ → SU → SU → Prop) (re0 : Units)
    (hdone : ∀ (i : Usize) (p : Units), ¬ i.val < 32 → body (⟨i, 32#usize⟩, p) = ok (done p))
    (hstep : ∀ (i : Usize) (p : Units), i.val < 32 → p[i.val]! = re0[i.val]! →
      body (⟨i, 32#usize⟩, p) ⦃ r =>
      ∃ (i' : Usize) (y : SU), i'.val = i.val + 1 ∧ P i.val (p[i.val]!) y ∧
        r = cont (⟨i', 32#usize⟩, p.set i y) ⦄) :
    loop body (⟨0#usize, 32#usize⟩, re0) ⦃ w => ∀ j < 32, P j (re0[j]!) (w[j]!) ⦄ := by
  apply loop.spec_decr_nat (fun x => 32 - x.1.start.val)
    (fun x => x.1.«end» = 32#usize ∧ x.1.start.val ≤ 32 ∧
      (∀ j < x.1.start.val, P j (re0[j]!) (x.2[j]!)) ∧
      (∀ j, x.1.start.val ≤ j → x.2[j]! = re0[j]!))
  · rintro ⟨⟨i, e⟩, v⟩ ⟨rfl, hi, hP, hsame⟩
    dsimp only at hi hP hsame ⊢
    by_cases h : i.val < 32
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

/-- A map over the units, unit by unit. -/
theorem map1_spec (op : SU → Result SU) (P : ℕ → SU → SU → Prop) (re0 : Units)
    (hop : ∀ i < 32, op (re0[i]!) ⦃ y => P i (re0[i]!) y ⦄) :
    loop (map1Body op) (⟨0#usize, 32#usize⟩, re0) ⦃ w => ∀ j < 32, P j (re0[j]!) (w[j]!) ⦄ := by
  apply units_loop_spec _ P re0
  · intro i p hi
    simp [map1Body, Bridge.Refine.next_of_not_lt i 32#usize (by simpa using hi)]
  · intro i p hi hp
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 32#usize (by simpa using hi)
    simp only [map1Body, hn]
    step as ⟨t, back, ht, hback⟩
    have e : t = re0[i.val]! := by rw [← hp, ht]; simp [show i.val < 32 from hi]
    subst e
    step with hop i.val hi as ⟨y, hy⟩
    exact ⟨i', y, hi', by rw [hp]; exact hy, by rw [hback]⟩

/-- A map over pairs of units, unit by unit. -/
theorem map2_spec (op : SU → SU → Result SU) (P : ℕ → SU → SU → Prop) (re0 rhs : Units)
    (hop : ∀ i < 32, op (re0[i]!) (rhs[i]!) ⦃ y => P i (re0[i]!) y ⦄) :
    loop (map2Body op rhs) (⟨0#usize, 32#usize⟩, re0) ⦃ w =>
      ∀ j < 32, P j (re0[j]!) (w[j]!) ⦄ := by
  apply units_loop_spec _ P re0
  · intro i p hi
    simp [map2Body, Bridge.Refine.next_of_not_lt i 32#usize (by simpa using hi)]
  · intro i p hi hp
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 32#usize (by simpa using hi)
    simp only [map2Body, hn]
    step as ⟨t, back, ht, hback⟩
    have e : t = re0[i.val]! := by rw [← hp, ht]; simp [show i.val < 32 from hi]
    subst e
    step as ⟨t1, ht1⟩
    have e1 : t1 = rhs[i.val]! := by rw [ht1]; simp [show i.val < 32 from hi]
    subst e1
    step with hop i.val hi as ⟨y, hy⟩
    exact ⟨i', y, hi', by rw [hp]; exact hy, by rw [hback]⟩


/-- Barrett reduction of one coefficient: `fe - q ⌊(fe + 2^22) / 2^23⌋`. -/
theorem barrett_reduce_element_spec (fe : Std.I32) (h : fe.val < 2 ^ 31 - 2 ^ 22) :
    simd.portable.arithmetic.barrett_reduce_element fe ⦃ r =>
      r.val = fe.val - 8380417 * ((fe.val + 2 ^ 22) / 2 ^ 23) ⦄ := by
  unfold simd.portable.arithmetic.barrett_reduce_element
  have hb := i32_bounds fe
  step as ⟨i, hi, _⟩
  have ei : i.val = 2 ^ 22 := by rw [hi]; simp [I32.size, I32.numBits]; decide
  step as ⟨i1, hi1⟩
  step as ⟨qt, hqt, _⟩
  have eq : qt.val = (fe.val + 2 ^ 22) / 2 ^ 23 := by
    rw [hqt, hi1, ei, Int.shiftRight_eq_div_pow]; norm_num
  have hq : simd.traits.FIELD_MODULUS.val = 8380417 := by simp [simd.traits.FIELD_MODULUS]
  have q1 : -256 ≤ qt.val ∧ qt.val ≤ 256 := by rw [eq]; omega
  step as ⟨i2, hi2⟩
  step as ⟨r, hr⟩
  rw [hr, hi2, hq, eq]; ring

/-- Barrett reduction of every lane of a unit. -/
theorem barrett_reduce_simd_unit_spec (a : SU) (h : ∀ j < 8, (a.values[j]!).val < 2 ^ 31 - 2 ^ 22) :
    simd.portable.arithmetic.barrett_reduce_simd_unit a ⦃ r => ∀ j < 8,
      (r.values[j]!).val = (a.values[j]!).val -
        8380417 * (((a.values[j]!).val + 2 ^ 22) / 2 ^ 23) ⦄ := by
  unfold simd.portable.arithmetic.barrett_reduce_simd_unit
    simd.portable.arithmetic.barrett_reduce_simd_unit_loop
  simp only [lift, bind_ok, len_to_slice8]
  refine WP.spec_bind (lanes8_spec
    (fun x => simd.portable.arithmetic.barrett_reduce_simd_unit_loop.body x.1 x.2)
    (fun _ x y => y.val = x.val - 8380417 * ((x.val + 2 ^ 22) / 2 ^ 23)) a.values ?_ ?_)
    (fun w hw => by simpa using hw)
  · intro i v hi
    simp [simd.portable.arithmetic.barrett_reduce_simd_unit_loop.body,
      Bridge.Refine.next_of_not_lt i 8#usize (by simpa using hi)]
  · intro i v hi hv
    simp only [simd.portable.arithmetic.barrett_reduce_simd_unit_loop.body]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 8#usize (by simpa using hi)
    simp only [hn]
    step as ⟨x, hx⟩
    have ex : x = v[i.val]! := by rw [hx]; simp [show i.val < 8 from hi]
    step with barrett_reduce_element_spec x (by rw [ex, hv]; exact h i.val hi) as ⟨y, hy⟩
    step*
    subst_vars
    refine ⟨_, _, hi', ?_, rfl⟩
    simpa [show i.val < 8 from hi] using hy

/-- `montgomery_multiply_fe_by_fer` with its first cast already made. -/
theorem montgomery_multiply_cast_bind {β : Type} (x d : Std.I32) (k : Std.I32 → Result β) :
    Std.bind (lift (IScalar.cast IScalarTy.I64 d)) (fun i4 =>
      Std.bind (IScalar.cast IScalarTy.I64 x * i4) (fun i5 =>
      Std.bind (simd.portable.arithmetic.montgomery_reduce_element i5) k)) =
    Std.bind (simd.portable.arithmetic.montgomery_multiply_fe_by_fer x d) k := by
  simp only [simd.portable.arithmetic.montgomery_multiply_fe_by_fer, Std.bind_assoc, lift, bind_ok]

/-- Lane-wise Montgomery product of two units. -/
theorem montgomery_multiply_spec (a b : SU) :
    simd.portable.arithmetic.montgomery_multiply a b ⦃ r => ∀ j < 8,
      MontOf (r.values[j]!).val ((a.values[j]!).val * (b.values[j]!).val) ⦄ := by
  unfold simd.portable.arithmetic.montgomery_multiply
    simd.portable.arithmetic.montgomery_multiply_loop
  simp only [lift, bind_ok, len_to_slice8]
  refine WP.spec_bind (lanes8_spec
    (fun x => simd.portable.arithmetic.montgomery_multiply_loop.body b x.1 x.2)
    (fun j x y => MontOf y.val (x.val * (b.values[j]!).val)) a.values ?_ ?_)
    (fun w hw => by simpa using hw)
  · intro i v hi
    simp [simd.portable.arithmetic.montgomery_multiply_loop.body,
      Bridge.Refine.next_of_not_lt i 8#usize (by simpa using hi)]
  · intro i v hi _
    simp only [simd.portable.arithmetic.montgomery_multiply_loop.body]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 8#usize (by simpa using hi)
    simp only [hn]
    step as ⟨x, hx⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    subst hc
    rw [montgomery_multiply_cast_bind]
    step with montgomery_multiply_fe_by_fer_spec as ⟨y, hy⟩
    step*
    subst_vars
    refine ⟨_, _, hi', ?_, rfl⟩
    have hl : (↑v : List Std.I32).length = 8 := v.property
    have hl2 : (↑b.values : List Std.I32).length = 8 := b.values.property
    simpa [List.getElem?_eq_getElem (show i.val < (↑v : List Std.I32).length by omega),
      List.getElem?_eq_getElem (show i.val < (↑b.values : List Std.I32).length by omega)] using hy

/-- Shifting every lane of a unit left by 13 bits, then reducing. -/
theorem shift_left_then_reduce_spec (a : SU) (h : ∀ j < 8, 0 ≤ (a.values[j]!).val ∧
      (a.values[j]!).val < 2 ^ 10) :
    simd.portable.arithmetic.shift_left_then_reduce 13#i32 a ⦃ r => ∀ j < 8,
      (r.values[j]!).val = (a.values[j]!).val * 2 ^ 13 -
        8380417 * (((a.values[j]!).val * 2 ^ 13 + 2 ^ 22) / 2 ^ 23) ⦄ := by
  unfold simd.portable.arithmetic.shift_left_then_reduce
    simd.portable.arithmetic.shift_left_then_reduce_loop
  simp only [lift, bind_ok, len_to_slice8]
  refine WP.spec_bind (lanes8_spec
    (fun x => simd.portable.arithmetic.shift_left_then_reduce_loop.body 13#i32 x.1 x.2)
    (fun _ x y => y.val = x.val * 2 ^ 13) a.values ?_ ?_) ?_
  · intro i v hi
    simp [simd.portable.arithmetic.shift_left_then_reduce_loop.body,
      Bridge.Refine.next_of_not_lt i 8#usize (by simpa using hi)]
  · intro i v hi hv
    simp only [simd.portable.arithmetic.shift_left_then_reduce_loop.body]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 8#usize (by simpa using hi)
    simp only [hn]
    step as ⟨x, hx⟩
    have ex : x = v[i.val]! := by rw [hx]; simp [show i.val < 8 from hi]
    have hb := h i.val hi
    rw [← hv, ← ex] at hb
    step as ⟨y, hy, _⟩
    step*
    subst_vars
    refine ⟨_, _, hi', ?_, rfl⟩
    rw [hy, Int.shiftLeft_eq, ex, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits]]
    rw [ex] at hb
    exact bmod32_of_le (by omega) (by omega)
  · intro w hw
    apply WP.spec_mono (barrett_reduce_simd_unit_spec ⟨w⟩ (fun j hj => by
      have := h j hj; simp only at hw ⊢; rw [hw j hj]; omega))
    intro r hr j hj
    rw [hr j hj]; simp only at hw ⊢; rw [hw j hj]


/-- `map1_spec` for a loop whose body is `map1Body op`. -/
theorem map1_spec' {body : core.ops.range.Range Usize × Units →
      Result (ControlFlow (core.ops.range.Range Usize × Units) Units)} (op : SU → Result SU)
    (hbody : body = map1Body op) (P : ℕ → SU → SU → Prop) (re0 : Units)
    (hop : ∀ i < 32, op (re0[i]!) ⦃ y => P i (re0[i]!) y ⦄) :
    loop body (⟨0#usize, 32#usize⟩, re0) ⦃ w => ∀ j < 32, P j (re0[j]!) (w[j]!) ⦄ := by
  subst hbody; exact map1_spec op P re0 hop

/-- `map2_spec` for a loop whose body is `map2Body op rhs`. -/
theorem map2_spec' {body : core.ops.range.Range Usize × Units →
      Result (ControlFlow (core.ops.range.Range Usize × Units) Units)} (op : SU → SU → Result SU)
    (rhs : Units) (hbody : body = map2Body op rhs) (P : ℕ → SU → SU → Prop) (re0 : Units)
    (hop : ∀ i < 32, op (re0[i]!) (rhs[i]!) ⦃ y => P i (re0[i]!) y ⦄) :
    loop body (⟨0#usize, 32#usize⟩, re0) ⦃ w => ∀ j < 32, P j (re0[j]!) (w[j]!) ⦄ := by
  subst hbody; exact map2_spec op P re0 rhs hop

/-- **Sum of polynomials**, coefficient by coefficient. -/
theorem poly_add_spec (a b : Poly) (h : ∀ n < 256, -2 ^ 31 ≤ coeffZ a.simd_units n + coeffZ b.simd_units n ∧
      coeffZ a.simd_units n + coeffZ b.simd_units n < 2 ^ 31) :
    polynomial.PolynomialRingElement.add portableOps a b ⦃ c => ∀ n < 256,
      coeffZ c.simd_units n = coeffZ a.simd_units n + coeffZ b.simd_units n ⦄ := by
  unfold polynomial.PolynomialRingElement.add polynomial.PolynomialRingElement.add_loop
  simp only [lift, bind_ok, len_to_slice32]
  refine WP.spec_bind (map2_spec' simd.portable.arithmetic.add b.simd_units
    (by funext ⟨_, _⟩; rfl) (fun i x y => ∀ l < 8, (y.values[l]!).val = (x.values[l]!).val + ((b.simd_units[i]!).values[l]!).val) _
    (fun i hi => WP.spec_mono (add_spec _ _ (fun l hl => ?_)) (fun y hy => hy))) ?_
  · have := h (i * 8 + l) (by omega)
    simp only [coeffZ, lane, show (i * 8 + l) / 8 = i by omega, show (i * 8 + l) % 8 = l by omega] at this
    rw [i32_min, i32_max]; omega
  · intro w hw
    rw [WP.spec_ok]
    intro n hn
    exact hw (n / 8) (by omega) (n % 8) (by omega)


/-- **Difference of polynomials**, coefficient by coefficient. -/
theorem poly_subtract_spec (a b : Poly)
    (h : ∀ n < 256, -2 ^ 31 ≤ coeffZ a.simd_units n - coeffZ b.simd_units n ∧
      coeffZ a.simd_units n - coeffZ b.simd_units n < 2 ^ 31) :
    polynomial.PolynomialRingElement.subtract portableOps a b ⦃ c => ∀ n < 256,
      coeffZ c.simd_units n = coeffZ a.simd_units n - coeffZ b.simd_units n ⦄ := by
  unfold polynomial.PolynomialRingElement.subtract polynomial.PolynomialRingElement.subtract_loop
  simp only [lift, bind_ok, len_to_slice32]
  refine WP.spec_bind (map2_spec' simd.portable.arithmetic.subtract b.simd_units
    (by funext ⟨_, _⟩; rfl) (fun i x y => ∀ l < 8,
      (y.values[l]!).val = (x.values[l]!).val - ((b.simd_units[i]!).values[l]!).val) _
    (fun i hi => WP.spec_mono (subtract_spec _ _ (fun l hl => ?_)) (fun y hy => hy))) ?_
  · have := h (i * 8 + l) (by omega)
    simp only [coeffZ, lane, show (i * 8 + l) / 8 = i by omega, show (i * 8 + l) % 8 = l by omega] at this
    rw [i32_min, i32_max]; omega
  · intro w hw
    rw [WP.spec_ok]
    intro n hn
    exact hw (n / 8) (by omega) (n % 8) (by omega)

/-- **Product in the NTT domain**: the coefficient-wise Montgomery product. -/
theorem ntt_multiply_montgomery_spec (a b : Poly) :
    ntt.ntt_multiply_montgomery portableOps a b ⦃ c => ∀ n < 256,
      MontOf (coeffZ c.simd_units n) (coeffZ a.simd_units n * coeffZ b.simd_units n) ⦄ := by
  unfold ntt.ntt_multiply_montgomery ntt.ntt_multiply_montgomery_loop
  simp only [lift, bind_ok, len_to_slice32]
  refine WP.spec_bind (map2_spec' simd.portable.arithmetic.montgomery_multiply b.simd_units
    (by funext ⟨_, _⟩; rfl) (fun i x y => ∀ l < 8,
      MontOf (y.values[l]!).val ((x.values[l]!).val * ((b.simd_units[i]!).values[l]!).val)) _
    (fun i hi => montgomery_multiply_spec _ _)) ?_
  intro w hw
  rw [WP.spec_ok]
  intro n hn
  exact hw (n / 8) (by omega) (n % 8) (by omega)

/-- **Barrett reduction of a polynomial**, coefficient by coefficient. -/
theorem poly_barrett_reduce_spec (a : Poly)
    (h : ∀ n < 256, coeffZ a.simd_units n < 2 ^ 31 - 2 ^ 22) :
    polynomial.PolynomialRingElement.barrett_reduce portableOps a ⦃ c => ∀ n < 256,
      coeffZ c.simd_units n = coeffZ a.simd_units n -
        8380417 * ((coeffZ a.simd_units n + 2 ^ 22) / 2 ^ 23) ⦄ := by
  unfold polynomial.PolynomialRingElement.barrett_reduce polynomial.PolynomialRingElement.barrett_reduce_loop
  simp only [lift, bind_ok, len_to_slice32]
  refine WP.spec_bind (map1_spec' simd.portable.arithmetic.barrett_reduce_simd_unit
    (by funext ⟨_, _⟩; rfl) (fun _ x y => ∀ l < 8,
      (y.values[l]!).val = (x.values[l]!).val - 8380417 * (((x.values[l]!).val + 2 ^ 22) / 2 ^ 23)) _
    (fun i hi => WP.spec_mono (barrett_reduce_simd_unit_spec _ (fun l hl => ?_)) (fun y hy => hy))) ?_
  · have := h (i * 8 + l) (by omega)
    simpa only [coeffZ, lane, show (i * 8 + l) / 8 = i by omega, show (i * 8 + l) % 8 = l by omega]
      using this
  · intro w hw
    rw [WP.spec_ok]
    intro n hn
    exact hw (n / 8) (by omega) (n % 8) (by omega)

/-- **`t₁ · 2^13`, reduced**, coefficient by coefficient, for `t₁` in `[0, 2^10)`. -/
theorem poly_shift_left_then_reduce_spec (a : Poly)
    (h : ∀ n < 256, 0 ≤ coeffZ a.simd_units n ∧ coeffZ a.simd_units n < 2 ^ 10) :
    arithmetic.shift_left_then_reduce 13#i32 portableOps a ⦃ c => ∀ n < 256,
      coeffZ c.simd_units n = coeffZ a.simd_units n * 2 ^ 13 -
        8380417 * ((coeffZ a.simd_units n * 2 ^ 13 + 2 ^ 22) / 2 ^ 23) ⦄ := by
  unfold arithmetic.shift_left_then_reduce arithmetic.shift_left_then_reduce_loop
  simp only [lift, bind_ok, len_to_slice32]
  refine WP.spec_bind (map1_spec' (simd.portable.arithmetic.shift_left_then_reduce 13#i32)
    (by funext ⟨_, _⟩; rfl) (fun _ x y => ∀ l < 8,
      (y.values[l]!).val = (x.values[l]!).val * 2 ^ 13 -
        8380417 * (((x.values[l]!).val * 2 ^ 13 + 2 ^ 22) / 2 ^ 23)) _
    (fun i hi => WP.spec_mono (shift_left_then_reduce_spec _ (fun l hl => ?_)) (fun y hy => hy))) ?_
  · have := h (i * 8 + l) (by omega)
    simpa only [coeffZ, lane, show (i * 8 + l) / 8 = i by omega, show (i * 8 + l) % 8 = l by omega]
      using this
  · intro w hw
    rw [WP.spec_ok]
    intro n hn
    exact hw (n / 8) (by omega) (n % 8) (by omega)

/-- **The NTT of a polynomial** (`ntt::ntt`). -/
theorem poly_ntt_spec (B : ℤ) (re : Poly) (hB0 : Bounded re.simd_units B)
    (hB : B + 8 * 6285312 < 2 ^ 31) :
    ntt.ntt portableOps re ⦃ r => (∀ n < 256, coeffQ r.simd_units n = nttZ (coeffQ re.simd_units) n) ∧
      Bounded r.simd_units (B + 8 * 6285312) ⦄ := by
  unfold ntt.ntt
  simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.ntt]
  step with ntt_spec B re.simd_units hB0 hB as ⟨r, h1, h2⟩
  exact ⟨h1, h2⟩

/-- **The inverse NTT of a polynomial** (`ntt::invert_ntt_montgomery`). -/
theorem poly_invert_ntt_montgomery_spec (B : ℤ) (re : Poly) (hB0 : Bounded re.simd_units B)
    (hB1 : 3142656 ≤ B) (hB2 : B < 2 ^ 23) :
    ntt.invert_ntt_montgomery portableOps re ⦃ r =>
      (∀ n < 256, coeffQ r.simd_units n = 16382 * invZ (coeffQ re.simd_units) n) ∧
      Bounded r.simd_units 4211198 ⦄ := by
  unfold ntt.invert_ntt_montgomery
  simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.invert_ntt_montgomery]
  step with invert_ntt_montgomery_spec B re.simd_units hB0 hB1 hB2 as ⟨r, h1, h2⟩
  exact ⟨h1, h2⟩


/-! ## Rounding and hints on units -/

/-- The value of an entry just written into an eight-lane array. -/
theorem lanes_set_self (a : Std.Array Std.I32 8#usize) (i : Std.Usize) (x : Std.I32) (h : i.val < 8) :
    (a.set i x)[i.val]! = x := by simp [h]

/-- Writing one lane leaves the others. -/
theorem lanes_set_ne (a : Std.Array Std.I32 8#usize) (i : Std.Usize) (x : Std.I32) (j : ℕ)
    (h : i.val ≠ j) : (a.set i x)[j]! = a[j]! := by simp [h]

/-- **Power2Round on a unit.** -/
theorem power2round_spec (t0 t1 : SU)
    (h : ∀ j < 8, -8380417 < (t0.values[j]!).val ∧ (t0.values[j]!).val < 8380417) :
    simd.portable.arithmetic.power2round t0 t1 ⦃ r => ∀ j < 8,
      (r.2.values[j]!).val = ((t0.values[j]!).val % 8380417 + 4095) / 8192 ∧
      (r.1.values[j]!).val = (t0.values[j]!).val % 8380417 -
        8192 * (((t0.values[j]!).val % 8380417 + 4095) / 8192) ⦄ := by
  unfold simd.portable.arithmetic.power2round simd.portable.arithmetic.power2round_loop
  simp only [lift, bind_ok, len_to_slice8]
  apply WP.spec_bind (Bridge.Refine.range_loop_spec _ 8#usize
    (fun i (s : Std.Array Std.I32 8#usize × SU) =>
      (∀ j < i, (s.2.values[j]!).val = ((t0.values[j]!).val % 8380417 + 4095) / 8192 ∧
        (s.1[j]!).val = (t0.values[j]!).val % 8380417 -
          8192 * (((t0.values[j]!).val % 8380417 + 4095) / 8192)) ∧
      ∀ j, i ≤ j → s.1[j]! = t0.values[j]!)
    (fun s => ∀ j < 8, (s.2.values[j]!).val = ((t0.values[j]!).val % 8380417 + 4095) / 8192 ∧
        (s.1[j]!).val = (t0.values[j]!).val % 8380417 -
          8192 * (((t0.values[j]!).val % 8380417 + 4095) / 8192)) ?_ ?_ 0#usize _ (by simp)
    ⟨fun j hj => absurd hj (by simp), fun j _ => rfl⟩)
  · rintro ⟨a, b⟩ hw
    show WP.spec (ok (({ values := a } : SU), b)) _
    rw [WP.spec_ok]; exact hw
  · rintro i ⟨a, b⟩ hi ⟨h1, h2⟩
    have hi8 : i.val < 8 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 8#usize hi
    simp only [simd.portable.arithmetic.power2round_loop.body, hn]
    step as ⟨x, hx⟩
    have ex : x = t0.values[i.val]! := by rw [← h2 _ le_rfl, hx]; simp [hi8]
    have hb := h i.val hi8
    rw [← ex] at hb
    step with power2round_element_spec x hb.1 hb.2 as ⟨lo, hi1, hy1, hy2⟩
    step*
    refine ⟨i', (a1, ⟨a2⟩), hi', fun j hj => ?_, fun j hj => ?_, rfl⟩
    · by_cases hji : j = i.val
      · subst hji
        simp only [a1_post, a2_post, lanes_set_self _ _ _ hi8, ← ex]
        exact ⟨hy1, hy2⟩
      · simp only [a1_post, a2_post, lanes_set_ne _ _ _ _ (Ne.symm hji)]
        exact h1 j (by omega)
    · simp only [a1_post, lanes_set_ne _ _ _ _ (show i.val ≠ j by omega)]
      exact h2 j (by omega)
  · rintro i ⟨a, b⟩ hi ⟨h1, -⟩
    simp only [simd.portable.arithmetic.power2round_loop.body,
      Bridge.Refine.next_of_not_lt i 8#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done (a, b))) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by simpa using hj)⟩


/-- **Decompose on a unit.** -/
theorem decompose_spec (gamma2 : Std.I32) (u low high : SU)
    (hg : gamma2.val = 95232 ∨ gamma2.val = 261888)
    (h : ∀ j < 8, -8380417 < (u.values[j]!).val ∧ (u.values[j]!).val < 8380417) :
    simd.portable.arithmetic.decompose gamma2 u low high ⦃ r => ∀ j < 8,
      (r.2.values[j]!).val = decomposeHigh gamma2.val ((u.values[j]!).val % 8380417) ∧
      (r.1.values[j]!).val = decomposeLow gamma2.val ((u.values[j]!).val % 8380417) ⦄ := by
  unfold simd.portable.arithmetic.decompose simd.portable.arithmetic.decompose_loop
  simp only [lift, bind_ok, len_to_slice8]
  apply WP.spec_bind (Bridge.Refine.range_loop_spec _ 8#usize
    (fun i (s : Std.Array Std.I32 8#usize × SU) =>
      ∀ j < i, (s.2.values[j]!).val = decomposeHigh gamma2.val ((u.values[j]!).val % 8380417) ∧
        (s.1[j]!).val = decomposeLow gamma2.val ((u.values[j]!).val % 8380417))
    (fun s => ∀ j < 8, (s.2.values[j]!).val = decomposeHigh gamma2.val ((u.values[j]!).val % 8380417) ∧
        (s.1[j]!).val = decomposeLow gamma2.val ((u.values[j]!).val % 8380417)) ?_ ?_ 0#usize _
    (by simp) (fun j hj => absurd hj (by simp)))
  · rintro ⟨a, b⟩ hw
    show WP.spec (ok (({ values := a } : SU), b)) _
    rw [WP.spec_ok]; exact hw
  · rintro i ⟨a, b⟩ hi h1
    have hi8 : i.val < 8 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 8#usize hi
    simp only [simd.portable.arithmetic.decompose_loop.body, hn]
    step as ⟨x, hx⟩
    have ex : x = u.values[i.val]! := by rw [hx]; simp [hi8]
    have hb := h i.val hi8
    rw [← ex] at hb
    step with decompose_element_spec gamma2 x hg hb.1 hb.2 as ⟨lo, hi1, hy1, hy2⟩
    step*
    refine ⟨i', (a1, ⟨a2⟩), hi', fun j hj => ?_, rfl⟩
    by_cases hji : j = i.val
    · subst hji
      simp only [a1_post, a2_post, lanes_set_self _ _ _ hi8, ← ex]
      exact ⟨hy1, hy2⟩
    · simp only [a1_post, a2_post, lanes_set_ne _ _ _ _ (Ne.symm hji)]
      exact h1 j (by omega)
  · rintro i ⟨a, b⟩ hi h1
    simp only [simd.portable.arithmetic.decompose_loop.body,
      Bridge.Refine.next_of_not_lt i 8#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done (a, b))) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by simpa using hj)⟩

/-- The number of ones among the first `i` hint bits of a unit. -/
def hintCount (low high : SU) (g : ℤ) (i : ℕ) : ℕ :=
  ((List.range i).map fun j =>
    (oneHint (low.values[j]!).val (high.values[j]!).val g).toNat).sum

/-- **The hint bits of a unit** and their number. -/
theorem compute_hint_spec (low high hint : SU) (gamma2 : Std.I32) (hg : 0 ≤ gamma2.val) :
    simd.portable.arithmetic.compute_hint low high gamma2 hint ⦃ r =>
      r.1.val = hintCount low high gamma2.val 8 ∧ ∀ j < 8,
      (r.2.values[j]!).val = oneHint (low.values[j]!).val (high.values[j]!).val gamma2.val ⦄ := by
  unfold simd.portable.arithmetic.compute_hint simd.portable.arithmetic.compute_hint_loop
  simp only [lift, bind_ok, len_to_slice8]
  apply WP.spec_bind (Bridge.Refine.range_loop_spec _ 8#usize
    (fun i (s : Std.Array Std.I32 8#usize × Std.Usize) =>
      s.2.val = hintCount low high gamma2.val i ∧ ∀ j < i,
        (s.1[j]!).val = oneHint (low.values[j]!).val (high.values[j]!).val gamma2.val)
    (fun s => s.2.val = hintCount low high gamma2.val 8 ∧ ∀ j < 8,
        (s.1[j]!).val = oneHint (low.values[j]!).val (high.values[j]!).val gamma2.val) ?_ ?_
    0#usize _ (by simp) ⟨by simp [hintCount], fun j hj => absurd hj (by simp)⟩)
  · rintro ⟨a, b⟩ hw
    show WP.spec (ok (b, ({ values := a } : SU))) _
    rw [WP.spec_ok]; exact hw
  · rintro i ⟨a, c⟩ hi ⟨h1, h2⟩
    have hi8 : i.val < 8 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 8#usize hi
    simp only [simd.portable.arithmetic.compute_hint_loop.body, hn]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with compute_one_hint_spec x y gamma2 hg as ⟨z, hz⟩
    have ex : x = low.values[i.val]! := by rw [hx]; simp [hi8]
    have ey : y = high.values[i.val]! := by rw [hy]; simp [hi8]
    rw [ex, ey] at hz
    have h01 : z.val = 0 ∨ z.val = 1 := by rw [hz, oneHint]; split_ifs <;> simp
    have hcount : hintCount low high gamma2.val (i.val + 1) = hintCount low high gamma2.val i.val +
        z.val.toNat := by
      simp [hintCount, List.range_succ, hz]
    have hc8 : hintCount low high gamma2.val i.val ≤ i.val := by
      unfold hintCount
      have : ∀ j : ℕ, (oneHint (low.values[j]!).val (high.values[j]!).val gamma2.val).toNat ≤ 1 := by
        intro j; unfold oneHint; split_ifs <;> simp
      calc _ ≤ ((List.range i.val).map fun _ => 1).sum :=
            List.sum_le_sum (fun j _ => this j)
        _ = i.val := by simp
    step as ⟨a1, ha1⟩
    step as ⟨i4, hi4⟩
    have e4 : i4 = z := by rw [hi4, ha1]; simp []
    subst e4
    step with IScalar.hcast_inBounds_spec .Usize i4 ⟨by omega, by
      have : i4.val ≤ 1 := by omega
      scalar_tac⟩ as ⟨i5, hi5⟩
    step as ⟨c1, hc1⟩
    refine ⟨i', (a1, c1), hi', ?_, fun j hj => ?_, rfl⟩
    · simp only at h1 ⊢
      rw [hc1, h1, hcount]
      rcases h01 with h0 | h0 <;> rw [h0] at hi5 ⊢ <;> simp <;> omega
    · by_cases hji : j = i.val
      · subst hji
        simp only [ha1, lanes_set_self _ _ _ hi8]
        exact hz
      · simp only [ha1, lanes_set_ne _ _ _ _ (Ne.symm hji)]
        exact h2 j (by omega)
  · rintro i ⟨a, c⟩ hi h1
    simp only [simd.portable.arithmetic.compute_hint_loop.body,
      Bridge.Refine.next_of_not_lt i 8#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done (a, c))) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, h1⟩


/-- **UseHint on a unit.** -/
theorem use_hint_spec (gamma2 : Std.I32) (u hint : SU)
    (hg : gamma2.val = 95232 ∨ gamma2.val = 261888)
    (h : ∀ j < 8, -8380417 < (u.values[j]!).val ∧ (u.values[j]!).val < 8380417)
    (hh : ∀ j < 8, (hint.values[j]!).val = 0 ∨ (hint.values[j]!).val = 1) :
    simd.portable.arithmetic.use_hint gamma2 u hint ⦃ r => ∀ j < 8,
      (r.values[j]!).val = useOneHint gamma2.val ((u.values[j]!).val % 8380417)
        (hint.values[j]!).val ⦄ := by
  unfold simd.portable.arithmetic.use_hint simd.portable.arithmetic.use_hint_loop
  simp only [lift, bind_ok, len_to_slice8]
  apply WP.spec_bind (Bridge.Refine.range_loop_spec _ 8#usize
    (fun i (a : Std.Array Std.I32 8#usize) =>
      (∀ j < i, (a[j]!).val = useOneHint gamma2.val ((u.values[j]!).val % 8380417)
        (hint.values[j]!).val) ∧ ∀ j, i ≤ j → a[j]! = hint.values[j]!)
    (fun a => ∀ j < 8, (a[j]!).val = useOneHint gamma2.val ((u.values[j]!).val % 8380417)
        (hint.values[j]!).val) ?_ ?_ 0#usize _ (by simp)
    ⟨fun j hj => absurd hj (by simp), fun j _ => rfl⟩)
  · intro a hw
    rw [WP.spec_ok]; exact hw
  · rintro i a hi ⟨h1, h2⟩
    have hi8 : i.val < 8 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 8#usize hi
    simp only [simd.portable.arithmetic.use_hint_loop.body, hn]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ex : x = u.values[i.val]! := by rw [hx]; simp [hi8]
    have ey : y = hint.values[i.val]! := by rw [← h2 _ le_rfl, hy]; simp [hi8]
    have hb := h i.val hi8
    have hb2 := hh i.val hi8
    rw [← ex] at hb; rw [← ey] at hb2
    step with use_one_hint_spec gamma2 x y hg hb.1 hb.2 hb2 as ⟨z, hz⟩
    step as ⟨a1, ha1⟩
    refine ⟨i', a1, hi', fun j hj => ?_, fun j hj => ?_, rfl⟩
    · by_cases hji : j = i.val
      · subst hji
        rw [ha1, lanes_set_self _ _ _ hi8, hz, ex, ey]
      · rw [ha1, lanes_set_ne _ _ _ _ (Ne.symm hji)]
        exact h1 j (by omega)
    · rw [ha1, lanes_set_ne _ _ _ _ (show i.val ≠ j by omega)]
      exact h2 j (by omega)
  · rintro i a hi ⟨h1, -⟩
    simp only [simd.portable.arithmetic.use_hint_loop.body,
      Bridge.Refine.next_of_not_lt i 8#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done a)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by simpa using hj)⟩

/-- **The norm check on a unit**: whether some lane has absolute value at least `bound`. -/
theorem infinity_norm_exceeds_spec (u : SU) (bound : Std.I32)
    (h : ∀ j < 8, -2 ^ 30 ≤ (u.values[j]!).val ∧ (u.values[j]!).val < 2 ^ 30) :
    simd.portable.arithmetic.infinity_norm_exceeds u bound ⦃ r =>
      (r = true ↔ ∃ j < 8, bound.val ≤ |(u.values[j]!).val|) ⦄ := by
  unfold simd.portable.arithmetic.infinity_norm_exceeds simd.portable.arithmetic.infinity_norm_exceeds_loop
  simp only [lift, bind_ok, len_to_slice8]
  apply WP.spec_bind (Bridge.Refine.range_loop_spec _ 8#usize
    (fun i (r : Std.U8) => (r.val = 0 ∨ r.val = 1) ∧
      (r.val = 1 ↔ ∃ j < i, bound.val ≤ |(u.values[j]!).val|))
    (fun r => (r.val = 0 ∨ r.val = 1) ∧
      (r.val = 1 ↔ ∃ j < 8, bound.val ≤ |(u.values[j]!).val|)) ?_ ?_ 0#usize _ (by simp)
    ⟨by simp, by simp⟩)
  · rintro r ⟨h01, hiff⟩
    rw [WP.spec_ok, ← hiff]
    rcases h01 with h0 | h0
    · have : r = 0#u8 := by rw [UScalar.eq_equiv]; exact h0
      simp [this]
    · have : r ≠ 0#u8 := fun e => by rw [e] at h0; simp at h0
      simp [this, h0]
  · rintro i r hi ⟨h01, hiff⟩
    have hi8 : i.val < 8 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 8#usize hi
    simp only [simd.portable.arithmetic.infinity_norm_exceeds_loop.body, hn]
    step as ⟨c, hc⟩
    have ec : c = u.values[i.val]! := by rw [hc]; simp [hi8]
    have hb := h i.val hi8
    rw [← ec] at hb
    step as ⟨sg, hsg, _⟩
    step as ⟨c2, hc2⟩
    step as ⟨i2, hi2, _⟩
    rw [sign_mask_and _ hsg, hc2] at hi2
    have en : c.val - i2.val = |c.val| := by
      rw [hi2]; split
      · rw [abs_of_neg (by omega)]; ring
      · rw [abs_of_nonneg (by omega)]; ring
    have habs := abs_le.2 (show -2 ^ 30 ≤ c.val ∧ c.val ≤ 2 ^ 30 by omega)
    step as ⟨nm, hnm⟩
    step as ⟨ex, hex⟩
    step as ⟨r1, hr1, _⟩
    have hge : (nm ≥ bound) ↔ bound.val ≤ |c.val| := by
      rw [← en, ← hnm]; exact Iff.rfl
    have key : ∀ a b : Std.U8, (a.val = 0 ∨ a.val = 1) → (b.val = 0 ∨ b.val = 1) →
        (a ||| b).val = if a.val = 1 ∨ b.val = 1 then 1 else 0 := by
      intro a b ha hb
      have ea : a = 0#u8 ∨ a = 1#u8 := by
        rcases ha with h | h <;> [left; right] <;> rw [UScalar.eq_equiv] <;> simpa using h
      have eb : b = 0#u8 ∨ b = 1#u8 := by
        rcases hb with h | h <;> [left; right] <;> rw [UScalar.eq_equiv] <;> simpa using h
      rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> decide
    have hx01 : ex.val = 0 ∨ ex.val = 1 := by
      rw [hex]; cases decide (nm ≥ bound) <;> simp
    rw [key r ex h01 hx01] at hr1
    refine ⟨i', r1, hi', ?_, ?_, rfl⟩
    · rw [hr1]; split <;> simp
    · have hx1 : ex.val = 1 ↔ bound.val ≤ |(u.values[i.val]!).val| := by
        rw [hex, ← ec, ← hge]; cases h : decide (nm ≥ bound) <;> simp_all
      rw [hr1]
      constructor
      · intro h1
        split at h1
        · rename_i hc
          rcases hc with hc | hc
          · obtain ⟨j, hj, hjb⟩ := hiff.1 hc; exact ⟨j, by omega, hjb⟩
          · exact ⟨i.val, by omega, hx1.1 hc⟩
        · simp at h1
      · rintro ⟨j, hj, hjb⟩
        have hc : r.val = 1 ∨ ex.val = 1 := by
          by_cases hji : j = i.val
          · subst hji; exact Or.inr (hx1.2 hjb)
          · exact Or.inl (hiff.2 ⟨j, by omega, hjb⟩)
        simp only [hc, ↓reduceIte]
  · rintro i r hi hinv
    simp only [simd.portable.arithmetic.infinity_norm_exceeds_loop.body,
      Bridge.Refine.next_of_not_lt i 8#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done r)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, by simpa using hinv⟩

end Bridge.MlDsa
