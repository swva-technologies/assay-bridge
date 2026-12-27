module

public import Bridge.MlKem.Scalar
public import Bridge.Refine.Loop
import Mathlib.Tactic.IntervalCases

/-!
# The portable vector operations of `libcrux-ml-kem`

A `PortableVector` holds 16 coefficients as `i16` values. Most of its operations loop over the 16
lanes and replace each by a function of it; `lanes_spec` turns such a loop into a statement about
every lane, from one about a single iteration. The statements below are about the values of the
lanes as integers (`(v.elements[j]!).val`), and say which bounds keep the build with overflow
checks from panicking.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlKem
open libcrux_ml_kem

attribute [step] montgomery_reduce_spec barrett_reduce_spec montgomery_multiply_spec

/-- The portable vector type. -/
abbrev PV := vector.portable.vector_type.PortableVector

/-- **Loop rule for the lanes of a vector.** If the iteration at index `i` replaces lane `i` by a
value `y` related to it by `P i`, the loop over the 16 lanes returns a vector whose every lane is
related to the original one. The iteration may assume that lane `i` still has its original value. -/
theorem lanes_spec (body : core.ops.range.Range Usize × PV →
      Result (ControlFlow (core.ops.range.Range Usize × PV) PV))
    (P : ℕ → Std.I16 → Std.I16 → Prop) (v0 : PV)
    (hdone : ∀ (i : Usize) (v : PV), ¬ i.val < 16 → body (⟨i, 16#usize⟩, v) = ok (done v))
    (hstep : ∀ (i : Usize) (v : PV), i.val < 16 → v.elements[i.val]! = v0.elements[i.val]! →
      body (⟨i, 16#usize⟩, v) ⦃ r =>
      ∃ (i' : Usize) (y : Std.I16), i'.val = i.val + 1 ∧ P i.val (v.elements[i.val]!) y ∧
        r = cont (⟨i', 16#usize⟩, ⟨v.elements.set i y⟩) ⦄) :
    loop body (⟨0#usize, 16#usize⟩, v0) ⦃ w =>
      ∀ j < 16, P j (v0.elements[j]!) (w.elements[j]!) ⦄ := by
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => x.1.«end» = 16#usize ∧ x.1.start.val ≤ 16 ∧
      (∀ j < x.1.start.val, P j (v0.elements[j]!) (x.2.elements[j]!)) ∧
      (∀ j, x.1.start.val ≤ j → x.2.elements[j]! = v0.elements[j]!))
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

/-- The iterator over the lanes, once finished, yields nothing. -/
theorem next_done (i : Usize) (h : ¬ i.val < 16) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, 16#usize⟩ =
      ok (none, ⟨i, 16#usize⟩) :=
  Bridge.Refine.next_of_not_lt i 16#usize (by simpa using h)

/-- One iteration of a lane loop: rewrite the iterator, then run the body. -/
macro "lane_step" h:term : tactic => `(tactic| (
  obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using $h)
  simp only [hn]
  step*
  all_goals first
    | (subst_vars; refine ⟨_, _, hi', ?_, rfl⟩; simp_all)
    | simp_all))

/-- The same, with more lemmas for the final `simp_all`. -/
macro "lane_step" h:term " with " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
  obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using $h)
  simp only [hn]
  step*
  all_goals first
    | (subst_vars; refine ⟨_, _, hi', ?_, rfl⟩; simp_all [$ls,*])
    | simp_all [$ls,*]))

/-! ## Addition, subtraction, scaling -/

/-- Lane-wise addition. -/
theorem add_spec (a b : PV) (h : ∀ j < 16, I16.min ≤ (a.elements[j]!).val + (b.elements[j]!).val ∧
      (a.elements[j]!).val + (b.elements[j]!).val ≤ I16.max) :
    vector.portable.arithmetic.add a b ⦃ c => ∀ j < 16,
      (c.elements[j]!).val = (a.elements[j]!).val + (b.elements[j]!).val ⦄ := by
  unfold vector.portable.arithmetic.add vector.portable.arithmetic.add_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec (fun x => vector.portable.arithmetic.add_loop.body b x.1 x.2)
    (fun j x y => y.val = x.val + (b.elements[j]!).val) a ?_ ?_) (fun _ h => h)
  · intro i v hi
    simp [vector.portable.arithmetic.add_loop.body, next_done i hi]
  · intro i v hi hv
    have := h i.val hi
    simp only [vector.portable.arithmetic.add_loop.body]
    lane_step hi

/-- Lane-wise subtraction. -/
theorem sub_spec (a b : PV) (h : ∀ j < 16, I16.min ≤ (a.elements[j]!).val - (b.elements[j]!).val ∧
      (a.elements[j]!).val - (b.elements[j]!).val ≤ I16.max) :
    vector.portable.arithmetic.sub a b ⦃ c => ∀ j < 16,
      (c.elements[j]!).val = (a.elements[j]!).val - (b.elements[j]!).val ⦄ := by
  unfold vector.portable.arithmetic.sub vector.portable.arithmetic.sub_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec (fun x => vector.portable.arithmetic.sub_loop.body b x.1 x.2)
    (fun j x y => y.val = x.val - (b.elements[j]!).val) a ?_ ?_) (fun _ h => h)
  · intro i v hi
    simp [vector.portable.arithmetic.sub_loop.body, next_done i hi]
  · intro i v hi hv
    have := h i.val hi
    simp only [vector.portable.arithmetic.sub_loop.body]
    lane_step hi

/-- Lane-wise multiplication by a constant. -/
theorem multiply_by_constant_spec (a : PV) (c : Std.I16)
    (h : ∀ j < 16, I16.min ≤ (a.elements[j]!).val * c.val ∧
      (a.elements[j]!).val * c.val ≤ I16.max) :
    vector.portable.arithmetic.multiply_by_constant a c ⦃ r => ∀ j < 16,
      (r.elements[j]!).val = (a.elements[j]!).val * c.val ⦄ := by
  unfold vector.portable.arithmetic.multiply_by_constant
    vector.portable.arithmetic.multiply_by_constant_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec
    (fun x => vector.portable.arithmetic.multiply_by_constant_loop.body c x.1 x.2)
    (fun _ x y => y.val = x.val * c.val) a ?_ ?_) (fun _ h => h)
  · intro i v hi
    simp [vector.portable.arithmetic.multiply_by_constant_loop.body, next_done i hi]
  · intro i v hi hv
    have := h i.val hi
    simp only [vector.portable.arithmetic.multiply_by_constant_loop.body]
    lane_step hi

/-! ## Reductions -/

/-- Lane-wise Barrett reduction. -/
theorem barrett_reduce_vec_spec (a : PV)
    (h : ∀ j < 16, -31625 ≤ (a.elements[j]!).val ∧ (a.elements[j]!).val ≤ 31625) :
    vector.portable.arithmetic.barrett_reduce a ⦃ r => ∀ j < 16,
      ∃ Q : ℤ, (r.elements[j]!).val = (a.elements[j]!).val - Q * 3329 ∧
        -1664 ≤ (r.elements[j]!).val ∧ (r.elements[j]!).val ≤ 1664 ⦄ := by
  unfold vector.portable.arithmetic.barrett_reduce vector.portable.arithmetic.barrett_reduce_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec
    (fun x => vector.portable.arithmetic.barrett_reduce_loop.body x.1 x.2)
    (fun _ x y => ∃ Q : ℤ, y.val = x.val - Q * 3329 ∧ -1664 ≤ y.val ∧ y.val ≤ 1664) a ?_ ?_)
    (fun _ h => h)
  · intro i v hi
    simp [vector.portable.arithmetic.barrett_reduce_loop.body, next_done i hi]
  · intro i v hi hv
    have := h i.val hi
    simp only [vector.portable.arithmetic.barrett_reduce_loop.body]
    lane_step hi

/-- Lane-wise Montgomery multiplication by a constant: lane `j` becomes `r` with
`r · 2^16 = a_j · c - k · q`. -/
theorem montgomery_multiply_by_constant_spec (a : PV) (c : Std.I16) :
    vector.portable.arithmetic.montgomery_multiply_by_constant a c ⦃ r => ∀ j < 16,
      ∃ k : ℤ, (r.elements[j]!).val * 65536 = (a.elements[j]!).val * c.val - k * 3329 ∧
        -32768 ≤ k ∧ k ≤ 32767 ⦄ := by
  unfold vector.portable.arithmetic.montgomery_multiply_by_constant
    vector.portable.arithmetic.montgomery_multiply_by_constant_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec
    (fun x => vector.portable.arithmetic.montgomery_multiply_by_constant_loop.body c x.1 x.2)
    (fun _ x y => ∃ k : ℤ, y.val * 65536 = x.val * c.val - k * 3329 ∧ -32768 ≤ k ∧ k ≤ 32767)
    a ?_ ?_) (fun _ h => h)
  · intro i v hi
    simp [vector.portable.arithmetic.montgomery_multiply_by_constant_loop.body, next_done i hi]
  · intro i v hi hv
    simp only [vector.portable.arithmetic.montgomery_multiply_by_constant_loop.body]
    lane_step hi

/-- Lane-wise conditional subtraction of `q`. -/
theorem cond_subtract_3329_spec (a : PV) :
    vector.portable.arithmetic.cond_subtract_3329 a ⦃ r => ∀ j < 16,
      (r.elements[j]!).val = if 3329 ≤ (a.elements[j]!).val then (a.elements[j]!).val - 3329
        else (a.elements[j]!).val ⦄ := by
  unfold vector.portable.arithmetic.cond_subtract_3329
    vector.portable.arithmetic.cond_subtract_3329_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec
    (fun x => vector.portable.arithmetic.cond_subtract_3329_loop.body x.1 x.2)
    (fun _ x y => y.val = if 3329 ≤ x.val then x.val - 3329 else x.val) a ?_ ?_) (fun _ h => h)
  · intro i v hi
    simp [vector.portable.arithmetic.cond_subtract_3329_loop.body, next_done i hi]
  · intro i v hi hv
    simp only [vector.portable.arithmetic.cond_subtract_3329_loop.body,
      libcrux_secrets.traits.Declassify.Blanket.declassify]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [hn]
    step*
    · subst_vars
      refine ⟨_, _, hi', ?_, rfl⟩
      simp_all
    · refine ⟨i', v.elements[i.val]!, hi', ?_, ?_⟩
      · simp_all
      · rw [Array.getElem!_Nat_eq, Array.set_getElem!_eq]

/-- An `i16` value shifted right by 15 is `-1` if it is negative and `0` otherwise. -/
theorem shr15_eq (x : Std.I16) :
    HShiftRight.hShiftRight x.val (15 : ℕ) = if x.val < 0 then -1 else 0 := by
  have := x.hmin; have := x.hmax
  rw [Int.shiftRight_eq_div_pow]
  simp only [IScalarTy.numBits] at *
  split <;> omega

/-- Lane-wise arithmetic right shift by 15: the sign of each lane. -/
theorem shift_right_15_spec (a : PV) :
    vector.portable.arithmetic.shift_right 15#i32 a ⦃ r => ∀ j < 16,
      (r.elements[j]!).val = if (a.elements[j]!).val < 0 then -1 else 0 ⦄ := by
  unfold vector.portable.arithmetic.shift_right vector.portable.arithmetic.shift_right_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec
    (fun x => vector.portable.arithmetic.shift_right_loop.body 15#i32 x.1 x.2)
    (fun _ x y => y.val = if x.val < 0 then -1 else 0) a ?_ ?_) (fun _ h => h)
  · intro i v hi
    simp [vector.portable.arithmetic.shift_right_loop.body, next_done i hi]
  · intro i v hi hv
    simp only [vector.portable.arithmetic.shift_right_loop.body]
    lane_step hi with [shr15_eq]

/-- Lane-wise bitwise and with a constant. -/
theorem bitwise_and_with_constant_spec (a : PV) (c : Std.I16) :
    vector.portable.arithmetic.bitwise_and_with_constant a c ⦃ r => ∀ j < 16,
      (r.elements[j]!).val = (a.elements[j]! &&& c).val ⦄ := by
  unfold vector.portable.arithmetic.bitwise_and_with_constant
    vector.portable.arithmetic.bitwise_and_with_constant_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec
    (fun x => vector.portable.arithmetic.bitwise_and_with_constant_loop.body c x.1 x.2)
    (fun _ x y => y.val = (x &&& c).val) a ?_ ?_) (fun _ h => h)
  · intro i v hi
    simp [vector.portable.arithmetic.bitwise_and_with_constant_loop.body, next_done i hi]
  · intro i v hi hv
    simp only [vector.portable.arithmetic.bitwise_and_with_constant_loop.body]
    lane_step hi

/-- `-1 &&& c = c` and `0 &&& c = 0` on `i16`. -/
theorem and_sign (y c : Std.I16) (h : y.val = -1 ∨ y.val = 0) :
    (y &&& c).val = if y.val < 0 then c.val else 0 := by
  rcases h with h | h
  · have hy : y = (-1)#i16 := IScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hy
    have hb : ((-1)#i16 : Std.I16).bv = BitVec.allOnes _ := by decide
    have : ((-1)#i16 &&& c) = c := (IScalar.eq_equiv_bv_eq _ _).2 (by
      rw [IScalar.bv_and, hb, BitVec.allOnes_and])
    rw [this, h]; simp
  · have hy : y = 0#i16 := IScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hy
    have hb : ((0)#i16 : Std.I16).bv = 0 := by decide
    have : ((0)#i16 &&& c) = 0#i16 := (IScalar.eq_equiv_bv_eq _ _).2 (by
      rw [IScalar.bv_and, hb]; exact BitVec.zero_and)
    rw [this, h]; simp

/-- **The representative in `[0, q)`** of a lane in `(-q, q)`: `q` is added to the negative
lanes. -/
theorem to_unsigned_representative_spec (a : PV) :
    vector.portable.arithmetic.to_unsigned_representative a ⦃ r => ∀ j < 16,
      (r.elements[j]!).val = if (a.elements[j]!).val < 0 then (a.elements[j]!).val + 3329
        else (a.elements[j]!).val ⦄ := by
  unfold vector.portable.arithmetic.to_unsigned_representative
  step with shift_right_15_spec as ⟨t, ht⟩
  step with bitwise_and_with_constant_spec as ⟨fm, hfm⟩
  have hfm' : ∀ j < 16, (fm.elements[j]!).val = if (a.elements[j]!).val < 0 then 3329 else 0 := by
    intro j hj
    rw [hfm j hj, and_sign _ _ (by rw [ht j hj]; split <;> simp), ht j hj]
    split <;> simp [vector.traits.FIELD_MODULUS]
  apply WP.spec_mono (add_spec a fm ?_)
  · intro r hr j hj
    rw [hr j hj, hfm' j hj]
    split <;> ring
  · intro j hj
    have := (a.elements[j]!).hmin; have := (a.elements[j]!).hmax
    rw [hfm' j hj]
    simp only [i16_min, i16_max, IScalarTy.numBits] at *
    split <;> omega

/-! ## Butterflies -/

/-- One forward butterfly on lanes `i` and `j`: lane `i` becomes `a_i + t` and lane `j` becomes
`a_i - t`, with `t = montRed (a_j · ζ)`. -/
theorem ntt_step_spec (v : PV) (z : Std.I16) (i j : Usize) (hi : i.val < 16) (hj : j.val < 16)
    (hz : -1664 ≤ z.val ∧ z.val ≤ 1664)
    (hbi : -30270 ≤ (v.elements[i.val]!).val ∧ (v.elements[i.val]!).val ≤ 30270)
    (hbj : -30270 ≤ (v.elements[j.val]!).val ∧ (v.elements[j.val]!).val ≤ 30270) :
    vector.portable.ntt.ntt_step v z i j ⦃ r => ∃ x y : Std.I16,
      x.val = (v.elements[i.val]!).val - montRed ((v.elements[j.val]!).val * z.val) ∧
      y.val = (v.elements[i.val]!).val + montRed ((v.elements[j.val]!).val * z.val) ∧
      r.elements = (v.elements.set j x).set i y ⦄ := by
  unfold vector.portable.ntt.ntt_step
  simp only [libcrux_secrets.traits.Classify.Blanket.classify]
  have hb := montRed_mul_bound (b := (v.elements[j.val]!).val) (by omega) (by omega) hz.1 hz.2
  have ej : v.elements[j.val]! = (↑v.elements : List Std.I16)[j.val]'(by simpa using hj) := by
    simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem]; rfl
  have ei : v.elements[i.val]! = (↑v.elements : List Std.I16)[i.val]'(by simpa using hi) := by
    simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem]; rfl
  rw [ej] at hbj hb ⊢; rw [ei] at hbi ⊢
  step
  step with montgomery_multiply_eq as ⟨t, ht⟩
  step*

/-- The lanes after a layer of forward butterflies of length `len` inside a vector: lane `l` is in
group `l / (2 len)`, whose twiddle is `zf (l / (2 len))`. -/
def fwdLane (a : ℕ → ℤ) (zf : ℕ → ℤ) (len l : ℕ) : ℤ :=
  if l % (2 * len) < len then a l + montRed (a (l + len) * zf (l / (2 * len)))
  else a (l - len) - montRed (a l * zf (l / (2 * len)))

/-- The lanes of a vector, as integers. -/
def laneZ (v : PV) (l : ℕ) : ℤ := (v.elements[l]!).val

/-- The lanes after a layer of inverse butterflies of length `len` inside a vector: the low lane
of a pair becomes the Barrett reduction of the sum, the high lane the Montgomery product of the
difference and the group's twiddle. -/
def invLane (a : ℕ → ℤ) (zf : ℕ → ℤ) (len l : ℕ) : ℤ :=
  if l % (2 * len) < len then barRed (a (l + len) + a l)
  else montRed ((a l - a (l - len)) * zf (l / (2 * len)))

/-- One inverse butterfly on lanes `i` and `j`: lane `i` becomes `barRed (a_j + a_i)` and lane `j`
becomes `montRed ((a_j - a_i) · ζ)`. -/
theorem inv_ntt_step_spec (v : PV) (z : Std.I16) (i j : Usize) (hi : i.val < 16) (hj : j.val < 16)
    (hbi : -15812 ≤ (v.elements[i.val]!).val ∧ (v.elements[i.val]!).val ≤ 15812)
    (hbj : -15812 ≤ (v.elements[j.val]!).val ∧ (v.elements[j.val]!).val ≤ 15812) :
    vector.portable.ntt.inv_ntt_step v z i j ⦃ r => ∃ x y : Std.I16,
      x.val = barRed ((v.elements[j.val]!).val + (v.elements[i.val]!).val) ∧
      y.val = montRed (((v.elements[j.val]!).val - (v.elements[i.val]!).val) * z.val) ∧
      r.elements = (v.elements.set i x).set j y ⦄ := by
  unfold vector.portable.ntt.inv_ntt_step
  simp only [libcrux_secrets.traits.Classify.Blanket.classify]
  have ej : v.elements[j.val]! = (↑v.elements : List Std.I16)[j.val]'(by simpa using hj) := by
    simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem]; rfl
  have ei : v.elements[i.val]! = (↑v.elements : List Std.I16)[i.val]'(by simpa using hi) := by
    simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem]; rfl
  rw [ej] at hbj ⊢; rw [ei] at hbi ⊢
  step; step; step; step
  step with barrett_reduce_eq as ⟨o0, h0⟩
  step with montgomery_multiply_eq as ⟨o1, h1⟩
  step*

/-- Forward layer 3 inside a vector: butterflies of length 8. -/
theorem ntt_layer_3_spec (v : PV) (z : Std.I16)
    (hz : -1664 ≤ z.val ∧ z.val ≤ 1664)
    (hB : ∀ l < 16, -30270 ≤ laneZ v l ∧ laneZ v l ≤ 30270) :
    vector.portable.ntt.ntt_layer_3_step v z ⦃ r =>
      ∀ l < 16, laneZ r l = fwdLane (laneZ v) (fun _ => z.val) 8 l ⦄ := by
  unfold vector.portable.ntt.ntt_layer_3_step
  simp only [laneZ] at hB ⊢
  step with ntt_step_spec as ⟨v1, x1, y1, hx1, hy1, he1⟩
  step with ntt_step_spec as ⟨v2, x2, y2, hx2, hy2, he2⟩
  all_goals try (simp only [he1]; simp_all)
  step with ntt_step_spec as ⟨v3, x3, y3, hx3, hy3, he3⟩
  all_goals try (simp only [he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v4, x4, y4, hx4, hy4, he4⟩
  all_goals try (simp only [he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v5, x5, y5, hx5, hy5, he5⟩
  all_goals try (simp only [he4, he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v6, x6, y6, hx6, hy6, he6⟩
  all_goals try (simp only [he5, he4, he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v7, x7, y7, hx7, hy7, he7⟩
  all_goals try (simp only [he6, he5, he4, he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v8, x8, y8, hx8, hy8, he8⟩
  case hbi => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  case hbj => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  rename_i l hl
  simp only [he8, he7, he6, he5, he4, he3, he2, he1]
  simp only [he1] at hx2 hy2
  simp at hx2 hy2
  simp only [he2, he1] at hx3 hy3
  simp at hx3 hy3
  simp only [he3, he2, he1] at hx4 hy4
  simp at hx4 hy4
  simp only [he4, he3, he2, he1] at hx5 hy5
  simp at hx5 hy5
  simp only [he5, he4, he3, he2, he1] at hx6 hy6
  simp at hx6 hy6
  simp only [he6, he5, he4, he3, he2, he1] at hx7 hy7
  simp at hx7 hy7
  simp only [he7, he6, he5, he4, he3, he2, he1] at hx8 hy8
  simp at hx8 hy8
  interval_cases l <;> simp [fwdLane, laneZ, hx1, hy1, hx2, hy2, hx3, hy3, hx4, hy4, hx5, hy5, hx6, hy6, hx7, hy7, hx8, hy8]

/-- Forward layer 2 inside a vector: butterflies of length 4. -/
theorem ntt_layer_2_spec (v : PV) (z0 : Std.I16) (z1 : Std.I16)
    (hz0 : -1664 ≤ z0.val ∧ z0.val ≤ 1664)
    (hz1 : -1664 ≤ z1.val ∧ z1.val ≤ 1664)
    (hB : ∀ l < 16, -30270 ≤ laneZ v l ∧ laneZ v l ≤ 30270) :
    vector.portable.ntt.ntt_layer_2_step v z0 z1 ⦃ r =>
      ∀ l < 16, laneZ r l = fwdLane (laneZ v) (fun g => if g = 0 then z0.val else z1.val) 4 l ⦄ := by
  unfold vector.portable.ntt.ntt_layer_2_step
  simp only [laneZ] at hB ⊢
  step with ntt_step_spec as ⟨v1, x1, y1, hx1, hy1, he1⟩
  step with ntt_step_spec as ⟨v2, x2, y2, hx2, hy2, he2⟩
  all_goals try (simp only [he1]; simp_all)
  step with ntt_step_spec as ⟨v3, x3, y3, hx3, hy3, he3⟩
  all_goals try (simp only [he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v4, x4, y4, hx4, hy4, he4⟩
  all_goals try (simp only [he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v5, x5, y5, hx5, hy5, he5⟩
  all_goals try (simp only [he4, he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v6, x6, y6, hx6, hy6, he6⟩
  all_goals try (simp only [he5, he4, he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v7, x7, y7, hx7, hy7, he7⟩
  all_goals try (simp only [he6, he5, he4, he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v8, x8, y8, hx8, hy8, he8⟩
  case hbi => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  case hbj => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  rename_i l hl
  simp only [he8, he7, he6, he5, he4, he3, he2, he1]
  simp only [he1] at hx2 hy2
  simp at hx2 hy2
  simp only [he2, he1] at hx3 hy3
  simp at hx3 hy3
  simp only [he3, he2, he1] at hx4 hy4
  simp at hx4 hy4
  simp only [he4, he3, he2, he1] at hx5 hy5
  simp at hx5 hy5
  simp only [he5, he4, he3, he2, he1] at hx6 hy6
  simp at hx6 hy6
  simp only [he6, he5, he4, he3, he2, he1] at hx7 hy7
  simp at hx7 hy7
  simp only [he7, he6, he5, he4, he3, he2, he1] at hx8 hy8
  simp at hx8 hy8
  interval_cases l <;> simp [fwdLane, laneZ, hx1, hy1, hx2, hy2, hx3, hy3, hx4, hy4, hx5, hy5, hx6, hy6, hx7, hy7, hx8, hy8]

/-- Forward layer 1 inside a vector: butterflies of length 2. -/
theorem ntt_layer_1_spec (v : PV) (z0 : Std.I16) (z1 : Std.I16) (z2 : Std.I16) (z3 : Std.I16)
    (hz0 : -1664 ≤ z0.val ∧ z0.val ≤ 1664)
    (hz1 : -1664 ≤ z1.val ∧ z1.val ≤ 1664)
    (hz2 : -1664 ≤ z2.val ∧ z2.val ≤ 1664)
    (hz3 : -1664 ≤ z3.val ∧ z3.val ≤ 1664)
    (hB : ∀ l < 16, -30270 ≤ laneZ v l ∧ laneZ v l ≤ 30270) :
    vector.portable.ntt.ntt_layer_1_step v z0 z1 z2 z3 ⦃ r =>
      ∀ l < 16, laneZ r l = fwdLane (laneZ v) (fun g => if g = 0 then z0.val else if g = 1 then z1.val else if g = 2 then z2.val else z3.val) 2 l ⦄ := by
  unfold vector.portable.ntt.ntt_layer_1_step
  simp only [laneZ] at hB ⊢
  step with ntt_step_spec as ⟨v1, x1, y1, hx1, hy1, he1⟩
  step with ntt_step_spec as ⟨v2, x2, y2, hx2, hy2, he2⟩
  all_goals try (simp only [he1]; simp_all)
  step with ntt_step_spec as ⟨v3, x3, y3, hx3, hy3, he3⟩
  all_goals try (simp only [he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v4, x4, y4, hx4, hy4, he4⟩
  all_goals try (simp only [he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v5, x5, y5, hx5, hy5, he5⟩
  all_goals try (simp only [he4, he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v6, x6, y6, hx6, hy6, he6⟩
  all_goals try (simp only [he5, he4, he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v7, x7, y7, hx7, hy7, he7⟩
  all_goals try (simp only [he6, he5, he4, he3, he2, he1]; simp_all)
  step with ntt_step_spec as ⟨v8, x8, y8, hx8, hy8, he8⟩
  case hbi => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  case hbj => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  rename_i l hl
  simp only [he8, he7, he6, he5, he4, he3, he2, he1]
  simp only [he1] at hx2 hy2
  simp at hx2 hy2
  simp only [he2, he1] at hx3 hy3
  simp at hx3 hy3
  simp only [he3, he2, he1] at hx4 hy4
  simp at hx4 hy4
  simp only [he4, he3, he2, he1] at hx5 hy5
  simp at hx5 hy5
  simp only [he5, he4, he3, he2, he1] at hx6 hy6
  simp at hx6 hy6
  simp only [he6, he5, he4, he3, he2, he1] at hx7 hy7
  simp at hx7 hy7
  simp only [he7, he6, he5, he4, he3, he2, he1] at hx8 hy8
  simp at hx8 hy8
  interval_cases l <;> simp [fwdLane, laneZ, hx1, hy1, hx2, hy2, hx3, hy3, hx4, hy4, hx5, hy5, hx6, hy6, hx7, hy7, hx8, hy8]

/-- Inverse layer 3 inside a vector: butterflies of length 8. -/
theorem inv_ntt_layer_3_spec (v : PV) (z : Std.I16)
    (hB : ∀ l < 16, -15812 ≤ laneZ v l ∧ laneZ v l ≤ 15812) :
    vector.portable.ntt.inv_ntt_layer_3_step v z ⦃ r =>
      ∀ l < 16, laneZ r l = invLane (laneZ v) (fun _ => z.val) 8 l ⦄ := by
  unfold vector.portable.ntt.inv_ntt_layer_3_step
  simp only [laneZ] at hB ⊢
  step with inv_ntt_step_spec as ⟨v1, x1, y1, hx1, hy1, he1⟩
  step with inv_ntt_step_spec as ⟨v2, x2, y2, hx2, hy2, he2⟩
  all_goals try (simp only [he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v3, x3, y3, hx3, hy3, he3⟩
  all_goals try (simp only [he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v4, x4, y4, hx4, hy4, he4⟩
  all_goals try (simp only [he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v5, x5, y5, hx5, hy5, he5⟩
  all_goals try (simp only [he4, he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v6, x6, y6, hx6, hy6, he6⟩
  all_goals try (simp only [he5, he4, he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v7, x7, y7, hx7, hy7, he7⟩
  all_goals try (simp only [he6, he5, he4, he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v8, x8, y8, hx8, hy8, he8⟩
  case hbi => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  case hbj => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  rename_i l hl
  simp only [he8, he7, he6, he5, he4, he3, he2, he1]
  simp only [he1] at hx2 hy2
  simp at hx2 hy2
  simp only [he2, he1] at hx3 hy3
  simp at hx3 hy3
  simp only [he3, he2, he1] at hx4 hy4
  simp at hx4 hy4
  simp only [he4, he3, he2, he1] at hx5 hy5
  simp at hx5 hy5
  simp only [he5, he4, he3, he2, he1] at hx6 hy6
  simp at hx6 hy6
  simp only [he6, he5, he4, he3, he2, he1] at hx7 hy7
  simp at hx7 hy7
  simp only [he7, he6, he5, he4, he3, he2, he1] at hx8 hy8
  simp at hx8 hy8
  interval_cases l <;> simp [invLane, laneZ, hx1, hy1, hx2, hy2, hx3, hy3, hx4, hy4, hx5, hy5, hx6, hy6, hx7, hy7, hx8, hy8]

/-- Inverse layer 2 inside a vector: butterflies of length 4. -/
theorem inv_ntt_layer_2_spec (v : PV) (z0 : Std.I16) (z1 : Std.I16)
    (hB : ∀ l < 16, -15812 ≤ laneZ v l ∧ laneZ v l ≤ 15812) :
    vector.portable.ntt.inv_ntt_layer_2_step v z0 z1 ⦃ r =>
      ∀ l < 16, laneZ r l = invLane (laneZ v) (fun g => if g = 0 then z0.val else z1.val) 4 l ⦄ := by
  unfold vector.portable.ntt.inv_ntt_layer_2_step
  simp only [laneZ] at hB ⊢
  step with inv_ntt_step_spec as ⟨v1, x1, y1, hx1, hy1, he1⟩
  step with inv_ntt_step_spec as ⟨v2, x2, y2, hx2, hy2, he2⟩
  all_goals try (simp only [he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v3, x3, y3, hx3, hy3, he3⟩
  all_goals try (simp only [he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v4, x4, y4, hx4, hy4, he4⟩
  all_goals try (simp only [he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v5, x5, y5, hx5, hy5, he5⟩
  all_goals try (simp only [he4, he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v6, x6, y6, hx6, hy6, he6⟩
  all_goals try (simp only [he5, he4, he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v7, x7, y7, hx7, hy7, he7⟩
  all_goals try (simp only [he6, he5, he4, he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v8, x8, y8, hx8, hy8, he8⟩
  case hbi => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  case hbj => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  rename_i l hl
  simp only [he8, he7, he6, he5, he4, he3, he2, he1]
  simp only [he1] at hx2 hy2
  simp at hx2 hy2
  simp only [he2, he1] at hx3 hy3
  simp at hx3 hy3
  simp only [he3, he2, he1] at hx4 hy4
  simp at hx4 hy4
  simp only [he4, he3, he2, he1] at hx5 hy5
  simp at hx5 hy5
  simp only [he5, he4, he3, he2, he1] at hx6 hy6
  simp at hx6 hy6
  simp only [he6, he5, he4, he3, he2, he1] at hx7 hy7
  simp at hx7 hy7
  simp only [he7, he6, he5, he4, he3, he2, he1] at hx8 hy8
  simp at hx8 hy8
  interval_cases l <;> simp [invLane, laneZ, hx1, hy1, hx2, hy2, hx3, hy3, hx4, hy4, hx5, hy5, hx6, hy6, hx7, hy7, hx8, hy8]

/-- Inverse layer 1 inside a vector: butterflies of length 2. -/
theorem inv_ntt_layer_1_spec (v : PV) (z0 : Std.I16) (z1 : Std.I16) (z2 : Std.I16) (z3 : Std.I16)
    (hB : ∀ l < 16, -15812 ≤ laneZ v l ∧ laneZ v l ≤ 15812) :
    vector.portable.ntt.inv_ntt_layer_1_step v z0 z1 z2 z3 ⦃ r =>
      ∀ l < 16, laneZ r l = invLane (laneZ v) (fun g => if g = 0 then z0.val else if g = 1 then z1.val else if g = 2 then z2.val else z3.val) 2 l ⦄ := by
  unfold vector.portable.ntt.inv_ntt_layer_1_step
  simp only [laneZ] at hB ⊢
  step with inv_ntt_step_spec as ⟨v1, x1, y1, hx1, hy1, he1⟩
  step with inv_ntt_step_spec as ⟨v2, x2, y2, hx2, hy2, he2⟩
  all_goals try (simp only [he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v3, x3, y3, hx3, hy3, he3⟩
  all_goals try (simp only [he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v4, x4, y4, hx4, hy4, he4⟩
  all_goals try (simp only [he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v5, x5, y5, hx5, hy5, he5⟩
  all_goals try (simp only [he4, he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v6, x6, y6, hx6, hy6, he6⟩
  all_goals try (simp only [he5, he4, he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v7, x7, y7, hx7, hy7, he7⟩
  all_goals try (simp only [he6, he5, he4, he3, he2, he1]; simp_all)
  step with inv_ntt_step_spec as ⟨v8, x8, y8, hx8, hy8, he8⟩
  case hbi => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  case hbj => simp only [he7, he6, he5, he4, he3, he2, he1]; simp_all
  rename_i l hl
  simp only [he8, he7, he6, he5, he4, he3, he2, he1]
  simp only [he1] at hx2 hy2
  simp at hx2 hy2
  simp only [he2, he1] at hx3 hy3
  simp at hx3 hy3
  simp only [he3, he2, he1] at hx4 hy4
  simp at hx4 hy4
  simp only [he4, he3, he2, he1] at hx5 hy5
  simp at hx5 hy5
  simp only [he5, he4, he3, he2, he1] at hx6 hy6
  simp at hx6 hy6
  simp only [he6, he5, he4, he3, he2, he1] at hx7 hy7
  simp at hx7 hy7
  simp only [he7, he6, he5, he4, he3, he2, he1] at hx8 hy8
  simp at hx8 hy8
  interval_cases l <;> simp [invLane, laneZ, hx1, hy1, hx2, hy2, hx3, hy3, hx4, hy4, hx5, hy5, hx6, hy6, hx7, hy7, hx8, hy8]

/-! ## Multiplication in the NTT domain -/

/-- An in-bounds `getElem!` of an array is the element of its list. -/
theorem getElem!_eq_list {α : Type} [Inhabited α] {n : Usize} (v : Std.Array α n) (k : ℕ)
    (h : k < (↑v : List α).length) : v[k]! = (↑v : List α)[k] := by
  simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem]; rfl

/-- Widening an `i16` to an `i32` keeps its value. -/
@[simp] theorem cast32 (x : Std.I16) : (IScalar.cast .I32 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits _ _ (by decide)

/-- One product of two degree-one binomials modulo `X² - ζ`, in Montgomery form: lanes `2i` and
`2i + 1` of `out` become `montRed (a₀ b₀ + montRed (a₁ b₁) ζ)` and `montRed (a₀ b₁ + a₁ b₀)`. -/
theorem ntt_multiply_binomials_spec (a b out : PV) (z : Std.I16) (i : Usize) (hi : i.val < 8)
    (hz : -1664 ≤ z.val ∧ z.val ≤ 1664)
    (ha : ∀ l < 16, -16384 ≤ laneZ a l ∧ laneZ a l ≤ 16384)
    (hb : ∀ l < 16, -16384 ≤ laneZ b l ∧ laneZ b l ≤ 16384) :
    vector.portable.ntt.ntt_multiply_binomials a b z i out ⦃ r =>
      laneZ r (2 * i.val) = montRed (laneZ a (2 * i.val) * laneZ b (2 * i.val) +
        montRed (laneZ a (2 * i.val + 1) * laneZ b (2 * i.val + 1)) * z.val) ∧
      laneZ r (2 * i.val + 1) = montRed (laneZ a (2 * i.val) * laneZ b (2 * i.val + 1) +
        laneZ a (2 * i.val + 1) * laneZ b (2 * i.val)) ∧
      ∀ l < 16, l ≠ 2 * i.val → l ≠ 2 * i.val + 1 → laneZ r l = laneZ out l ⦄ := by
  unfold vector.portable.ntt.ntt_multiply_binomials
  simp only [I16.Insts.Libcrux_secretsIntCastOps.as_i32, laneZ] at ha hb ⊢
  step; step; step; step; step; step; step
  subst_vars
  have hlen : ∀ (v : PV) (k : ℕ), k < 16 → k < (↑v.elements : List Std.I16).length := by simp
  have hai := ha (2 * i.val) (by omega)
  have haj := ha (2 * i.val + 1) (by omega)
  have hbi := hb (2 * i.val) (by omega)
  have hbj := hb (2 * i.val + 1) (by omega)
  have e32 : i3 = i2 := by scalar_tac
  subst e32
  rw [← i1_post] at hai haj hbi hbj ⊢
  rw [← i2_post] at haj hbj ⊢
  rw [getElem!_eq_list _ _ (hlen _ _ (by omega))] at hai haj hbi hbj
  rw [getElem!_eq_list a.elements i1.val (hlen _ _ (by omega)),
    getElem!_eq_list a.elements i3.val (hlen _ _ (by omega)),
    getElem!_eq_list b.elements i1.val (hlen _ _ (by omega)),
    getElem!_eq_list b.elements i3.val (hlen _ _ (by omega))]
  generalize (↑a.elements : List Std.I16)[i1.val]'(hlen _ _ (by omega)) = ai at *
  generalize (↑a.elements : List Std.I16)[i3.val]'(hlen _ _ (by omega)) = aj at *
  generalize (↑b.elements : List Std.I16)[i1.val]'(hlen _ _ (by omega)) = bi at *
  generalize (↑b.elements : List Std.I16)[i3.val]'(hlen _ _ (by omega)) = bj at *
  have p1 : -(2 ^ 28) ≤ ai.val * bi.val ∧ ai.val * bi.val ≤ 2 ^ 28 := by
    constructor <;> nlinarith
  have p2 : -(2 ^ 28) ≤ aj.val * bj.val ∧ aj.val * bj.val ≤ 2 ^ 28 := by
    constructor <;> nlinarith
  have p3 : -(2 ^ 28) ≤ ai.val * bj.val ∧ ai.val * bj.val ≤ 2 ^ 28 := by
    constructor <;> nlinarith
  have p4 : -(2 ^ 28) ≤ aj.val * bi.val ∧ aj.val * bi.val ≤ 2 ^ 28 := by
    constructor <;> nlinarith
  have m1 := montRed_bound p2.1 p2.2 (by norm_num)
  norm_num at m1
  have p5 : -9586304 ≤ montRed (aj.val * bj.val) * z.val ∧
      montRed (aj.val * bj.val) * z.val ≤ 9586304 := by
    constructor <;> nlinarith
  step; step
  step with montgomery_reduce_eq as ⟨aj_bj, h1⟩
  step; step
  step with montgomery_reduce_eq as ⟨o0, h2⟩
  step; step; step
  step with montgomery_reduce_eq as ⟨o1, h3⟩
  step*
  simp only [cast32] at *
  subst_vars
  have hi10 : i10.val ≠ i1.val := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Array.getElem!_Nat_set_ne _ _ _ _ hi10, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp; omega⟩,
      h2, ai_bi_aj_bj_post, ai_bi_post, aj_bj_zeta_post, h1, aj_bj__post]
  · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨by omega, by simp; omega⟩, h3, ai_bj_aj_bi_post,
      ai_bj_post, aj_bi_post]
  · intro l _ hl1 hl2
    rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega), Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]

/-- The lanes of a product in the NTT domain: pair `p` (lanes `2p`, `2p + 1`) is the product of
binomials modulo `X² - zf p`, in Montgomery form. -/
def mulLane (a b : ℕ → ℤ) (zf : ℕ → ℤ) (l : ℕ) : ℤ :=
  if l % 2 = 0 then montRed (a l * b l + montRed (a (l + 1) * b (l + 1)) * zf (l / 2))
  else montRed (a (l - 1) * b l + a l * b (l - 1))

/-- The twiddles of `ntt_multiply`: `ζ₀, -ζ₀, ζ₁, -ζ₁, …`. -/
def mulZeta (z0 z1 z2 z3 : ℤ) (p : ℕ) : ℤ :=
  if p = 0 then z0 else if p = 1 then -z0 else if p = 2 then z1 else if p = 3 then -z1
  else if p = 4 then z2 else if p = 5 then -z2 else if p = 6 then z3 else -z3

/-- **Multiplication in the NTT domain** of two vectors: eight binomial products. -/
theorem ntt_multiply_spec (a b : PV) (z0 z1 z2 z3 : Std.I16)
    (hz0 : -1664 ≤ z0.val ∧ z0.val ≤ 1664) (hz1 : -1664 ≤ z1.val ∧ z1.val ≤ 1664)
    (hz2 : -1664 ≤ z2.val ∧ z2.val ≤ 1664) (hz3 : -1664 ≤ z3.val ∧ z3.val ≤ 1664)
    (ha : ∀ l < 16, -16384 ≤ laneZ a l ∧ laneZ a l ≤ 16384)
    (hb : ∀ l < 16, -16384 ≤ laneZ b l ∧ laneZ b l ≤ 16384) :
    vector.portable.ntt.ntt_multiply a b z0 z1 z2 z3 ⦃ r => ∀ l < 16,
      laneZ r l = mulLane (laneZ a) (laneZ b) (mulZeta z0.val z1.val z2.val z3.val) l ⦄ := by
  unfold vector.portable.ntt.ntt_multiply vector.portable.vector_type.zero
  simp only [libcrux_secrets.traits.Classify.Blanket.classify,
    Array.Insts.Libcrux_secretsTraitsClassifyArray.classify]
  step*
  step with ntt_multiply_binomials_spec as ⟨o1, e1, f1, g1⟩
  step with ntt_multiply_binomials_spec as ⟨o2, e2, f2, g2⟩
  all_goals try (constructor <;> omega)
  step with ntt_multiply_binomials_spec as ⟨o3, e3, f3, g3⟩
  step with ntt_multiply_binomials_spec as ⟨o4, e4, f4, g4⟩
  all_goals try (constructor <;> omega)
  step with ntt_multiply_binomials_spec as ⟨o5, e5, f5, g5⟩
  step with ntt_multiply_binomials_spec as ⟨o6, e6, f6, g6⟩
  all_goals try (constructor <;> omega)
  step with ntt_multiply_binomials_spec as ⟨o7, e7, f7, g7⟩
  step with ntt_multiply_binomials_spec as ⟨o8, e8, f8, g8⟩
  all_goals try (constructor <;> omega)
  rename_i l hl
  norm_num at e1 f1 e2 f2 e3 f3 e4 f4 e5 f5 e6 f6 e7 f7 e8 f8
  interval_cases l <;> simp [mulLane, mulZeta, *]
