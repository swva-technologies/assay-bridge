module

public import Bridge.MlKem.PolyOps
import Mathlib.Tactic.IntervalCases

/-!
# The matrix and vector products of `libcrux-ml-kem`

`compute_As_plus_e`, `compute_vector_u`, `compute_ring_element_v` and `compute_message` against
the model's `matVecMul`, `matTransposeVecMul` and `dot`, modulo `q`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLKEM MLKEM.Concrete

namespace Bridge.MlKem
open libcrux_ml_kem

/-! ## Enumerating a slice -/

/-- The enumeration of a slice at position `j`. -/
abbrev enumAt {T : Type} (s : Slice T) (j : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) := ⟨⟨s, j.val⟩, j⟩

theorem enum_next_lt {T : Type} [Inhabited T] (s : Slice T) (j : Usize) (hj : j.val < s.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter T) (enumAt s j) ⦃ o it =>
      ∃ j' : Usize, j'.val = j.val + 1 ∧ o = some (j, s.val[j.val]!) ∧ it = enumAt s j' ⦄ := by
  have hj' : j.val < s.len.val := by rw [Slice.len_val]; exact hj
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, enumAt, hj', ↓reduceDIte, bind_ok]
  step*
  refine ⟨count', count'_post, ?_, by rw [count'_post]⟩
  have hl : j.val < s.val.length := hj
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  rw [getElem!_pos s.val j.val hl]
  rfl

theorem enum_next_ge {T : Type} (s : Slice T) (j : Usize) (hj : s.length ≤ j.val) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter T) (enumAt s j) = ok (none, enumAt s j) := by
  have hj' : ¬ j.val < s.val.length := by simp only [Slice.length] at hj; omega
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next,
    hj']

/-- **Loop rule for the enumeration of a slice, with an invariant.** -/
theorem enum_loop_spec {T σ β : Type} (body : core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.Iter T) × σ →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) × σ) β))
    (s : Slice T) (Inv : ℕ → σ → Prop) (Post : β → Prop)
    (hstep : ∀ (j : Usize) (st : σ), j.val < s.length → Inv j.val st →
      body (enumAt s j, st) ⦃ r => ∃ (j' : Usize) (st' : σ), j'.val = j.val + 1 ∧
        Inv (j.val + 1) st' ∧ r = cont (enumAt s j', st') ⦄)
    (hdone : ∀ (j : Usize) (st : σ), j.val = s.length → Inv s.length st →
      body (enumAt s j, st) ⦃ r => ∃ b, r = done b ∧ Post b ⦄)
    (st0 : σ) (h0 : Inv 0 st0) :
    loop body (enumAt s 0#usize, st0) ⦃ Post ⦄ := by
  apply loop.spec_decr_nat (fun x => s.length - x.1.count.val)
    (fun x => x.1 = enumAt s x.1.count ∧ x.1.count.val ≤ s.length ∧ Inv x.1.count.val x.2)
  · rintro ⟨it, st⟩ ⟨hit, hj, hinv⟩
    dsimp only at hit hj hinv ⊢
    rw [hit]
    by_cases h : it.count.val < s.length
    · apply WP.spec_mono (hstep it.count st h hinv)
      rintro r ⟨j', st', hj', hs', rfl⟩
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩ <;> simp only [hj'] <;> omega
    · have he : it.count.val = s.length := by omega
      rw [he] at hinv
      apply WP.spec_mono (hdone it.count st he hinv)
      rintro r ⟨b, rfl, hb⟩
      exact hb
  · exact ⟨rfl, by simp, by simpa using h0⟩

/-! ## Products and sums of polynomials -/

/-- Lane `l` of vector `r` of `ntt_multiply f g`. -/
def prodZ (f g : Poly) (r l : ℕ) : ℤ := mulLane (vecZ f r) (vecZ g r) (mulZetaOf r) l

/-- Each lane of a product in the NTT domain lies in `[-3328, 3328]`. -/
theorem prodZ_bound {f g : Poly} (hf : VBound f 4096) (hg : VBound g 4096) {r l : ℕ} (hr : r < 16)
    (hl : l < 16) : -3328 ≤ prodZ f g r l ∧ prodZ f g r l ≤ 3328 := by
  unfold prodZ mulLane
  split_ifs with h
  · obtain ⟨a1, a2⟩ := hf r hr l hl; obtain ⟨b1, b2⟩ := hg r hr l hl
    obtain ⟨c1, c2⟩ := hf r hr (l + 1) (by omega); obtain ⟨d1, d2⟩ := hg r hr (l + 1) (by omega)
    have p1 := mul_bound4096 a1 a2 b1 b2
    have p2 := mul_bound4096 c1 c2 d1 d2
    have m := montRed_bound p2.1 p2.2 (by norm_num)
    have m' : -1921 ≤ montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) ∧
        montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) ≤ 1921 := by omega
    have hz : -1664 ≤ mulZetaOf r (l / 2) ∧ mulZetaOf r (l / 2) ≤ 1664 := by
      rw [mulZetaOf_eq r _ (by omega)]
      have := zetaZ_bound' (64 + 4 * r + l / 2 / 2)
      split_ifs <;> omega
    have : -3196544 ≤ montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) * mulZetaOf r (l / 2) ∧
        montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) * mulZetaOf r (l / 2) ≤ 3196544 := by
      constructor <;> nlinarith
    have := montRed_bound (v := vecZ f r l * vecZ g r l +
      montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) * mulZetaOf r (l / 2))
      (V := 19973760) (by omega) (by omega) (by norm_num)
    omega
  · obtain ⟨a1, a2⟩ := hf r hr l hl; obtain ⟨b1, b2⟩ := hg r hr l hl
    obtain ⟨c1, c2⟩ := hf r hr (l - 1) (by omega); obtain ⟨d1, d2⟩ := hg r hr (l - 1) (by omega)
    have p1 := mul_bound4096 c1 c2 b1 b2
    have p2 := mul_bound4096 a1 a2 d1 d2
    have := montRed_bound (v := vecZ f r (l - 1) * vecZ g r l + vecZ f r l * vecZ g r (l - 1))
      (V := 33554432) (by omega) (by omega) (by norm_num)
    omega

/-- `ntt_multiply`, lane by lane. -/
theorem ntt_multiply_prodZ (f g : Poly) (hf : VBound f 4096) (hg : VBound g 4096) :
    polynomial.PolynomialRingElement.ntt_multiply portableOps f g ⦃ res =>
      ∀ r < 16, ∀ l < 16, vecZ res r l = prodZ f g r l ⦄ := by
  unfold polynomial.PolynomialRingElement.ntt_multiply
  exact ntt_multiply_poly_spec f g hf hg

/-- Zeroizing a polynomial succeeds, and only its success matters where it is dropped. -/
theorem bind_poly_zeroize {β : Type} (p : Poly) (b : Result β) :
    (do
      let _ ← polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize
        portableOps p
      b) = b := by
  have hv : ∀ v : PV, ∃ y, vector.portable.vector_type.PortableVector.Insts.Libcrux_secretsZeroizationZeroize.zeroize v = ok y := by
    intro v
    have hm := List.mapM_with_length_spec (post := fun _ _ => True)
      (f := I16.Insts.Libcrux_secretsZeroizationZeroize.zeroize) (l := v.elements.val)
      (fun i hi => by simp [I16.Insts.Libcrux_secretsZeroizationZeroize.zeroize])
    simp only [vector.portable.vector_type.PortableVector.Insts.Libcrux_secretsZeroizationZeroize.zeroize,
      libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize]
    cases hr : List.mapM_with_length I16.Insts.Libcrux_secretsZeroizationZeroize.zeroize v.elements.val <;>
      simp_all
  have hm := List.mapM_with_length_spec (post := fun _ _ => True)
    (f := vector.portable.vector_type.PortableVector.Insts.Libcrux_secretsZeroizationZeroize.zeroize)
    (l := p.coefficients.val) (fun i hi => by obtain ⟨y, hy⟩ := hv p.coefficients.val[i]; simp [hy])
  simp only [polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize,
    libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize]
  cases hr : List.mapM_with_length
    vector.portable.vector_type.PortableVector.Insts.Libcrux_secretsZeroizationZeroize.zeroize
    p.coefficients.val <;> simp_all

instance : Inhabited Poly := ⟨⟨Array.repeat 16#usize default⟩⟩

/-- A vector of `K` polynomials. -/
abbrev PolyArr (K : Usize) := Std.Array Poly K

/-! ## `compute_As_plus_e` -/

/-- The sum of the products of row `row` with `s`, for the first `j` columns. -/
def rowSum (row s : ℕ → Poly) (j r l : ℕ) : ℤ := ∑ j' ∈ Finset.range j, prodZ (row j') (s j') r l

theorem rowSum_bound {row s : ℕ → Poly} {j : ℕ} (hrow : ∀ j' < j, VBound (row j') 4096)
    (hs : ∀ j' < j, VBound (s j') 4096) {r l : ℕ} (hr : r < 16) (hl : l < 16) :
    -(3328 * j) ≤ rowSum row s j r l ∧ rowSum row s j r l ≤ 3328 * j := by
  induction j with
  | zero => simp [rowSum]
  | succ j ih =>
    have := ih (fun j' h => hrow j' (by omega)) (fun j' h => hs j' (by omega))
    have hp := prodZ_bound (hrow j (by omega)) (hs j (by omega)) hr hl
    simp only [rowSum, Finset.sum_range_succ] at this ⊢
    push_cast
    constructor <;> linarith [this.1, this.2, hp.1, hp.2]

theorem compute_As_plus_e_inner_spec (K : Usize) (hK : K.val ≤ 4) (row : PolyArr K) (s : PolyArr K)
    (i : Usize) (hi : i.val < K.val) (t0 : PolyArr K) (prod0 : Poly)
    (hrow : ∀ j < K.val, VBound (row[j]!) 4096) (hs : ∀ j < K.val, VBound (s[j]!) 4096)
    (hz : ∀ r < 16, ∀ l < 16, vecZ (t0[i.val]!) r l = 0) :
    matrix.compute_As_plus_e_loop0_loop0 portableOps (enumAt row.to_slice 0#usize) t0 s prod0 i
      ⦃ res => (∀ r < 16, ∀ l < 16, vecZ (res.1[i.val]!) r l =
          rowSum (fun j => row[j]!) (fun j => s[j]!) K.val r l) ∧
        ∀ i' ≠ i.val, res.1[i']! = t0[i']! ⦄ := by
  unfold matrix.compute_As_plus_e_loop0_loop0
  have hlen : row.to_slice.length = K.val := by simp
  refine enum_loop_spec _ row.to_slice
    (fun j st => (∀ r < 16, ∀ l < 16, vecZ (st.1[i.val]!) r l =
        rowSum (fun j => row[j]!) (fun j => s[j]!) j r l) ∧ ∀ i' ≠ i.val, st.1[i']! = t0[i']!)
    _ ?_ ?_ (t0, prod0) ⟨fun r hr l hl => by rw [hz r hr l hl]; simp [rowSum], fun _ _ => rfl⟩
  · rintro j ⟨t, p⟩ hj ⟨hp, ho⟩
    rw [hlen] at hj
    simp only [matrix.compute_As_plus_e_loop0_loop0.body]
    step with enum_next_lt as ⟨o, it, j', hj', ho', hit⟩
    subst ho' hit
    simp only [Array.val_to_slice] at hp ho ⊢
    have hrj : (row.val)[j.val]! = row[j.val]! := (Array.getElem!_Nat_eq _ _).symm
    step as ⟨pre, hpre⟩
    have hpre' : pre = s[j.val]! := by rw [hpre, getElem!_eq_list _ _ (by simpa using hj)]
    step with ntt_multiply_prodZ as ⟨prod, hprod⟩
    rw [hrj, hpre'] at hprod
    step as ⟨pre1, back, hpre1, hback⟩
    have hpre1' : pre1 = t[i.val]! := by rw [hpre1, getElem!_eq_list _ _ (by simpa using hi)]
    step with add_to_ring_element_spec as ⟨sum, hsum⟩
    · intro r hr l hl
      rw [hpre1', hp r hr l hl, hprod r hr l hl]
      have h1 := rowSum_bound (row := fun j => row[j]!) (s := fun j => s[j]!) (j := j.val)
        (fun j' h => hrow j' (by omega)) (fun j' h => hs j' (by omega)) hr hl
      have h2 := prodZ_bound (hrow j.val hj) (hs j.val hj) hr hl
      constructor <;> nlinarith
    refine ⟨j', (back sum, prod), hj', ?_, ?_, rfl⟩
    · intro r hr l hl
      simp only
      rw [hback, Array.getElem!_Nat_set_eq _ i i.val sum ⟨rfl, by simp; omega⟩, hsum r hr l hl,
        hpre1', hp r hr l hl, hprod r hr l hl]
      simp only [rowSum, Finset.sum_range_succ]
    · intro i' hi'
      simp only
      rw [hback, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hi')]
      exact ho i' hi'
  · rintro j ⟨t, p⟩ hj ⟨hp, ho⟩
    simp only [matrix.compute_As_plus_e_loop0_loop0.body, enum_next_ge row.to_slice j (by omega)]
    rw [hlen] at hp
    simp only [bind_ok]
    exact (WP.spec_ok (done (t, p))).2 ⟨_, rfl, hp, ho⟩

/-- The zero polynomial. -/
theorem poly_zero_spec :
    polynomial.PolynomialRingElement.ZERO portableOps ⦃ z => ∀ r < 16, ∀ l < 16, vecZ z r l = 0 ⦄ := by
  simp only [polynomial.PolynomialRingElement.ZERO,
    vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.ZERO,
    vector.portable.vector_type.zero, Array.Insts.Libcrux_secretsTraitsClassifyArray.classify, bind_ok,
    WP.spec_ok]
  intro r hr l hl
  simp [vecZ, laneZ, Array.getElem!_Nat_eq, hr, hl]
  interval_cases r <;> interval_cases l <;> rfl

/-- The value of row `i` of `A s + e` in `compute_As_plus_e`. -/
def asPlusE (K : ℕ) (A : ℕ → ℕ → Poly) (s e : ℕ → Poly) (i r l : ℕ) : ℤ :=
  barRed (montRed (rowSum (A i) s K r l * 1353) + vecZ (e i) r l)

theorem compute_As_plus_e_outer_spec (K : Usize) (hK : K.val ≤ 4) (A : Std.Array (PolyArr K) K)
    (s e : PolyArr K) (z : Poly) (hz : ∀ r < 16, ∀ l < 16, vecZ z r l = 0) (t0 : PolyArr K)
    (prod0 : Poly)
    (hA : ∀ i < K.val, ∀ j < K.val, VBound ((A[i]!)[j]!) 4096) (hs : ∀ j < K.val, VBound (s[j]!) 4096)
    (he : ∀ i < K.val, VBound (e[i]!) 29128) :
    matrix.compute_As_plus_e_loop0 portableOps z (enumAt A.to_slice 0#usize) t0 s e prod0
      ⦃ res => ∀ i < K.val, ∀ r < 16, ∀ l < 16, vecZ (res.1[i]!) r l =
        asPlusE K.val (fun i j => (A[i]!)[j]!) (fun j => s[j]!) (fun i => e[i]!) i r l ⦄ := by
  unfold matrix.compute_As_plus_e_loop0
  have hlen : A.to_slice.length = K.val := by simp
  refine enum_loop_spec _ A.to_slice
    (fun i st => ∀ i' < i, ∀ r < 16, ∀ l < 16, vecZ (st.1[i']!) r l =
        asPlusE K.val (fun i j => (A[i]!)[j]!) (fun j => s[j]!) (fun i => e[i]!) i' r l)
    _ ?_ ?_ (t0, prod0) (fun _ h => absurd h (Nat.not_lt_zero _))
  · rintro i ⟨t, p⟩ hi hp
    rw [hlen] at hi
    simp only [matrix.compute_As_plus_e_loop0.body]
    step with enum_next_lt as ⟨o, it, i', hi', ho', hit⟩
    subst ho' hit
    simp only [Array.val_to_slice] at hp ⊢
    have hAi : (A.val)[i.val]! = A[i.val]! := (Array.getElem!_Nat_eq _ _).symm
    rw [hAi]
    step as ⟨a, ha⟩
    simp only [lift, bind_ok, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    rw [show (⟨⟨A[i.val]!.to_slice, 0⟩, 0#usize⟩ : core.iter.adapters.enumerate.Enumerate _) =
      enumAt A[i.val]!.to_slice 0#usize from rfl]
    step with compute_As_plus_e_inner_spec as ⟨t1, p1, ht1, ho1⟩
    · intro r hr l hl
      rw [ha, Array.getElem!_Nat_set_eq _ i i.val z ⟨rfl, by simp; omega⟩]; exact hz r hr l hl
    step as ⟨pre, back, hpre, hback⟩
    have hpre' : pre = t1[i.val]! := by rw [hpre, getElem!_eq_list _ _ (by simpa using hi)]
    step as ⟨pe, hpe⟩
    have hpe' : pe = e[i.val]! := by rw [hpe, getElem!_eq_list _ _ (by simpa using hi)]
    step with add_standard_error_reduce_spec as ⟨q, hq⟩
    refine ⟨i', (back q, p1), hi', ?_, rfl⟩
    intro i'' hi'' r hr l hl
    simp only
    rw [hback]
    by_cases hii : i'' = i.val
    · subst hii
      rw [Array.getElem!_Nat_set_eq _ i i.val q ⟨rfl, by simp; omega⟩, hq r hr l hl, hpre', hpe',
        ht1 r hr l hl]
      rfl
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hii), ho1 i'' hii, ha,
        Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hii)]
      exact hp i'' (by omega) r hr l hl
  · rintro i ⟨t, p⟩ hi hp
    simp only [matrix.compute_As_plus_e_loop0.body, enum_next_ge A.to_slice i (by omega), bind_ok]
    rw [hlen] at hp
    exact (WP.spec_ok (done (t, p))).2 ⟨_, rfl, hp⟩

/-- **`compute_As_plus_e`**: row `i` of the result is `asPlusE`, in Montgomery-free form. -/
theorem compute_As_plus_e_spec (K : Usize) (hK : K.val ≤ 4) (t0 : PolyArr K)
    (A : Std.Array (PolyArr K) K) (s e : PolyArr K)
    (hA : ∀ i < K.val, ∀ j < K.val, VBound ((A[i]!)[j]!) 4096) (hs : ∀ j < K.val, VBound (s[j]!) 4096)
    (he : ∀ i < K.val, VBound (e[i]!) 29128) :
    matrix.compute_As_plus_e portableOps t0 A s e ⦃ t => ∀ i < K.val, ∀ r < 16, ∀ l < 16,
      vecZ (t[i]!) r l =
        asPlusE K.val (fun i j => (A[i]!)[j]!) (fun j => s[j]!) (fun i => e[i]!) i r l ⦄ := by
  unfold matrix.compute_As_plus_e
  step with poly_zero_spec as ⟨z, hz⟩
  simp only [lift, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [show (⟨⟨A.to_slice, 0⟩, 0#usize⟩ : core.iter.adapters.enumerate.Enumerate _) =
    enumAt A.to_slice 0#usize from rfl]
  step with compute_As_plus_e_outer_spec as ⟨t1, p1, ht1⟩
  rw [bind_poly_zeroize]
  exact (WP.spec_ok _).2 ht1
