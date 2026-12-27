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

/-! ## `compute_vector_u` -/

theorem compute_vector_u_inner_spec (K : Usize) (hK : K.val ≤ 4) (row : PolyArr K) (s : PolyArr K)
    (i : Usize) (hi : i.val < K.val) (t0 : PolyArr K) (prod0 : Poly)
    (hrow : ∀ j < K.val, VBound (row[j]!) 4096) (hs : ∀ j < K.val, VBound (s[j]!) 4096)
    (hz : ∀ r < 16, ∀ l < 16, vecZ (t0[i.val]!) r l = 0) :
    matrix.compute_vector_u_loop0_loop0 portableOps (enumAt row.to_slice 0#usize) s t0 prod0 i
      ⦃ res => (∀ r < 16, ∀ l < 16, vecZ (res.1[i.val]!) r l =
          rowSum (fun j => row[j]!) (fun j => s[j]!) K.val r l) ∧
        ∀ i' ≠ i.val, res.1[i']! = t0[i']! ⦄ := by
  unfold matrix.compute_vector_u_loop0_loop0
  have hlen : row.to_slice.length = K.val := by simp
  refine enum_loop_spec _ row.to_slice
    (fun j st => (∀ r < 16, ∀ l < 16, vecZ (st.1[i.val]!) r l =
        rowSum (fun j => row[j]!) (fun j => s[j]!) j r l) ∧ ∀ i' ≠ i.val, st.1[i']! = t0[i']!)
    _ ?_ ?_ (t0, prod0) ⟨fun r hr l hl => by rw [hz r hr l hl]; simp [rowSum], fun _ _ => rfl⟩
  · rintro j ⟨t, p⟩ hj ⟨hp, ho⟩
    rw [hlen] at hj
    simp only [matrix.compute_vector_u_loop0_loop0.body]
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
    simp only [matrix.compute_vector_u_loop0_loop0.body, enum_next_ge row.to_slice j (by omega)]
    rw [hlen] at hp
    simp only [bind_ok]
    exact (WP.spec_ok (done (t, p))).2 ⟨_, rfl, hp, ho⟩


theorem invZ_congr {a b : ℕ → Coeff} (h : ∀ m < 256, a m = b m) : ∀ n < 256, invZ a n = invZ b n := by
  intro n hn
  unfold invZ
  refine invLayer_congr 0 (by norm_num) (fun m5 h5 => ?_) hn
  refine invLayer_congr 1 (by norm_num) (fun m4 h4 => ?_) h5
  refine invLayer_congr 2 (by norm_num) (fun m3 h3 => ?_) h4
  refine invLayer_congr 3 (by norm_num) (fun m2 h2 => ?_) h3
  refine invLayer_congr 4 (by norm_num) (fun m1 h1 => ?_) h2
  refine invLayer_congr 5 (by norm_num) (fun m0 h0 => ?_) h1
  exact invLayer_congr 6 (by norm_num) h h0

/-- The sum of row `i` of products, as coefficients modulo `q`. -/
def rowSumQ (row s : ℕ → Poly) (K m : ℕ) : Coeff := (rowSum row s K (m / 16) (m % 16) : Coeff)

/-- Row `i` of `u` in `compute_vector_u`, modulo `q`, and its bound. -/
def VecUSpec (K : ℕ) (row r : ℕ → Poly) (e1 res : Poly) : Prop :=
  VBound res 1664 ∧ ∀ n < 256, coeffQ res n = 512 * invZ (rowSumQ row r K) n + coeffQ e1 n

/-- The inverse NTT of a sum of products, scaled by `1441` and reduced, plus an error `E`. -/
theorem montAdd_of {K : ℕ} {row sv : ℕ → Poly} {pre w q : Poly} {E : ℕ → ℕ → ℤ}
    (hpre : ∀ r < 16, ∀ l < 16, vecZ pre r l = rowSum row sv K r l) (hwb : VBound w 1664)
    (hwc : ∀ n < 256, coeffQ w n = invZ (coeffQ pre) n)
    (hE : ∀ r < 16, ∀ l < 16, -29128 ≤ E r l ∧ E r l ≤ 29128)
    (hq : ∀ r < 16, ∀ l < 16, vecZ q r l = barRed (montRed (vecZ w r l * 1441) + E r l)) :
    VBound q 1664 ∧
      ∀ n < 256, coeffQ q n = 512 * invZ (rowSumQ row sv K) n + (E (n / 16) (n % 16) : Coeff) := by
  have hin : ∀ r < 16, ∀ l < 16, -31625 ≤ montRed (vecZ w r l * 1441) + E r l ∧
      montRed (vecZ w r l * 1441) + E r l ≤ 31625 := by
    intro r hr l hl
    have h1 := hwb r hr l hl
    have h2 := hE r hr l hl
    have h3 := montRed_bound (v := vecZ w r l * 1441) (V := 1664 * 1441) (by omega) (by omega)
      (by norm_num)
    norm_num at h3
    omega
  refine ⟨fun r hr l hl => ?_, fun n hn => ?_⟩
  · rw [hq r hr l hl]; exact barRed_bound (hin r hr l hl).1 (hin r hr l hl).2
  have hr : n / 16 < 16 := by omega
  have hl : n % 16 < 16 := by omega
  have hw := hwb _ hr _ hl
  have hb : ((barRed (montRed (vecZ w (n / 16) (n % 16) * 1441) + E (n / 16) (n % 16)) : ℤ)
      : Coeff) = ((montRed (vecZ w (n / 16) (n % 16) * 1441) + E (n / 16) (n % 16) : ℤ) : Coeff) :=
    barRed_zmod _
  have hm : ((montRed (vecZ w (n / 16) (n % 16) * 1441) : ℤ) : Coeff) =
      ((vecZ w (n / 16) (n % 16) * 1441 : ℤ) : Coeff) * 169 := montRed_zmod _ (by omega) (by omega)
  have hpq : ∀ m < 256, coeffQ pre m = rowSumQ row sv K m := by
    intro m hm'
    rw [coeffQ_eq, hpre _ (by omega) _ (by omega)]
    rfl
  have hwn : ((vecZ w (n / 16) (n % 16) : ℤ) : Coeff) = invZ (rowSumQ row sv K) n := by
    rw [← coeffQ_eq, hwc n hn]; exact invZ_congr hpq n hn
  rw [coeffQ_eq, hq _ hr _ hl, hb, Int.cast_add, hm, Int.cast_mul, hwn]
  rw [mul_assoc, show ((1441 : ℤ) : Coeff) * 169 = 512 by decide, mul_comm]

/-- The inverse NTT of a sum of products, scaled by `1441` and reduced, subtracted from `v`. -/
theorem montSub_of {K : ℕ} {row sv : ℕ → Poly} {pre w q : Poly} {v : Poly}
    (hpre : ∀ r < 16, ∀ l < 16, vecZ pre r l = rowSum row sv K r l) (hwb : VBound w 1664)
    (hwc : ∀ n < 256, coeffQ w n = invZ (coeffQ pre) n)
    (hv : VBound v 29128)
    (hq : ∀ r < 16, ∀ l < 16, vecZ q r l = barRed (vecZ v r l - montRed (vecZ w r l * 1441))) :
    VBound q 1664 ∧
      ∀ n < 256, coeffQ q n = coeffQ v n - 512 * invZ (rowSumQ row sv K) n := by
  have hin : ∀ r < 16, ∀ l < 16, -31625 ≤ vecZ v r l - montRed (vecZ w r l * 1441) ∧
      vecZ v r l - montRed (vecZ w r l * 1441) ≤ 31625 := by
    intro r hr l hl
    have h1 := hwb r hr l hl
    have h2 := hv r hr l hl
    have h3 := montRed_bound (v := vecZ w r l * 1441) (V := 1664 * 1441) (by omega) (by omega)
      (by norm_num)
    norm_num at h3
    omega
  refine ⟨fun r hr l hl => ?_, fun n hn => ?_⟩
  · rw [hq r hr l hl]; exact barRed_bound (hin r hr l hl).1 (hin r hr l hl).2
  have hr : n / 16 < 16 := by omega
  have hl : n % 16 < 16 := by omega
  have hw := hwb _ hr _ hl
  have hb : ((barRed (vecZ v (n / 16) (n % 16) - montRed (vecZ w (n / 16) (n % 16) * 1441)) : ℤ)
      : Coeff) = ((vecZ v (n / 16) (n % 16) - montRed (vecZ w (n / 16) (n % 16) * 1441) : ℤ) : Coeff) :=
    barRed_zmod _
  have hm : ((montRed (vecZ w (n / 16) (n % 16) * 1441) : ℤ) : Coeff) =
      ((vecZ w (n / 16) (n % 16) * 1441 : ℤ) : Coeff) * 169 := montRed_zmod _ (by omega) (by omega)
  have hpq : ∀ m < 256, coeffQ pre m = rowSumQ row sv K m := by
    intro m hm'
    rw [coeffQ_eq, hpre _ (by omega) _ (by omega)]
    rfl
  have hwn : ((vecZ w (n / 16) (n % 16) : ℤ) : Coeff) = invZ (rowSumQ row sv K) n := by
    rw [← coeffQ_eq, hwc n hn]; exact invZ_congr hpq n hn
  rw [coeffQ_eq, hq _ hr _ hl, hb, Int.cast_sub, hm, Int.cast_mul, hwn, coeffQ_eq]
  rw [mul_assoc, show ((1441 : ℤ) : Coeff) * 169 = 512 by decide, mul_comm (invZ _ n)]

/-- Row `i` of `u`, from the inverse NTT of its sum of products and its error. -/
theorem vecUSpec_of {K : ℕ} {row sv : ℕ → Poly} {e1 pre w q : Poly}
    (hpre : ∀ r < 16, ∀ l < 16, vecZ pre r l = rowSum row sv K r l) (hwb : VBound w 1664)
    (hwc : ∀ n < 256, coeffQ w n = invZ (coeffQ pre) n) (he : VBound e1 29128)
    (hq : ∀ r < 16, ∀ l < 16, vecZ q r l = barRed (montRed (vecZ w r l * 1441) + vecZ e1 r l)) :
    VecUSpec K row sv e1 q :=
  montAdd_of (E := vecZ e1) hpre hwb hwc he hq

/-- One pass of the outer loop of `compute_vector_u`: row `i` of `u` is computed. -/
theorem compute_vector_u_step (K : Usize) (hK : K.val ≤ 4) (A : Std.Array (PolyArr K) K)
    (rv e1 : PolyArr K)
    (hA : ∀ i < K.val, ∀ j < K.val, VBound ((A[i]!)[j]!) 4096) (hr : ∀ j < K.val, VBound (rv[j]!) 4096)
    (he : ∀ i < K.val, VBound (e1[i]!) 29128) (i : Usize) (t : PolyArr K) (p : Poly)
    (hi : i.val < K.val)
    (hp : ∀ i' < i.val, VecUSpec K.val (fun j => (A[i']!)[j]!) (fun j => rv[j]!) (e1[i']!) (t[i']!))
    (hzz : ∀ i' < K.val, i.val ≤ i' → ∀ r < 16, ∀ l < 16, vecZ (t[i']!) r l = 0) :
    matrix.compute_vector_u_loop0.body portableOps rv e1 (enumAt A.to_slice i) t p ⦃ res =>
      ∃ (j' : Usize) (st' : PolyArr K × Poly), j'.val = i.val + 1 ∧
        (∀ i' < i.val + 1, VecUSpec K.val (fun j => (A[i']!)[j]!) (fun j => rv[j]!) (e1[i']!) (st'.1[i']!)) ∧
        (∀ i' < K.val, i.val + 1 ≤ i' → ∀ r < 16, ∀ l < 16, vecZ (st'.1[i']!) r l = 0) ∧
        res = cont (enumAt A.to_slice j', st') ⦄ := by
  have hlen : A.to_slice.length = K.val := by simp
  unfold matrix.compute_vector_u_loop0.body
  step with enum_next_lt as ⟨o, it, i', hi', ho', hit⟩
  subst ho' hit
  simp only [Array.val_to_slice] at hp hzz ⊢
  have hAi : (A.val)[i.val]! = A[i.val]! := (Array.getElem!_Nat_eq _ _).symm
  rw [hAi]
  simp only [lift, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  change (do
    let (result1, product1) ← matrix.compute_vector_u_loop0_loop0 portableOps
      (enumAt A[i.val]!.to_slice 0#usize) rv t p i
    let (pre, index_mut_back) ← result1.index_mut_usize i
    let pre1 ← invert_ntt.invert_ntt_montgomery K portableOps pre
    let (pre2, index_mut_back1) ← (index_mut_back pre1).index_mut_usize i
    let pre3 ← Array.index_usize e1 i
    let pre4 ← polynomial.PolynomialRingElement.add_error_reduce portableOps pre2 pre3
    ok (cont (enumAt A.to_slice i', index_mut_back1 pre4, product1))) ⦃ _ ⦄
  step with compute_vector_u_inner_spec as ⟨t1, p1, ht1, ho1⟩
  step as ⟨pre, back, hpre, hback⟩
  have hpre' : pre = t1[i.val]! := by rw [hpre, getElem!_eq_list _ _ (by simpa using hi)]
  step with invert_ntt_montgomery_spec as ⟨w, hwb, hwc⟩
  · intro r hr' l hl
    rw [hpre', ht1 r hr' l hl]
    have := rowSum_bound (row := fun j => (A[i.val]!)[j]!) (s := fun j => rv[j]!) (j := K.val)
      (fun j' h => hA i.val hi j' h) (fun j' h => hr j' h) hr' hl
    constructor <;> nlinarith
  step as ⟨pre2, back1, hpre2, hback1⟩
  have hpre2' : pre2 = w := by
    rw [hpre2, ← getElem!_eq_list _ _ (by simpa using hi), hback,
      Array.getElem!_Nat_set_eq _ i i.val w ⟨rfl, by simp; omega⟩]
  clear hpre2
  step with Array.index_usize_spec e1 i (by simp; omega) as ⟨pe, hpe⟩
  have hpe' : pe = e1[i.val]! := by rw [hpe, getElem!_eq_list _ _ (by simpa using hi)]
  step with add_error_reduce_spec pre2 pe (by rw [hpe']; exact he i.val hi) as ⟨q, hq⟩
  subst hback1 hback
  refine ⟨i', (((t1.set i w).set i q), p1), hi', ?_, ?_, rfl⟩
  · intro i'' hi''
    dsimp only
    by_cases hii : i'' = i.val
    · subst hii
      rw [Array.getElem!_Nat_set_eq _ i i.val q ⟨rfl, by simp; omega⟩]
      rw [hpe', hpre2'] at hq
      exact vecUSpec_of (fun r hr l hl => by rw [hpre']; exact ht1 r hr l hl) hwb hwc
        (he i.val hi) hq
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hii), Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hii),
        ho1 i'' hii]
      exact hp i'' (by omega)
  · intro i'' hi'' hle r hr' l hl
    dsimp only
    rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega),
      Array.getElem!_Nat_set_ne _ _ _ _ (by omega), ho1 i'' (by omega)]
    exact hzz i'' hi'' (by omega) r hr' l hl

theorem compute_vector_u_outer_spec (K : Usize) (hK : K.val ≤ 4) (A : Std.Array (PolyArr K) K)
    (rv e1 : PolyArr K) (res0 : PolyArr K) (prod0 : Poly)
    (hz : ∀ i < K.val, ∀ r < 16, ∀ l < 16, vecZ (res0[i]!) r l = 0)
    (hA : ∀ i < K.val, ∀ j < K.val, VBound ((A[i]!)[j]!) 4096) (hr : ∀ j < K.val, VBound (rv[j]!) 4096)
    (he : ∀ i < K.val, VBound (e1[i]!) 29128) :
    matrix.compute_vector_u_loop0 portableOps (enumAt A.to_slice 0#usize) rv e1 res0 prod0
      ⦃ res => ∀ i < K.val, VecUSpec K.val (fun j => (A[i]!)[j]!) (fun j => rv[j]!) (e1[i]!) (res.1[i]!) ⦄ := by
  unfold matrix.compute_vector_u_loop0
  have hlen : A.to_slice.length = K.val := by simp
  refine enum_loop_spec _ A.to_slice
    (fun i st => (∀ i' < i, VecUSpec K.val (fun j => (A[i']!)[j]!) (fun j => rv[j]!) (e1[i']!) (st.1[i']!)) ∧
      ∀ i' < K.val, i ≤ i' → ∀ r < 16, ∀ l < 16, vecZ (st.1[i']!) r l = 0)
    _ ?_ ?_ (res0, prod0) ?_
  rotate_left 2
  · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun i' hi' _ => hz i' hi'⟩
  · rintro i ⟨t, p⟩ hi ⟨hp, hzz⟩
    rw [hlen] at hi
    exact WP.spec_mono (compute_vector_u_step K hK A rv e1 hA hr he i t p hi hp hzz)
      (fun _ ⟨j', st', h1, h2, h3, h4⟩ => ⟨j', st', h1, ⟨h2, h3⟩, h4⟩)
  · rintro i ⟨t, p⟩ hi ⟨hp, _⟩
    simp only [matrix.compute_vector_u_loop0.body, enum_next_ge A.to_slice i (by omega), bind_ok]
    rw [hlen] at hp
    exact (WP.spec_ok (done (t, p))).2 ⟨_, rfl, hp⟩

/-- **`compute_vector_u`**: row `i` of `u` is `512 · invNTT (Σⱼ Aᵢⱼ ∘ rⱼ) + e₁ᵢ` modulo `q`. -/
theorem compute_vector_u_spec (K : Usize) (hK : K.val ≤ 4) (A : Std.Array (PolyArr K) K)
    (rv e1 : PolyArr K)
    (hA : ∀ i < K.val, ∀ j < K.val, VBound ((A[i]!)[j]!) 4096) (hr : ∀ j < K.val, VBound (rv[j]!) 4096)
    (he : ∀ i < K.val, VBound (e1[i]!) 29128) :
    matrix.compute_vector_u portableOps A rv e1 ⦃ u => ∀ i < K.val,
      VecUSpec K.val (fun j => (A[i]!)[j]!) (fun j => rv[j]!) (e1[i]!) (u[i]!) ⦄ := by
  unfold matrix.compute_vector_u
  step with core.array.from_fn.spec_stateless_getElem! K
      (matrix.compute_vector_u.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
        K portableOps) ()
      (fun _ z => ∀ r < 16, ∀ l < 16, vecZ z r l = 0) (fun i _ => by
        simp only [matrix.compute_vector_u.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement.call_mut]
        step with poly_zero_spec as ⟨z, hz⟩
        exact hz) as ⟨res0, hz⟩
  step with poly_zero_spec as ⟨z, _⟩
  simp only [lift, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [show (⟨⟨A.to_slice, 0⟩, 0#usize⟩ : core.iter.adapters.enumerate.Enumerate _) =
    enumAt A.to_slice 0#usize from rfl]
  step with compute_vector_u_outer_spec as ⟨t1, p1, ht1⟩
  rw [bind_poly_zeroize]
  exact (WP.spec_ok _).2 ht1

/-! ## `compute_ring_element_v` and `compute_message` -/

/-- The loop of `compute_ring_element_v`: the sum over `j < K` of the products of the `j`-th entries. -/
theorem compute_ring_element_v_loop_spec (K : Usize) (hK : K.val ≤ 4) (a b : PolyArr K) (res0 prod0 : Poly)
    (hz : ∀ r < 16, ∀ l < 16, vecZ res0 r l = 0)
    (ha : ∀ j < K.val, VBound (a[j]!) 4096) (hb : ∀ j < K.val, VBound (b[j]!) 4096) :
    matrix.compute_ring_element_v_loop portableOps ⟨0#usize, K⟩ a b res0 prod0 ⦃ res =>
      ∀ r < 16, ∀ l < 16, vecZ res.1 r l = rowSum (fun j => a[j]!) (fun j => b[j]!) K.val r l ⦄ := by
  unfold matrix.compute_ring_element_v_loop
  refine range_loop_spec _ K
    (fun j st => ∀ r < 16, ∀ l < 16, vecZ st.1 r l = rowSum (fun j => a[j]!) (fun j => b[j]!) j r l)
    _ ?_ ?_ 0#usize (res0, prod0) (by simp) (fun r hr l hl => by rw [hz r hr l hl]; simp [rowSum])
  · rintro j ⟨t, p⟩ hj hp
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ K hj
    simp only [matrix.compute_ring_element_v_loop.body, hn]
    simp only at hp
    step as ⟨pa, hpa⟩
    have hpa' : pa = a[j.val]! := by rw [hpa, getElem!_eq_list _ _ (by simpa using hj)]
    step as ⟨pb, hpb⟩
    have hpb' : pb = b[j.val]! := by rw [hpb, getElem!_eq_list _ _ (by simpa using hj)]
    subst hpa' hpb'
    step with ntt_multiply_prodZ as ⟨prod, hprod⟩
    step with add_to_ring_element_spec as ⟨sum, hsum⟩
    · intro r hr l hl
      rw [hp r hr l hl, hprod r hr l hl]
      have h1 := rowSum_bound (row := fun j => a[j]!) (s := fun j => b[j]!) (j := j.val)
        (fun j' h => ha j' (by omega)) (fun j' h => hb j' (by omega)) hr hl
      have h2 := prodZ_bound (ha j.val hj) (hb j.val hj) hr hl
      constructor <;> nlinarith
    refine ⟨j', (sum, prod), hj', ?_, rfl⟩
    intro r hr l hl
    simp only
    rw [hsum r hr l hl, hp r hr l hl, hprod r hr l hl]
    simp only [rowSum, Finset.sum_range_succ]
  · rintro j ⟨t, p⟩ hj hp
    simp only [matrix.compute_ring_element_v_loop.body, Bridge.Refine.next_of_not_lt j K (by omega), bind_ok]
    exact (WP.spec_ok (done (t, p))).2 ⟨_, rfl, hp⟩

/-- The loop of `compute_message`: the sum over `j < K` of the products of the `j`-th entries. -/
theorem compute_message_loop_spec (K : Usize) (hK : K.val ≤ 4) (a b : PolyArr K) (res0 prod0 : Poly)
    (hz : ∀ r < 16, ∀ l < 16, vecZ res0 r l = 0)
    (ha : ∀ j < K.val, VBound (a[j]!) 4096) (hb : ∀ j < K.val, VBound (b[j]!) 4096) :
    matrix.compute_message_loop portableOps ⟨0#usize, K⟩ a b res0 prod0 ⦃ res =>
      ∀ r < 16, ∀ l < 16, vecZ res.1 r l = rowSum (fun j => a[j]!) (fun j => b[j]!) K.val r l ⦄ := by
  unfold matrix.compute_message_loop
  refine range_loop_spec _ K
    (fun j st => ∀ r < 16, ∀ l < 16, vecZ st.1 r l = rowSum (fun j => a[j]!) (fun j => b[j]!) j r l)
    _ ?_ ?_ 0#usize (res0, prod0) (by simp) (fun r hr l hl => by rw [hz r hr l hl]; simp [rowSum])
  · rintro j ⟨t, p⟩ hj hp
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ K hj
    simp only [matrix.compute_message_loop.body, hn]
    simp only at hp
    step as ⟨pa, hpa⟩
    have hpa' : pa = a[j.val]! := by rw [hpa, getElem!_eq_list _ _ (by simpa using hj)]
    step as ⟨pb, hpb⟩
    have hpb' : pb = b[j.val]! := by rw [hpb, getElem!_eq_list _ _ (by simpa using hj)]
    subst hpa' hpb'
    step with ntt_multiply_prodZ as ⟨prod, hprod⟩
    step with add_to_ring_element_spec as ⟨sum, hsum⟩
    · intro r hr l hl
      rw [hp r hr l hl, hprod r hr l hl]
      have h1 := rowSum_bound (row := fun j => a[j]!) (s := fun j => b[j]!) (j := j.val)
        (fun j' h => ha j' (by omega)) (fun j' h => hb j' (by omega)) hr hl
      have h2 := prodZ_bound (ha j.val hj) (hb j.val hj) hr hl
      constructor <;> nlinarith
    refine ⟨j', (sum, prod), hj', ?_, rfl⟩
    intro r hr l hl
    simp only
    rw [hsum r hr l hl, hp r hr l hl, hprod r hr l hl]
    simp only [rowSum, Finset.sum_range_succ]
  · rintro j ⟨t, p⟩ hj hp
    simp only [matrix.compute_message_loop.body, Bridge.Refine.next_of_not_lt j K (by omega), bind_ok]
    exact (WP.spec_ok (done (t, p))).2 ⟨_, rfl, hp⟩

/-- **`compute_ring_element_v`**: `v = 512 · invNTT (Σⱼ tⱼ ∘ rⱼ) + e₂ + m` modulo `q`. -/
theorem compute_ring_element_v_spec (K : Usize) (hK : K.val ≤ 4) (t r : PolyArr K) (e2 m : Poly)
    (ht : ∀ j < K.val, VBound (t[j]!) 4096) (hr : ∀ j < K.val, VBound (r[j]!) 4096)
    (hem : ∀ r < 16, ∀ l < 16, -29128 ≤ vecZ e2 r l + vecZ m r l ∧ vecZ e2 r l + vecZ m r l ≤ 29128) :
    matrix.compute_ring_element_v portableOps t r e2 m ⦃ v => VBound v 1664 ∧ ∀ n < 256,
      coeffQ v n = 512 * invZ (rowSumQ (fun j => t[j]!) (fun j => r[j]!) K.val) n +
        (coeffQ e2 n + coeffQ m n) ⦄ := by
  unfold matrix.compute_ring_element_v
  step with poly_zero_spec as ⟨z, hz⟩
  step with compute_ring_element_v_loop_spec as ⟨s1, p1, hs1⟩
  rw [bind_poly_zeroize]
  step with invert_ntt_montgomery_spec as ⟨w, hwb, hwc⟩
  · intro r' hr' l hl
    rw [hs1 r' hr' l hl]
    have := rowSum_bound (row := fun j => t[j]!) (s := fun j => r[j]!) (j := K.val) ht hr hr' hl
    constructor <;> nlinarith
  apply WP.spec_mono (add_message_error_reduce_spec e2 m w hem)
  intro q hq
  obtain ⟨hb, hc⟩ := montAdd_of (E := fun r l => vecZ e2 r l + vecZ m r l) hs1 hwb hwc hem hq
  refine ⟨hb, fun n hn => ?_⟩
  rw [hc n hn, Int.cast_add]
  rfl

/-- **`compute_message`**: `w = v - 512 · invNTT (Σⱼ sⱼ ∘ uⱼ)` modulo `q`. -/
theorem compute_message_spec (K : Usize) (hK : K.val ≤ 4) (v : Poly) (s u : PolyArr K)
    (hv : VBound v 29128) (hs : ∀ j < K.val, VBound (s[j]!) 4096)
    (hu : ∀ j < K.val, VBound (u[j]!) 4096) :
    matrix.compute_message portableOps v s u ⦃ w => VBound w 1664 ∧ ∀ n < 256,
      coeffQ w n = coeffQ v n - 512 * invZ (rowSumQ (fun j => s[j]!) (fun j => u[j]!) K.val) n ⦄ := by
  unfold matrix.compute_message
  step with poly_zero_spec as ⟨z, hz⟩
  step with compute_message_loop_spec as ⟨s1, p1, hs1⟩
  rw [bind_poly_zeroize]
  step with invert_ntt_montgomery_spec as ⟨w, hwb, hwc⟩
  · intro r' hr' l hl
    rw [hs1 r' hr' l hl]
    have := rowSum_bound (row := fun j => s[j]!) (s := fun j => u[j]!) (j := K.val) hs hu hr' hl
    constructor <;> nlinarith
  apply WP.spec_mono (subtract_reduce_spec v w hv)
  intro q hq
  exact montSub_of hs1 hwb hwc hv hq

/-! ## The sums of products, modulo `q` -/

/-- **A sum of products modulo `q`** is `2^-16` times the sum of the model's products. -/
theorem rowSumQ_eq {row s : ℕ → Poly} {K : ℕ} (hrow : ∀ j < K, VBound (row j) 4096)
    (hs : ∀ j < K, VBound (s j) 4096) (m : ℕ) (hm : m < 256) :
    rowSumQ row s K m = 169 * ∑ j ∈ Finset.range K, mulZ (coeffQ (row j)) (coeffQ (s j)) m := by
  unfold rowSumQ rowSum
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.1 hj
  exact mulLane_coeffQ _ _ (hrow j hj') (hs j hj') m hm
