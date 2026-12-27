module

public import Bridge.MlKem.Vector
public import Bridge.MlKem.NttModel
import Mathlib.Tactic.IntervalCases
import all LatticeCrypto.MLKEM.Concrete.NTT

/-!
# Polynomials of `libcrux-ml-kem`

A `PolynomialRingElement` holds 256 coefficients in 16 vectors of 16 lanes: coefficient `n` is lane
`n % 16` of vector `n / 16` (`coeffZ`). This file proves the layers of the NTT and of the inverse
NTT, and the product in the NTT domain, on whole polynomials, against the model's layers
(`fwdLayer`, `invLayer`) modulo `q`, with the bounds that keep every `i16` from overflowing.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLKEM MLKEM.Concrete

namespace Bridge.MlKem
open libcrux_ml_kem

instance : Inhabited PV := ⟨⟨Array.repeat 16#usize 0#i16⟩⟩

/-- A polynomial of the portable code. -/
abbrev Poly := polynomial.PolynomialRingElement PV

/-- Coefficient `n` of a polynomial, as an integer: lane `n % 16` of vector `n / 16`. -/
def coeffZ (re : Poly) (n : ℕ) : ℤ := laneZ (re.coefficients[n / 16]!) (n % 16)

/-- Coefficient `n` of a polynomial, modulo `q`. -/
def coeffQ (re : Poly) (n : ℕ) : Coeff := (coeffZ re n : Coeff)

/-- Every coefficient lies in `[-B, B]`. -/
def Bounded (re : Poly) (B : ℤ) : Prop := ∀ n < 256, -B ≤ coeffZ re n ∧ coeffZ re n ≤ B

/-! ## Twiddles -/

/-- The table of twiddles, as integers. -/
def zetaList : List ℤ := polynomial.ZETAS_TIMES_MONTGOMERY_R.val.map (·.val)

theorem zetaList_length : zetaList.length = 128 := by decide +kernel

/-- Each twiddle of the table is `ζ^BitRev₇(k) · 2^16` modulo `q`, in `[-1664, 1664]`. -/
theorem zetaList_facts : ∀ k < 128,
    ((zetaList.getD k 0 : ℤ) * 169 - (17 ^ bitRev7 k : ℕ)) % 3329 = 0 ∧
      -1664 ≤ zetaList.getD k 0 ∧ zetaList.getD k 0 ≤ 1664 := by decide +kernel

/-- Twiddle `k` of the table, as an integer. -/
def zetaZ (k : ℕ) : ℤ := zetaList.getD k 0

theorem zetaZ_zmod {k : ℕ} (hk : k < 128) : (zetaZ k : Coeff) * 169 = zeta ^ bitRev7 k := by
  have h := (zetaList_facts k hk).1
  have : ((zetaZ k * 169 - (17 ^ bitRev7 k : ℕ) : ℤ) : Coeff) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero h
  push_cast at this
  rw [sub_eq_zero] at this
  rw [this]; rfl

theorem zetaZ_bound {k : ℕ} (hk : k < 128) : -1664 ≤ zetaZ k ∧ zetaZ k ≤ 1664 :=
  (zetaList_facts k hk).2

/-- `polynomial.zeta k` returns twiddle `k`. -/
theorem zeta_spec (k : Usize) (hk : k.val < 128) :
    polynomial.zeta k ⦃ r => r.val = zetaZ k.val ⦄ := by
  unfold polynomial.zeta
  step*
  subst r_post
  unfold zetaZ zetaList
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

/-! ## Loops over a range -/

/-- **Loop rule for a range, with an invariant.** `Inv i s` holds before iteration `i`; each
iteration keeps it, and the exit establishes `Post`. -/
theorem range_loop_spec {σ β : Type} (body : core.ops.range.Range Usize × σ →
      Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (e : Usize) (Inv : ℕ → σ → Prop) (Post : β → Prop)
    (hstep : ∀ (i : Usize) (s : σ), i.val < e.val → Inv i.val s →
      body (⟨i, e⟩, s) ⦃ r => ∃ (i' : Usize) (s' : σ), i'.val = i.val + 1 ∧ Inv (i.val + 1) s' ∧
        r = cont (⟨i', e⟩, s') ⦄)
    (hdone : ∀ (i : Usize) (s : σ), i.val = e.val → Inv e.val s →
      body (⟨i, e⟩, s) ⦃ r => ∃ b, r = done b ∧ Post b ⦄)
    (a : Usize) (s0 : σ) (ha : a.val ≤ e.val) (h0 : Inv a.val s0) :
    loop body (⟨a, e⟩, s0) ⦃ Post ⦄ := by
  apply loop.spec_decr_nat (fun x => e.val - x.1.start.val)
    (fun x => x.1.«end» = e ∧ x.1.start.val ≤ e.val ∧ Inv x.1.start.val x.2)
  · rintro ⟨⟨i, e'⟩, s⟩ ⟨rfl, hi, hinv⟩
    dsimp only at hi hinv ⊢
    by_cases h : i.val < e'.val
    · apply WP.spec_mono (hstep i s h hinv)
      rintro r ⟨i', s', hi', hs', rfl⟩
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩ <;> simp only [hi'] <;> omega
    · have he : i.val = e'.val := by omega
      rw [he] at hinv
      apply WP.spec_mono (hdone i s he hinv)
      rintro r ⟨b, rfl, hb⟩
      exact hb
  · exact ⟨rfl, ha, h0⟩

/-! ## The forward layers inside vectors -/

/-- The trait instance of the portable vectors. -/
abbrev portableOps := vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations

/-- Two vectors with the same 16 lanes have the same lane function. -/
theorem laneZ_ext {v w : PV} (h : ∀ l < 16, laneZ v l = laneZ w l) : laneZ v = laneZ w := by
  funext l
  by_cases hl : l < 16
  · exact h l hl
  · have hv : v.elements[l]! = default := by
      simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]; rfl
    have hw : w.elements[l]! = default := by
      simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]; rfl
    simp only [laneZ, hv, hw]

/-- Vector `r` of a polynomial, as lanes. -/
def vecZ (re : Poly) (r : ℕ) : ℕ → ℤ := laneZ (re.coefficients[r]!)

theorem ntt_at_layer_3_spec (re : Poly) (zi : Usize) (hzi : zi.val = 15) (b : Usize)
    (hB : ∀ r < 16, ∀ l < 16, -30270 ≤ vecZ re r l ∧ vecZ re r l ≤ 30270) :
    ntt.ntt_at_layer_3 portableOps zi re b ⦃ res => res.1.val = 31 ∧
      ∀ r < 16, ∀ l < 16, vecZ res.2 r l = fwdLane (vecZ re r) (fun _ => zetaZ (16 + r)) 8 l ⦄ := by
  unfold ntt.ntt_at_layer_3
  refine range_loop_spec _ 16#usize
    (fun i s => s.1.val = 15 + i ∧ ∀ r < 16, ∀ l < 16, vecZ s.2 r l =
      if r < i then fwdLane (vecZ re r) (fun _ => zetaZ (16 + r)) 8 l else vecZ re r l)
    _ ?_ ?_ 0#usize (zi, re) (by simp) ⟨by simp [hzi], fun r _ l _ => by simp⟩
  · rintro i ⟨z, p⟩ hi ⟨hz, hp⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize hi
    simp only [ntt.ntt_at_layer_3_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.ntt_layer_3_step]
    simp only at hz hp
    have hi16 : i.val < 16 := by simpa using hi
    have hzv : (z.val + 1) < 128 := by omega
    step
    step
    step with zeta_spec as ⟨zt, hzt⟩
    have hvi : vecZ p i.val = vecZ re i.val := by
      apply laneZ_ext
      intro l hl
      have h := hp i.val hi16 l hl
      simp only [lt_irrefl, ↓reduceIte] at h
      exact h
    have ht : laneZ t = vecZ re i.val := by
      rw [← hvi, t_post, vecZ, getElem!_eq_list _ _ (by simpa using hi16)]
    step with ntt_layer_3_spec as ⟨v', hv'⟩
    · rw [hzt]; exact zetaZ_bound (by omega)
    · rw [ht]; exact hB i.val hi16
    step*
    refine ⟨i', (o, ⟨a⟩), hi', by simp only; omega, ?_, rfl⟩
    intro r hr l hl
    subst a_post
    by_cases hri : r = i.val
    · subst hri
      have ho : o.val = 16 + i.val := by omega
      simp only [vecZ, Array.getElem!_Nat_set_eq p.coefficients i i.val v' ⟨rfl, by simp; omega⟩,
        hv' l hl, ht, hzt, ho, Nat.lt_succ_self, ↓reduceIte]
    · simp only [vecZ, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri)]
      have h := hp r hr l hl
      simp only [vecZ] at h
      rw [h]
      by_cases hlt : r < i.val
      · simp [hlt, show r < i.val + 1 by omega]
      · simp [hlt, show ¬ r < i.val + 1 by omega]
  · rintro i ⟨z, p⟩ hi ⟨hz, hp⟩
    simp only [ntt.ntt_at_layer_3_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by omega)]
    simp at hz hp ⊢
    refine ⟨by omega, fun r hr l hl => by simpa [hr] using hp r hr l hl⟩

theorem ntt_at_layer_2_spec (re : Poly) (zi : Usize) (hzi : zi.val = 31) (b : Usize)
    (hB : ∀ r < 16, ∀ l < 16, -30270 ≤ vecZ re r l ∧ vecZ re r l ≤ 30270) :
    ntt.ntt_at_layer_2 portableOps zi re b ⦃ res => res.1.val = 63 ∧
      ∀ r < 16, ∀ l < 16, vecZ res.2 r l = fwdLane (vecZ re r) (fun g => if g = 0 then zetaZ (32 + 2 * r) else zetaZ (33 + 2 * r)) 4 l ⦄ := by
  unfold ntt.ntt_at_layer_2
  refine range_loop_spec _ 16#usize
    (fun i s => s.1.val = 31 + 2 * i ∧ ∀ r < 16, ∀ l < 16, vecZ s.2 r l =
      if r < i then fwdLane (vecZ re r) (fun g => if g = 0 then zetaZ (32 + 2 * r) else zetaZ (33 + 2 * r)) 4 l else vecZ re r l)
    _ ?_ ?_ 0#usize (zi, re) (by simp) ⟨by simp [hzi], fun r _ l _ => by simp⟩
  · rintro i ⟨z, p⟩ hi ⟨hz, hp⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize hi
    simp only [ntt.ntt_at_layer_2_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.ntt_layer_2_step]
    simp only at hz hp
    have hi16 : i.val < 16 := by simpa using hi
    have hzv : (z.val + 2) < 128 := by omega
    step
    step
    step with zeta_spec as ⟨zt0, hzt0⟩
    step
    step with zeta_spec as ⟨zt1, hzt1⟩
    have hvi : vecZ p i.val = vecZ re i.val := by
      apply laneZ_ext
      intro l hl
      have h := hp i.val hi16 l hl
      simp only [lt_irrefl, ↓reduceIte] at h
      exact h
    have ht : laneZ t = vecZ re i.val := by
      rw [← hvi, t_post, vecZ, getElem!_eq_list _ _ (by simpa using hi16)]
    step with ntt_layer_2_spec as ⟨v', hv'⟩
    · rw [hzt0]; exact zetaZ_bound (by omega)
    · rw [hzt1]; exact zetaZ_bound (by omega)
    · rw [ht]; exact hB i.val hi16
    step*
    refine ⟨i', (i1, ⟨a⟩), hi', by simp only; omega, ?_, rfl⟩
    intro r hr l hl
    subst a_post
    by_cases hri : r = i.val
    · subst hri
      simp only [vecZ, Array.getElem!_Nat_set_eq p.coefficients i i.val v' ⟨rfl, by simp; omega⟩,
        hv' l hl, ht, Nat.lt_succ_self, ↓reduceIte]
      congr 1; funext g
      split_ifs <;> simp only [hzt0, hzt1] <;> congr 1 <;> omega
    · simp only [vecZ, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri)]
      have h := hp r hr l hl
      simp only [vecZ] at h
      rw [h]
      by_cases hlt : r < i.val
      · simp [hlt, show r < i.val + 1 by omega]
      · simp [hlt, show ¬ r < i.val + 1 by omega]
  · rintro i ⟨z, p⟩ hi ⟨hz, hp⟩
    simp only [ntt.ntt_at_layer_2_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by omega)]
    simp at hz hp ⊢
    refine ⟨by omega, fun r hr l hl => by simpa [hr] using hp r hr l hl⟩
theorem ntt_at_layer_1_spec (re : Poly) (zi : Usize) (hzi : zi.val = 63) (b : Usize)
    (hB : ∀ r < 16, ∀ l < 16, -30270 ≤ vecZ re r l ∧ vecZ re r l ≤ 30270) :
    ntt.ntt_at_layer_1 portableOps zi re b ⦃ res => res.1.val = 127 ∧
      ∀ r < 16, ∀ l < 16, vecZ res.2 r l = fwdLane (vecZ re r) (fun g => if g = 0 then zetaZ (64 + 4 * r) else if g = 1 then zetaZ (65 + 4 * r) else if g = 2 then zetaZ (66 + 4 * r) else zetaZ (67 + 4 * r)) 2 l ⦄ := by
  unfold ntt.ntt_at_layer_1
  refine range_loop_spec _ 16#usize
    (fun i s => s.1.val = 63 + 4 * i ∧ ∀ r < 16, ∀ l < 16, vecZ s.2 r l =
      if r < i then fwdLane (vecZ re r) (fun g => if g = 0 then zetaZ (64 + 4 * r) else if g = 1 then zetaZ (65 + 4 * r) else if g = 2 then zetaZ (66 + 4 * r) else zetaZ (67 + 4 * r)) 2 l else vecZ re r l)
    _ ?_ ?_ 0#usize (zi, re) (by simp) ⟨by simp [hzi], fun r _ l _ => by simp⟩
  · rintro i ⟨z, p⟩ hi ⟨hz, hp⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize hi
    simp only [ntt.ntt_at_layer_1_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.ntt_layer_1_step]
    simp only at hz hp
    have hi16 : i.val < 16 := by simpa using hi
    have hzv : (z.val + 4) < 128 := by omega
    step
    step
    step with zeta_spec as ⟨zt0, hzt0⟩
    step
    step with zeta_spec as ⟨zt1, hzt1⟩
    step
    step with zeta_spec as ⟨zt2, hzt2⟩
    step
    step with zeta_spec as ⟨zt3, hzt3⟩
    have hvi : vecZ p i.val = vecZ re i.val := by
      apply laneZ_ext
      intro l hl
      have h := hp i.val hi16 l hl
      simp only [lt_irrefl, ↓reduceIte] at h
      exact h
    have ht : laneZ t = vecZ re i.val := by
      rw [← hvi, t_post, vecZ, getElem!_eq_list _ _ (by simpa using hi16)]
    step with ntt_layer_1_spec as ⟨v', hv'⟩
    · rw [hzt0]; exact zetaZ_bound (by omega)
    · rw [hzt1]; exact zetaZ_bound (by omega)
    · rw [hzt2]; exact zetaZ_bound (by omega)
    · rw [hzt3]; exact zetaZ_bound (by omega)
    · rw [ht]; exact hB i.val hi16
    step*
    refine ⟨i', (i5, ⟨a⟩), hi', by simp only; omega, ?_, rfl⟩
    intro r hr l hl
    subst a_post
    by_cases hri : r = i.val
    · subst hri
      simp only [vecZ, Array.getElem!_Nat_set_eq p.coefficients i i.val v' ⟨rfl, by simp; omega⟩,
        hv' l hl, ht, Nat.lt_succ_self, ↓reduceIte]
      congr 1; funext g
      split_ifs <;> simp only [hzt0, hzt1, hzt2, hzt3] <;> congr 1 <;> omega
    · simp only [vecZ, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri)]
      have h := hp r hr l hl
      simp only [vecZ] at h
      rw [h]
      by_cases hlt : r < i.val
      · simp [hlt, show r < i.val + 1 by omega]
      · simp [hlt, show ¬ r < i.val + 1 by omega]
  · rintro i ⟨z, p⟩ hi ⟨hz, hp⟩
    simp only [ntt.ntt_at_layer_1_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by omega)]
    simp at hz hp ⊢
    refine ⟨by omega, fun r hr l hl => by simpa [hr] using hp r hr l hl⟩
/-! ## The forward layers across vectors -/

/-- One butterfly of whole vectors: `(a + t, a - t)` with `t = montRed (b · ζ)` lane by lane. -/
theorem ntt_layer_int_vec_step_spec (a b : PV) (z : Std.I16) (hz : -1664 ≤ z.val ∧ z.val ≤ 1664)
    (ha : ∀ l < 16, -30270 ≤ laneZ a l ∧ laneZ a l ≤ 30270) :
    ntt.ntt_layer_int_vec_step portableOps a b z ⦃ res => ∀ l < 16,
      laneZ res.1 l = laneZ a l + montRed (laneZ b l * z.val) ∧
      laneZ res.2 l = laneZ a l - montRed (laneZ b l * z.val) ⦄ := by
  unfold ntt.ntt_layer_int_vec_step
  simp only [vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.montgomery_multiply_by_constant,
    vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.sub,
    vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.add,
    libcrux_secrets.traits.Classify.Blanket.classify]
  step with montgomery_multiply_by_constant_spec as ⟨t, ht⟩
  have ht' : ∀ l < 16, laneZ t l = montRed (laneZ b l * z.val) := by
    intro l hl
    obtain ⟨k, hk, hk1, hk2⟩ := ht l hl
    exact eq_montRed hk hk1 hk2 (i16_mul_bound _ _).1 (i16_mul_bound _ _).2
  have htb : ∀ l < 16, -2497 ≤ laneZ t l ∧ laneZ t l ≤ 2497 := by
    intro l hl
    rw [ht' l hl]
    have h1 := (b.elements[l]!).hmin; have h2 := (b.elements[l]!).hmax
    simp only [IScalarTy.numBits] at h1 h2
    exact montRed_mul_bound (b := laneZ b l) (by simp only [laneZ]; omega)
      (by simp only [laneZ]; omega) hz.1 hz.2
  step with sub_spec as ⟨b1, hb1⟩
  · intro j hj
    have := ha j hj; have := htb j hj
    simp only [laneZ, i16_min, i16_max] at *; omega
  step with add_spec as ⟨a1, ha1⟩
  · intro j hj
    have := ha j hj; have := htb j hj
    simp only [laneZ, i16_min, i16_max] at *; omega
  intro l hl
  simp only [laneZ] at ht' ⊢
  rw [ha1 l hl, hb1 l hl, ht' l hl]
  exact ⟨rfl, rfl⟩

/-- The inner loop of `ntt_at_layer_4_plus`: butterflies between vectors `r` and `r + sv` for
`ov ≤ r < ov + sv`, all with twiddle `zetaZ zk`. -/
theorem ntt_at_layer_4_plus_inner_spec (re : Poly) (ov e sv zk : Usize) (he : e.val = ov.val + sv.val)
    (hfit : ov.val + 2 * sv.val ≤ 16) (hzk : zk.val < 128)
    (hB : ∀ r, ov.val ≤ r → r < ov.val + sv.val → ∀ l < 16, -30270 ≤ vecZ re r l ∧
      vecZ re r l ≤ 30270) :
    ntt.ntt_at_layer_4_plus_loop0_loop0 portableOps ⟨ov, e⟩ zk re sv ⦃ re' =>
      ∀ r < 16, ∀ l < 16, vecZ re' r l =
        if ov.val ≤ r ∧ r < ov.val + sv.val then
          vecZ re r l + montRed (vecZ re (r + sv.val) l * zetaZ zk.val)
        else if ov.val + sv.val ≤ r ∧ r < ov.val + 2 * sv.val then
          vecZ re (r - sv.val) l - montRed (vecZ re r l * zetaZ zk.val)
        else vecZ re r l ⦄ := by
  unfold ntt.ntt_at_layer_4_plus_loop0_loop0
  refine range_loop_spec _ e
    (fun j p => ov.val ≤ j ∧ ∀ r < 16, ∀ l < 16, vecZ p r l =
      if ov.val ≤ r ∧ r < j then
        vecZ re r l + montRed (vecZ re (r + sv.val) l * zetaZ zk.val)
      else if ov.val + sv.val ≤ r ∧ r < j + sv.val then
        vecZ re (r - sv.val) l - montRed (vecZ re r l * zetaZ zk.val)
      else vecZ re r l)
    _ ?_ ?_ ov re (by omega) ⟨le_rfl, fun r _ l _ => by
      split_ifs <;> first | rfl | omega⟩
  · rintro j p hj ⟨hov, hp⟩
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ _ hj
    simp only [ntt.ntt_at_layer_4_plus_loop0_loop0.body, hn]
    have hje : j.val < ov.val + sv.val := by omega
    have hj16 : j.val < 16 := by omega
    have hjs16 : j.val + sv.val < 16 := by omega
    step as ⟨t, t_post⟩
    step as ⟨i, i_post⟩
    step as ⟨t1, t1_post⟩
    step with zeta_spec as ⟨zt, hzt⟩
    have hvj : laneZ t = vecZ re j.val := by
      apply laneZ_ext; intro l hl
      have h := hp j.val hj16 l hl
      rw [t_post, ← getElem!_eq_list _ _ (by simpa using hj16)]
      simp only [vecZ] at h ⊢
      rw [h]; split_ifs <;> first | rfl | omega
    have hvi : laneZ t1 = vecZ re (j.val + sv.val) := by
      apply laneZ_ext; intro l hl
      have h := hp (j.val + sv.val) hjs16 l hl
      rw [t1_post, ← getElem!_eq_list _ _ (by simp; omega), i_post]
      simp only [vecZ] at h ⊢
      rw [h]; split_ifs <;> first | rfl | omega
    step with ntt_layer_int_vec_step_spec as ⟨x, y, hxy⟩
    · rw [hzt]; exact zetaZ_bound hzk
    · rw [hvj]; exact hB j.val hov hje
    step*
    refine ⟨j', ⟨a1⟩, hj', by omega, ?_, rfl⟩
    intro r hr l hl
    subst a1_post a_post
    have hij : i.val ≠ j.val := by omega
    by_cases hri : r = i.val
    · subst hri
      simp only [vecZ]
      rw [Array.getElem!_Nat_set_eq _ i i.val y ⟨rfl, by simp; omega⟩, (hxy l hl).2, hvj, hvi, hzt]
      simp only [vecZ, i_post, Nat.add_sub_cancel]
      split_ifs <;> first | rfl | omega
    · simp only [vecZ, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri)]
      by_cases hrj : r = j.val
      · subst hrj
        rw [Array.getElem!_Nat_set_eq _ j j.val x ⟨rfl, by simp; omega⟩, (hxy l hl).1, hvj, hvi, hzt]
        simp only [vecZ]
        split_ifs <;> first | rfl | omega
      · simp only [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj)]
        have h := hp r hr l hl
        simp only [vecZ] at h
        rw [h]
        split_ifs <;> first | rfl | omega
  · rintro j p hj ⟨hov, hp⟩
    simp only [ntt.ntt_at_layer_4_plus_loop0_loop0.body, Bridge.Refine.next_of_not_lt j e (by omega)]
    simp
    intro r hr l hl
    rw [hp r hr l hl, he, show ov.val + sv.val + sv.val = ov.val + 2 * sv.val by ring]

/-- The vectors after a layer of butterflies between vectors `sv` apart, the group `g` of `2 sv`
vectors with twiddle `zf g`. -/
def fwdVec (re : Poly) (zf : ℕ → ℤ) (sv r l : ℕ) : ℤ :=
  if r % (2 * sv) < sv then vecZ re r l + montRed (vecZ re (r + sv) l * zf (r / (2 * sv)))
  else vecZ re (r - sv) l - montRed (vecZ re r l * zf (r / (2 * sv)))

/-- **A forward layer across vectors** (`layer` from 4 to 7): butterflies between vectors
`2^(layer-4)` apart, with twiddles `2^(7-layer) + g`. -/
theorem ntt_at_layer_4_plus_spec (re : Poly) (layer : Usize) (L : ℕ) (hL : layer.val = L)
    (hL4 : 4 ≤ L) (hL7 : L ≤ 7) (zi : Usize) (hzi : zi.val = 2 ^ (7 - L) - 1) (b : Usize)
    (hB : ∀ r < 16, ∀ l < 16, -30270 ≤ vecZ re r l ∧ vecZ re r l ≤ 30270) :
    ntt.ntt_at_layer_4_plus portableOps zi re layer b ⦃ res => res.1.val = 2 ^ (8 - L) - 1 ∧
      ∀ r < 16, ∀ l < 16, vecZ res.2 r l =
        fwdVec re (fun g => zetaZ (2 ^ (7 - L) + g)) (2 ^ (L - 4)) r l ⦄ := by
  unfold ntt.ntt_at_layer_4_plus
  step as ⟨st, hst0, hst⟩
  · rcases System.Platform.numBits_eq with h | h <;> omega
  step as ⟨rounds, hr0, hrounds⟩
  · rcases System.Platform.numBits_eq with h | h <;> omega
  have hst' : st.val = 2 ^ L := by
    have h32 : 2 ^ 32 ≤ Usize.size := by
      simp only [Usize.size, Usize.numBits]
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    have hlt : 2 ^ L < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [hst0, hL, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by omega)]
  have hr' : rounds.val = 2 ^ (7 - L) := by
    rw [hr0, hL]
    interval_cases L <;> rfl
  have h16 : 16 * 2 ^ (L - 4) = 2 ^ L := by interval_cases L <;> rfl
  have hrs : 2 ^ (7 - L) * (2 * 2 ^ (L - 4)) = 16 := by interval_cases L <;> rfl
  have h8 : 2 ^ (8 - L) = 2 * 2 ^ (7 - L) := by interval_cases L <;> rfl
  have hZ1 : 1 ≤ 2 ^ (7 - L) := Nat.one_le_two_pow
  have hZ64 : 2 ^ (7 - L) ≤ 8 := by interval_cases L <;> norm_num
  have hsv1 : 1 ≤ 2 ^ (L - 4) := Nat.one_le_two_pow
  rw [← h16] at hst'
  rw [h8]
  clear hst hst0 hrounds hr0 h16 h8
  generalize 2 ^ (L - 4) = sv at *
  generalize 2 ^ (7 - L) = Z at *
  unfold ntt.ntt_at_layer_4_plus_loop0
  refine range_loop_spec _ rounds
    (fun k s => s.1.val = Z - 1 + k ∧ ∀ r < 16, ∀ l < 16, vecZ s.2 r l =
      if r / (2 * sv) < k then fwdVec re (fun g => zetaZ (Z + g)) sv r l else vecZ re r l)
    _ ?_ ?_ 0#usize (zi, re) (by simp) ⟨by simp [hzi], fun r _ l _ => by simp⟩
  · rintro k ⟨z, p⟩ hk ⟨hz, hp⟩
    obtain ⟨k', hk', hn⟩ := Bridge.Refine.next_of_lt _ _ hk
    simp only [ntt.ntt_at_layer_4_plus_loop0.body, hn]
    simp only at hz hp
    have hkZ : k.val < Z := by omega
    have hksv : k.val * sv ≤ 7 := by
      have : k.val * (2 * sv) < 16 := by
        calc k.val * (2 * sv) < Z * (2 * sv) := Nat.mul_lt_mul_of_pos_right hkZ (by omega)
          _ = 16 := hrs
      have e : k.val * (2 * sv) = 2 * (k.val * sv) := by ring
      omega
    have hkst : k.val * st.val = 16 * (k.val * sv) := by rw [hst']; ring
    step*
    have hov : offset_vec.val = 2 * (k.val * sv) := by
      simp only [offset_vec_post, offset_post, i_post, hkst]; omega
    have hsvv : step_vec.val = sv := by simp only [step_vec_post, hst']; omega
    have hgrp : ∀ r, r / (2 * sv) = k.val ↔ 2 * (k.val * sv) ≤ r ∧ r < 2 * (k.val * sv) + 2 * sv := by
      intro r
      rw [Nat.div_eq_iff (by omega), show k.val * (2 * sv) = 2 * (k.val * sv) by ring]
      omega
    have hfit : 2 * (k.val * sv) + 2 * sv ≤ 16 := by
      have : (k.val + 1) * (2 * sv) ≤ Z * (2 * sv) := Nat.mul_le_mul_right _ hkZ
      rw [show (k.val + 1) * (2 * sv) = 2 * (k.val * sv) + 2 * sv by ring] at this
      omega
    step with ntt_at_layer_4_plus_inner_spec as ⟨re1, hre1⟩
    refine ⟨k', (zeta_i1, re1), hk', by simp only; omega, ?_, rfl⟩
    intro r hr l hl
    simp only
    rw [hre1 r hr l hl, hov, hsvv]
    have hmod : ∀ r, r / (2 * sv) = k.val → r % (2 * sv) = r - 2 * (k.val * sv) := by
      intro r h
      have := Nat.mod_add_div r (2 * sv)
      rw [h, show 2 * sv * k.val = 2 * (k.val * sv) by ring] at this
      omega
    have hz1 : zeta_i1.val = Z + k.val := by omega
    have hpre : ∀ r < 16, r / (2 * sv) = k.val → ∀ l < 16, vecZ p r l = vecZ re r l := by
      intro r hr h l hl
      rw [hp r hr l hl]; split_ifs <;> first | rfl | omega
    split_ifs with h1 h2 h3 h4 h3
    · have hk := (hgrp r).2 ⟨h1.1, by omega⟩
      have hk2 := (hgrp (r + sv)).2 ⟨by omega, by omega⟩
      rw [hpre r hr hk l hl, hpre (r + sv) (by omega) hk2 l hl, fwdVec, hmod r hk, hk, hz1]
      split_ifs <;> first | rfl | omega
    · exact absurd ((hgrp r).2 ⟨h1.1, by omega⟩) (by omega)
    · have hk := (hgrp r).2 ⟨by omega, by omega⟩
      have hk2 := (hgrp (r - sv)).2 ⟨by omega, by omega⟩
      rw [hpre r hr hk l hl, hpre (r - sv) (by omega) hk2 l hl, fwdVec, hmod r hk, hk, hz1]
      split_ifs <;> first | rfl | omega
    · exact absurd ((hgrp r).2 ⟨by omega, by omega⟩) (by omega)
    · have hne : r / (2 * sv) ≠ k.val := fun h => by have := (hgrp r).1 h; omega
      rw [hp r hr l hl]; split_ifs <;> first | rfl | omega
    · rw [hp r hr l hl]; split_ifs <;> first | rfl | omega
  · rintro k ⟨z, p⟩ hk ⟨hz, hp⟩
    simp only [ntt.ntt_at_layer_4_plus_loop0.body, Bridge.Refine.next_of_not_lt k rounds (by omega)]
    simp at hz hp ⊢
    refine ⟨by omega, fun r hr l hl => ?_⟩
    have hrd : r / (2 * sv) < Z := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    simpa [hr', hrd] using hp r hr l hl

/-- **Layer 7** of the forward NTT, for small inputs: vectors `r` and `r + 8` with the plain
twiddle `-1600 ≡ ζ^64`. -/
theorem ntt_at_layer_7_spec (re : Poly)
    (hB : ∀ r < 16, ∀ l < 16, -20 ≤ vecZ re r l ∧ vecZ re r l ≤ 20) :
    ntt.ntt_at_layer_7 portableOps re ⦃ re' => ∀ r < 16, ∀ l < 16, vecZ re' r l =
      if r < 8 then vecZ re r l + vecZ re (r + 8) l * (-1600)
      else vecZ re (r - 8) l - vecZ re r l * (-1600) ⦄ := by
  unfold ntt.ntt_at_layer_7
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  step as ⟨st, hst⟩
  unfold ntt.ntt_at_layer_7_loop
  refine range_loop_spec _ st
    (fun j p => ∀ r < 16, ∀ l < 16, vecZ p r l =
      if r < j then vecZ re r l + vecZ re (r + 8) l * (-1600)
      else if 8 ≤ r ∧ r < j + 8 then vecZ re (r - 8) l - vecZ re r l * (-1600)
      else vecZ re r l)
    _ ?_ ?_ 0#usize re (by simp) (fun r _ l _ => by
      simp only [show (0#usize : Usize).val = 0 from rfl]; split_ifs <;> first | rfl | omega)
  · rintro j p hj hp
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ _ hj
    simp only [ntt.ntt_at_layer_7_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.multiply_by_constant,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.sub,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.add]
    have hj8 : j.val < 8 := by simp at hst; omega
    have hst8 : st.val = 8 := by simp at hst; omega
    step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    have hvt : laneZ t = vecZ re (j.val + 8) := by
      apply laneZ_ext; intro l hl
      have h := hp (j.val + 8) (by omega) l hl
      rw [ht, ← getElem!_eq_list _ _ (by simp; omega), hi, hst8]
      simp only [vecZ] at h ⊢
      rw [h]; split_ifs <;> first | rfl | omega
    step with multiply_by_constant_spec as ⟨t1, ht1⟩
    · intro l hl
      have := hB (j.val + 8) (by omega) l hl
      have e := congrFun hvt l
      simp only [laneZ, vecZ] at e this
      rw [e, show ((-1600)#i16 : Std.I16).val = -1600 from rfl, i16_min, i16_max]
      constructor <;> omega
    step as ⟨t2, ht2⟩
    have hvt2 : laneZ t2 = vecZ re j.val := by
      apply laneZ_ext; intro l hl
      have h := hp j.val (by omega) l hl
      rw [ht2, ← getElem!_eq_list _ _ (by simp; omega)]
      simp only [vecZ] at h ⊢
      rw [h]; split_ifs <;> first | rfl | omega
    have hb1 : ∀ l < 16, -32000 ≤ (t1.elements[l]!).val ∧ (t1.elements[l]!).val ≤ 32000 ∧
        (t1.elements[l]!).val = vecZ re (j.val + 8) l * (-1600) := by
      intro l hl
      have := hB (j.val + 8) (by omega) l hl
      have e := congrFun hvt l
      simp only [laneZ] at e
      rw [ht1 l hl, e]
      refine ⟨by omega, by omega, rfl⟩
    have hb2 : ∀ l < 16, (t2.elements[l]!).val = vecZ re j.val l := by
      intro l hl; exact congrFun hvt2 l
    step with sub_spec as ⟨t3, ht3⟩
    step as ⟨a, ha⟩
    step as ⟨t4, ht4⟩
    have hij : i.val ≠ j.val := by omega
    have hb4 : ∀ l < 16, (t4.elements[l]!).val = vecZ re j.val l := by
      intro l hl
      rw [ht4, ← getElem!_eq_list _ _ (by simp; omega), ha,
        Array.getElem!_Nat_set_ne _ _ _ _ hij]
      have h := hp j.val (by omega) l hl
      simp only [vecZ, laneZ] at h ⊢
      rw [h]; split_ifs <;> first | rfl | omega
    step with add_spec as ⟨t5, ht5⟩
    · intro l hl
      have := hB j.val (by omega) l hl
      have := hB (j.val + 8) (by omega) l hl
      rw [hb4 l hl, (hb1 l hl).2.2, i16_min, i16_max]; constructor <;> omega
    step*
    refine ⟨j', ⟨a1⟩, hj', ?_, rfl⟩
    intro r hr l hl
    subst a1_post ha
    by_cases hrj : r = j.val
    · subst hrj
      simp only [vecZ, laneZ]
      rw [Array.getElem!_Nat_set_eq _ j j.val t5 ⟨rfl, by simp; omega⟩, ht5 l hl, hb4 l hl,
        (hb1 l hl).2.2]
      split_ifs <;> first | rfl | omega
    · simp only [vecZ, laneZ]
      rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj)]
      by_cases hri : r = i.val
      · subst hri
        rw [Array.getElem!_Nat_set_eq _ i i.val t3 ⟨rfl, by simp; omega⟩, ht3 l hl, hb2 l hl,
          (hb1 l hl).2.2, hi, hst8]
        split_ifs <;> first | (simp only [Nat.add_sub_cancel]; rfl) | omega
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri)]
        have h := hp r hr l hl
        simp only [vecZ, laneZ] at h
        rw [h]
        split_ifs <;> first | rfl | omega
  · rintro j p hj hp
    simp only [ntt.ntt_at_layer_7_loop.body, Bridge.Refine.next_of_not_lt j st (by omega)]
    simp at hp ⊢
    intro r hr l hl
    norm_num at hst
    rw [hp r hr l hl, hst]
    split_ifs <;> first | rfl | omega

/-! ## Maps over the vectors of a polynomial -/

/-- **Loop rule for a map over the 16 vectors.** If iteration `i` replaces vector `i`, still the
original one, by a vector related to it by `P i`, the loop relates each vector of the result to the
original one. -/
theorem vecs_spec (body : core.ops.range.Range Usize × Poly →
      Result (ControlFlow (core.ops.range.Range Usize × Poly) Poly))
    (P : ℕ → PV → PV → Prop) (re0 : Poly)
    (hdone : ∀ (i : Usize) (p : Poly), ¬ i.val < 16 → body (⟨i, 16#usize⟩, p) = ok (done p))
    (hstep : ∀ (i : Usize) (p : Poly), i.val < 16 → p.coefficients[i.val]! = re0.coefficients[i.val]! →
      body (⟨i, 16#usize⟩, p) ⦃ r =>
      ∃ (i' : Usize) (y : PV), i'.val = i.val + 1 ∧ P i.val (p.coefficients[i.val]!) y ∧
        r = cont (⟨i', 16#usize⟩, ⟨p.coefficients.set i y⟩) ⦄) :
    loop body (⟨0#usize, 16#usize⟩, re0) ⦃ w =>
      ∀ j < 16, P j (re0.coefficients[j]!) (w.coefficients[j]!) ⦄ := by
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => x.1.«end» = 16#usize ∧ x.1.start.val ≤ 16 ∧
      (∀ j < x.1.start.val, P j (re0.coefficients[j]!) (x.2.coefficients[j]!)) ∧
      (∀ j, x.1.start.val ≤ j → x.2.coefficients[j]! = re0.coefficients[j]!))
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

/-- Barrett reduction of every coefficient. -/
theorem poly_barrett_reduce_spec (re : Poly)
    (hB : ∀ r < 16, ∀ l < 16, -31625 ≤ vecZ re r l ∧ vecZ re r l ≤ 31625) :
    polynomial.poly_barrett_reduce portableOps re ⦃ re' => ∀ r < 16, ∀ l < 16,
      vecZ re' r l = barRed (vecZ re r l) ⦄ := by
  unfold polynomial.poly_barrett_reduce polynomial.poly_barrett_reduce_loop
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  refine WP.spec_mono (vecs_spec _ (fun r v w => ∀ l < 16, laneZ w l = barRed (laneZ v l)) re ?_ ?_)
    (fun _ h r hr l hl => h r hr l hl)
  · intro i p hi
    simp [polynomial.poly_barrett_reduce_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by simpa using hi)]
  · intro i p hi hp
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [polynomial.poly_barrett_reduce_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.barrett_reduce]
    step as ⟨t, ht⟩
    have htp : t = p.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi)]
    step with barrett_reduce_vec_spec as ⟨t1, ht1⟩
    · intro j hj
      have := hB i.val hi j hj
      rw [htp, hp]; exact this
    step as ⟨a, ha⟩
    refine ⟨i', t1, hi', fun l hl => ?_, by rw [ha]⟩
    obtain ⟨Q, hQ, h1, h2⟩ := ht1 l hl
    have := hB i.val hi l hl
    rw [htp, hp] at hQ
    simp only [laneZ, hp]
    exact eq_barRed this.1 this.2 hQ h1 h2
