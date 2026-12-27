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