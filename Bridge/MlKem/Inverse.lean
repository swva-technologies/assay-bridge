module

public import Bridge.MlKem.Forward
import Mathlib.Tactic.IntervalCases
import all LatticeCrypto.MLKEM.Concrete.NTT

/-!
# The inverse NTT of `libcrux-ml-kem`

The inverse layers on whole polynomials, their bounds, and their composition into the model's
inverse NTT (`invZ`) modulo `q`. The code leaves one factor `2^-16` from its Montgomery
multiplications in each coefficient, removed later by the caller.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLKEM MLKEM.Concrete

namespace Bridge.MlKem
open libcrux_ml_kem

/-! ## The inverse layers inside the vectors -/

theorem invert_ntt_at_layer_3_spec (re : Poly) (zi : Usize) (hzi : zi.val = 32)
    (hB : ∀ r < 16, ∀ l < 16, -15812 ≤ vecZ re r l ∧ vecZ re r l ≤ 15812) :
    invert_ntt.invert_ntt_at_layer_3 portableOps zi re ⦃ res => res.1.val = 16 ∧
      ∀ r < 16, ∀ l < 16, vecZ res.2 r l = invLane (vecZ re r) (fun _ => zetaZ (31 - r)) 8 l ⦄ := by
  unfold invert_ntt.invert_ntt_at_layer_3
  refine range_loop_spec _ 16#usize
    (fun i s => s.1.val = 32 - i ∧ ∀ r < 16, ∀ l < 16, vecZ s.2 r l =
      if r < i then invLane (vecZ re r) (fun _ => zetaZ (31 - r)) 8 l else vecZ re r l)
    _ ?_ ?_ 0#usize (zi, re) (by simp) ⟨by simp [hzi], fun r _ l _ => by simp⟩
  · rintro i ⟨z, p⟩ hi ⟨hz, hp⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize hi
    simp only [invert_ntt.invert_ntt_at_layer_3_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.inv_ntt_layer_3_step]
    simp only at hz hp
    have hi16 : i.val < 16 := by simpa using hi
    have hzv : 1 ≤ z.val ∧ z.val ≤ 128 := by omega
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
    step with inv_ntt_layer_3_spec as ⟨v', hv'⟩
    · rw [ht]; exact hB i.val hi16
    step*
    refine ⟨i', (o, ⟨a⟩), hi', by simp only; omega, ?_, rfl⟩
    intro r hr l hl
    subst a_post
    by_cases hri : r = i.val
    · subst hri
      have ho : o.val = 31 - i.val := by omega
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
    simp only [invert_ntt.invert_ntt_at_layer_3_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by omega)]
    simp at hz hp ⊢
    refine ⟨by omega, fun r hr l hl => by simpa [hr] using hp r hr l hl⟩

theorem invert_ntt_at_layer_2_spec (re : Poly) (zi : Usize) (hzi : zi.val = 64)
    (hB : ∀ r < 16, ∀ l < 16, -15812 ≤ vecZ re r l ∧ vecZ re r l ≤ 15812) :
    invert_ntt.invert_ntt_at_layer_2 portableOps zi re ⦃ res => res.1.val = 32 ∧
      ∀ r < 16, ∀ l < 16, vecZ res.2 r l = invLane (vecZ re r) (fun g => if g = 0 then zetaZ (63 - 2 * r) else zetaZ (62 - 2 * r)) 4 l ⦄ := by
  unfold invert_ntt.invert_ntt_at_layer_2
  refine range_loop_spec _ 16#usize
    (fun i s => s.1.val = 64 - 2 * i ∧ ∀ r < 16, ∀ l < 16, vecZ s.2 r l =
      if r < i then invLane (vecZ re r) (fun g => if g = 0 then zetaZ (63 - 2 * r) else zetaZ (62 - 2 * r)) 4 l else vecZ re r l)
    _ ?_ ?_ 0#usize (zi, re) (by simp) ⟨by simp [hzi], fun r _ l _ => by simp⟩
  · rintro i ⟨z, p⟩ hi ⟨hz, hp⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize hi
    simp only [invert_ntt.invert_ntt_at_layer_2_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.inv_ntt_layer_2_step]
    simp only at hz hp
    have hi16 : i.val < 16 := by simpa using hi
    have hzv : 2 ≤ z.val ∧ z.val ≤ 128 := by omega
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
    step with inv_ntt_layer_2_spec as ⟨v', hv'⟩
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
    simp only [invert_ntt.invert_ntt_at_layer_2_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by omega)]
    simp at hz hp ⊢
    refine ⟨by omega, fun r hr l hl => by simpa [hr] using hp r hr l hl⟩
theorem invert_ntt_at_layer_1_spec (re : Poly) (zi : Usize) (hzi : zi.val = 128)
    (hB : ∀ r < 16, ∀ l < 16, -15812 ≤ vecZ re r l ∧ vecZ re r l ≤ 15812) :
    invert_ntt.invert_ntt_at_layer_1 portableOps zi re ⦃ res => res.1.val = 64 ∧
      ∀ r < 16, ∀ l < 16, vecZ res.2 r l = invLane (vecZ re r) (fun g => if g = 0 then zetaZ (127 - 4 * r) else if g = 1 then zetaZ (126 - 4 * r) else if g = 2 then zetaZ (125 - 4 * r) else zetaZ (124 - 4 * r)) 2 l ⦄ := by
  unfold invert_ntt.invert_ntt_at_layer_1
  refine range_loop_spec _ 16#usize
    (fun i s => s.1.val = 128 - 4 * i ∧ ∀ r < 16, ∀ l < 16, vecZ s.2 r l =
      if r < i then invLane (vecZ re r) (fun g => if g = 0 then zetaZ (127 - 4 * r) else if g = 1 then zetaZ (126 - 4 * r) else if g = 2 then zetaZ (125 - 4 * r) else zetaZ (124 - 4 * r)) 2 l else vecZ re r l)
    _ ?_ ?_ 0#usize (zi, re) (by simp) ⟨by simp [hzi], fun r _ l _ => by simp⟩
  · rintro i ⟨z, p⟩ hi ⟨hz, hp⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize hi
    simp only [invert_ntt.invert_ntt_at_layer_1_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.inv_ntt_layer_1_step]
    simp only at hz hp
    have hi16 : i.val < 16 := by simpa using hi
    have hzv : 4 ≤ z.val ∧ z.val ≤ 128 := by omega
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
    step with inv_ntt_layer_1_spec as ⟨v', hv'⟩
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
    simp only [invert_ntt.invert_ntt_at_layer_1_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by omega)]
    simp at hz hp ⊢
    refine ⟨by omega, fun r hr l hl => by simpa [hr] using hp r hr l hl⟩

/-! ## The inverse layers across vectors -/

/-- One inverse butterfly of whole vectors: `(barRed (a + b), montRed ((b - a) · ζ))`. -/
theorem inv_ntt_layer_int_vec_step_reduce_spec (a b : PV) (z : Std.I16)
    (hz : -1664 ≤ z.val ∧ z.val ≤ 1664)
    (ha : ∀ l < 16, -15812 ≤ laneZ a l ∧ laneZ a l ≤ 15812)
    (hb : ∀ l < 16, -15812 ≤ laneZ b l ∧ laneZ b l ≤ 15812) :
    invert_ntt.inv_ntt_layer_int_vec_step_reduce portableOps a b z ⦃ res => ∀ l < 16,
      laneZ res.1 l = barRed (laneZ a l + laneZ b l) ∧
      laneZ res.2 l = montRed ((laneZ b l - laneZ a l) * z.val) ⦄ := by
  unfold invert_ntt.inv_ntt_layer_int_vec_step_reduce
  simp only [vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.montgomery_multiply_by_constant,
    vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.sub,
    vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.add,
    vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.barrett_reduce,
    libcrux_secrets.traits.Classify.Blanket.classify]
  simp only [laneZ] at ha hb ⊢
  step with sub_spec as ⟨d, hd⟩
  step with add_spec as ⟨t, ht⟩
  · intro j hj
    have := ha j hj; have := hb j hj
    simp only [i16_min, i16_max]; omega
  step with barrett_reduce_vec_spec as ⟨a1, ha1⟩
  · intro j hj
    have := ha j hj; have := hb j hj
    rw [ht j hj]; omega
  step with montgomery_multiply_by_constant_spec as ⟨b1, hb1⟩
  intro l hl
  have h1 := ha l hl; have h2 := hb l hl
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ, q1, q2⟩ := ha1 l hl
    rw [ht l hl] at hQ
    exact eq_barRed (by omega) (by omega) hQ q1 q2
  · obtain ⟨k, hk, hk1, hk2⟩ := hb1 l hl
    rw [hd l hl] at hk
    have hd1 : -31624 ≤ (b.elements[l]!).val - (a.elements[l]!).val := by omega
    have hd2 : (b.elements[l]!).val - (a.elements[l]!).val ≤ 31624 := by omega
    have p1 : ((b.elements[l]!).val - (a.elements[l]!).val) * z.val ≤ 2 ^ 30 := by nlinarith
    have p2 : -(2 ^ 30) ≤ ((b.elements[l]!).val - (a.elements[l]!).val) * z.val := by nlinarith
    exact eq_montRed hk hk1 hk2 p2 p1
theorem invert_ntt_at_layer_4_plus_inner_spec (re : Poly) (ov e sv zk : Usize) (he : e.val = ov.val + sv.val)
    (hfit : ov.val + 2 * sv.val ≤ 16) (hzk : zk.val < 128)
    (hB : ∀ r, ov.val ≤ r → r < ov.val + 2 * sv.val → ∀ l < 16, -15812 ≤ vecZ re r l ∧
      vecZ re r l ≤ 15812) :
    invert_ntt.invert_ntt_at_layer_4_plus_loop0_loop0 portableOps ⟨ov, e⟩ zk re sv ⦃ re' =>
      ∀ r < 16, ∀ l < 16, vecZ re' r l =
        if ov.val ≤ r ∧ r < ov.val + sv.val then
          barRed (vecZ re r l + vecZ re (r + sv.val) l)
        else if ov.val + sv.val ≤ r ∧ r < ov.val + 2 * sv.val then
          montRed ((vecZ re r l - vecZ re (r - sv.val) l) * zetaZ zk.val)
        else vecZ re r l ⦄ := by
  unfold invert_ntt.invert_ntt_at_layer_4_plus_loop0_loop0
  refine range_loop_spec _ e
    (fun j p => ov.val ≤ j ∧ ∀ r < 16, ∀ l < 16, vecZ p r l =
      if ov.val ≤ r ∧ r < j then
        barRed (vecZ re r l + vecZ re (r + sv.val) l)
      else if ov.val + sv.val ≤ r ∧ r < j + sv.val then
        montRed ((vecZ re r l - vecZ re (r - sv.val) l) * zetaZ zk.val)
      else vecZ re r l)
    _ ?_ ?_ ov re (by omega) ⟨le_rfl, fun r _ l _ => by
      split_ifs <;> first | rfl | omega⟩
  · rintro j p hj ⟨hov, hp⟩
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ _ hj
    simp only [invert_ntt.invert_ntt_at_layer_4_plus_loop0_loop0.body, hn]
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
    step with inv_ntt_layer_int_vec_step_reduce_spec as ⟨x, y, hxy⟩
    · rw [hzt]; exact zetaZ_bound hzk
    · rw [hvj]; exact hB j.val hov (by omega)
    · rw [hvi]; exact hB (j.val + sv.val) (by omega) (by omega)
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
        rw [Array.getElem!_Nat_set_eq _ j j.val x ⟨rfl, by simp; omega⟩, (hxy l hl).1, hvj, hvi]
        simp only [vecZ]
        split_ifs <;> first | rfl | omega
      · simp only [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj)]
        have h := hp r hr l hl
        simp only [vecZ] at h
        rw [h]
        split_ifs <;> first | rfl | omega
  · rintro j p hj ⟨hov, hp⟩
    simp only [invert_ntt.invert_ntt_at_layer_4_plus_loop0_loop0.body, Bridge.Refine.next_of_not_lt j e (by omega)]
    simp
    intro r hr l hl
    rw [hp r hr l hl, he, show ov.val + sv.val + sv.val = ov.val + 2 * sv.val by ring]

/-- The vectors after a layer of inverse butterflies between vectors `sv` apart, the group `g` of
`2 sv` vectors with twiddle `zf g`. -/
def invVec (re : Poly) (zf : ℕ → ℤ) (sv r l : ℕ) : ℤ :=
  if r % (2 * sv) < sv then barRed (vecZ re r l + vecZ re (r + sv) l)
  else montRed ((vecZ re r l - vecZ re (r - sv) l) * zf (r / (2 * sv)))

/-- **An inverse layer across vectors** (`layer` from 4 to 7): butterflies between vectors
`2^(layer-4)` apart, with twiddles `2^(8-layer) - 1 - g`. -/
theorem invert_ntt_at_layer_4_plus_spec (re : Poly) (layer : Usize) (L : ℕ) (hL : layer.val = L)
    (hL4 : 4 ≤ L) (hL7 : L ≤ 7) (zi : Usize) (hzi : zi.val = 2 ^ (8 - L))
    (hB : ∀ r < 16, ∀ l < 16, -15812 ≤ vecZ re r l ∧ vecZ re r l ≤ 15812) :
    invert_ntt.invert_ntt_at_layer_4_plus portableOps zi re layer ⦃ res => res.1.val = 2 ^ (7 - L) ∧
      ∀ r < 16, ∀ l < 16, vecZ res.2 r l =
        invVec re (fun g => zetaZ (2 ^ (8 - L) - 1 - g)) (2 ^ (L - 4)) r l ⦄ := by
  unfold invert_ntt.invert_ntt_at_layer_4_plus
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
  rw [h8] at hzi ⊢
  clear hst hst0 hrounds hr0 h16 h8
  generalize 2 ^ (L - 4) = sv at *
  generalize 2 ^ (7 - L) = Z at *
  unfold invert_ntt.invert_ntt_at_layer_4_plus_loop0
  refine range_loop_spec _ rounds
    (fun k s => s.1.val = 2 * Z - k ∧ ∀ r < 16, ∀ l < 16, vecZ s.2 r l =
      if r / (2 * sv) < k then invVec re (fun g => zetaZ (2 * Z - 1 - g)) sv r l else vecZ re r l)
    _ ?_ ?_ 0#usize (zi, re) (by simp) ⟨by simp [hzi], fun r _ l _ => by simp⟩
  · rintro k ⟨z, p⟩ hk ⟨hz, hp⟩
    obtain ⟨k', hk', hn⟩ := Bridge.Refine.next_of_lt _ _ hk
    simp only [invert_ntt.invert_ntt_at_layer_4_plus_loop0.body, hn]
    simp only at hz hp
    have hkZ : k.val < Z := by omega
    have hksv : k.val * sv ≤ 7 := by
      have : k.val * (2 * sv) < 16 := by
        calc k.val * (2 * sv) < Z * (2 * sv) := Nat.mul_lt_mul_of_pos_right hkZ (by omega)
          _ = 16 := hrs
      have e : k.val * (2 * sv) = 2 * (k.val * sv) := by ring
      omega
    have hkst : k.val * st.val = 16 * (k.val * sv) := by rw [hst']; ring
    simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
    have hz1le : 1 ≤ z.val := by omega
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
    step with invert_ntt_at_layer_4_plus_inner_spec as ⟨re1, hre1⟩
    · omega
    refine ⟨k', (zeta_i1, re1), hk', by simp only; omega, ?_, rfl⟩
    intro r hr l hl
    simp only
    rw [hre1 r hr l hl, hov, hsvv]
    have hmod : ∀ r, r / (2 * sv) = k.val → r % (2 * sv) = r - 2 * (k.val * sv) := by
      intro r h
      have := Nat.mod_add_div r (2 * sv)
      rw [h, show 2 * sv * k.val = 2 * (k.val * sv) by ring] at this
      omega
    have hz1 : zeta_i1.val = 2 * Z - 1 - k.val := by omega
    have hpre : ∀ r < 16, r / (2 * sv) = k.val → ∀ l < 16, vecZ p r l = vecZ re r l := by
      intro r hr h l hl
      rw [hp r hr l hl]; split_ifs <;> first | rfl | omega
    split_ifs with h1 h2 h3 h4 h3
    · have hk := (hgrp r).2 ⟨h1.1, by omega⟩
      have hk2 := (hgrp (r + sv)).2 ⟨by omega, by omega⟩
      rw [hpre r hr hk l hl, hpre (r + sv) (by omega) hk2 l hl, invVec, hmod r hk]
      split_ifs <;> first | rfl | omega
    · exact absurd ((hgrp r).2 ⟨h1.1, by omega⟩) (by omega)
    · have hk := (hgrp r).2 ⟨by omega, by omega⟩
      have hk2 := (hgrp (r - sv)).2 ⟨by omega, by omega⟩
      rw [hpre r hr hk l hl, hpre (r - sv) (by omega) hk2 l hl, invVec, hmod r hk, hk, hz1]
      split_ifs <;> first | rfl | omega
    · exact absurd ((hgrp r).2 ⟨by omega, by omega⟩) (by omega)
    · have hne : r / (2 * sv) ≠ k.val := fun h => by have := (hgrp r).1 h; omega
      rw [hp r hr l hl]; split_ifs <;> first | rfl | omega
    · rw [hp r hr l hl]; split_ifs <;> first | rfl | omega
  · rintro k ⟨z, p⟩ hk ⟨hz, hp⟩
    simp only [invert_ntt.invert_ntt_at_layer_4_plus_loop0.body, Bridge.Refine.next_of_not_lt k rounds (by omega)]
    simp at hz hp ⊢
    refine ⟨by omega, fun r hr l hl => ?_⟩
    have hrd : r / (2 * sv) < Z := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    simpa [hr', hrd] using hp r hr l hl


/-! ## The inverse layers modulo `q` -/

/-- **An inverse layer inside the vectors** (butterflies `2^k` lanes apart, `k` from 1 to 3) is
the model's inverse layer `7 - k`, modulo `q`. -/
theorem invLane_coeff (re res : Poly) (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (zf : ℕ → ℕ → ℤ)
    (hzf : ∀ r < 16, ∀ g < 2 ^ (3 - k), zf r g = zetaZ (2 ^ (8 - k) - 1 - r * 2 ^ (3 - k) - g))
    (hB : VBound re 15812)
    (hres : ∀ r < 16, ∀ l < 16, vecZ res r l = invLane (vecZ re r) (zf r) (2 ^ k) l) :
    ∀ n < 256, coeffQ res n = invLayer (7 - k) (coeffQ re) n := by
  intro n hn
  have hr : n / 16 < 16 := by omega
  have hl : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [coeffQ_eq, hres _ hr _ hl]
  unfold invLane invLayer invTwiddle
  simp only [coeffQ_eq]
  obtain ⟨len, hlen⟩ : ∃ len, len = 2 ^ k := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ (7 - k + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (3 - k) := ⟨_, rfl⟩
  have hs' : 2 ^ (8 - k) = s := by rw [hs]; congr 1; omega
  rw [← hlen, ← hs]
  rw [← hm, hs'] at hzf
  have hsl : 2 ^ (7 - (7 - k)) = len := by rw [hlen]; congr 1; omega
  rw [hsl]
  interval_cases k <;> simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] at hlen hs hm <;>
    subst hlen hs hm
  · -- butterflies 2 lanes apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 2) / 16 = n / 16 := by omega
      have e2 : (n + 2) % 16 = n % 16 + 2 := by omega
      have hbar : ((barRed (vecZ re (n / 16) (n % 16 + 2) + vecZ re (n / 16) (n % 16)) : ℤ) :
          Coeff) = ((vecZ re (n / 16) (n % 16 + 2) + vecZ re (n / 16) (n % 16) : ℤ) : Coeff) :=
        barRed_zmod _
      rw [e1, e2, hbar]; push_cast; ring
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 2) / 16 = n / 16 := by omega
      have e2 : (n - 2) % 16 = n % 16 - 2 := by omega
      have hz : zf (n / 16) (n % 16 / (2 * 2)) = zetaZ (128 - 1 - n / (2 * 2)) := by
        rw [hzf _ hr _ (by omega)]; congr 1; omega
      have hb1 := hB (n / 16) hr (n % 16) hl
      have hb2 := hB (n / 16) hr (n % 16 - 2) (by omega)
      rw [e1, e2, hz]
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
      push_cast; ring
  · -- butterflies 4 lanes apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 4) / 16 = n / 16 := by omega
      have e2 : (n + 4) % 16 = n % 16 + 4 := by omega
      have hbar : ((barRed (vecZ re (n / 16) (n % 16 + 4) + vecZ re (n / 16) (n % 16)) : ℤ) :
          Coeff) = ((vecZ re (n / 16) (n % 16 + 4) + vecZ re (n / 16) (n % 16) : ℤ) : Coeff) :=
        barRed_zmod _
      rw [e1, e2, hbar]; push_cast; ring
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 4) / 16 = n / 16 := by omega
      have e2 : (n - 4) % 16 = n % 16 - 4 := by omega
      have hz : zf (n / 16) (n % 16 / (2 * 4)) = zetaZ (64 - 1 - n / (2 * 4)) := by
        rw [hzf _ hr _ (by omega)]; congr 1; omega
      have hb1 := hB (n / 16) hr (n % 16) hl
      have hb2 := hB (n / 16) hr (n % 16 - 4) (by omega)
      rw [e1, e2, hz]
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
      push_cast; ring
  · -- butterflies 8 lanes apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 8) / 16 = n / 16 := by omega
      have e2 : (n + 8) % 16 = n % 16 + 8 := by omega
      have hbar : ((barRed (vecZ re (n / 16) (n % 16 + 8) + vecZ re (n / 16) (n % 16)) : ℤ) :
          Coeff) = ((vecZ re (n / 16) (n % 16 + 8) + vecZ re (n / 16) (n % 16) : ℤ) : Coeff) :=
        barRed_zmod _
      rw [e1, e2, hbar]; push_cast; ring
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 8) / 16 = n / 16 := by omega
      have e2 : (n - 8) % 16 = n % 16 - 8 := by omega
      have hz : zf (n / 16) (n % 16 / (2 * 8)) = zetaZ (32 - 1 - n / (2 * 8)) := by
        rw [hzf _ hr _ (by omega)]; congr 1; omega
      have hb1 := hB (n / 16) hr (n % 16) hl
      have hb2 := hB (n / 16) hr (n % 16 - 8) (by omega)
      rw [e1, e2, hz]
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
      push_cast; ring

/-- **An inverse layer across the vectors** (butterflies `2^(L-4)` vectors apart, `L` from 4 to
7) is the model's inverse layer `7 - L`, modulo `q`. -/
theorem invVec_coeff (re res : Poly) (L : ℕ) (hL4 : 4 ≤ L) (hL7 : L ≤ 7)
    (hB : VBound re 15812)
    (hres : ∀ r < 16, ∀ l < 16, vecZ res r l =
      invVec re (fun g => zetaZ (2 ^ (8 - L) - 1 - g)) (2 ^ (L - 4)) r l) :
    ∀ n < 256, coeffQ res n = invLayer (7 - L) (coeffQ re) n := by
  intro n hn
  have hr : n / 16 < 16 := by omega
  have hl : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [coeffQ_eq, hres _ hr _ hl]
  unfold invVec invLayer invTwiddle
  simp only [coeffQ_eq]
  obtain ⟨sv, hsv⟩ : ∃ sv, sv = 2 ^ (L - 4) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ (7 - L + 1) := ⟨_, rfl⟩
  obtain ⟨len, hlen⟩ : ∃ len, len = 2 ^ L := ⟨_, rfl⟩
  have hs' : 2 ^ (8 - L) = s := by rw [hs]; congr 1; omega
  rw [← hsv, ← hs, hs']
  have hsl : 2 ^ (7 - (7 - L)) = len := by rw [hlen]; congr 1; omega
  rw [hsl]
  interval_cases L <;> simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] at hlen hs hsv <;>
    subst hlen hs hsv
  · -- butterflies 1 vectors apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 16) / 16 = n / 16 + 1 := by omega
      have e2 : (n + 16) % 16 = n % 16 := by omega
      have hbar : ((barRed (vecZ re (n / 16) (n % 16) + vecZ re (n / 16 + 1) (n % 16)) : ℤ) :
          Coeff) = ((vecZ re (n / 16) (n % 16) + vecZ re (n / 16 + 1) (n % 16) : ℤ) : Coeff) :=
        barRed_zmod _
      rw [e1, e2, hbar]; push_cast; ring
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 16) / 16 = n / 16 - 1 := by omega
      have e2 : (n - 16) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 1) = n / (2 * 16) := by omega
      have hb1 := hB (n / 16) hr (n % 16) hl
      have hb2 := hB (n / 16 - 1) (by omega) (n % 16) hl
      rw [e1, e2, e3]
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
      push_cast; ring
  · -- butterflies 2 vectors apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 32) / 16 = n / 16 + 2 := by omega
      have e2 : (n + 32) % 16 = n % 16 := by omega
      have hbar : ((barRed (vecZ re (n / 16) (n % 16) + vecZ re (n / 16 + 2) (n % 16)) : ℤ) :
          Coeff) = ((vecZ re (n / 16) (n % 16) + vecZ re (n / 16 + 2) (n % 16) : ℤ) : Coeff) :=
        barRed_zmod _
      rw [e1, e2, hbar]; push_cast; ring
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 32) / 16 = n / 16 - 2 := by omega
      have e2 : (n - 32) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 2) = n / (2 * 32) := by omega
      have hb1 := hB (n / 16) hr (n % 16) hl
      have hb2 := hB (n / 16 - 2) (by omega) (n % 16) hl
      rw [e1, e2, e3]
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
      push_cast; ring
  · -- butterflies 4 vectors apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 64) / 16 = n / 16 + 4 := by omega
      have e2 : (n + 64) % 16 = n % 16 := by omega
      have hbar : ((barRed (vecZ re (n / 16) (n % 16) + vecZ re (n / 16 + 4) (n % 16)) : ℤ) :
          Coeff) = ((vecZ re (n / 16) (n % 16) + vecZ re (n / 16 + 4) (n % 16) : ℤ) : Coeff) :=
        barRed_zmod _
      rw [e1, e2, hbar]; push_cast; ring
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 64) / 16 = n / 16 - 4 := by omega
      have e2 : (n - 64) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 4) = n / (2 * 64) := by omega
      have hb1 := hB (n / 16) hr (n % 16) hl
      have hb2 := hB (n / 16 - 4) (by omega) (n % 16) hl
      rw [e1, e2, e3]
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
      push_cast; ring
  · -- butterflies 8 vectors apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 128) / 16 = n / 16 + 8 := by omega
      have e2 : (n + 128) % 16 = n % 16 := by omega
      have hbar : ((barRed (vecZ re (n / 16) (n % 16) + vecZ re (n / 16 + 8) (n % 16)) : ℤ) :
          Coeff) = ((vecZ re (n / 16) (n % 16) + vecZ re (n / 16 + 8) (n % 16) : ℤ) : Coeff) :=
        barRed_zmod _
      rw [e1, e2, hbar]; push_cast; ring
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 128) / 16 = n / 16 - 8 := by omega
      have e2 : (n - 128) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 8) = n / (2 * 128) := by omega
      have hb1 := hB (n / 16) hr (n % 16) hl
      have hb2 := hB (n / 16 - 8) (by omega) (n % 16) hl
      rw [e1, e2, e3]
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
      push_cast; ring

/-! ## Bounds of the inverse layers -/

/-- After an inverse layer inside the vectors, every lane lies in `[-2497, 2497]`. -/
theorem invLane_bound {a zf : ℕ → ℤ} {len : ℕ} (hlen : len = 2 ∨ len = 4 ∨ len = 8)
    (ha : ∀ l < 16, -15812 ≤ a l ∧ a l ≤ 15812) (hz : ∀ g, -1664 ≤ zf g ∧ zf g ≤ 1664) :
    ∀ l < 16, -2497 ≤ invLane a zf len l ∧ invLane a zf len l ≤ 2497 := by
  intro l hl
  unfold invLane
  have hz' := hz (l / (2 * len))
  split_ifs with h
  · have h1 := ha l hl
    have h2 := ha (l + len) (by rcases hlen with rfl | rfl | rfl <;> omega)
    have := barRed_bound (v := a (l + len) + a l) (by omega) (by omega)
    omega
  · have h1 := ha l hl
    have h2 := ha (l - len) (by omega)
    exact montRed_mul_bound (b := a l - a (l - len)) (by omega) (by omega) hz'.1 hz'.2

/-- After an inverse layer across the vectors, every lane lies in `[-2497, 2497]`. -/
theorem invVec_bound {re : Poly} {zf : ℕ → ℤ} {sv : ℕ}
    (hsv : sv = 1 ∨ sv = 2 ∨ sv = 4 ∨ sv = 8) (ha : VBound re 15812)
    (hz : ∀ g, -1664 ≤ zf g ∧ zf g ≤ 1664) :
    ∀ r < 16, ∀ l < 16, -2497 ≤ invVec re zf sv r l ∧ invVec re zf sv r l ≤ 2497 := by
  intro r hr l hl
  unfold invVec
  have hz' := hz (r / (2 * sv))
  split_ifs with h
  · have h1 := ha r hr l hl
    have h2 := ha (r + sv) (by rcases hsv with rfl | rfl | rfl | rfl <;> omega) l hl
    have := barRed_bound (v := vecZ re r l + vecZ re (r + sv) l) (by omega) (by omega)
    omega
  · have h1 := ha r hr l hl
    have h2 := ha (r - sv) (by omega) l hl
    exact montRed_mul_bound (b := vecZ re r l - vecZ re (r - sv) l) (by omega) (by omega)
      hz'.1 hz'.2

/-! ## Each inverse layer, with its bound and its model layer -/

theorem inv_layer_4_plus (re : Poly) (layer : Usize) (L : ℕ) (hL : layer.val = L)
    (hL4 : 4 ≤ L) (hL7 : L ≤ 7) (zi : Usize) (hzi : zi.val = 2 ^ (8 - L))
    (hB : VBound re 15812) :
    invert_ntt.invert_ntt_at_layer_4_plus portableOps zi re layer ⦃ res =>
      res.1.val = 2 ^ (7 - L) ∧ VBound res.2 2497 ∧
      ∀ n < 256, coeffQ res.2 n = invLayer (7 - L) (coeffQ re) n ⦄ := by
  refine WP.spec_mono (invert_ntt_at_layer_4_plus_spec re layer L hL hL4 hL7 zi hzi hB) ?_
  rintro res ⟨h1, h2⟩
  refine ⟨h1, fun r hr l hl => ?_, invVec_coeff re res.2 L hL4 hL7 hB h2⟩
  rw [h2 r hr l hl]
  exact invVec_bound (by interval_cases L <;> simp) hB (fun g => zetaZ_bound' _) r hr l hl

theorem inv_layer_3 (re : Poly) (zi : Usize) (hzi : zi.val = 32) (hB : VBound re 15812) :
    invert_ntt.invert_ntt_at_layer_3 portableOps zi re ⦃ res => res.1.val = 16 ∧
      VBound res.2 2497 ∧ ∀ n < 256, coeffQ res.2 n = invLayer 4 (coeffQ re) n ⦄ := by
  refine WP.spec_mono (invert_ntt_at_layer_3_spec re zi hzi hB) ?_
  rintro res ⟨h1, h2⟩
  refine ⟨h1, fun r hr l hl => ?_,
    invLane_coeff re res.2 3 (by norm_num) le_rfl (fun r _ => zetaZ (31 - r)) ?_ hB h2⟩
  · rw [h2 r hr l hl]
    exact invLane_bound (by simp) (fun l hl => hB r hr l hl) (fun g => zetaZ_bound' _) l hl
  · intro r _ g hg
    simp at hg; subst hg; simp

theorem inv_layer_2 (re : Poly) (zi : Usize) (hzi : zi.val = 64) (hB : VBound re 15812) :
    invert_ntt.invert_ntt_at_layer_2 portableOps zi re ⦃ res => res.1.val = 32 ∧
      VBound res.2 2497 ∧ ∀ n < 256, coeffQ res.2 n = invLayer 5 (coeffQ re) n ⦄ := by
  refine WP.spec_mono (invert_ntt_at_layer_2_spec re zi hzi hB) ?_
  rintro res ⟨h1, h2⟩
  refine ⟨h1, fun r hr l hl => ?_, invLane_coeff re res.2 2 (by norm_num) (by norm_num)
    (fun r g => if g = 0 then zetaZ (63 - 2 * r) else zetaZ (62 - 2 * r)) ?_ hB h2⟩
  · rw [h2 r hr l hl]
    exact invLane_bound (by simp) (fun l hl => hB r hr l hl)
      (fun g => by split_ifs <;> exact zetaZ_bound' _) l hl
  · intro r _ g hg
    simp at hg
    interval_cases g <;> simp <;> congr 1 <;> omega

theorem inv_layer_1 (re : Poly) (zi : Usize) (hzi : zi.val = 128) (hB : VBound re 15812) :
    invert_ntt.invert_ntt_at_layer_1 portableOps zi re ⦃ res => res.1.val = 64 ∧
      VBound res.2 2497 ∧ ∀ n < 256, coeffQ res.2 n = invLayer 6 (coeffQ re) n ⦄ := by
  refine WP.spec_mono (invert_ntt_at_layer_1_spec re zi hzi hB) ?_
  rintro res ⟨h1, h2⟩
  refine ⟨h1, fun r hr l hl => ?_, invLane_coeff re res.2 1 le_rfl (by norm_num)
    (fun r g => if g = 0 then zetaZ (127 - 4 * r) else if g = 1 then zetaZ (126 - 4 * r)
      else if g = 2 then zetaZ (125 - 4 * r) else zetaZ (124 - 4 * r)) ?_ hB h2⟩
  · rw [h2 r hr l hl]
    exact invLane_bound (by simp) (fun l hl => hB r hr l hl)
      (fun g => by split_ifs <;> exact zetaZ_bound' _) l hl
  · intro r _ g hg
    simp at hg
    interval_cases g <;> simp <;> congr 1 <;> omega

/-! ## The whole inverse NTT -/

/-- **The inverse NTT** of `libcrux-ml-kem`, on coefficients in `[-15812, 15812]`, is the model's
inverse NTT before its final scaling by `128⁻¹`, modulo `q`, with every coefficient reduced to
`[-1664, 1664]`. -/
theorem invert_ntt_montgomery_spec (K : Usize) (re : Poly) (hB : VBound re 15812) :
    invert_ntt.invert_ntt_montgomery K portableOps re ⦃ res =>
      VBound res 1664 ∧ ∀ n < 256, coeffQ res n = invZ (coeffQ re) n ⦄ := by
  unfold invert_ntt.invert_ntt_montgomery
  simp only [constants.COEFFICIENTS_IN_RING_ELEMENT]
  step as ⟨z0, hz0⟩
  step with inv_layer_1 as ⟨z1, re1, hz1, hb1, hc1⟩
  step with inv_layer_2 as ⟨z2, re2, hz2, hb2, hc2⟩
  · exact hb1.mono (by norm_num)
  step with inv_layer_3 as ⟨z3, re3, hz3, hb3, hc3⟩
  · exact hb2.mono (by norm_num)
  step with inv_layer_4_plus (L := 4) as ⟨z4, re4, hz4, hb4, hc4⟩
  · exact hb3.mono (by norm_num)
  step with inv_layer_4_plus (L := 5) as ⟨z5, re5, hz5, hb5, hc5⟩
  · exact hb4.mono (by norm_num)
  step with inv_layer_4_plus (L := 6) as ⟨z6, re6, hz6, hb6, hc6⟩
  · exact hb5.mono (by norm_num)
  step with inv_layer_4_plus (L := 7) as ⟨z7, re7, hz7, hb7, hc7⟩
  · exact hb6.mono (by norm_num)
  unfold polynomial.PolynomialRingElement.poly_barrett_reduce
  refine WP.spec_mono (poly_barrett_reduce_spec re7 (hb7.mono (by norm_num))) ?_
  intro res hres
  refine ⟨fun r hr l hl => ?_, fun n hn => ?_⟩
  · rw [hres r hr l hl]
    have := hb7 r hr l hl
    exact barRed_bound (by omega) (by omega)
  · have hr : n / 16 < 16 := by omega
    have hl : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have hbar : ((barRed (vecZ re7 (n / 16) (n % 16)) : ℤ) : Coeff) = coeffQ re7 n :=
      barRed_zmod _
    rw [coeffQ_eq, hres _ hr _ hl, hbar, hc7 n hn]
    unfold invZ
    refine invLayer_congr 0 (by norm_num) (fun m5 h5 => (hc6 m5 h5).trans ?_) hn
    refine invLayer_congr 1 (by norm_num) (fun m4 h4 => (hc5 m4 h4).trans ?_) h5
    refine invLayer_congr 2 (by norm_num) (fun m3 h3 => (hc4 m3 h3).trans ?_) h4
    refine invLayer_congr 3 (by norm_num) (fun m2 h2 => (hc3 m2 h2).trans ?_) h3
    refine invLayer_congr 4 (by norm_num) (fun m1 h1 => (hc2 m1 h1).trans ?_) h2
    exact invLayer_congr 5 (by norm_num) (fun m0 h0 => hc1 m0 h0) h1
