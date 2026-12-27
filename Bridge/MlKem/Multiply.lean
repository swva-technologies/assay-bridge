module

public import Bridge.MlKem.Inverse

/-!
# Multiplication in the NTT domain in `libcrux-ml-kem`

The product of two polynomials in the NTT domain is the model's product (`mulZ`) times `2^-16`
modulo `q`: each binomial product ends with one Montgomery reduction, whose factor the caller
removes.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLKEM MLKEM.Concrete

namespace Bridge.MlKem
open libcrux_ml_kem

/-- The twiddles of vector `r` in `ntt_multiply`. -/
def mulZetaOf (r : ℕ) : ℕ → ℤ :=
  mulZeta (zetaZ (64 + 4 * r)) (zetaZ (65 + 4 * r)) (zetaZ (66 + 4 * r)) (zetaZ (67 + 4 * r))

/-- **The product in the NTT domain of two polynomials**, vector by vector. -/
theorem ntt_multiply_poly_spec (f g : Poly) (hf : VBound f 4096) (hg : VBound g 4096) :
    polynomial.ntt_multiply portableOps f g ⦃ res => ∀ r < 16, ∀ l < 16,
      vecZ res r l = mulLane (vecZ f r) (vecZ g r) (mulZetaOf r) l ⦄ := by
  unfold polynomial.ntt_multiply polynomial.ntt_multiply_loop
  simp only [polynomial.ZERO, polynomial.VECTORS_IN_RING_ELEMENT,
    vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.ZERO]
  simp only [vector.portable.vector_type.zero,
    Array.Insts.Libcrux_secretsTraitsClassifyArray.classify, bind_ok]
  refine WP.spec_mono (vecs_spec _ (fun r _ y => ∀ l < 16, laneZ y l =
    mulLane (vecZ f r) (vecZ g r) (mulZetaOf r) l) _ ?_ ?_) (fun _ h r hr l hl => h r hr l hl)
  · intro i p hi
    simp [polynomial.ntt_multiply_loop.body, Bridge.Refine.next_of_not_lt i 16#usize (by simpa using hi)]
  · intro i p hi _
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [polynomial.ntt_multiply_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.ntt_multiply]
    step as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    have hvt : laneZ t = vecZ f i.val := by
      rw [ht, vecZ, getElem!_eq_list _ _ (by simpa using hi)]
    have hvt1 : laneZ t1 = vecZ g i.val := by
      rw [ht1, vecZ, getElem!_eq_list _ _ (by simpa using hi)]
    step*
    step with zeta_spec as ⟨z0, hz0⟩
    step*
    step with zeta_spec as ⟨z1, hz1⟩
    step*
    step with zeta_spec as ⟨z2, hz2⟩
    step*
    step with zeta_spec as ⟨z3, hz3⟩
    step with ntt_multiply_spec as ⟨t2, ht2⟩
    · rw [hz0]; exact zetaZ_bound' _
    · rw [hz1]; exact zetaZ_bound' _
    · rw [hz2]; exact zetaZ_bound' _
    · rw [hz3]; exact zetaZ_bound' _
    · rw [hvt]; intro l hl; have := hf i.val hi l hl; constructor <;> omega
    · rw [hvt1]; intro l hl; have := hg i.val hi l hl; constructor <;> omega
    step as ⟨a, ha⟩
    refine ⟨i', t2, hi', fun l hl => ?_, by rw [ha]⟩
    rw [ht2 l hl, hvt, hvt1, hz0, hz1, hz2, hz3, mulZetaOf]
    congr 4 <;> omega

theorem mulZetaOf_eq (r p : ℕ) (hp : p < 8) :
    mulZetaOf r p = if p % 2 = 0 then zetaZ (64 + 4 * r + p / 2) else -zetaZ (64 + 4 * r + p / 2) := by
  unfold mulZetaOf mulZeta
  interval_cases p <;> simp <;> congr 1 <;> omega

/-- A product of two integers of size at most `2^12`. -/
theorem mul_bound4096 {x y : ℤ} (hx1 : -4096 ≤ x) (hx2 : x ≤ 4096) (hy1 : -4096 ≤ y) (hy2 : y ≤ 4096) :
    -16777216 ≤ x * y ∧ x * y ≤ 16777216 := by
  constructor <;> nlinarith

/-- One lane of the product in the NTT domain, modulo `q`. -/
theorem mulLane_zmod (a b : ℕ → ℤ) (r l : ℕ) (hr : r < 16) (hl : l < 16)
    (ha : ∀ l < 16, -4096 ≤ a l ∧ a l ≤ 4096) (hb : ∀ l < 16, -4096 ≤ b l ∧ b l ≤ 4096) :
    (mulLane a b (mulZetaOf r) l : Coeff) = 169 * (if l % 2 = 0 then
      (a l : Coeff) * b l + (a (l + 1) : Coeff) * b (l + 1) *
        (if l / 2 % 2 = 0 then zeta ^ bitRev7 (64 + 4 * r + l / 4)
         else -zeta ^ bitRev7 (64 + 4 * r + l / 4))
      else (a (l - 1) : Coeff) * b l + (a l : Coeff) * b (l - 1)) := by
  unfold mulLane
  have hk : 64 + 4 * r + l / 2 / 2 < 128 := by omega
  have hl4 : l / 2 / 2 = l / 4 := by omega
  split_ifs with h h2
  · obtain ⟨a1, a2⟩ := ha l hl; obtain ⟨b1, b2⟩ := hb l hl
    obtain ⟨c1, c2⟩ := ha (l + 1) (by omega); obtain ⟨d1, d2⟩ := hb (l + 1) (by omega)
    have p1 := mul_bound4096 a1 a2 b1 b2
    have p2 := mul_bound4096 c1 c2 d1 d2
    have m := montRed_bound p2.1 p2.2 (by norm_num)
    have m' : -1921 ≤ montRed (a (l + 1) * b (l + 1)) ∧ montRed (a (l + 1) * b (l + 1)) ≤ 1921 := by
      omega
    have hz := zetaZ_bound' (64 + 4 * r + l / 2 / 2)
    rw [mulZetaOf_eq r _ (by omega)]; simp only [h2, ↓reduceIte]
    have : -3196544 ≤ montRed (a (l + 1) * b (l + 1)) * zetaZ (64 + 4 * r + l / 2 / 2) ∧
        montRed (a (l + 1) * b (l + 1)) * zetaZ (64 + 4 * r + l / 2 / 2) ≤ 3196544 := by
      constructor <;> nlinarith
    have e1 : ((montRed (a l * b l + montRed (a (l + 1) * b (l + 1)) *
        zetaZ (64 + 4 * r + l / 2 / 2)) : ℤ) : Coeff) = ((a l * b l + montRed (a (l + 1) * b (l + 1)) *
        zetaZ (64 + 4 * r + l / 2 / 2) : ℤ) : Coeff) * 169 := montRed_zmod _ (by omega) (by omega)
    have e2 : ((montRed (a (l + 1) * b (l + 1)) : ℤ) : Coeff) = ((a (l + 1) * b (l + 1) : ℤ) : Coeff) * 169 :=
      montRed_zmod _ (by omega) (by omega)
    have e3 := zetaZ_zmod hk
    rw [e1]; push_cast; rw [e2, ← hl4, ← e3]; push_cast; ring
  · obtain ⟨a1, a2⟩ := ha l hl; obtain ⟨b1, b2⟩ := hb l hl
    obtain ⟨c1, c2⟩ := ha (l + 1) (by omega); obtain ⟨d1, d2⟩ := hb (l + 1) (by omega)
    have p1 := mul_bound4096 a1 a2 b1 b2
    have p2 := mul_bound4096 c1 c2 d1 d2
    have m := montRed_bound p2.1 p2.2 (by norm_num)
    have m' : -1921 ≤ montRed (a (l + 1) * b (l + 1)) ∧ montRed (a (l + 1) * b (l + 1)) ≤ 1921 := by
      omega
    have hz := zetaZ_bound' (64 + 4 * r + l / 2 / 2)
    rw [mulZetaOf_eq r _ (by omega)]; simp only [h2, ↓reduceIte]
    have : -3196544 ≤ montRed (a (l + 1) * b (l + 1)) * -zetaZ (64 + 4 * r + l / 2 / 2) ∧
        montRed (a (l + 1) * b (l + 1)) * -zetaZ (64 + 4 * r + l / 2 / 2) ≤ 3196544 := by
      constructor <;> nlinarith
    have e1 : ((montRed (a l * b l + montRed (a (l + 1) * b (l + 1)) *
        -zetaZ (64 + 4 * r + l / 2 / 2)) : ℤ) : Coeff) = ((a l * b l + montRed (a (l + 1) * b (l + 1)) *
        -zetaZ (64 + 4 * r + l / 2 / 2) : ℤ) : Coeff) * 169 := montRed_zmod _ (by omega) (by omega)
    have e2 : ((montRed (a (l + 1) * b (l + 1)) : ℤ) : Coeff) = ((a (l + 1) * b (l + 1) : ℤ) : Coeff) * 169 :=
      montRed_zmod _ (by omega) (by omega)
    have e3 := zetaZ_zmod hk
    rw [e1]; push_cast; rw [e2, ← hl4, ← e3]; push_cast; ring
  · obtain ⟨a1, a2⟩ := ha l hl; obtain ⟨b1, b2⟩ := hb l hl
    obtain ⟨c1, c2⟩ := ha (l - 1) (by omega); obtain ⟨d1, d2⟩ := hb (l - 1) (by omega)
    have p1 := mul_bound4096 c1 c2 b1 b2
    have p2 := mul_bound4096 a1 a2 d1 d2
    have e1 : ((montRed (a (l - 1) * b l + a l * b (l - 1)) : ℤ) : Coeff) =
        ((a (l - 1) * b l + a l * b (l - 1) : ℤ) : Coeff) * 169 := montRed_zmod _ (by omega) (by omega)
    rw [e1]; push_cast; ring

/-- **One lane of a product modulo `q`** is `2^-16` times the model's coefficient. -/
theorem mulLane_coeffQ (f g : Poly) (hf : VBound f 4096) (hg : VBound g 4096) (n : ℕ) (hn : n < 256) :
    ((mulLane (vecZ f (n / 16)) (vecZ g (n / 16)) (mulZetaOf (n / 16)) (n % 16) : ℤ) : Coeff) =
      169 * mulZ (coeffQ f) (coeffQ g) n := by
  have hr : n / 16 < 16 := by omega
  have hl : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [mulLane_zmod _ _ _ _ hr hl (hf _ hr) (hg _ hr)]
  unfold mulZ
  simp only [coeffQ_eq]
  have e0 : n / 2 * 2 / 16 = n / 16 := by omega
  have e1 : (n / 2 * 2 + 1) / 16 = n / 16 := by omega
  have e4 : n / 4 = 4 * (n / 16) + n % 16 / 4 := by omega
  have e5 : n / 2 % 2 = n % 16 / 2 % 2 := by omega
  rw [e0, e1, e4, e5]
  split_ifs with h1 h2 h3 h3 h2 <;> try (exfalso; omega)
  · have e2 : n / 2 * 2 % 16 = n % 16 := by omega
    have e3 : (n / 2 * 2 + 1) % 16 = n % 16 + 1 := by omega
    rw [e2, e3]; ring_nf
  · have e2 : n / 2 * 2 % 16 = n % 16 := by omega
    have e3 : (n / 2 * 2 + 1) % 16 = n % 16 + 1 := by omega
    rw [e2, e3]; ring_nf
  · have e2 : n / 2 * 2 % 16 = n % 16 - 1 := by omega
    have e3 : (n / 2 * 2 + 1) % 16 = n % 16 := by omega
    rw [e2, e3]

/-- **The product in the NTT domain modulo `q`**: `2^-16` times the model's product, with every
coefficient in `[-3328, 3328]`. -/
theorem mulLane_coeff (f g res : Poly) (hf : VBound f 4096) (hg : VBound g 4096)
    (hres : ∀ r < 16, ∀ l < 16, vecZ res r l = mulLane (vecZ f r) (vecZ g r) (mulZetaOf r) l) :
    VBound res 3328 ∧ ∀ n < 256, coeffQ res n = 169 * mulZ (coeffQ f) (coeffQ g) n := by
  have hq : ((3329 : ℤ) : Coeff) = 0 := by decide
  refine ⟨fun r hr l hl => ?_, fun n hn => ?_⟩
  · rw [hres r hr l hl]
    unfold mulLane
    split_ifs with h
    · obtain ⟨a1, a2⟩ := hf r hr l hl; obtain ⟨b1, b2⟩ := hg r hr l hl
      obtain ⟨c1, c2⟩ := hf r hr (l + 1) (by omega); obtain ⟨d1, d2⟩ := hg r hr (l + 1) (by omega)
      have p1 := mul_bound4096 a1 a2 b1 b2
      have p2 := mul_bound4096 c1 c2 d1 d2
      have m := montRed_bound p2.1 p2.2 (by norm_num)
      have m' : -1921 ≤ montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) ∧
          montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) ≤ 1921 := by omega
      have hz := zetaZ_bound' (64 + 4 * r + l / 2 / 2)
      rw [mulZetaOf_eq r _ (by omega)]
      split_ifs
      · have : -3196544 ≤ montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) * zetaZ (64 + 4 * r + l / 2 / 2) ∧
            montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) * zetaZ (64 + 4 * r + l / 2 / 2) ≤ 3196544 := by
          constructor <;> nlinarith
        have := montRed_bound (v := vecZ f r l * vecZ g r l + montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) *
          zetaZ (64 + 4 * r + l / 2 / 2)) (V := 19973760) (by omega) (by omega) (by norm_num)
        omega
      · have : -3196544 ≤ montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) * -zetaZ (64 + 4 * r + l / 2 / 2) ∧
            montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) * -zetaZ (64 + 4 * r + l / 2 / 2) ≤ 3196544 := by
          constructor <;> nlinarith
        have := montRed_bound (v := vecZ f r l * vecZ g r l + montRed (vecZ f r (l + 1) * vecZ g r (l + 1)) *
          -zetaZ (64 + 4 * r + l / 2 / 2)) (V := 19973760) (by omega) (by omega) (by norm_num)
        omega
    · obtain ⟨a1, a2⟩ := hf r hr l hl; obtain ⟨b1, b2⟩ := hg r hr l hl
      obtain ⟨c1, c2⟩ := hf r hr (l - 1) (by omega); obtain ⟨d1, d2⟩ := hg r hr (l - 1) (by omega)
      have p1 := mul_bound4096 c1 c2 b1 b2
      have p2 := mul_bound4096 a1 a2 d1 d2
      have := montRed_bound (v := vecZ f r (l - 1) * vecZ g r l + vecZ f r l * vecZ g r (l - 1))
        (V := 33554432) (by omega) (by omega) (by norm_num)
      omega
  · have hr : n / 16 < 16 := by omega
    have hl : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
    rw [coeffQ_eq, hres _ hr _ hl]
    exact mulLane_coeffQ f g hf hg n hn

/-- **The product in the NTT domain**: `2^-16` times the model's product modulo `q`. -/
theorem ntt_multiply_full (f g : Poly) (hf : VBound f 4096) (hg : VBound g 4096) :
    polynomial.PolynomialRingElement.ntt_multiply portableOps f g ⦃ res =>
      VBound res 3328 ∧ ∀ n < 256, coeffQ res n = 169 * mulZ (coeffQ f) (coeffQ g) n ⦄ := by
  unfold polynomial.PolynomialRingElement.ntt_multiply
  exact WP.spec_mono (ntt_multiply_poly_spec f g hf hg) (fun res h => mulLane_coeff f g res hf hg h)
