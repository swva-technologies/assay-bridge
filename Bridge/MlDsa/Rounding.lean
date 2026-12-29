module

public import Bridge.MlDsa.PolyOps
public import Bridge.Refine.Slice

/-!
# Rounding, hints and norms on vectors in `libcrux-ml-dsa`

Power2Round, Decompose, MakeHint, UseHint and the norm check, on polynomials and on vectors of
polynomials (slices), coefficient by coefficient; and the conversions between a polynomial and an
array of 256 `i32` values, in which the crate keeps hints. `make_hint_spec` also counts the ones of
the hint (`vecHintCount`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa
open libcrux_ml_dsa

/-- The zero-filled polynomial, for reads out of range. -/
instance : Inhabited Poly := ⟨⟨default⟩⟩

/-- The high part of Power2Round of `t ∈ (-q, q)`. -/
def p2High (t : ℤ) : ℤ := (t % 8380417 + 4095) / 8192

/-- The low part of Power2Round of `t ∈ (-q, q)`. -/
def p2Low (t : ℤ) : ℤ := t % 8380417 - 8192 * p2High t

/-- **Power2Round on a polynomial**: `t` becomes the low parts, `t1` the high parts. -/
theorem poly_power2round_spec (t t1 : Poly)
    (h : ∀ n < 256, -8380417 < coeffZ t.simd_units n ∧ coeffZ t.simd_units n < 8380417) :
    arithmetic.power2round_element portableOps t t1 ⦃ r => ∀ n < 256,
      coeffZ r.2.simd_units n = p2High (coeffZ t.simd_units n) ∧
      coeffZ r.1.simd_units n = p2Low (coeffZ t.simd_units n) ⦄ := by
  unfold arithmetic.power2round_element arithmetic.power2round_element_loop
  simp only [lift, bind_ok, len_to_slice32]
  apply WP.spec_bind (Bridge.Refine.range_loop_spec _ 32#usize
    (fun i (s : Units × Poly) =>
      (∀ u < i, ∀ l < 8, lane s.2.simd_units u l = p2High (lane t.simd_units u l) ∧
        lane s.1 u l = p2Low (lane t.simd_units u l)) ∧
      ∀ u, i ≤ u → s.1[u]! = t.simd_units[u]!)
    (fun s => ∀ u < 32, ∀ l < 8, lane s.2.simd_units u l = p2High (lane t.simd_units u l) ∧
        lane s.1 u l = p2Low (lane t.simd_units u l)) ?_ ?_ 0#usize _ (by simp)
    ⟨fun u hu => absurd hu (by simp), fun u _ => rfl⟩)
  · rintro ⟨a, b⟩ hw
    show WP.spec (ok (({ simd_units := a } : Poly), b)) _
    rw [WP.spec_ok]
    intro n hn
    exact hw (n / 8) (by omega) (n % 8) (Nat.mod_lt _ (by norm_num))
  · rintro i ⟨a, b⟩ hi ⟨h1, h2⟩
    have hi32 : i.val < 32 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 32#usize hi
    simp only [arithmetic.power2round_element_loop.body, hn]
    step as ⟨x, back, hx, hback⟩
    step as ⟨y, back1, hy, hback1⟩
    have ex : x = t.simd_units[i.val]! := by rw [← h2 _ le_rfl, hx]; simp [hi32]
    simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.power2round]
    step with power2round_spec x y (fun l hl => by
      rw [ex]; have := h (i.val * 8 + l) (by omega)
      simpa only [coeffZ, lane, show (i.val * 8 + l) / 8 = i.val by omega,
        show (i.val * 8 + l) % 8 = l by omega] using this) as ⟨p1, p2, hp⟩
    refine ⟨i', (back p1, ⟨back1 p2⟩), hi', fun u hu l hl => ?_, fun u hu => ?_, rfl⟩
    · by_cases hui : u = i.val
      · subst hui
        simp only [lane, hback, hback1, units_set_self _ _ _ hi32, ← ex, p2High, p2Low]
        exact hp l hl
      · simp only [lane, hback, hback1, units_set_ne _ _ _ _ (Ne.symm hui)]
        exact h1 u (by omega) l hl
    · simp only [hback, units_set_ne _ _ _ _ (show i.val ≠ u by omega)]
      exact h2 u (by omega)
  · rintro i ⟨a, b⟩ hi ⟨h1, -⟩
    simp only [arithmetic.power2round_element_loop.body,
      Bridge.Refine.next_of_not_lt i 32#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done (a, b))) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun u hu => h1 u (by simpa using hu)⟩


/-- **Power2Round on a vector**: `t` becomes the low parts, `t1` the high parts. -/
theorem power2round_vector_spec (t t1 : Slice Poly) (hlen : t1.length = t.length)
    (h : ∀ r < t.length, ∀ n < 256, -8380417 < coeffZ (t[r]!).simd_units n ∧
      coeffZ (t[r]!).simd_units n < 8380417) :
    arithmetic.power2round_vector portableOps t t1 ⦃ x =>
      x.1.length = t.length ∧ x.2.length = t.length ∧ ∀ r < t.length, ∀ n < 256,
      coeffZ (x.2[r]!).simd_units n = p2High (coeffZ (t[r]!).simd_units n) ∧
      coeffZ (x.1[r]!).simd_units n = p2Low (coeffZ (t[r]!).simd_units n) ⦄ := by
  unfold arithmetic.power2round_vector arithmetic.power2round_vector_loop
  apply Bridge.Refine.range_loop_spec _ (Slice.len t)
    (fun i (s : Slice Poly × Slice Poly) => s.1.length = t.length ∧ s.2.length = t.length ∧
      (∀ r < i, ∀ n < 256, coeffZ (s.2[r]!).simd_units n = p2High (coeffZ (t[r]!).simd_units n) ∧
        coeffZ (s.1[r]!).simd_units n = p2Low (coeffZ (t[r]!).simd_units n)) ∧
      ∀ r, i ≤ r → s.1[r]! = t[r]!)
  · rintro i ⟨a, b⟩ hi ⟨hla, hlb, h1, h2⟩
    simp only [Slice.len_val] at hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ (Slice.len t) (by simpa using hi)
    simp only [arithmetic.power2round_vector_loop.body, hn]
    step with Slice.index_mut_usize_spec a i (by simp only at hla; omega) as ⟨x, back, hx, hback⟩
    step with Slice.index_mut_usize_spec b i (by simp only at hlb; omega) as ⟨y, back1, hy, hback1⟩
    have ex : x = t[i.val]! := by
      rw [← h2 _ le_rfl, hx]; simp only [Slice.getElem!_Nat_eq]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
    step with poly_power2round_spec x y (fun n hn => by rw [ex]; exact h i.val hi n hn) as ⟨p1, p2, hp⟩
    refine ⟨i', (back p1, back1 p2), hi', ?_, ?_, fun r hr n hn => ?_, fun r hr => ?_, rfl⟩
    · simp [hback, hla]
    · simp [hback1, hlb]
    · by_cases hri : r = i.val
      · subst hri
        simp only [hback, hback1]
        rw [Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp only at hla hlb; omega⟩,
          Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp only at hla hlb; omega⟩, ← ex]
        exact hp n hn
      · simp only [hback, hback1]
        rw [Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri), Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri)]
        exact h1 r (by omega) n hn
    · simp only [hback]
      rw [Slice.getElem!_Nat_set_ne _ _ _ _ (show i.val ≠ r by omega)]
      exact h2 r (by omega)
  · rintro i ⟨a, b⟩ hi ⟨hla, hlb, h1, -⟩
    simp only [arithmetic.power2round_vector_loop.body,
      Bridge.Refine.next_of_not_lt i (Slice.len t) (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done (a, b))) _
    rw [WP.spec_ok]
    simp only [Slice.len_val] at hi
    refine ⟨_, rfl, hla, hlb, fun r hr n hn => h1 r (by simpa using hr) n hn⟩
  · simp
  · exact ⟨rfl, hlen, fun r hr => absurd hr (by simp), fun r _ => rfl⟩


/-- **Decompose on a polynomial**: the low parts and the high parts. -/
theorem poly_decompose_spec (gamma2 : Std.I32) (t low high : Poly)
    (hg : gamma2.val = 95232 ∨ gamma2.val = 261888)
    (h : ∀ n < 256, -8380417 < coeffZ t.simd_units n ∧ coeffZ t.simd_units n < 8380417) :
    arithmetic.decompose_element portableOps gamma2 t low high ⦃ r => ∀ n < 256,
      coeffZ r.2.simd_units n = decomposeHigh gamma2.val (coeffZ t.simd_units n % 8380417) ∧
      coeffZ r.1.simd_units n = decomposeLow gamma2.val (coeffZ t.simd_units n % 8380417) ⦄ := by
  unfold arithmetic.decompose_element arithmetic.decompose_element_loop
  simp only [lift, bind_ok, len_to_slice32]
  apply WP.spec_bind (Bridge.Refine.range_loop_spec _ 32#usize
    (fun i (s : Units × Poly) =>
      ∀ u < i, ∀ l < 8,
        lane s.2.simd_units u l = decomposeHigh gamma2.val (lane t.simd_units u l % 8380417) ∧
        lane s.1 u l = decomposeLow gamma2.val (lane t.simd_units u l % 8380417))
    (fun s => ∀ u < 32, ∀ l < 8,
        lane s.2.simd_units u l = decomposeHigh gamma2.val (lane t.simd_units u l % 8380417) ∧
        lane s.1 u l = decomposeLow gamma2.val (lane t.simd_units u l % 8380417)) ?_ ?_ 0#usize _
    (by simp) (fun u hu => absurd hu (by simp)))
  · rintro ⟨a, b⟩ hw
    show WP.spec (ok (({ simd_units := a } : Poly), b)) _
    rw [WP.spec_ok]
    intro n hn
    exact hw (n / 8) (by omega) (n % 8) (Nat.mod_lt _ (by norm_num))
  · rintro i ⟨a, b⟩ hi h1
    have hi32 : i.val < 32 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 32#usize hi
    simp only [arithmetic.decompose_element_loop.body, hn]
    step as ⟨x, hx⟩
    step as ⟨y, back, hy, hback⟩
    step as ⟨z, back1, hz, hback1⟩
    have ex : x = t.simd_units[i.val]! := by rw [hx]; simp [hi32]
    simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.decompose]
    step with decompose_spec gamma2 x y z hg (fun l hl => by
      rw [ex]; have := h (i.val * 8 + l) (by omega)
      simpa only [coeffZ, lane, show (i.val * 8 + l) / 8 = i.val by omega,
        show (i.val * 8 + l) % 8 = l by omega] using this) as ⟨p1, p2, hp⟩
    refine ⟨i', (back p1, ⟨back1 p2⟩), hi', fun u hu l hl => ?_, rfl⟩
    by_cases hui : u = i.val
    · subst hui
      simp only [lane, hback, hback1, units_set_self _ _ _ hi32, ← ex]
      exact hp l hl
    · simp only [lane, hback, hback1, units_set_ne _ _ _ _ (Ne.symm hui)]
      exact h1 u (by omega) l hl
  · rintro i ⟨a, b⟩ hi h1
    simp only [arithmetic.decompose_element_loop.body,
      Bridge.Refine.next_of_not_lt i 32#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done (a, b))) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun u hu => h1 u (by simpa using hu)⟩

/-- A read of a slice by index, as `[ ]!`. -/
theorem slice_get (a : Slice Poly) (i : ℕ) (h : i < a.length) :
    a.val[i]'h = a[i]! := by
  simp only [Slice.getElem!_Nat_eq]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- **Decompose on a vector** of `dimension` polynomials. -/
theorem decompose_vector_spec (dimension : Std.Usize) (gamma2 : Std.I32) (t low high : Slice Poly)
    (hg : gamma2.val = 95232 ∨ gamma2.val = 261888)
    (hl1 : t.length = dimension.val) (hl2 : low.length = dimension.val)
    (hl3 : high.length = dimension.val)
    (h : ∀ r < dimension.val, ∀ n < 256, -8380417 < coeffZ (t[r]!).simd_units n ∧
      coeffZ (t[r]!).simd_units n < 8380417) :
    arithmetic.decompose_vector portableOps dimension gamma2 t low high ⦃ x =>
      x.1.length = dimension.val ∧ x.2.length = dimension.val ∧ ∀ r < dimension.val, ∀ n < 256,
      coeffZ (x.2[r]!).simd_units n = decomposeHigh gamma2.val (coeffZ (t[r]!).simd_units n % 8380417) ∧
      coeffZ (x.1[r]!).simd_units n = decomposeLow gamma2.val (coeffZ (t[r]!).simd_units n % 8380417) ⦄ := by
  unfold arithmetic.decompose_vector arithmetic.decompose_vector_loop
  apply Bridge.Refine.range_loop_spec _ dimension
    (fun i (s : Slice Poly × Slice Poly) => s.1.length = dimension.val ∧ s.2.length = dimension.val ∧
      ∀ r < i, ∀ n < 256,
      coeffZ (s.2[r]!).simd_units n = decomposeHigh gamma2.val (coeffZ (t[r]!).simd_units n % 8380417) ∧
      coeffZ (s.1[r]!).simd_units n = decomposeLow gamma2.val (coeffZ (t[r]!).simd_units n % 8380417))
  · rintro i ⟨a, b⟩ hi ⟨hla, hlb, h1⟩
    simp only at hla hlb h1
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ dimension hi
    simp only [arithmetic.decompose_vector_loop.body, hn]
    step with Slice.index_usize_spec t i (by omega) as ⟨x, hx⟩
    step with Slice.index_mut_usize_spec a i (by omega) as ⟨y, back, hy, hback⟩
    step with Slice.index_mut_usize_spec b i (by omega) as ⟨z, back1, hz, hback1⟩
    have ex : x = t[i.val]! := by rw [hx, slice_get]
    step with poly_decompose_spec gamma2 x y z hg (fun n hn => by rw [ex]; exact h i.val hi n hn)
      as ⟨p1, p2, hp⟩
    refine ⟨i', (back p1, back1 p2), hi', ?_, ?_, fun r hr n hn => ?_, rfl⟩
    · simp [hback, hla]
    · simp [hback1, hlb]
    · by_cases hri : r = i.val
      · subst hri
        simp only [hback, hback1]
        rw [Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩,
          Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩, ← ex]
        exact hp n hn
      · simp only [hback, hback1]
        rw [Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri), Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri)]
        exact h1 r (by omega) n hn
  · rintro i ⟨a, b⟩ hi ⟨hla, hlb, h1⟩
    simp only [arithmetic.decompose_vector_loop.body,
      Bridge.Refine.next_of_not_lt i dimension (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done (a, b))) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, hla, hlb, fun r hr n hn => h1 r (by omega) n hn⟩
  · simp
  · exact ⟨hl2, hl3, fun r hr => absurd hr (by simp)⟩


/-- **The norm check on a polynomial**: whether some coefficient has absolute value at least
`bound`. -/
theorem poly_infinity_norm_exceeds_spec (re : Poly) (bound : Std.I32)
    (h : ∀ n < 256, -2 ^ 30 ≤ coeffZ re.simd_units n ∧ coeffZ re.simd_units n < 2 ^ 30) :
    polynomial.PolynomialRingElement.infinity_norm_exceeds portableOps re bound ⦃ r =>
      (r = true ↔ ∃ n < 256, bound.val ≤ |coeffZ re.simd_units n|) ⦄ := by
  unfold polynomial.PolynomialRingElement.infinity_norm_exceeds
    polynomial.PolynomialRingElement.infinity_norm_exceeds_loop
  simp only [lift, bind_ok, len_to_slice32]
  apply Bridge.Refine.range_loop_spec _ 32#usize
    (fun i (r : Bool) => (r = true ↔ ∃ n < i * 8, bound.val ≤ |coeffZ re.simd_units n|))
  · rintro i r hi hinv
    have hi32 : i.val < 32 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 32#usize hi
    simp only [polynomial.PolynomialRingElement.infinity_norm_exceeds_loop.body, hn]
    step as ⟨x, hx⟩
    have ex : x = re.simd_units[i.val]! := by rw [hx]; simp [hi32]
    simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.infinity_norm_exceeds]
    step with infinity_norm_exceeds_spec x bound (fun l hl => by
      rw [ex]; have := h (i.val * 8 + l) (by omega)
      simpa only [coeffZ, lane, show (i.val * 8 + l) / 8 = i.val by omega,
        show (i.val * 8 + l) % 8 = l by omega] using this) as ⟨b, hb⟩
    simp only [libcrux_secrets.mem_requests.ct_declassify, bind_ok]
    have hunit : (b = true ↔ ∃ n, i.val * 8 ≤ n ∧ n < (i.val + 1) * 8 ∧
        bound.val ≤ |coeffZ re.simd_units n|) := by
      rw [hb, ex]
      constructor
      · rintro ⟨l, hl, hlb⟩
        refine ⟨i.val * 8 + l, by omega, by omega, ?_⟩
        simpa only [coeffZ, lane, show (i.val * 8 + l) / 8 = i.val by omega,
          show (i.val * 8 + l) % 8 = l by omega] using hlb
      · rintro ⟨n, hn1, hn2, hnb⟩
        refine ⟨n % 8, Nat.mod_lt _ (by norm_num), ?_⟩
        simpa only [coeffZ, lane, show n / 8 = i.val by omega] using hnb
    split
    · rename_i hr
      rw [WP.spec_ok]
      refine ⟨i', true, hi', ?_, rfl⟩
      simp only [true_iff]
      obtain ⟨n, hn, hnb⟩ := hinv.1 hr
      exact ⟨n, by omega, hnb⟩
    · rename_i hr
      rw [WP.spec_ok]
      refine ⟨i', b, hi', ?_, rfl⟩
      rw [hunit]
      constructor
      · rintro ⟨n, -, hn2, hnb⟩; exact ⟨n, hn2, hnb⟩
      · rintro ⟨n, hn, hnb⟩
        by_cases hlt : n < i.val * 8
        · exact absurd (hinv.2 ⟨n, hlt, hnb⟩) (by simpa using hr)
        · exact ⟨n, by omega, hn, hnb⟩
  · rintro i r hi hinv
    simp only [polynomial.PolynomialRingElement.infinity_norm_exceeds_loop.body,
      Bridge.Refine.next_of_not_lt i 32#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done r)) _
    rw [WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    simpa using hinv
  · simp
  · simp


/-- **The norm check on a vector**: whether some coefficient of some polynomial has absolute value
at least `bound`. -/
theorem vector_infinity_norm_exceeds_spec (v : Slice Poly) (bound : Std.I32)
    (h : ∀ r < v.length, ∀ n < 256, -2 ^ 30 ≤ coeffZ (v[r]!).simd_units n ∧
      coeffZ (v[r]!).simd_units n < 2 ^ 30) :
    arithmetic.vector_infinity_norm_exceeds portableOps v bound ⦃ x =>
      (x = true ↔ ∃ r < v.length, ∃ n < 256, bound.val ≤ |coeffZ (v[r]!).simd_units n|) ⦄ := by
  unfold arithmetic.vector_infinity_norm_exceeds arithmetic.vector_infinity_norm_exceeds_loop
  apply Bridge.Refine.range_loop_spec _ (Slice.len v)
    (fun i (x : Bool) => (x = true ↔ ∃ r < i, ∃ n < 256, bound.val ≤ |coeffZ (v[r]!).simd_units n|))
  · rintro i x hi hinv
    simp only [Slice.len_val] at hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ (Slice.len v) (by simpa using hi)
    simp only [arithmetic.vector_infinity_norm_exceeds_loop.body, hn, bind_ok]
    cases x
    · show WP.spec (do
        let pre ← Slice.index_usize v i
        let r ← polynomial.PolynomialRingElement.infinity_norm_exceeds portableOps pre bound
        ok (cont (({ start := i', «end» := Slice.len v } : core.ops.range.Range Std.Usize), r))) _
      step with Slice.index_usize_spec v i hi as ⟨p, hp⟩
      have ep : p = v[i.val]! := by rw [hp, slice_get]
      step with poly_infinity_norm_exceeds_spec p bound (fun n hn => by rw [ep]; exact h i.val hi n hn)
        as ⟨b, hb⟩
      refine ⟨i', b, hi', ?_, rfl⟩
      rw [hb, ep]
      constructor
      · rintro ⟨n, hn, hnb⟩; exact ⟨i.val, by omega, n, hn, hnb⟩
      · rintro ⟨r, hr, n, hn, hnb⟩
        by_cases hri : r = i.val
        · subst hri; exact ⟨n, hn, hnb⟩
        · exact absurd (hinv.2 ⟨r, by omega, n, hn, hnb⟩) (by simp)
    · show WP.spec (ok (cont (({ start := i', «end» := Slice.len v } : core.ops.range.Range Std.Usize), true))) _
      rw [WP.spec_ok]
      refine ⟨i', true, hi', ?_, rfl⟩
      simp only [true_iff]
      obtain ⟨r, hr, hrb⟩ := hinv.1 rfl
      exact ⟨r, by omega, hrb⟩
  · rintro i x hi hinv
    simp only [arithmetic.vector_infinity_norm_exceeds_loop.body,
      Bridge.Refine.next_of_not_lt i (Slice.len v) (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done x)) _
    rw [WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    simpa using hinv
  · simp
  · simp


/-- Reading a list after a run of its entries was replaced. -/
theorem setSlice!_getElem! {α : Type} [Inhabited α] (l v : List α) (a k : ℕ)
    (h : a + v.length ≤ l.length) :
    (l.setSlice! a v)[k]! = if a ≤ k ∧ k < a + v.length then v[k - a]! else l[k]! := by
  have hv : v = (List.range v.length).map fun i => v[i]! := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  conv_lhs => rw [hv, Bridge.Refine.setSlice!_eq_overwrite _ _ _ _ (by simpa using h)]
  by_cases hk : k < l.length
  · rw [List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
      Bridge.Refine.getD_overwrite _ _ _ _ _ _ hk, List.getD_eq_getElem?_getD,
      ← List.getElem!_eq_getElem?_getD]
  · have h1 : (Bridge.Refine.overwrite l a v.length fun i => v[i]!)[k]! = default := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [h1, ite_eq_right_iff.2 (fun hc => absurd hc (by omega)), List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]; rfl

/-- `&mut a[x..y]` for an array, inside the bounds, as a specification. -/
theorem array_index_mut_range_spec {α : Type} {n : Std.Usize} (t : Std.Array α n) (a b : Std.Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ n.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice α)) t ⟨a, b⟩ ⦃ s back =>
      s.val = t.val.slice a.val b.val ∧
      ∀ s' : Slice α, (back s').val = t.val.setSlice! a.val s'.val ⦄ := by
  rw [Bridge.Refine.array_index_mut_range _ _ _ hab hb, WP.spec_ok]
  exact ⟨by simp, fun _ => by simp⟩

/-- `copy_from_slice` between slices of equal length, as a specification. -/
theorem copy_from_slice_spec {α : Type} (inst : core.marker.Copy α) (s t : Slice α)
    (h : s.val.length = t.val.length) :
    core.slice.Slice.copy_from_slice inst s t ⦃ r => r = t ⦄ := by
  rw [Bridge.Refine.copy_from_slice_eq _ _ _ h, WP.spec_ok]

/-- **A polynomial as an array of 256 `i32` values.** -/
theorem to_i32_array_spec (re : Poly) :
    polynomial.PolynomialRingElement.to_i32_array portableOps re ⦃ arr =>
      ∀ n < 256, (arr[n]!).val = coeffZ re.simd_units n ⦄ := by
  unfold polynomial.PolynomialRingElement.to_i32_array polynomial.PolynomialRingElement.to_i32_array_loop
  simp only [lift, bind_ok, len_to_slice32]
  apply Bridge.Refine.range_loop_spec _ 32#usize
    (fun i (arr : Std.Array Std.I32 256#usize) => ∀ n < i * 8, (arr[n]!).val = coeffZ re.simd_units n)
  · rintro i arr hi hinv
    have hi32 : i.val < 32 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 32#usize hi
    simp only [polynomial.PolynomialRingElement.to_i32_array_loop.body, hn]
    step as ⟨x, hx⟩
    have ex : x = re.simd_units[i.val]! := by rw [hx]; simp [hi32]
    simp only [simd.traits.COEFFICIENTS_IN_SIMD_UNIT]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with array_index_mut_range_spec arr i1 i3 (by omega) (by simp; omega) as ⟨sl, back, hsl, hback⟩
    simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.to_coefficient_array,
      simd.portable.vector_type.to_coefficient_array, lift, bind_ok]
    step with copy_from_slice_spec _ sl (Array.to_slice x.values) (by
      simp [hsl, List.slice, Array.to_slice, hi1, hi3, hi2]; omega) as ⟨s1, hs1⟩
    refine ⟨i', _, hi', fun n hn => ?_, rfl⟩
    have hl : (↑x.values : List Std.I32).length = 8 := by simp
    rw [Array.getElem!_Nat_eq, hback, hs1]
    have ht : (↑x.values.to_slice : List Std.I32) = ↑x.values := by simp
    rw [ht, setSlice!_getElem! _ _ _ _ (by simp [hl, hi1]; omega), hl]
    split_ifs with hc
    · rw [hi1, ex]
      simp only [coeffZ, lane, show n / 8 = i.val by omega, show n - i.val * 8 = n % 8 by omega,
        Array.getElem!_Nat_eq]
    · have := hinv n (by omega)
      rwa [Array.getElem!_Nat_eq] at this
  · rintro i arr hi hinv
    simp only [polynomial.PolynomialRingElement.to_i32_array_loop.body,
      Bridge.Refine.next_of_not_lt i 32#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done arr)) _
    rw [WP.spec_ok]
    have : i.val = 32 := by simpa using hi
    exact ⟨_, rfl, fun n hn => hinv n (by omega)⟩
  · simp
  · intro n hn; simp at hn


/-- `&s[a..b]` inside the bounds, as a specification. -/
theorem slice_index_range_spec {α : Type} (s : Slice α) (a b : Std.Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ s ⦃ r =>
      r.val = s.val.slice a.val b.val ⦄ := by
  have := Bridge.Refine.index_range s a b hab hb
  simp only [core.slice.index.Slice.index] at this
  rw [this, WP.spec_ok]; simp

/-- A unit filled from the first eight entries of a slice. -/
theorem from_coefficient_array_spec (a : Slice Std.I32) (out : SU) (h : 8 ≤ a.val.length) :
    simd.portable.vector_type.from_coefficient_array a out ⦃ r =>
      ∀ l < 8, r.values[l]! = a.val[l]! ⦄ := by
  unfold simd.portable.vector_type.from_coefficient_array
  step with Array.to_slice_mut_spec out.values as ⟨s, back, hs, hback⟩
  step with slice_index_range_spec a 0#usize simd.traits.COEFFICIENTS_IN_SIMD_UNIT (by simp)
    (by simp [simd.traits.COEFFICIENTS_IN_SIMD_UNIT]; omega) as ⟨s1, hs1⟩
  step with copy_from_slice_spec _ s s1 (by
    simp [hs, hs1, List.slice, simd.traits.COEFFICIENTS_IN_SIMD_UNIT]; omega) as ⟨s2, hs2⟩
  intro l hl
  have hlen : s1.val.length = 8 := by
    simp [hs1, List.slice, simd.traits.COEFFICIENTS_IN_SIMD_UNIT]; omega
  rw [Array.getElem!_Nat_eq, hback, Array.from_slice_val _ _ (by rw [hs2, hlen]; rfl), hs2, hs1]
  simp [List.slice, simd.traits.COEFFICIENTS_IN_SIMD_UNIT, List.getElem!_eq_getElem?_getD,
    hl]

/-- **The first 256 entries of an `i32` array as a polynomial.** -/
theorem from_i32_array_spec (a : Slice Std.I32) (out : Poly) (h : 256 ≤ a.val.length) :
    polynomial.PolynomialRingElement.from_i32_array portableOps a out ⦃ r =>
      ∀ n < 256, coeffZ r.simd_units n = (a.val[n]!).val ⦄ := by
  unfold polynomial.PolynomialRingElement.from_i32_array polynomial.PolynomialRingElement.from_i32_array_loop
  simp only [simd.traits.SIMD_UNITS_IN_RING_ELEMENT]
  apply Bridge.Refine.range_loop_spec _ 32#usize
    (fun i (p : Poly) => ∀ n < i * 8, coeffZ p.simd_units n = (a.val[n]!).val)
  · rintro i p hi hinv
    have hi32 : i.val < 32 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 32#usize hi
    simp only [polynomial.PolynomialRingElement.from_i32_array_loop.body, hn,
      simd.traits.COEFFICIENTS_IN_SIMD_UNIT]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with slice_index_range_spec a i1 i3 (by omega) (by omega) as ⟨s, hs⟩
    step as ⟨t, back, ht, hback⟩
    simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.from_coefficient_array]
    step with from_coefficient_array_spec s t (by simp [hs, List.slice]; omega) as ⟨u, hu⟩
    refine ⟨i', ⟨back u⟩, hi', fun n hn => ?_, rfl⟩
    by_cases hni : n / 8 = i.val
    · simp only [coeffZ, lane, hni, hback, units_set_self _ _ _ hi32]
      rw [hu _ (Nat.mod_lt _ (by norm_num)), hs]
      simp only [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
        Nat.mod_lt _ (show 8 > 0 by norm_num), show (i3.val - i1.val) = 8 by omega, ite_true]
      congr 3; omega
    · have := hinv n (by omega)
      simp only [coeffZ, lane, hback, units_set_ne _ _ _ _ (Ne.symm hni)] at this ⊢
      exact this
  · rintro i p hi hinv
    simp only [polynomial.PolynomialRingElement.from_i32_array_loop.body,
      Bridge.Refine.next_of_not_lt i 32#usize (by simp [hi])]
    simp only [bind_ok]
    show WP.spec (ok (done p)) _
    rw [WP.spec_ok]
    have : i.val = 32 := by simpa using hi
    exact ⟨_, rfl, fun n hn => hinv n (by omega)⟩
  · simp
  · intro n hn; simp at hn


/-- The zero polynomial of the portable code. -/
theorem zero_spec : polynomial.PolynomialRingElement.zero portableOps ⦃ _ => True ⦄ := by
  unfold polynomial.PolynomialRingElement.zero
  simp [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.zero,
    simd.portable.vector_type.zero]

/-- The inner loop of `use_hint`: every unit of `tmp`, holding hint bits, becomes UseHint of the
unit of polynomial `i` and those bits. -/
theorem use_hint_inner_spec (gamma2 : Std.I32) (v : Slice Poly) (i : Std.Usize) (tmp : Poly)
    (hg : gamma2.val = 95232 ∨ gamma2.val = 261888) (hi : i.val < v.length)
    (h : ∀ n < 256, -8380417 < coeffZ (v[i.val]!).simd_units n ∧
      coeffZ (v[i.val]!).simd_units n < 8380417)
    (hh : ∀ n < 256, coeffZ tmp.simd_units n = 0 ∨ coeffZ tmp.simd_units n = 1) :
    arithmetic.use_hint_loop0_loop0 portableOps ⟨0#usize, 32#usize⟩ gamma2 v i tmp ⦃ r =>
      ∀ n < 256, coeffZ r.simd_units n =
        useOneHint gamma2.val (coeffZ (v[i.val]!).simd_units n % 8380417) (coeffZ tmp.simd_units n) ⦄ := by
  unfold arithmetic.use_hint_loop0_loop0
  apply Bridge.Refine.range_loop_spec _ 32#usize
    (fun j (p : Poly) => (∀ u < j, ∀ l < 8, lane p.simd_units u l =
        useOneHint gamma2.val (lane (v[i.val]!).simd_units u l % 8380417) (lane tmp.simd_units u l)) ∧
      ∀ u, j ≤ u → p.simd_units[u]! = tmp.simd_units[u]!)
  · rintro j p hj ⟨h1, h2⟩
    have hj32 : j.val < 32 := by simpa using hj
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ 32#usize hj
    simp only [arithmetic.use_hint_loop0_loop0.body, hn]
    step with Slice.index_usize_spec v i hi as ⟨pre, hpre⟩
    have epre : pre = v[i.val]! := by rw [hpre, slice_get]
    step as ⟨x, hx⟩
    step as ⟨y, back, hy, hback⟩
    have ex : x = (v[i.val]!).simd_units[j.val]! := by rw [hx, ← epre]; simp [hj32]
    have ey : y = tmp.simd_units[j.val]! := by rw [← h2 _ le_rfl, hy]; simp [hj32]
    simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.use_hint]
    step with use_hint_spec gamma2 x y hg (fun l hl => by
        rw [ex]; have := h (j.val * 8 + l) (by omega)
        simpa only [coeffZ, lane, show (j.val * 8 + l) / 8 = j.val by omega,
          show (j.val * 8 + l) % 8 = l by omega] using this)
      (fun l hl => by
        rw [ey]; have := hh (j.val * 8 + l) (by omega)
        simpa only [coeffZ, lane, show (j.val * 8 + l) / 8 = j.val by omega,
          show (j.val * 8 + l) % 8 = l by omega] using this) as ⟨z, hz⟩
    refine ⟨j', ⟨back z⟩, hj', fun u hu l hl => ?_, fun u hu => ?_, rfl⟩
    · by_cases hui : u = j.val
      · subst hui
        simp only [lane, hback, units_set_self _ _ _ hj32]
        rw [hz l hl, ex, ey]
      · simp only [lane, hback, units_set_ne _ _ _ _ (Ne.symm hui)]
        exact h1 u (by omega) l hl
    · simp only [hback, units_set_ne _ _ _ _ (show j.val ≠ u by omega)]
      exact h2 u (by omega)
  · rintro j p hj ⟨h1, -⟩
    simp only [arithmetic.use_hint_loop0_loop0.body,
      Bridge.Refine.next_of_not_lt j 32#usize (by simp [hj])]
    simp only [bind_ok]
    show WP.spec (ok (done p)) _
    rw [WP.spec_ok]
    have : j.val = 32 := by simpa using hj
    exact ⟨_, rfl, fun n hn => h1 (n / 8) (by omega) (n % 8) (Nat.mod_lt _ (by norm_num))⟩
  · simp
  · exact ⟨fun u hu => absurd hu (by simp), fun u _ => rfl⟩

/-- The hint bit of coefficient `n` of polynomial `r` of a hint, as an integer. -/
def hintAt (hint : Slice (Std.Array Std.I32 256#usize)) (r n : ℕ) : ℤ := ((hint.val[r]!)[n]!).val

/-- **UseHint on a vector.** -/
theorem use_hint_vector_spec (gamma2 : Std.I32) (hint : Slice (Std.Array Std.I32 256#usize))
    (v : Slice Poly) (hg : gamma2.val = 95232 ∨ gamma2.val = 261888)
    (hl : hint.length = v.length) (hv : 0 < v.length)
    (h : ∀ r < v.length, ∀ n < 256, -8380417 < coeffZ (v[r]!).simd_units n ∧
      coeffZ (v[r]!).simd_units n < 8380417)
    (hh : ∀ r < v.length, ∀ n < 256, hintAt hint r n = 0 ∨ hintAt hint r n = 1) :
    arithmetic.use_hint portableOps gamma2 hint v ⦃ x => x.length = v.length ∧
      ∀ r < v.length, ∀ n < 256, coeffZ (x[r]!).simd_units n =
        useOneHint gamma2.val (coeffZ (v[r]!).simd_units n % 8380417) (hintAt hint r n) ⦄ := by
  unfold arithmetic.use_hint arithmetic.use_hint_loop0
  apply Bridge.Refine.range_loop_spec _ (Slice.len v)
    (fun i (s : Slice Poly) => s.length = v.length ∧
      (∀ r < i, ∀ n < 256, coeffZ (s[r]!).simd_units n =
        useOneHint gamma2.val (coeffZ (v[r]!).simd_units n % 8380417) (hintAt hint r n)) ∧
      ∀ r, i ≤ r → s[r]! = v[r]!)
  · rintro i s hi ⟨hls, h1, h2⟩
    simp only [Slice.len_val] at hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ (Slice.len v) (by simpa using hi)
    simp only [arithmetic.use_hint_loop0.body, hn]
    step with zero_spec as ⟨z⟩
    step with Slice.index_usize_spec hint i (by omega) as ⟨a, ha⟩
    step as ⟨sa, hsa⟩
    step with from_i32_array_spec sa z (by simp [hsa]) as ⟨t1, ht1⟩
    step with Slice.index_usize_spec s 0#usize (by simp [hls, hv]) as ⟨p0, hp0⟩
    simp only [lift, bind_ok, len_to_slice32]
    have hsi : s[i.val]! = v[i.val]! := h2 _ le_rfl
    have hcoef : ∀ n < 256, coeffZ t1.simd_units n = hintAt hint i.val n := by
      intro n hn
      have hlt : i.val < hint.val.length := by
        have h3 := hl; have h4 := hi; simp only [Slice.length] at h3 h4; omega
      rw [ht1 n hn, hsa, hintAt, ha]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Array.getElem!_Nat_eq,
        Array.to_slice]
    step with use_hint_inner_spec gamma2 s i t1 hg (by omega)
      (fun n hn => by rw [hsi]; exact h i.val hi n hn)
      (fun n hn => by rw [hcoef n hn]; exact hh i.val hi n hn) as ⟨t2, ht2⟩
    step as ⟨s2, hs2⟩
    refine ⟨i', s2, hi', ?_, fun r hr n hn => ?_, fun r hr => ?_, rfl⟩
    · simp [hs2, Slice.set, hls]
    · by_cases hri : r = i.val
      · subst hri
        rw [hs2, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩, ht2 n hn, hsi, hcoef n hn]
      · rw [hs2, Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri)]
        exact h1 r (by omega) n hn
    · rw [hs2, Slice.getElem!_Nat_set_ne _ _ _ _ (show i.val ≠ r by omega)]
      exact h2 r (by omega)
  · rintro i s hi ⟨hls, h1, -⟩
    simp only [arithmetic.use_hint_loop0.body,
      Bridge.Refine.next_of_not_lt i (Slice.len v) (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done s)) _
    rw [WP.spec_ok]
    have hi2 : i.val = v.length := by simpa using hi
    exact ⟨_, rfl, hls, fun r hr n hn => h1 r (by omega) n hn⟩
  · simp
  · exact ⟨rfl, fun r hr => absurd hr (by simp), fun r _ => rfl⟩


/-- The number of ones among the first `m` hint bits of polynomials `lo` and `hi`. -/
def polyHintCount (lo hi : Poly) (g : ℤ) (m : ℕ) : ℕ :=
  ∑ n ∈ Finset.range m, (oneHint (coeffZ lo.simd_units n) (coeffZ hi.simd_units n) g).toNat

/-- The number of ones in the hint of the first `i` polynomials of `low` and `high`. -/
def vecHintCount (low high : Slice Poly) (g : ℤ) (i : ℕ) : ℕ :=
  ∑ r ∈ Finset.range i, polyHintCount (low[r]!) (high[r]!) g 256

theorem oneHint_toNat_le (a b g : ℤ) : (oneHint a b g).toNat ≤ 1 := by
  unfold oneHint; split_ifs <;> simp

theorem polyHintCount_le (lo hi : Poly) (g : ℤ) (m : ℕ) : polyHintCount lo hi g m ≤ m := by
  unfold polyHintCount
  calc _ ≤ ∑ _n ∈ Finset.range m, 1 := Finset.sum_le_sum (fun n _ => oneHint_toNat_le _ _ _)
    _ = m := by simp

theorem vecHintCount_le (low high : Slice Poly) (g : ℤ) (i : ℕ) :
    vecHintCount low high g i ≤ i * 256 := by
  unfold vecHintCount
  calc _ ≤ ∑ _r ∈ Finset.range i, 256 := Finset.sum_le_sum (fun r _ => polyHintCount_le _ _ _ _)
    _ = i * 256 := by simp

/-- The ones of unit `u` add to the count of the units before it. -/
theorem polyHintCount_succ (lo hi : Poly) (g : ℤ) (u : ℕ) :
    polyHintCount lo hi g ((u + 1) * 8) = polyHintCount lo hi g (u * 8) +
      hintCount (lo.simd_units[u]!) (hi.simd_units[u]!) g 8 := by
  unfold polyHintCount hintCount
  rw [show (u + 1) * 8 = u * 8 + 8 by ring, Finset.sum_range_add]
  congr 1
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, coeffZ, lane]
  have e : ∀ l < 8, (u * 8 + l) / 8 = u ∧ (u * 8 + l) % 8 = l := fun l hl => ⟨by omega, by omega⟩
  rw [(e 0 (by norm_num)).1, (e 0 (by norm_num)).2, (e 1 (by norm_num)).1, (e 1 (by norm_num)).2,
    (e 2 (by norm_num)).1, (e 2 (by norm_num)).2, (e 3 (by norm_num)).1, (e 3 (by norm_num)).2,
    (e 4 (by norm_num)).1, (e 4 (by norm_num)).2, (e 5 (by norm_num)).1, (e 5 (by norm_num)).2,
    (e 6 (by norm_num)).1, (e 6 (by norm_num)).2, (e 7 (by norm_num)).1, (e 7 (by norm_num)).2]
  ring


/-- The inner loop of `make_hint`: the hint bits of polynomial `i`, and the count so far plus
their number of ones. -/
theorem make_hint_inner_spec (low high : Slice Poly) (gamma2 : Std.I32) (c : Std.Usize)
    (a : Units) (i : Std.Usize) (hg : 0 ≤ gamma2.val) (hl : i.val < low.length)
    (hh : i.val < high.length) (hc : c.val ≤ 2048 * 256) :
    arithmetic.make_hint_loop0_loop0 portableOps ⟨0#usize, 32#usize⟩ low high gamma2 c a i ⦃ r =>
      r.1.val = c.val + polyHintCount (low[i.val]!) (high[i.val]!) gamma2.val 256 ∧
      ∀ n < 256, coeffZ r.2 n =
        oneHint (coeffZ (low[i.val]!).simd_units n) (coeffZ (high[i.val]!).simd_units n) gamma2.val ⦄ := by
  unfold arithmetic.make_hint_loop0_loop0
  apply Bridge.Refine.range_loop_spec _ 32#usize
    (fun j (s : Std.Usize × Units) =>
      s.1.val = c.val + polyHintCount (low[i.val]!) (high[i.val]!) gamma2.val (j * 8) ∧
      ∀ u < j, ∀ l < 8, lane s.2 u l = oneHint (lane (low[i.val]!).simd_units u l)
        (lane (high[i.val]!).simd_units u l) gamma2.val)
  · rintro j ⟨cnt, p⟩ hj ⟨h1, h2⟩
    simp only at h1 h2
    have hj32 : j.val < 32 := by simpa using hj
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ 32#usize hj
    simp only [arithmetic.make_hint_loop0_loop0.body, hn]
    step with Slice.index_usize_spec low i hl as ⟨plo, hplo⟩
    step as ⟨x, hx⟩
    step with Slice.index_usize_spec high i hh as ⟨phi, hphi⟩
    step as ⟨y, hy⟩
    step as ⟨z, back, hz, hback⟩
    have ex : x = (low[i.val]!).simd_units[j.val]! := by rw [hx, hplo, slice_get]; simp [hj32]
    have ey : y = (high[i.val]!).simd_units[j.val]! := by rw [hy, hphi, slice_get]; simp [hj32]
    simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.compute_hint]
    step with compute_hint_spec x y z gamma2 hg as ⟨k, w, hk, hw⟩
    have hle := polyHintCount_le (low[i.val]!) (high[i.val]!) gamma2.val (j.val * 8)
    have hk8 : hintCount x y gamma2.val 8 ≤ 8 := by
      unfold hintCount
      calc _ ≤ ((List.range 8).map fun _ => 1).sum :=
            List.sum_le_sum (fun l _ => oneHint_toNat_le _ _ _)
        _ = 8 := by simp
    have hsum : cnt.val + k.val ≤ 2048 * 256 + 264 := by rw [h1, hk]; omega
    step as ⟨cnt1, hcnt1⟩
    refine ⟨j', (cnt1, back w), hj', ?_, fun u hu l hl => ?_, rfl⟩
    · simp only
      rw [hcnt1, h1, hk, polyHintCount_succ, ex, ey]; ring
    · by_cases hui : u = j.val
      · subst hui
        simp only [lane, hback, units_set_self _ _ _ hj32]
        rw [hw l hl, ex, ey]
      · simp only [lane, hback, units_set_ne _ _ _ _ (Ne.symm hui)]
        exact h2 u (by omega) l hl
  · rintro j ⟨cnt, p⟩ hj ⟨h1, h2⟩
    simp only [arithmetic.make_hint_loop0_loop0.body,
      Bridge.Refine.next_of_not_lt j 32#usize (by simp [hj])]
    simp only [bind_ok]
    show WP.spec (ok (done (cnt, p))) _
    rw [WP.spec_ok]
    have e32 : (32#usize : Std.Usize).val = 32 := rfl
    simp only [e32] at h1 h2
    exact ⟨_, rfl, h1, fun n hn => h2 (n / 8) (by omega) (n % 8) (Nat.mod_lt _ (by norm_num))⟩
  · simp
  · simp [polyHintCount]


/-- **MakeHint on a vector**: the hint bits, and their number of ones. -/
theorem make_hint_spec (low high : Slice Poly) (gamma2 : Std.I32)
    (hint : Slice (Std.Array Std.I32 256#usize)) (hg : 0 ≤ gamma2.val)
    (h1 : high.length = low.length) (h2 : hint.length = low.length) (h3 : low.length ≤ 2048) :
    arithmetic.make_hint portableOps low high gamma2 hint ⦃ r =>
      r.1.val = vecHintCount low high gamma2.val low.length ∧ r.2.length = low.length ∧
      ∀ i < low.length, ∀ n < 256, hintAt r.2 i n =
        oneHint (coeffZ (low[i]!).simd_units n) (coeffZ (high[i]!).simd_units n) gamma2.val ⦄ := by
  unfold arithmetic.make_hint arithmetic.make_hint_loop0
  step with zero_spec as ⟨z⟩
  apply Bridge.Refine.range_loop_spec _ (Slice.len low)
    (fun i (s : Slice (Std.Array Std.I32 256#usize) × Std.Usize × Poly) =>
      s.2.1.val = vecHintCount low high gamma2.val i ∧ s.1.length = low.length ∧
      ∀ r < i, ∀ n < 256, hintAt s.1 r n =
        oneHint (coeffZ (low[r]!).simd_units n) (coeffZ (high[r]!).simd_units n) gamma2.val)
  · rintro i ⟨hs, cnt, p⟩ hi ⟨hc, hl, hr⟩
    simp only at hc hl hr
    simp only [Slice.len_val] at hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ (Slice.len low) (by simpa using hi)
    simp only [arithmetic.make_hint_loop0.body, hn, lift, bind_ok, len_to_slice32]
    have hcb := vecHintCount_le low high gamma2.val i.val
    step with make_hint_inner_spec low high gamma2 cnt p.simd_units i hg hi (by omega)
      (by omega) as ⟨cnt1, a, hcnt1, ha⟩
    step with to_i32_array_spec ({ simd_units := a } : Poly) as ⟨arr, harr⟩
    step as ⟨s1, hs1⟩
    refine ⟨i', (s1, cnt1, ⟨a⟩), hi', ?_, ?_, fun r hr' n hn => ?_, rfl⟩
    · simp only
      rw [hcnt1, hc, vecHintCount, vecHintCount, Finset.sum_range_succ]
    · simp [hs1, Slice.set, hl]
    · simp only
      by_cases hri : r = i.val
      · subst hri
        rw [hintAt, hs1, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩,
          harr n hn, ha n hn]
      · have := hr r (by omega) n hn
        rw [hintAt, hs1, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri)]
        rwa [hintAt, ← Slice.getElem!_Nat_eq] at this
  · rintro i ⟨hs, cnt, p⟩ hi hinv
    simp only [arithmetic.make_hint_loop0.body,
      Bridge.Refine.next_of_not_lt i (Slice.len low) (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done (cnt, hs))) _
    rw [WP.spec_ok]
    have hi2 : i.val = low.length := by simpa using hi
    obtain ⟨hc, hl, hr⟩ := hinv
    simp only [Slice.len_val] at hc hr
    exact ⟨_, rfl, hc, hl, hr⟩
  · simp
  · exact ⟨by simp [vecHintCount], h2, fun r hr => absurd hr (by simp)⟩

end Bridge.MlDsa
