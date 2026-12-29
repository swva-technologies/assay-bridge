module

public import Bridge.MlDsa.Rounding
public import Bridge.MlDsa.KeyEncoding

/-!
# The matrix and vector operations of `libcrux-ml-dsa`

The crate keeps the matrix `Â` as a flat slice, row `r` and column `j` at `r · columns + j`, and
multiplies in the NTT domain with Montgomery reduction, which leaves a factor `2^-32`; the inverse
NTT's factor `16382` then gives `256⁻¹`, so the results here are stated with the model's inverse
NTT, `8347681 · invZ`:

* `compute_as1_plus_s2_spec`: `NTT⁻¹(Â ŝ₁) + s₂` (key generation; the crate overwrites the matrix
  with the products);
* `compute_matrix_x_mask_spec`: `NTT⁻¹(Â ŷ)` (signing);
* `vector_times_ring_element_spec`: `NTT⁻¹(v̂_i ĉ)` (`c s₁`, `c s₂`, `c t₀`);
* `add_vectors_spec`, `subtract_vectors_spec`: coefficient by coefficient;
* `compute_w_approx_spec`: `NTT⁻¹(Â ẑ - ĉ NTT(t₁ 2^13))` (verification).

The bounds keep every intermediate value inside an `i32`: matrix entries lie in `[0, q)`, NTT outputs
within `2^26`, so a Montgomery product lies within `4321153` (or `6287361` for two NTT outputs).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa

open libcrux_ml_dsa

/-- The bound on a Montgomery reduction of a product of a matrix entry and an NTT output. -/
theorem montOf_bound {y x : ℤ} (h : MontOf y x) (hx : -(8380417 * 2 ^ 26) ≤ x ∧ x ≤ 8380417 * 2 ^ 26) :
    -4321153 ≤ y ∧ y ≤ 4321153 := by
  obtain ⟨k, hk, hk1, hk2⟩ := h
  constructor <;> nlinarith

/-- An in-bounds entry of a slice is its `getElem!`. -/
theorem getElem!_slice (s : Slice Poly) (i : ℕ) (h : i < s.length) : s.val[i] = s[i]! := by
  simp only [Slice.getElem!_Nat_eq]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl

/-- The Montgomery products of row `i` summed over the first `j` columns, modulo `q`. -/
def rowMont (A S : Slice Poly) (cols i j n : ℕ) : MLDSA.Coeff :=
  ∑ j' ∈ Finset.range j, coeffQ (A[i * cols + j']!).simd_units n * coeffQ (S[j']!).simd_units n * 8265825

/-- The inner loop of `compute_as1_plus_s2`: row `i` accumulates the Montgomery products of its entries with `ŝ₁`, overwriting the entries it has read. -/
theorem as1_inner_spec (cols : Usize) (hcols : cols.val ≤ 7) (A S R : Slice Poly) (i : Usize)
    (hi : (i.val + 1) * cols.val ≤ A.length) (hS : cols.val ≤ S.length) (hR : i.val < R.length)
    (hA : ∀ j < cols.val, ∀ n < 256, 0 ≤ coeffZ (A[i.val * cols.val + j]!).simd_units n ∧
      coeffZ (A[i.val * cols.val + j]!).simd_units n < 8380417)
    (hSb : ∀ j < cols.val, Bounded (S[j]!).simd_units (2 ^ 26))
    (hz : ∀ n < 256, coeffZ (R[i.val]!).simd_units n = 0) :
    matrix.compute_as1_plus_s2_loop0_loop0 portableOps ⟨0#usize, cols⟩ cols A S R i
      ⦃ res => res.1.length = A.length ∧ res.2.length = R.length ∧
        (∀ n < 256, coeffQ (res.2[i.val]!).simd_units n = rowMont A S cols.val i.val cols.val n) ∧
        Bounded (res.2[i.val]!).simd_units (cols.val * 4321153) ∧
        (∀ r ≠ i.val, res.2[r]! = R[r]!) ∧ ∀ k, (i.val + 1) * cols.val ≤ k → res.1[k]! = A[k]! ⦄ := by
  unfold matrix.compute_as1_plus_s2_loop0_loop0
  apply Bridge.Refine.range_loop_spec _ cols
    (fun j (st : Slice Poly × Slice Poly) => st.1.length = A.length ∧ st.2.length = R.length ∧
      (∀ n < 256, coeffQ (st.2[i.val]!).simd_units n = rowMont A S cols.val i.val j n) ∧
      Bounded (st.2[i.val]!).simd_units (j * 4321153) ∧
      (∀ r ≠ i.val, st.2[r]! = R[r]!) ∧ ∀ k, i.val * cols.val + j ≤ k → st.1[k]! = A[k]!)
  · rintro j ⟨a, r⟩ hj ⟨hla, hlr, hsum, hb, hro, hao⟩
    dsimp only at hla hlr hsum hb hro hao
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ cols hj
    simp only [matrix.compute_as1_plus_s2_loop0_loop0.body, hn]
    have hij : i.val * cols.val + j.val < A.length := by
      have : i.val * cols.val + cols.val = (i.val + 1) * cols.val := by ring
      omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with Slice.index_mut_usize_spec a i2 (by rw [hi2, hi1, hla]; exact hij) as ⟨x, back, hx, hback⟩
    step with Slice.index_usize_spec S j (by omega) as ⟨y, hy⟩
    step with ntt_multiply_montgomery_spec as ⟨p, hp⟩
    have ex : x = A[i.val * cols.val + j.val]! := by
      rw [hx, getElem!_slice a _ (by omega), hi2, hi1, hao _ (by omega)]
    have ey : y = S[j.val]! := by rw [hy, getElem!_slice S _ (by omega)]
    step with Slice.index_mut_usize_spec r i (by omega) as ⟨z, back1, hzr, hback1⟩
    step as ⟨i3, hi3⟩
    step with Slice.index_mut_usize_spec (back p) i3 (by simp only [hback, Slice.set_length]; rw [hi3, hi1, hla]; exact hij) as ⟨w, back2, hw, hback2⟩
    have ew : w = p := by
      subst hback
      rw [hw, getElem!_slice _ _ (by simp only [Slice.set_length]; rw [hi3, hi1, hla]; exact hij)]
      rw [Slice.getElem!_Nat_set_eq _ _ _ _ ⟨by rw [hi3, hi2], by rw [hi3, hi1, hla]; exact hij⟩]
    have hpb : ∀ n < 256, -4321153 ≤ coeffZ p.simd_units n ∧ coeffZ p.simd_units n ≤ 4321153 := by
      intro n hn
      refine montOf_bound (hp n hn) ?_
      rw [ex, ey]
      have h1 := hA j.val hj n hn
      have h2 := hSb j.val hj n hn
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    have ez : z = r[i.val]! := by rw [hzr, getElem!_slice r _ (by omega)]
    step with poly_add_spec z w (fun n hn => by
      rw [ez, ew]; have := hb n hn; have := hpb n hn; constructor <;> nlinarith) as ⟨c, hc⟩
    refine ⟨j', (back2 w, back1 c), hj', ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp [hback2, hback, hla]
    · simp [hback1, hlr]
    · intro n hn
      simp only [hback1]
      rw [Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩]
      simp only [coeffQ] at hsum ⊢
      rw [hc n hn, ez, ew, Int.cast_add, hsum n hn]
      have hm := (hp n hn).zmod
      rw [ex, ey] at hm
      rw [show ((coeffZ p.simd_units n : ℤ) : MLDSA.Coeff) = ((coeffZ p.simd_units n : ℤ) : ZMod 8380417) from rfl,
        hm, rowMont, rowMont, Finset.sum_range_succ]
      push_cast; rfl
    · intro n hn
      simp only [hback1]
      rw [Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩, hc n hn, ez, ew]
      have := hb n hn; have := hpb n hn
      push_cast
      constructor <;> nlinarith
    · intro r' hr'
      simp only [hback1]
      rw [Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hr')]
      exact hro r' hr'
    · intro k hk
      simp only [hback2, hback]
      rw [Slice.getElem!_Nat_set_ne _ _ _ _ (by omega), Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]
      exact hao k (by omega)
  · rintro j ⟨a, r⟩ hj ⟨hla, hlr, hsum, hb, hro, hao⟩
    simp only [matrix.compute_as1_plus_s2_loop0_loop0.body,
      Bridge.Refine.next_of_not_lt j cols (by omega), bind_ok]
    show WP.spec (ok (done (a, r))) _
    rw [WP.spec_ok]
    refine ⟨_, rfl, hla, hlr, hsum, hb, hro, fun k hk => hao k (by
      have : i.val * cols.val + cols.val = (i.val + 1) * cols.val := by ring
      omega)⟩
  · simp
  · refine ⟨rfl, rfl, fun n hn => ?_, fun n hn => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · simp only [coeffQ]; rw [hz n hn]; simp [rowMont]
    · rw [hz n hn]; simp

/-- `invZ` reads its argument only below 256. -/
theorem invZ_congr {a b : ℕ → MLDSA.Coeff} (h : ∀ m < 256, a m = b m) :
    ∀ n < 256, invZ a n = invZ b n := by
  have h1 := fun m (hm : m < 256) => invLayer_congr 7 (by norm_num) h hm
  have h2 := fun m (hm : m < 256) => invLayer_congr 6 (by norm_num) h1 hm
  have h3 := fun m (hm : m < 256) => invLayer_congr 5 (by norm_num) h2 hm
  have h4 := fun m (hm : m < 256) => invLayer_congr 4 (by norm_num) h3 hm
  have h5 := fun m (hm : m < 256) => invLayer_congr 3 (by norm_num) h4 hm
  have h6 := fun m (hm : m < 256) => invLayer_congr 2 (by norm_num) h5 hm
  have h7 := fun m (hm : m < 256) => invLayer_congr 1 (by norm_num) h6 hm
  exact fun m hm => invLayer_congr 0 (by norm_num) h7 hm

/-- `rowMont` of row `i` depends only on the entries from row `i` on. -/
theorem rowMont_congr (A A' S : Slice Poly) (cols i j n : ℕ)
    (h : ∀ k, i * cols ≤ k → A'[k]! = A[k]!) :
    rowMont A' S cols i j n = rowMont A S cols i j n := by
  unfold rowMont
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [h _ (by omega)]

/-- The rows loop of `compute_as1_plus_s2`: each row holds its Montgomery sum. -/
theorem as1_rows_spec (rows cols : Usize) (hcols : cols.val ≤ 7)
    (A S R : Slice Poly)
    (hAl : rows.val * cols.val ≤ A.length) (hS : cols.val ≤ S.length) (hR : rows.val ≤ R.length)
    (hA : ∀ r < rows.val, ∀ j < cols.val, ∀ n < 256, 0 ≤ coeffZ (A[r * cols.val + j]!).simd_units n ∧
      coeffZ (A[r * cols.val + j]!).simd_units n < 8380417)
    (hSb : ∀ j < cols.val, Bounded (S[j]!).simd_units (2 ^ 26))
    (hz : ∀ r < rows.val, ∀ n < 256, coeffZ (R[r]!).simd_units n = 0) :
    matrix.compute_as1_plus_s2_loop0 portableOps ⟨0#usize, rows⟩ cols A S R
      ⦃ res => res.2.length = R.length ∧
        (∀ r < rows.val, ∀ n < 256, coeffQ (res.2[r]!).simd_units n = rowMont A S cols.val r cols.val n) ∧
        (∀ r < rows.val, Bounded (res.2[r]!).simd_units (cols.val * 4321153)) ∧
        ∀ r, rows.val ≤ r → res.2[r]! = R[r]! ⦄ := by
  unfold matrix.compute_as1_plus_s2_loop0
  apply Bridge.Refine.range_loop_spec _ rows
    (fun i (st : Slice Poly × Slice Poly) => st.1.length = A.length ∧ st.2.length = R.length ∧
      (∀ r < i, ∀ n < 256, coeffQ (st.2[r]!).simd_units n = rowMont A S cols.val r cols.val n) ∧
      (∀ r < i, Bounded (st.2[r]!).simd_units (cols.val * 4321153)) ∧
      (∀ r, i ≤ r → st.2[r]! = R[r]!) ∧ ∀ k, i * cols.val ≤ k → st.1[k]! = A[k]!)
  · rintro i ⟨a, r⟩ hi ⟨hla, hlr, hsum, hb, hro, hao⟩
    dsimp only at hla hlr hsum hb hro hao
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ rows hi
    simp only [matrix.compute_as1_plus_s2_loop0.body, hn]
    have hic : (i.val + 1) * cols.val ≤ rows.val * cols.val := Nat.mul_le_mul_right _ (by omega)
    step with as1_inner_spec cols hcols a S r i (by omega) hS (by omega)
      (fun j hj n hn => by rw [hao _ (by omega)]; exact hA i.val hi j hj n hn) hSb
      (fun n hn => by rw [hro _ le_rfl]; exact hz i.val hi n hn) as ⟨a1, r1, hla1, hlr1, hs1, hb1, hro1, hao1⟩
    refine ⟨i', (a1, r1), hi', ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [hla1, hla]
    · rw [hlr1, hlr]
    · intro r' hr' n hn
      by_cases h : r' = i.val
      · subst h; rw [hs1 n hn, rowMont_congr A a S _ _ _ _ (fun k hk => hao k hk)]
      · rw [hro1 r' h]; exact hsum r' (by omega) n hn
    · intro r' hr'
      by_cases h : r' = i.val
      · subst h; exact hb1
      · rw [hro1 r' h]; exact hb r' (by omega)
    · intro r' hr'
      rw [hro1 r' (by omega)]; exact hro r' (by omega)
    · intro k hk
      rw [hao1 k (by rw [Nat.add_mul, one_mul] at *; omega), hao k (by
        have : i.val * cols.val ≤ (i.val + 1) * cols.val := Nat.mul_le_mul_right _ (by omega)
        omega)]
  · rintro i ⟨a, r⟩ hi ⟨hla, hlr, hsum, hb, hro, hao⟩
    simp only [matrix.compute_as1_plus_s2_loop0.body,
      Bridge.Refine.next_of_not_lt i rows (by omega), bind_ok]
    show WP.spec (ok (done (a, r))) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, hlr, hsum, hb, hro⟩
  · simp
  · exact ⟨rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ _ => rfl, fun _ _ => rfl⟩

/-- Barrett reduction of a sum of at most seven Montgomery products fits the inverse NTT. -/
theorem barrett_small (x : ℤ) (hx : -30248071 ≤ x ∧ x ≤ 30248071) :
    -4235260 ≤ x - 8380417 * ((x + 2 ^ 22) / 2 ^ 23) ∧
      x - 8380417 * ((x + 2 ^ 22) / 2 ^ 23) ≤ 4235260 := by
  omega

/-- The second loop of `compute_as1_plus_s2`: Barrett reduction, the inverse NTT and `s₂`. -/
theorem as1_add_spec (cols : Usize) (hcols : cols.val ≤ 7) (S12 R : Slice Poly)
    (hR : R.length + cols.val ≤ S12.length) (hRl : R.length ≤ 8)
    (hb : ∀ r < R.length, Bounded (R[r]!).simd_units (7 * 4321153))
    (he : ∀ r < R.length, Bounded (S12[cols.val + r]!).simd_units 4) :
    matrix.compute_as1_plus_s2_loop1 portableOps ⟨0#usize, Slice.len R⟩ cols S12 R
      ⦃ res => res.length = R.length ∧ ∀ r < R.length, (∀ n < 256,
        coeffQ (res[r]!).simd_units n = 16382 * invZ (coeffQ (R[r]!).simd_units) n +
          coeffQ (S12[cols.val + r]!).simd_units n) ∧ Bounded (res[r]!).simd_units 4211202 ⦄ := by
  unfold matrix.compute_as1_plus_s2_loop1
  apply Bridge.Refine.range_loop_spec _ (Slice.len R)
    (fun i (st : Slice Poly) => st.length = R.length ∧ (∀ r < i, (∀ n < 256,
        coeffQ (st[r]!).simd_units n = 16382 * invZ (coeffQ (R[r]!).simd_units) n +
          coeffQ (S12[cols.val + r]!).simd_units n) ∧ Bounded (st[r]!).simd_units 4211202) ∧
      ∀ r, i ≤ r → st[r]! = R[r]!)
  · rintro i st hi ⟨hl, hdone, hrest⟩
    simp only [Slice.len_val] at hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ (Slice.len R) (by simpa using hi)
    simp only [matrix.compute_as1_plus_s2_loop1.body, hn]
    have ex : st[i.val]! = R[i.val]! := hrest _ le_rfl
    step with Slice.index_mut_usize_spec st i (by omega) as ⟨x, back, hx, hback⟩
    have ex' : x = R[i.val]! := by rw [hx, getElem!_slice st _ (by omega), ex]
    step with poly_barrett_reduce_spec x (fun n hn => by rw [ex']; have := hb i.val hi n hn; omega) as ⟨y, hy⟩
    step with Slice.index_mut_usize_spec (back y) i (by simp only [hback, Slice.set_length]; omega) as ⟨y', back1, hy', hback1⟩
    have ey : y' = y := by
      subst hback; rw [hy', getElem!_slice _ _ (by simp only [Slice.set_length]; omega),
        Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩]
    have hyb : Bounded y'.simd_units 4235260 := fun n hn => by
      rw [ey, hy n hn, ex']; exact barrett_small _ (hb i.val hi n hn)
    step with poly_invert_ntt_montgomery_spec 4235260 y' hyb (by norm_num) (by norm_num) as ⟨z, hz, hzb⟩
    step with Slice.index_mut_usize_spec (back1 z) i (by simp only [hback1, hback, Slice.set_length]; omega) as ⟨z', back2, hz', hback2⟩
    have ez : z' = z := by
      subst hback1; rw [hz', getElem!_slice _ _ (by simp only [hback, Slice.set_length]; omega),
        Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp only [hback, Slice.set_length]; omega⟩]
    step as ⟨i1, hi1⟩
    step with Slice.index_usize_spec S12 i1 (by omega) as ⟨e, he1⟩
    have ee : e = S12[cols.val + i.val]! := by rw [he1, getElem!_slice S12 _ (by omega), hi1]
    step with poly_add_spec z' e (fun n hn => by
      rw [ez, ee]; have := hzb n hn; have := he i.val hi n hn; omega) as ⟨c, hc⟩
    refine ⟨i', back2 c, hi', ?_, ?_, ?_, rfl⟩
    · simp [hback2, hback1, hback, hl]
    · intro r hr
      by_cases h : r = i.val
      · subst h
        have hset : (back2 c)[i.val]! = c := by
          rw [hback2, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp only [hback1, hback, Slice.set_length]; omega⟩]
        rw [hset]
        refine ⟨fun n hn => ?_, fun n hn => ?_⟩
        · simp only [coeffQ] at hz ⊢
          have hq0 : ((8380417 : ℤ) : MLDSA.Coeff) = 0 := by decide
          have hinv2 : invZ (coeffQ y'.simd_units) n = invZ (coeffQ (R[i.val]!).simd_units) n :=
            invZ_congr (fun m hm => by
              simp only [coeffQ]
              rw [ey, hy m hm, ex', Int.cast_sub, Int.cast_mul, hq0, zero_mul, sub_zero]) n hn
          rw [hc n hn, Int.cast_add, ez, hz n hn, ee, hinv2]
        · rw [hc n hn, ez, ee]; have := hzb n hn; have := he i.val hi n hn; omega
      · have : (back2 c)[r]! = st[r]! := by
          rw [hback2, hback1, hback, Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm h),
            Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm h), Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm h)]
        rw [this]; exact hdone r (by omega)
    · intro r hr
      rw [hback2, hback1, hback, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
        Slice.getElem!_Nat_set_ne _ _ _ _ (by omega), Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]
      exact hrest r (by omega)
  · rintro i st hi ⟨hl, hdone, -⟩
    simp only [matrix.compute_as1_plus_s2_loop1.body,
      Bridge.Refine.next_of_not_lt i (Slice.len R) (by omega), bind_ok]
    show WP.spec (ok (done st)) _
    rw [WP.spec_ok]
    have hi2 : i.val = R.length := by simpa using hi
    exact ⟨_, rfl, hl, fun r hr => hdone r (by omega)⟩
  · simp
  · exact ⟨rfl, fun _ h => by simp at h, fun _ _ => rfl⟩

/-- A layer of the inverse NTT is linear. -/
theorem invLayer_smul (s : ℕ) (c : MLDSA.Coeff) (a : ℕ → MLDSA.Coeff) :
    invLayer s (fun m => c * a m) = fun n => c * invLayer s a n := by
  funext n; unfold invLayer; split_ifs <;> ring

/-- `invZ` commutes with scaling. -/
theorem invZ_smul (c : MLDSA.Coeff) (a : ℕ → MLDSA.Coeff) (n : ℕ) :
    invZ (fun m => c * a m) n = c * invZ a n := by
  simp only [invZ, invLayer_smul]

/-- The sum of the products of row `i` of the matrix with `ŝ₁`, modulo `q`. -/
def rowDot (A S : Slice Poly) (cols i n : ℕ) : MLDSA.Coeff :=
  ∑ j ∈ Finset.range cols, coeffQ (A[i * cols + j]!).simd_units n * coeffQ (S[j]!).simd_units n

/-- **`compute_as1_plus_s2`**: row `r` of the result is `NTT⁻¹(Â ŝ₁) + s₂`, with the inverse NTT
of the model (`8347681 = 256⁻¹` times `invZ`). -/
theorem compute_as1_plus_s2_spec (rows cols : Usize) (hcols : cols.val ≤ 7) (hrows : rows.val ≤ 8)
    (A S S12 R : Slice Poly)
    (hAl : rows.val * cols.val ≤ A.length) (hS : cols.val ≤ S.length) (hR : R.length = rows.val)
    (hS12 : rows.val + cols.val ≤ S12.length)
    (hA : ∀ r < rows.val, ∀ j < cols.val, ∀ n < 256, 0 ≤ coeffZ (A[r * cols.val + j]!).simd_units n ∧
      coeffZ (A[r * cols.val + j]!).simd_units n < 8380417)
    (hSb : ∀ j < cols.val, Bounded (S[j]!).simd_units (2 ^ 26))
    (he : ∀ r < rows.val, Bounded (S12[cols.val + r]!).simd_units 4)
    (hz : ∀ r < rows.val, ∀ n < 256, coeffZ (R[r]!).simd_units n = 0) :
    matrix.compute_as1_plus_s2 portableOps rows cols A S S12 R
      ⦃ res => res.2.length = rows.val ∧ ∀ r < rows.val, (∀ n < 256,
        coeffQ (res.2[r]!).simd_units n = 8347681 * invZ (rowDot A S cols.val r) n +
          coeffQ (S12[cols.val + r]!).simd_units n) ∧ Bounded (res.2[r]!).simd_units 4211202 ⦄ := by
  unfold matrix.compute_as1_plus_s2
  step with as1_rows_spec rows cols hcols A S R hAl hS (by omega) hA hSb hz as
    ⟨a1, r1, hl1, hs1, hb1, hrest1⟩
  step with as1_add_spec cols hcols S12 r1 (by omega) (by omega)
    (fun r hr n hn => by
      have h1 := hb1 r (by omega) n hn
      have h2 : cols.val * 4321153 ≤ 7 * 4321153 := by omega
      constructor <;> linarith [h1.1, h1.2]) (fun r hr => he r (by omega)) as ⟨r2, hl2, h2⟩
  refine ⟨by omega, fun r hr => ⟨fun n hn => ?_, (h2 r (by omega)).2⟩⟩
  rw [(h2 r (by omega)).1 n hn]
  congr 1
  have : invZ (coeffQ (r1[r]!).simd_units) n = invZ (fun m => 8265825 * rowDot A S cols.val r m) n :=
    invZ_congr (fun m hm => by
      rw [hs1 r hr m hm, rowMont, rowDot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring) n hn
  rw [this, invZ_smul, ← mul_assoc]
  congr 1

/-- The bound on a Montgomery reduction of a product of two NTT outputs. -/
theorem montOf_bound' {y x : ℤ} (h : MontOf y x) (hx : -(2 ^ 53) ≤ x ∧ x ≤ 2 ^ 53) :
    -6287361 ≤ y ∧ y ≤ 6287361 := by
  obtain ⟨k, hk, hk1, hk2⟩ := h
  constructor <;> nlinarith

/-- The Montgomery products of `ŷ` with row `i` summed over the first `j` columns, modulo `q`. -/
def rowMontM (A Y : Slice Poly) (cols i j n : ℕ) : MLDSA.Coeff :=
  ∑ j' ∈ Finset.range j, coeffQ (Y[j']!).simd_units n * coeffQ (A[i * cols + j']!).simd_units n * 8265825

/-- The inner loop of `compute_matrix_x_mask`: row `i` accumulates the Montgomery products of `ŷ` with its entries. -/
theorem mask_inner_spec (cols : Usize) (hcols : cols.val ≤ 7) (A Y R : Slice Poly) (i : Usize)
    (hi : (i.val + 1) * cols.val ≤ A.length) (hY : cols.val ≤ Y.length) (hR : i.val < R.length)
    (hA : ∀ j < cols.val, ∀ n < 256, 0 ≤ coeffZ (A[i.val * cols.val + j]!).simd_units n ∧
      coeffZ (A[i.val * cols.val + j]!).simd_units n < 8380417)
    (hYb : ∀ j < cols.val, Bounded (Y[j]!).simd_units (2 ^ 26))
    (hz : ∀ n < 256, coeffZ (R[i.val]!).simd_units n = 0) :
    matrix.compute_matrix_x_mask_loop0_loop0 portableOps ⟨0#usize, cols⟩ cols A Y R i
      ⦃ res => res.length = R.length ∧
        (∀ n < 256, coeffQ (res[i.val]!).simd_units n = rowMontM A Y cols.val i.val cols.val n) ∧
        Bounded (res[i.val]!).simd_units (cols.val * 4321153) ∧
        (∀ r ≠ i.val, res[r]! = R[r]!) ⦄ := by
  unfold matrix.compute_matrix_x_mask_loop0_loop0
  apply Bridge.Refine.range_loop_spec _ cols
    (fun j (st : Slice Poly) => st.length = R.length ∧
      (∀ n < 256, coeffQ (st[i.val]!).simd_units n = rowMontM A Y cols.val i.val j n) ∧
      Bounded (st[i.val]!).simd_units (j * 4321153) ∧ (∀ r ≠ i.val, st[r]! = R[r]!))
  · rintro j r hj ⟨hlr, hsum, hb, hro⟩
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ cols hj
    simp only [matrix.compute_matrix_x_mask_loop0_loop0.body, hn]
    have hij : i.val * cols.val + j.val < A.length := by
      have : i.val * cols.val + cols.val = (i.val + 1) * cols.val := by ring
      omega
    step with Slice.index_usize_spec Y j (by omega) as ⟨y, hy⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with Slice.index_usize_spec A i2 (by rw [hi2, hi1]; exact hij) as ⟨x, hx⟩
    step with ntt_multiply_montgomery_spec as ⟨p, hp⟩
    have ex : x = A[i.val * cols.val + j.val]! := by rw [hx, getElem!_slice A _ (by omega), hi2, hi1]
    have ey : y = Y[j.val]! := by rw [hy, getElem!_slice Y _ (by omega)]
    have hpb : ∀ n < 256, -4321153 ≤ coeffZ p.simd_units n ∧ coeffZ p.simd_units n ≤ 4321153 := by
      intro n hn
      refine montOf_bound (hp n hn) ?_
      rw [ex, ey]
      have h1 := hA j.val hj n hn
      have h2 := hYb j.val hj n hn
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    step with Slice.index_mut_usize_spec r i (by omega) as ⟨z, back1, hzr, hback1⟩
    have ez : z = r[i.val]! := by rw [hzr, getElem!_slice r _ (by omega)]
    step with poly_add_spec z p (fun n hn => by
      rw [ez]; have := hb n hn; have := hpb n hn; constructor <;> nlinarith) as ⟨c, hc⟩
    refine ⟨j', back1 c, hj', ?_, ?_, ?_, ?_, rfl⟩
    · simp [hback1, hlr]
    · intro n hn
      simp only [hback1]
      rw [Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩]
      simp only [coeffQ] at hsum ⊢
      rw [hc n hn, ez, Int.cast_add, hsum n hn]
      have hm := (hp n hn).zmod
      rw [ex, ey] at hm
      rw [show ((coeffZ p.simd_units n : ℤ) : MLDSA.Coeff) = ((coeffZ p.simd_units n : ℤ) : ZMod 8380417) from rfl,
        hm, rowMontM, rowMontM, Finset.sum_range_succ]
      push_cast; rfl
    · intro n hn
      simp only [hback1]
      rw [Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩, hc n hn, ez]
      have := hb n hn; have := hpb n hn
      push_cast
      constructor <;> nlinarith
    · intro r' hr'
      simp only [hback1]
      rw [Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hr')]
      exact hro r' hr'
  · rintro j r hj ⟨hlr, hsum, hb, hro⟩
    simp only [matrix.compute_matrix_x_mask_loop0_loop0.body,
      Bridge.Refine.next_of_not_lt j cols (by omega), bind_ok]
    show WP.spec (ok (done r)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, hlr, hsum, hb, hro⟩
  · simp
  · refine ⟨rfl, fun n hn => ?_, fun n hn => ?_, fun _ _ => rfl⟩
    · simp only [coeffQ]; rw [hz n hn]; simp [rowMontM]
    · rw [hz n hn]; simp

/-- The sum of the products of `ŷ` with row `i` of the matrix, modulo `q`. -/
def rowDotM (A Y : Slice Poly) (cols i n : ℕ) : MLDSA.Coeff :=
  ∑ j ∈ Finset.range cols, coeffQ (Y[j]!).simd_units n * coeffQ (A[i * cols + j]!).simd_units n

/-- Barrett reduction of a value below `2^26` fits the inverse NTT. -/
theorem barrett_small' (x : ℤ) (hx : -(2 ^ 26) ≤ x ∧ x ≤ 2 ^ 26) :
    -4268039 ≤ x - 8380417 * ((x + 2 ^ 22) / 2 ^ 23) ∧
      x - 8380417 * ((x + 2 ^ 22) / 2 ^ 23) ≤ 4268039 := by
  omega

/-- After Barrett reduction and the inverse NTT, a value `x` is `16382 · invZ` of it. -/
theorem barrett_coeffQ (x : ℤ) : (((x - 8380417 * ((x + 2 ^ 22) / 2 ^ 23) : ℤ)) : MLDSA.Coeff) = x := by
  have hq0 : ((8380417 : ℤ) : MLDSA.Coeff) = 0 := by decide
  rw [Int.cast_sub, Int.cast_mul, hq0, zero_mul, sub_zero]

/-- **`compute_matrix_x_mask`**: row `r` of the result is `NTT⁻¹(Â ŷ)`. -/
theorem compute_matrix_x_mask_spec (rows cols : Usize) (hcols : cols.val ≤ 7)
    (A Y R : Slice Poly)
    (hAl : rows.val * cols.val ≤ A.length) (hY : cols.val ≤ Y.length) (hR : rows.val ≤ R.length)
    (hA : ∀ r < rows.val, ∀ j < cols.val, ∀ n < 256, 0 ≤ coeffZ (A[r * cols.val + j]!).simd_units n ∧
      coeffZ (A[r * cols.val + j]!).simd_units n < 8380417)
    (hYb : ∀ j < cols.val, Bounded (Y[j]!).simd_units (2 ^ 26))
    (hz : ∀ r < rows.val, ∀ n < 256, coeffZ (R[r]!).simd_units n = 0) :
    matrix.compute_matrix_x_mask portableOps rows cols A Y R
      ⦃ res => res.length = R.length ∧ ∀ r < rows.val, (∀ n < 256,
        coeffQ (res[r]!).simd_units n = 8347681 * invZ (rowDotM A Y cols.val r) n) ∧
        Bounded (res[r]!).simd_units 4211198 ⦄ := by
  unfold matrix.compute_matrix_x_mask matrix.compute_matrix_x_mask_loop0
  apply Bridge.Refine.range_loop_spec _ rows
    (fun i (st : Slice Poly) => st.length = R.length ∧ (∀ r < i, (∀ n < 256,
        coeffQ (st[r]!).simd_units n = 8347681 * invZ (rowDotM A Y cols.val r) n) ∧
        Bounded (st[r]!).simd_units 4211198) ∧ ∀ r, i ≤ r → st[r]! = R[r]!)
  · rintro i st hi ⟨hl, hdone, hrest⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ rows hi
    simp only [matrix.compute_matrix_x_mask_loop0.body, hn]
    have hic : (i.val + 1) * cols.val ≤ rows.val * cols.val := Nat.mul_le_mul_right _ (by omega)
    step with mask_inner_spec cols hcols A Y st i (by omega) hY (by omega)
      (fun j hj n hn => hA i.val hi j hj n hn) hYb
      (fun n hn => by rw [hrest _ le_rfl]; exact hz i.val hi n hn) as ⟨r1, hl1, hs1, hb1, hro1⟩
    step with Slice.index_mut_usize_spec r1 i (by omega) as ⟨x, back, hx, hback⟩
    have ex : x = r1[i.val]! := by rw [hx, getElem!_slice r1 _ (by omega)]
    step with poly_barrett_reduce_spec x (fun n hn => by
      rw [ex]; have := hb1 n hn; have : cols.val * 4321153 ≤ 7 * 4321153 := by omega
      omega) as ⟨y, hy⟩
    step with Slice.index_mut_usize_spec (back y) i (by simp only [hback, Slice.set_length]; omega) as
      ⟨y', back1, hy', hback1⟩
    have ey : y' = y := by
      subst hback; rw [hy', getElem!_slice _ _ (by simp only [Slice.set_length]; omega),
        Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩]
    have hyb : Bounded y'.simd_units 4268039 := fun n hn => by
      rw [ey, hy n hn, ex]
      have := hb1 n hn; have : cols.val * 4321153 ≤ 7 * 4321153 := by omega
      exact barrett_small' _ (by omega)
    step with poly_invert_ntt_montgomery_spec 4268039 y' hyb (by norm_num) (by norm_num) as ⟨z, hz', hzb⟩
    refine ⟨i', back1 z, hi', ?_, ?_, ?_, rfl⟩
    · simp [hback1, hback, hl1]; exact hl
    · intro r hr
      by_cases h : r = i.val
      · subst h
        have hset : (back1 z)[i.val]! = z := by
          rw [hback1, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp only [hback, Slice.set_length]; omega⟩]
        rw [hset]
        refine ⟨fun n hn => ?_, hzb⟩
        rw [hz' n hn]
        have : invZ (coeffQ y'.simd_units) n = invZ (fun m => 8265825 * rowDotM A Y cols.val i.val m) n :=
          invZ_congr (fun m hm => by
            simp only [coeffQ] at hs1 ⊢
            rw [ey, hy m hm, barrett_coeffQ, ex, hs1 m hm, rowMontM, rowDotM, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring) n hn
        rw [this, invZ_smul, ← mul_assoc]
        congr 1
      · have : (back1 z)[r]! = st[r]! := by
          rw [hback1, hback, Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm h),
            Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm h), hro1 r h]
        rw [this]; exact hdone r (by omega)
    · intro r hr
      rw [hback1, hback, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
        Slice.getElem!_Nat_set_ne _ _ _ _ (by omega), hro1 r (by omega)]
      exact hrest r (by omega)
  · rintro i st hi ⟨hl, hdone, -⟩
    simp only [matrix.compute_matrix_x_mask_loop0.body,
      Bridge.Refine.next_of_not_lt i rows (by omega), bind_ok]
    show WP.spec (ok (done st)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, hl, fun r hr => hdone r (by omega)⟩
  · simp
  · exact ⟨rfl, fun _ h => by simp at h, fun _ _ => rfl⟩

/-- **`vector_times_ring_element`**: each polynomial `v_i` (in the NTT domain) becomes
`NTT⁻¹(v_i ĉ)`. -/
theorem vector_times_ring_element_spec (v : Slice Poly) (c : Poly)
    (hv : ∀ i < v.length, Bounded (v[i]!).simd_units (2 ^ 26)) (hc : Bounded c.simd_units (2 ^ 26)) :
    matrix.vector_times_ring_element portableOps v c
      ⦃ res => res.length = v.length ∧ ∀ i < v.length, (∀ n < 256,
        coeffQ (res[i]!).simd_units n =
          8347681 * invZ (fun m => coeffQ (v[i]!).simd_units m * coeffQ c.simd_units m) n) ∧
        Bounded (res[i]!).simd_units 4211198 ⦄ := by
  unfold matrix.vector_times_ring_element matrix.vector_times_ring_element_loop
  apply Bridge.Refine.range_loop_spec _ (Slice.len v)
    (fun i (st : Slice Poly) => st.length = v.length ∧ (∀ r < i, (∀ n < 256,
        coeffQ (st[r]!).simd_units n =
          8347681 * invZ (fun m => coeffQ (v[r]!).simd_units m * coeffQ c.simd_units m) n) ∧
        Bounded (st[r]!).simd_units 4211198) ∧ ∀ r, i ≤ r → st[r]! = v[r]!)
  · rintro i st hi ⟨hl, hdone, hrest⟩
    simp only [Slice.len_val] at hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ (Slice.len v) (by simpa using hi)
    simp only [matrix.vector_times_ring_element_loop.body, hn]
    have hiv : i.val < v.length := by simpa using hi
    step with Slice.index_mut_usize_spec st i (by omega) as ⟨x, back, hx, hback⟩
    have ex : x = v[i.val]! := by rw [hx, getElem!_slice st _ (by omega), hrest _ le_rfl]
    step with ntt_multiply_montgomery_spec as ⟨p, hp⟩
    have hpb : Bounded p.simd_units 6287361 := fun n hn => by
      refine montOf_bound' (hp n hn) ?_
      rw [ex]
      have h1 := hv i.val hiv n hn
      have h2 := hc n hn
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    step with Slice.index_mut_usize_spec (back p) i (by simp only [hback, Slice.set_length]; omega) as
      ⟨p', back1, hp', hback1⟩
    have ep : p' = p := by
      subst hback; rw [hp', getElem!_slice _ _ (by simp only [Slice.set_length]; omega),
        Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩]
    rw [← ep] at hpb
    step with poly_invert_ntt_montgomery_spec 6287361 p' hpb (by norm_num) (by norm_num) as ⟨z, hz, hzb⟩
    refine ⟨i', back1 z, hi', ?_, ?_, ?_, rfl⟩
    · simp [hback1, hback]; exact hl
    · intro r hr
      by_cases h : r = i.val
      · subst h
        have hset : (back1 z)[i.val]! = z := by
          rw [hback1, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp only [hback, Slice.set_length]; omega⟩]
        rw [hset]
        refine ⟨fun n hn => ?_, hzb⟩
        rw [hz n hn]
        have : invZ (coeffQ p'.simd_units) n =
            invZ (fun m => 8265825 * (coeffQ (v[i.val]!).simd_units m * coeffQ c.simd_units m)) n :=
          invZ_congr (fun m hm => by
            have hm' : ((coeffZ p.simd_units m : ℤ) : MLDSA.Coeff) =
                ((coeffZ x.simd_units m * coeffZ c.simd_units m : ℤ) : MLDSA.Coeff) * 8265825 :=
              (hp m hm).zmod
            simp only [coeffQ]
            rw [ep, hm', ex]
            push_cast; ring) n hn
        rw [this, invZ_smul, ← mul_assoc]
        congr 1
      · have : (back1 z)[r]! = st[r]! := by
          rw [hback1, hback, Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm h),
            Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm h)]
        rw [this]; exact hdone r (by omega)
    · intro r hr
      rw [hback1, hback, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
        Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]
      exact hrest r (by omega)
  · rintro i st hi ⟨hl, hdone, -⟩
    simp only [matrix.vector_times_ring_element_loop.body,
      Bridge.Refine.next_of_not_lt i (Slice.len v) (by omega), bind_ok]
    show WP.spec (ok (done st)) _
    rw [WP.spec_ok]
    have hi2 : i.val = v.length := by simpa using hi
    exact ⟨_, rfl, hl, fun r hr => hdone r (by omega)⟩
  · simp
  · exact ⟨rfl, fun _ h => by simp at h, fun _ _ => rfl⟩

/-- **`add_vectors`**: the first `dimension` polynomials are added coefficient by coefficient. -/
theorem add_vectors_spec (dim : Usize) (lhs rhs : Slice Poly) (hl : dim.val ≤ lhs.length)
    (hr : dim.val ≤ rhs.length)
    (hb : ∀ i < dim.val, ∀ n < 256, -2 ^ 31 ≤ coeffZ (lhs[i]!).simd_units n + coeffZ (rhs[i]!).simd_units n ∧
      coeffZ (lhs[i]!).simd_units n + coeffZ (rhs[i]!).simd_units n < 2 ^ 31) :
    matrix.add_vectors portableOps dim lhs rhs
      ⦃ res => res.length = lhs.length ∧ ∀ i < dim.val, ∀ n < 256,
        coeffZ (res[i]!).simd_units n = coeffZ (lhs[i]!).simd_units n + coeffZ (rhs[i]!).simd_units n ⦄ := by
  unfold matrix.add_vectors matrix.add_vectors_loop
  apply Bridge.Refine.range_loop_spec _ dim
    (fun i (st : Slice Poly) => st.length = lhs.length ∧ (∀ r < i, ∀ n < 256,
        coeffZ (st[r]!).simd_units n = coeffZ (lhs[r]!).simd_units n + coeffZ (rhs[r]!).simd_units n) ∧
      ∀ r, i ≤ r → st[r]! = lhs[r]!)
  · rintro i st hi ⟨hlen, hdone, hrest⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ dim hi
    simp only [matrix.add_vectors_loop.body, hn]
    step with Slice.index_mut_usize_spec st i (by omega) as ⟨x, back, hx, hback⟩
    have ex : x = lhs[i.val]! := by rw [hx, getElem!_slice st _ (by omega), hrest _ le_rfl]
    step with Slice.index_usize_spec rhs i (by omega) as ⟨y, hy⟩
    have ey : y = rhs[i.val]! := by rw [hy, getElem!_slice rhs _ (by omega)]
    step with poly_add_spec x y (fun n hn => by rw [ex, ey]; exact hb i.val hi n hn) as ⟨c, hc⟩
    refine ⟨i', back c, hi', ?_, ?_, ?_, rfl⟩
    · simp [hback]; exact hlen
    · intro r hr n hn
      by_cases h : r = i.val
      · subst h
        rw [hback, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩, hc n hn, ex, ey]
      · rw [hback, Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm h)]; exact hdone r (by omega) n hn
    · intro r hr
      rw [hback, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]; exact hrest r (by omega)
  · rintro i st hi ⟨hlen, hdone, -⟩
    simp only [matrix.add_vectors_loop.body, Bridge.Refine.next_of_not_lt i dim (by omega), bind_ok]
    show WP.spec (ok (done st)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, hlen, fun r hr => hdone r (by omega)⟩
  · simp
  · exact ⟨rfl, fun _ h => by simp at h, fun _ _ => rfl⟩

/-- **`subtract_vectors`**: the first `dimension` polynomials are subtracted coefficient by
coefficient. -/
theorem subtract_vectors_spec (dim : Usize) (lhs rhs : Slice Poly) (hl : dim.val ≤ lhs.length)
    (hr : dim.val ≤ rhs.length)
    (hb : ∀ i < dim.val, ∀ n < 256, -2 ^ 31 ≤ coeffZ (lhs[i]!).simd_units n - coeffZ (rhs[i]!).simd_units n ∧
      coeffZ (lhs[i]!).simd_units n - coeffZ (rhs[i]!).simd_units n < 2 ^ 31) :
    matrix.subtract_vectors portableOps dim lhs rhs
      ⦃ res => res.length = lhs.length ∧ ∀ i < dim.val, ∀ n < 256,
        coeffZ (res[i]!).simd_units n = coeffZ (lhs[i]!).simd_units n - coeffZ (rhs[i]!).simd_units n ⦄ := by
  unfold matrix.subtract_vectors matrix.subtract_vectors_loop
  apply Bridge.Refine.range_loop_spec _ dim
    (fun i (st : Slice Poly) => st.length = lhs.length ∧ (∀ r < i, ∀ n < 256,
        coeffZ (st[r]!).simd_units n = coeffZ (lhs[r]!).simd_units n - coeffZ (rhs[r]!).simd_units n) ∧
      ∀ r, i ≤ r → st[r]! = lhs[r]!)
  · rintro i st hi ⟨hlen, hdone, hrest⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ dim hi
    simp only [matrix.subtract_vectors_loop.body, hn]
    step with Slice.index_mut_usize_spec st i (by omega) as ⟨x, back, hx, hback⟩
    have ex : x = lhs[i.val]! := by rw [hx, getElem!_slice st _ (by omega), hrest _ le_rfl]
    step with Slice.index_usize_spec rhs i (by omega) as ⟨y, hy⟩
    have ey : y = rhs[i.val]! := by rw [hy, getElem!_slice rhs _ (by omega)]
    step with poly_subtract_spec x y (fun n hn => by rw [ex, ey]; exact hb i.val hi n hn) as ⟨c, hc⟩
    refine ⟨i', back c, hi', ?_, ?_, ?_, rfl⟩
    · simp [hback]; exact hlen
    · intro r hr n hn
      by_cases h : r = i.val
      · subst h
        rw [hback, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩, hc n hn, ex, ey]
      · rw [hback, Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm h)]; exact hdone r (by omega) n hn
    · intro r hr
      rw [hback, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]; exact hrest r (by omega)
  · rintro i st hi ⟨hlen, hdone, -⟩
    simp only [matrix.subtract_vectors_loop.body, Bridge.Refine.next_of_not_lt i dim (by omega), bind_ok]
    show WP.spec (ok (done st)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, hlen, fun r hr => hdone r (by omega)⟩
  · simp
  · exact ⟨rfl, fun _ h => by simp at h, fun _ _ => rfl⟩

/-- The zero polynomial has zero coefficients. -/
theorem poly_zero_coeff_spec :
    polynomial.PolynomialRingElement.zero portableOps ⦃ z => ∀ n < 256, coeffZ z.simd_units n = 0 ⦄ := by
  unfold polynomial.PolynomialRingElement.zero
  simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.zero,
    simd.portable.vector_type.zero, bind_ok, WP.spec_ok]
  intro n hn
  have h1 : n / 8 < 32 := by omega
  have h2 : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  simp only [coeffZ, lane, Std.Array.getElem!_Nat_eq, Std.Array.repeat_val]
  rw [show (32#usize).val = 32 from rfl,
    getElem!_pos (List.replicate 32 _) (n / 8) (by rw [List.length_replicate]; exact h1),
    List.getElem_replicate]
  simp only [Std.Array.repeat_val]
  rw [show (8#usize).val = 8 from rfl,
    getElem!_pos (List.replicate 8 _) (n % 8) (by rw [List.length_replicate]; exact h2),
    List.getElem_replicate]
  rfl

/-- The inner loop of `compute_w_approx`: the Montgomery products of row `i` with `ẑ`. -/
theorem wapprox_inner_spec (cols : Usize) (hcols : cols.val ≤ 7) (A Z : Slice Poly) (i : Usize)
    (hi : (i.val + 1) * cols.val ≤ A.length) (hZ : cols.val ≤ Z.length) (acc : Poly)
    (hA : ∀ j < cols.val, ∀ n < 256, 0 ≤ coeffZ (A[i.val * cols.val + j]!).simd_units n ∧
      coeffZ (A[i.val * cols.val + j]!).simd_units n < 8380417)
    (hZb : ∀ j < cols.val, Bounded (Z[j]!).simd_units (2 ^ 26))
    (hz : ∀ n < 256, coeffZ acc.simd_units n = 0) :
    matrix.compute_w_approx_loop0_loop0 portableOps ⟨0#usize, cols⟩ cols A Z i acc
      ⦃ res => (∀ n < 256, coeffQ res.simd_units n = rowMont A Z cols.val i.val cols.val n) ∧
        Bounded res.simd_units (cols.val * 4321153) ⦄ := by
  unfold matrix.compute_w_approx_loop0_loop0
  apply Bridge.Refine.range_loop_spec _ cols
    (fun j (st : Poly) => (∀ n < 256, coeffQ st.simd_units n = rowMont A Z cols.val i.val j n) ∧
      Bounded st.simd_units (j * 4321153))
  · rintro j r hj ⟨hsum, hb⟩
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ cols hj
    simp only [matrix.compute_w_approx_loop0_loop0.body, hn]
    have hij : i.val * cols.val + j.val < A.length := by
      have : i.val * cols.val + cols.val = (i.val + 1) * cols.val := by ring
      omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with Slice.index_usize_spec A i2 (by rw [hi2, hi1]; exact hij) as ⟨x, hx⟩
    step with Slice.index_usize_spec Z j (by omega) as ⟨y, hy⟩
    step with ntt_multiply_montgomery_spec as ⟨p, hp⟩
    have ex : x = A[i.val * cols.val + j.val]! := by rw [hx, getElem!_slice A _ (by omega), hi2, hi1]
    have ey : y = Z[j.val]! := by rw [hy, getElem!_slice Z _ (by omega)]
    have hpb : ∀ n < 256, -4321153 ≤ coeffZ p.simd_units n ∧ coeffZ p.simd_units n ≤ 4321153 := by
      intro n hn
      refine montOf_bound (hp n hn) ?_
      rw [ex, ey]
      have h1 := hA j.val hj n hn
      have h2 := hZb j.val hj n hn
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    step with poly_add_spec r p (fun n hn => by
      have := hb n hn; have := hpb n hn; constructor <;> nlinarith) as ⟨c, hc⟩
    refine ⟨j', c, hj', ?_, ?_, rfl⟩
    · intro n hn
      simp only [coeffQ] at hsum ⊢
      rw [hc n hn, Int.cast_add, hsum n hn]
      have hm := (hp n hn).zmod
      rw [ex, ey] at hm
      rw [show ((coeffZ p.simd_units n : ℤ) : MLDSA.Coeff) = ((coeffZ p.simd_units n : ℤ) : ZMod 8380417) from rfl,
        hm, rowMont, rowMont, Finset.sum_range_succ]
      push_cast; rfl
    · intro n hn
      rw [hc n hn]
      have := hb n hn; have := hpb n hn
      push_cast
      constructor <;> nlinarith
  · rintro j r hj ⟨hsum, hb⟩
    simp only [matrix.compute_w_approx_loop0_loop0.body,
      Bridge.Refine.next_of_not_lt j cols (by omega), bind_ok]
    show WP.spec (ok (done r)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, hsum, hb⟩
  · simp
  · refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · simp only [coeffQ]; rw [hz n hn]; simp [rowMont]
    · rw [hz n hn]; simp

/-- Reading a slice where it was just set. -/
theorem set_get (s : Slice Poly) (i : Usize) (x : Poly) (h : i.val < s.length) :
    (s.set i x)[i.val]! = x := Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, h⟩

/-- Reading a slice elsewhere than where it was set. -/
theorem set_get_ne (s : Slice Poly) (i : Usize) (x : Poly) (r : ℕ) (h : r ≠ i.val) :
    (s.set i x)[r]! = s[r]! := Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm h)

/-- `t₁ · 2^13` reduced: within `2^22` and equal to `t₁ · 2^13` modulo `q`. -/
theorem shift13_bound (x : ℤ) (hx : 0 ≤ x ∧ x < 2 ^ 10) :
    -4194304 ≤ x * 2 ^ 13 - 8380417 * ((x * 2 ^ 13 + 2 ^ 22) / 2 ^ 23) ∧
      x * 2 ^ 13 - 8380417 * ((x * 2 ^ 13 + 2 ^ 22) / 2 ^ 23) ≤ 4194304 := by
  omega

/-- The body of the rows of `w'_approx`: row `r` is `NTT⁻¹(Â ẑ - ĉ NTT(t₁ 2^13))`. -/
def wApproxRow (A Z T1 : Slice Poly) (C : Poly) (cols r n : ℕ) : MLDSA.Coeff :=
  8347681 * invZ (fun m => rowDot A Z cols r m -
    nttZ (fun m' => coeffQ (T1[r]!).simd_units m' * 8192) m * coeffQ C.simd_units m) n

/-- **`compute_w_approx`**: row `r` of the result is `NTT⁻¹(Â ẑ - ĉ NTT(t₁ 2^13))`. -/
theorem compute_w_approx_spec (rows cols : Usize) (hcols : cols.val ≤ 7)
    (A Z : Slice Poly) (C : Poly) (T1 : Slice Poly)
    (hAl : rows.val * cols.val ≤ A.length) (hZ : cols.val ≤ Z.length) (hT : rows.val ≤ T1.length)
    (hA : ∀ r < rows.val, ∀ j < cols.val, ∀ n < 256, 0 ≤ coeffZ (A[r * cols.val + j]!).simd_units n ∧
      coeffZ (A[r * cols.val + j]!).simd_units n < 8380417)
    (hZb : ∀ j < cols.val, Bounded (Z[j]!).simd_units (2 ^ 26))
    (hC : Bounded C.simd_units (2 ^ 26))
    (hT1 : ∀ r < rows.val, ∀ n < 256, 0 ≤ coeffZ (T1[r]!).simd_units n ∧ coeffZ (T1[r]!).simd_units n < 2 ^ 10) :
    matrix.compute_w_approx portableOps rows cols A Z C T1
      ⦃ res => res.length = T1.length ∧ ∀ r < rows.val, (∀ n < 256,
        coeffQ (res[r]!).simd_units n = wApproxRow A Z T1 C cols.val r n) ∧
        Bounded (res[r]!).simd_units 4211198 ⦄ := by
  unfold matrix.compute_w_approx matrix.compute_w_approx_loop0
  apply Bridge.Refine.range_loop_spec _ rows
    (fun i (st : Slice Poly) => st.length = T1.length ∧ (∀ r < i, (∀ n < 256,
        coeffQ (st[r]!).simd_units n = wApproxRow A Z T1 C cols.val r n) ∧
        Bounded (st[r]!).simd_units 4211198) ∧ ∀ r, i ≤ r → st[r]! = T1[r]!)
  · rintro i st hi ⟨hl, hdone, hrest⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ rows hi
    simp only [matrix.compute_w_approx_loop0.body, hn]
    have hic : (i.val + 1) * cols.val ≤ rows.val * cols.val := Nat.mul_le_mul_right _ (by omega)
    have hil : i.val < st.length := by omega
    step with poly_zero_coeff_spec as ⟨z0, hz0⟩
    step with wapprox_inner_spec cols hcols A Z i (by omega) hZ z0 (fun j hj n hn => hA i.val hi j hj n hn)
      hZb hz0 as ⟨w, hw, hwb⟩
    step with Slice.index_mut_usize_spec st i hil as ⟨x0, back, hx0, hback⟩
    have ex0 : x0 = T1[i.val]! := by rw [hx0, getElem!_slice st _ hil, hrest _ le_rfl]
    step with poly_shift_left_then_reduce_spec x0 (fun n hn => by rw [ex0]; exact hT1 i.val hi n hn) as
      ⟨v, hv⟩
    have hvb : Bounded v.simd_units 4194304 := fun n hn => by
      rw [hv n hn, ex0]; exact shift13_bound _ (hT1 i.val hi n hn)
    subst hback
    step with Slice.index_mut_usize_spec (st.set i v) i (by simpa using hil) as ⟨x1, back1, hx1, hback1⟩
    have ex1 : x1 = v := by rw [hx1, getElem!_slice _ _ (by simpa using hil), set_get _ _ _ hil]
    rw [ex1]
    step with poly_ntt_spec 4194304 v hvb (by norm_num) as ⟨u, hu, hub⟩
    subst hback1
    step with Slice.index_mut_usize_spec ((st.set i v).set i u) i (by simpa using hil) as
      ⟨x2, back2, hx2, hback2⟩
    have ex2 : x2 = u := by rw [hx2, getElem!_slice _ _ (by simpa using hil), set_get _ _ _ (by simpa using hil)]
    rw [ex2]
    step with ntt_multiply_montgomery_spec as ⟨p, hp⟩
    have hpb : Bounded p.simd_units 6287361 := fun n hn => by
      refine montOf_bound' (hp n hn) ?_
      have h1 := hub n hn
      have h2 := hC n hn
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    subst hback2
    step with Slice.index_usize_spec (((st.set i v).set i u).set i p) i (by simpa using hil) as ⟨x3, hx3⟩
    have ex3 : x3 = p := by rw [hx3, getElem!_slice _ _ (by simpa using hil), set_get _ _ _ (by simpa using hil)]
    rw [ex3]
    step with poly_subtract_spec w p (fun n hn => by
      have := hwb n hn; have := hpb n hn; have : cols.val * 4321153 ≤ 7 * 4321153 := by omega
      constructor <;> omega) as ⟨d, hd⟩
    step with Slice.update_spec (((st.set i v).set i u).set i p) i d (by simpa using hil) as ⟨t14, ht14⟩
    subst ht14
    have hil' : ∀ (s : Slice Poly), s.length = st.length → i.val < s.length := fun s h => by omega
    step with Slice.index_mut_usize_spec ((((st.set i v).set i u).set i p).set i d) i
      (hil' _ (by simp)) as ⟨x4, back3, hx4, hback3⟩
    have ex4 : x4 = d := by rw [hx4, getElem!_slice _ _ (hil' _ (by simp)), set_get _ _ _ (hil' _ (by simp))]
    rw [ex4]
    have hdb : ∀ n < 256, -(2 ^ 26) ≤ coeffZ d.simd_units n ∧ coeffZ d.simd_units n ≤ 2 ^ 26 := by
      intro n hn
      rw [hd n hn]
      have := hwb n hn; have := hpb n hn; have : cols.val * 4321153 ≤ 7 * 4321153 := by omega
      constructor <;> omega
    step with poly_barrett_reduce_spec d (fun n hn => by have := hdb n hn; omega) as ⟨e, he⟩
    subst hback3
    step with Slice.index_mut_usize_spec (((((st.set i v).set i u).set i p).set i d).set i e) i
      (hil' _ (by simp)) as ⟨x5, back4, hx5, hback4⟩
    have ex5 : x5 = e := by rw [hx5, getElem!_slice _ _ (hil' _ (by simp)), set_get _ _ _ (hil' _ (by simp))]
    have heb : Bounded x5.simd_units 4268039 := fun n hn => by
      rw [ex5, he n hn]; exact barrett_small' _ (hdb n hn)
    step with poly_invert_ntt_montgomery_spec 4268039 x5 heb (by norm_num) (by norm_num) as ⟨f, hf, hfb⟩
    subst hback4
    refine ⟨i', _, hi', ?_, ?_, ?_, rfl⟩
    · simp; exact hl
    · intro r hr
      by_cases h : r = i.val
      · subst h
        rw [set_get _ _ _ (hil' _ (by simp))]
        refine ⟨fun n hn => ?_, hfb⟩
        rw [hf n hn, wApproxRow]
        have : invZ (coeffQ x5.simd_units) n = invZ (fun m => 8265825 * (rowDot A Z cols.val i.val m -
            nttZ (fun m' => coeffQ (T1[i.val]!).simd_units m' * 8192) m * coeffQ C.simd_units m)) n :=
          invZ_congr (fun m hm => by
            have hm' : ((coeffZ p.simd_units m : ℤ) : MLDSA.Coeff) =
                ((coeffZ u.simd_units m * coeffZ C.simd_units m : ℤ) : MLDSA.Coeff) * 8265825 :=
              (hp m hm).zmod
            have hum : ((coeffZ u.simd_units m : ℤ) : MLDSA.Coeff) =
                nttZ (fun m' => coeffQ (T1[i.val]!).simd_units m' * 8192) m := by
              rw [show ((coeffZ u.simd_units m : ℤ) : MLDSA.Coeff) = coeffQ u.simd_units m from rfl, hu m hm]
              refine nttZ_congr (fun m' hm' => ?_) m hm
              simp only [coeffQ]
              rw [hv m' hm', barrett_coeffQ, ex0]; push_cast; ring
            have hwm := hw m hm
            simp only [coeffQ] at hwm ⊢
            rw [ex5, he m hm, barrett_coeffQ, hd m hm, Int.cast_sub, hwm, hm', Int.cast_mul, hum,
              rowMont, ← Finset.sum_mul, rowDot]
            simp only [coeffQ]; ring) n hn
        rw [this, invZ_smul, ← mul_assoc]
        congr 1
      · rw [set_get_ne _ _ _ _ h, set_get_ne _ _ _ _ h, set_get_ne _ _ _ _ h, set_get_ne _ _ _ _ h,
          set_get_ne _ _ _ _ h, set_get_ne _ _ _ _ h]
        exact hdone r (by omega)
    · intro r hr
      have h : r ≠ i.val := by omega
      rw [set_get_ne _ _ _ _ h, set_get_ne _ _ _ _ h, set_get_ne _ _ _ _ h, set_get_ne _ _ _ _ h,
        set_get_ne _ _ _ _ h, set_get_ne _ _ _ _ h]
      exact hrest r (by omega)
  · rintro i st hi ⟨hl, hdone, -⟩
    simp only [matrix.compute_w_approx_loop0.body,
      Bridge.Refine.next_of_not_lt i rows (by omega), bind_ok]
    show WP.spec (ok (done st)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, hl, fun r hr => hdone r (by omega)⟩
  · simp
  · exact ⟨rfl, fun _ h => by simp at h, fun _ _ => rfl⟩

end Bridge.MlDsa
