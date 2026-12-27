module

public import LatticeCrypto.MLKEM.Concrete.NTT
import all LatticeCrypto.MLKEM.Concrete.NTT

/-!
# The model's NTT, coefficient by coefficient

VCVio defines the NTT of FIPS 203 (Algorithm 9) as seven layers of butterflies. This file states each
layer as a function of the coefficients, `fwdLayer`, in the form the translated code computes it.
-/

@[expose] public section

open MLKEM MLKEM.Concrete LatticeCrypto.NTTCert

namespace Bridge.MlKem

/-- The twiddle of group `g` in layer `s`: `ζ^BitRev₇(2^s + g)`. -/
def twiddle (s g : ℕ) : Coeff := zeta ^ bitRev7 (2 ^ s + g)

/-- Layer `s` of the forward NTT (Algorithm 9), on coefficients: butterflies of length
`len = 2^(7-s)` in groups of `2 len`. -/
def fwdLayer (s : ℕ) (a : ℕ → Coeff) (n : ℕ) : Coeff :=
  if n % (2 * 2 ^ (7 - s)) < 2 ^ (7 - s) then
    a n + twiddle s (n / (2 * 2 ^ (7 - s))) * a (n + 2 ^ (7 - s))
  else a (n - 2 ^ (7 - s)) - twiddle s (n / (2 * 2 ^ (7 - s))) * a n

private theorem coeffAt_nttStage (s : Fin 7) (a : Fin polyBackend.degree → Coeff) (n : ℕ)
    (hn : n < 256) : coeffAt ((nttStage s).forward a) n = fwdLayer s.val (coeffAt a) n := by
  obtain ⟨s, hs⟩ := s
  have hlen : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by
    interval_cases s <;> norm_num
  have hpos : 0 < 2 * 2 ^ (7 - s) := by positivity
  have hg : n / (2 * 2 ^ (7 - s)) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul hpos, hlen]; exact hn
  have hdec := Nat.div_add_mod n (2 * 2 ^ (7 - s))
  have htw : twiddle s (n / (2 * 2 ^ (7 - s))) = getZ zetaArray (2 ^ s + n / (2 * 2 ^ (7 - s))) := by
    rw [getZ_zetaArray _ (by have : 2 ^ s ≤ 64 := by interval_cases s <;> norm_num
                             omega)]
    rfl
  unfold nttStage ctStage butterflyStage
  unfold fwdLayer
  split_ifs with hr
  · have := coeffAt_forwardStage_ctLayout_left (R := Coeff) (len := 2 ^ (7 - s))
      ((ctLayer_shape 8 (Fin.castLE (by decide) ⟨s, hs⟩)).trans degree_eq)
      (fun g => getZ zetaArray (2 ^ s + g.val)) a ⟨_, hg⟩ hr
    simp only [Fin.val_mk] at this hr ⊢
    rw [show n / (2 * 2 ^ (7 - s)) * (2 * 2 ^ (7 - s)) + n % (2 * 2 ^ (7 - s)) = n by
        rw [Nat.mul_comm]; exact hdec,
      show n / (2 * 2 ^ (7 - s)) * (2 * 2 ^ (7 - s)) + 2 ^ (7 - s) + n % (2 * 2 ^ (7 - s)) =
        n + 2 ^ (7 - s) by rw [Nat.mul_comm]; omega] at this
    rw [htw]; exact this
  · have hr' : n % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s) < 2 ^ (7 - s) := by
      have := Nat.mod_lt n hpos; omega
    have := coeffAt_forwardStage_ctLayout_right (R := Coeff) (len := 2 ^ (7 - s))
      ((ctLayer_shape 8 (Fin.castLE (by decide) ⟨s, hs⟩)).trans degree_eq)
      (fun g => getZ zetaArray (2 ^ s + g.val)) a ⟨_, hg⟩ hr'
    simp only [Fin.val_mk] at this hr ⊢
    rw [show n / (2 * 2 ^ (7 - s)) * (2 * 2 ^ (7 - s)) + 2 ^ (7 - s) +
        (n % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s)) = n by rw [Nat.mul_comm]; omega,
      show n / (2 * 2 ^ (7 - s)) * (2 * 2 ^ (7 - s)) + (n % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s)) =
        n - 2 ^ (7 - s) by rw [Nat.mul_comm]; omega] at this
    rw [htw]; exact this

/-- `fwdLayer s a n` for `n < 256` reads `a` only below 256. -/
theorem fwdLayer_congr (s : ℕ) (hs : s < 7) {a b : ℕ → Coeff} (h : ∀ m < 256, a m = b m) {n : ℕ}
    (hn : n < 256) : fwdLayer s a n = fwdLayer s b n := by
  have hlen : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by interval_cases s <;> norm_num
  have hpos : 0 < 2 * 2 ^ (7 - s) := by positivity
  have hm := Nat.mod_lt n hpos
  have hdec := Nat.div_add_mod n (2 * 2 ^ (7 - s))
  have hg : n / (2 * 2 ^ (7 - s)) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul hpos, hlen]; exact hn
  have hg' : (n / (2 * 2 ^ (7 - s)) + 1) * (2 * 2 ^ (7 - s)) ≤ 256 := by
    rw [← hlen]; exact Nat.mul_le_mul_right _ hg
  unfold fwdLayer
  split_ifs with hr
  · rw [h n hn, h (n + 2 ^ (7 - s)) (by rw [Nat.add_mul] at hg'; rw [Nat.mul_comm] at hdec; omega)]
  · rw [h n hn, h (n - 2 ^ (7 - s)) (by omega)]

/-- The seven forward layers, on coefficients. -/
def nttZ (a : ℕ → Coeff) : ℕ → Coeff :=
  fwdLayer 6 (fwdLayer 5 (fwdLayer 4 (fwdLayer 3 (fwdLayer 2 (fwdLayer 1 (fwdLayer 0 a))))))

private theorem coeffAt_nttCoeffs (a : Fin polyBackend.degree → Coeff) (n : ℕ) (hn : n < 256) :
    coeffAt (nttCoeffs a) n = nttZ (coeffAt a) n := by
  have step : ∀ (s : Fin 7) (b : Fin polyBackend.degree → Coeff) (c : ℕ → Coeff),
      (∀ m < 256, coeffAt b m = c m) →
        ∀ m < 256, coeffAt ((nttStage s).forward b) m = fwdLayer s.val c m := by
    intro s b c h m hm
    rw [coeffAt_nttStage s b m hm]
    exact fwdLayer_congr s.val s.isLt h hm
  have h0 : ∀ m < 256, coeffAt a m = coeffAt a m := fun _ _ => rfl
  have h1 := step 0 _ _ h0
  have h2 := step 1 _ _ h1
  have h3 := step 2 _ _ h2
  have h4 := step 3 _ _ h3
  have h5 := step 4 _ _ h4
  have h6 := step 5 _ _ h5
  have h7 := step 6 _ _ h6
  exact h7 n hn

/-- **The model's NTT, coefficient by coefficient**: coefficient `i` of `ntt f` is `nttZ` of the
coefficients of `f`. -/
theorem ntt_coeff (f : Rq) (i : Fin polyBackend.degree) :
    polyBackend.coeff (ntt f).coeffs i = nttZ (coeffAt (polyBackend.coeff f)) i := by
  rw [ntt_eq]
  have := coeffAt_nttCoeffs (polyBackend.coeff f) i.val i.isLt
  rw [coeffAt_fin] at this
  rw [← this]
  simp [applyCoeffTransform]

/-! ## The inverse NTT -/

/-- The twiddle of group `g` in inverse layer `s`: `-ζ^BitRev₇(2^(s+1) - 1 - g)`. -/
def invTwiddle (s g : ℕ) : Coeff := -zeta ^ bitRev7 (2 ^ (s + 1) - 1 - g)

/-- Layer `s` of the inverse NTT (Algorithm 10), on coefficients. -/
def invLayer (s : ℕ) (a : ℕ → Coeff) (n : ℕ) : Coeff :=
  if n % (2 * 2 ^ (7 - s)) < 2 ^ (7 - s) then a n + a (n + 2 ^ (7 - s))
  else invTwiddle s (n / (2 * 2 ^ (7 - s))) * (a (n - 2 ^ (7 - s)) - a n)

private theorem coeffAt_nttStage_inverse (s : Fin 7) (a : Fin polyBackend.degree → Coeff) (n : ℕ)
    (hn : n < 256) : coeffAt ((nttStage s).inverse a) n = invLayer s.val (coeffAt a) n := by
  obtain ⟨s, hs⟩ := s
  have hlen : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by
    interval_cases s <;> norm_num
  have hpos : 0 < 2 * 2 ^ (7 - s) := by positivity
  have hg : n / (2 * 2 ^ (7 - s)) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul hpos, hlen]; exact hn
  have hdec := Nat.div_add_mod n (2 * 2 ^ (7 - s))
  have htw : invTwiddle s (n / (2 * 2 ^ (7 - s))) =
      -getZ zetaArray (2 ^ (s + 1) - 1 - n / (2 * 2 ^ (7 - s))) := by
    have hb : 2 ^ (s + 1) - 1 - n / (2 * 2 ^ (7 - s)) < 128 := by
      have h64 : 2 ^ (s + 1) ≤ 128 := by interval_cases s <;> norm_num
      generalize 2 ^ (s + 1) = P at *
      generalize n / (2 * 2 ^ (7 - s)) = G at *
      omega
    rw [getZ_zetaArray _ hb]
    rfl
  unfold nttStage ctStage butterflyStage
  unfold invLayer
  split_ifs with hr
  · have := coeffAt_inverseStage_ctLayout_left (R := Coeff) (len := 2 ^ (7 - s))
      ((ctLayer_shape 8 (Fin.castLE (by decide) ⟨s, hs⟩)).trans degree_eq)
      (fun g => -getZ zetaArray (2 ^ (s + 1) - 1 - g.val)) a ⟨_, hg⟩ hr
    simp only [Fin.val_mk] at this hr ⊢
    rw [show n / (2 * 2 ^ (7 - s)) * (2 * 2 ^ (7 - s)) + n % (2 * 2 ^ (7 - s)) = n by
        rw [Nat.mul_comm]; exact hdec,
      show n / (2 * 2 ^ (7 - s)) * (2 * 2 ^ (7 - s)) + 2 ^ (7 - s) + n % (2 * 2 ^ (7 - s)) =
        n + 2 ^ (7 - s) by rw [Nat.mul_comm]; omega] at this
    exact this
  · have hr' : n % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s) < 2 ^ (7 - s) := by
      have := Nat.mod_lt n hpos; omega
    have := coeffAt_inverseStage_ctLayout_right (R := Coeff) (len := 2 ^ (7 - s))
      ((ctLayer_shape 8 (Fin.castLE (by decide) ⟨s, hs⟩)).trans degree_eq)
      (fun g => -getZ zetaArray (2 ^ (s + 1) - 1 - g.val)) a ⟨_, hg⟩ hr'
    simp only [Fin.val_mk] at this hr ⊢
    rw [show n / (2 * 2 ^ (7 - s)) * (2 * 2 ^ (7 - s)) + 2 ^ (7 - s) +
        (n % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s)) = n by rw [Nat.mul_comm]; omega,
      show n / (2 * 2 ^ (7 - s)) * (2 * 2 ^ (7 - s)) + (n % (2 * 2 ^ (7 - s)) - 2 ^ (7 - s)) =
        n - 2 ^ (7 - s) by rw [Nat.mul_comm]; omega] at this
    rw [htw]; exact this

/-- `invLayer s a n` for `n < 256` reads `a` only below 256. -/
theorem invLayer_congr (s : ℕ) (hs : s < 7) {a b : ℕ → Coeff} (h : ∀ m < 256, a m = b m) {n : ℕ}
    (hn : n < 256) : invLayer s a n = invLayer s b n := by
  have hlen : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by interval_cases s <;> norm_num
  have hpos : 0 < 2 * 2 ^ (7 - s) := by positivity
  have hm := Nat.mod_lt n hpos
  have hdec := Nat.div_add_mod n (2 * 2 ^ (7 - s))
  have hg : n / (2 * 2 ^ (7 - s)) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul hpos, hlen]; exact hn
  have hg' : (n / (2 * 2 ^ (7 - s)) + 1) * (2 * 2 ^ (7 - s)) ≤ 256 := by
    rw [← hlen]; exact Nat.mul_le_mul_right _ hg
  unfold invLayer
  split_ifs with hr
  · rw [h n hn, h (n + 2 ^ (7 - s)) (by rw [Nat.add_mul] at hg'; rw [Nat.mul_comm] at hdec; omega)]
  · rw [h n hn, h (n - 2 ^ (7 - s)) (by omega)]

/-- The seven inverse layers, on coefficients, before the scaling by `128⁻¹`. -/
def invZ (a : ℕ → Coeff) : ℕ → Coeff :=
  invLayer 0 (invLayer 1 (invLayer 2 (invLayer 3 (invLayer 4 (invLayer 5 (invLayer 6 a))))))

/-- **The model's inverse NTT, coefficient by coefficient**: `3303 = 128⁻¹` times `invZ`. -/
theorem invNTT_coeff (fHat : Tq) (i : Fin polyBackend.degree) :
    polyBackend.coeff (invNTT fHat) i = 3303 * invZ (coeffAt (polyBackend.coeff fHat.coeffs)) i := by
  have step : ∀ (s : Fin 7) (b : Fin polyBackend.degree → Coeff) (c : ℕ → Coeff),
      (∀ m < 256, coeffAt b m = c m) →
        ∀ m < 256, coeffAt ((nttStage s).inverse b) m = invLayer s.val c m := by
    intro s b c h m hm
    rw [coeffAt_nttStage_inverse s b m hm]
    exact invLayer_congr s.val s.isLt h hm
  have h0 : ∀ m < 256, coeffAt (polyBackend.coeff fHat.coeffs) m =
      coeffAt (polyBackend.coeff fHat.coeffs) m := fun _ _ => rfl
  have h1 := step 6 _ _ h0
  have h2 := step 5 _ _ h1
  have h3 := step 4 _ _ h2
  have h4 := step 3 _ _ h3
  have h5 := step 2 _ _ h4
  have h6 := step 1 _ _ h5
  have h7 := step 0 _ _ h6
  have := h7 i.val i.isLt
  rw [coeffAt_fin] at this
  rw [invNTT_eq]
  simp only [applyCoeffTransform, invNTTCoeffs]
  simp [scaleCoeffs, nInv]
  congr 1

/-! ## Multiplication in the NTT domain -/

/-- Coefficient `n` of the product in the NTT domain (FIPS 203 Algorithms 11 and 12): pair
`n / 2` is multiplied in `ℤ_q[X]/(X² - γ)` with `γ = ±ζ^BitRev₇(64 + n / 4)`. -/
def mulZ (a b : ℕ → Coeff) (n : ℕ) : Coeff :=
  let gamma := if (n / 2) % 2 = 0 then zeta ^ bitRev7 (64 + n / 4) else -zeta ^ bitRev7 (64 + n / 4)
  if n % 2 = 0 then a (n / 2 * 2) * b (n / 2 * 2) + a (n / 2 * 2 + 1) * b (n / 2 * 2 + 1) * gamma
  else a (n / 2 * 2) * b (n / 2 * 2 + 1) + a (n / 2 * 2 + 1) * b (n / 2 * 2)

/-- **The model's product in the NTT domain, coefficient by coefficient.** -/
theorem multiplyNTTs_coeff (f g : Tq) (i : Fin polyBackend.degree) :
    polyBackend.coeff (multiplyNTTs f g).coeffs i =
      mulZ (coeffAt (polyBackend.coeff f.coeffs)) (coeffAt (polyBackend.coeff g.coeffs)) i := by
  have hi : i.val < 256 := i.isLt
  have hb0 : i.val / 2 * 2 < 256 := by omega
  have hb1 : i.val / 2 * 2 + 1 < 256 := by omega
  have hz : i.val / 4 + 64 < 128 := by omega
  have c0 := fun (h : Fin polyBackend.degree → Coeff) => coeffAt_fin h ⟨_, hb0⟩
  have c1 := fun (h : Fin polyBackend.degree → Coeff) => coeffAt_fin h ⟨_, hb1⟩
  simp only at c0 c1
  unfold multiplyNTTs mulZ
  rw [c0, c0, c1, c1]
  change (Vector.ofFn _).get i = _
  rw [Vector.get_ofFn]
  simp only
  rw [getZ_toArray f hb0 rfl, getZ_toArray f hb1 rfl, getZ_toArray g hb0 rfl,
    getZ_toArray g hb1 rfl, getZ_zetaArray _ (by omega), baseCaseMultiply_eq]
  simp only [beq_iff_eq]
