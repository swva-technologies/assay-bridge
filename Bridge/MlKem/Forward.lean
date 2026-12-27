module

public import Bridge.MlKem.Poly
import Mathlib.Tactic.IntervalCases
import all LatticeCrypto.MLKEM.Concrete.NTT

/-!
# The forward NTT of `libcrux-ml-kem`

The layers proved in `Bridge.MlKem.Poly` compose to the model's NTT (`nttZ`) modulo `q`. Each
Montgomery butterfly multiplies by a twiddle stored times `2^16` and reduces by `2^-16`, so the
two factors cancel; the bounds grow by at most 2497 per layer and never reach the `i16` limits.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLKEM MLKEM.Concrete

namespace Bridge.MlKem
open libcrux_ml_kem

/-- A Montgomery product with a stored twiddle is the product with the twiddle, modulo `q`. -/
theorem montRed_twiddle {x : ℤ} {k : ℕ} (hk : k < 128) (hx1 : -32768 ≤ x) (hx2 : x ≤ 32768) :
    (montRed (x * zetaZ k) : Coeff) = zeta ^ bitRev7 k * x := by
  obtain ⟨hz1, hz2⟩ := zetaZ_bound hk
  have h1 : x * zetaZ k ≤ 2 ^ 30 := by nlinarith
  have h2 : -(2 ^ 30) ≤ x * zetaZ k := by nlinarith
  have h : ((montRed (x * zetaZ k) : ℤ) : Coeff) = ((x * zetaZ k : ℤ) : Coeff) * 169 :=
    montRed_zmod _ h2 h1
  rw [h, ← zetaZ_zmod hk]
  push_cast; ring

/-- Every lane of every vector lies in `[-B, B]`. -/
def VBound (re : Poly) (B : ℤ) : Prop := ∀ r < 16, ∀ l < 16, -B ≤ vecZ re r l ∧ vecZ re r l ≤ B

theorem VBound.mono {re : Poly} {B C : ℤ} (h : VBound re B) (hBC : B ≤ C) : VBound re C :=
  fun r hr l hl => ⟨by linarith [(h r hr l hl).1], by linarith [(h r hr l hl).2]⟩

theorem coeffQ_eq (re : Poly) (n : ℕ) : coeffQ re n = (vecZ re (n / 16) (n % 16) : Coeff) := rfl

/-! ## Layers inside the vectors -/

/-- **A layer inside the vectors** (butterflies `2^k` lanes apart, `k` from 1 to 3) is the
model's layer `7 - k`, modulo `q`. -/
theorem fwdLane_coeff (re res : Poly) (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (zf : ℕ → ℕ → ℤ)
    (hzf : ∀ r < 16, ∀ g < 2 ^ (3 - k), zf r g = zetaZ (2 ^ (7 - k) + r * 2 ^ (3 - k) + g))
    (hB : VBound re 30270)
    (hres : ∀ r < 16, ∀ l < 16, vecZ res r l = fwdLane (vecZ re r) (zf r) (2 ^ k) l) :
    ∀ n < 256, coeffQ res n = fwdLayer (7 - k) (coeffQ re) n := by
  intro n hn
  have hr : n / 16 < 16 := by omega
  have hl : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [coeffQ_eq, hres _ hr _ hl]
  unfold fwdLane fwdLayer twiddle
  simp only [coeffQ_eq]
  obtain ⟨len, hlen⟩ : ∃ len, len = 2 ^ k := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ (7 - k) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (3 - k) := ⟨_, rfl⟩
  rw [← hlen, ← hs]
  rw [← hm] at hzf
  have hsl : 2 ^ (7 - (7 - k)) = len := by rw [hlen]; congr 1; omega
  rw [hsl]
  interval_cases k <;> simp only [Nat.reducePow, Nat.reduceSub] at hlen hs hm <;> subst hlen hs hm
  · -- butterflies 2 lanes apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 2) / 16 = n / 16 := by omega
      have e2 : (n + 2) % 16 = n % 16 + 2 := by omega
      have hz : zf (n / 16) (n % 16 / (2 * 2)) = zetaZ (64 + n / (2 * 2)) := by
        rw [hzf _ hr _ (by omega)]; congr 1; omega
      have hb := hB (n / 16) hr (n % 16 + 2) (by omega)
      rw [e1, e2, hz]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 2) / 16 = n / 16 := by omega
      have e2 : (n - 2) % 16 = n % 16 - 2 := by omega
      have hz : zf (n / 16) (n % 16 / (2 * 2)) = zetaZ (64 + n / (2 * 2)) := by
        rw [hzf _ hr _ (by omega)]; congr 1; omega
      have hb := hB (n / 16) hr (n % 16) hl
      rw [e1, e2, hz]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
  · -- butterflies 4 lanes apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 4) / 16 = n / 16 := by omega
      have e2 : (n + 4) % 16 = n % 16 + 4 := by omega
      have hz : zf (n / 16) (n % 16 / (2 * 4)) = zetaZ (32 + n / (2 * 4)) := by
        rw [hzf _ hr _ (by omega)]; congr 1; omega
      have hb := hB (n / 16) hr (n % 16 + 4) (by omega)
      rw [e1, e2, hz]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 4) / 16 = n / 16 := by omega
      have e2 : (n - 4) % 16 = n % 16 - 4 := by omega
      have hz : zf (n / 16) (n % 16 / (2 * 4)) = zetaZ (32 + n / (2 * 4)) := by
        rw [hzf _ hr _ (by omega)]; congr 1; omega
      have hb := hB (n / 16) hr (n % 16) hl
      rw [e1, e2, hz]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
  · -- butterflies 8 lanes apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 8) / 16 = n / 16 := by omega
      have e2 : (n + 8) % 16 = n % 16 + 8 := by omega
      have hz : zf (n / 16) (n % 16 / (2 * 8)) = zetaZ (16 + n / (2 * 8)) := by
        rw [hzf _ hr _ (by omega)]; congr 1; omega
      have hb := hB (n / 16) hr (n % 16 + 8) (by omega)
      rw [e1, e2, hz]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 8) / 16 = n / 16 := by omega
      have e2 : (n - 8) % 16 = n % 16 - 8 := by omega
      have hz : zf (n / 16) (n % 16 / (2 * 8)) = zetaZ (16 + n / (2 * 8)) := by
        rw [hzf _ hr _ (by omega)]; congr 1; omega
      have hb := hB (n / 16) hr (n % 16) hl
      rw [e1, e2, hz]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]

/-! ## Layers across the vectors -/

/-- **A layer across the vectors** (butterflies `2^(L-4)` vectors apart, `L` from 4 to 7) is the
model's layer `7 - L`, modulo `q`. -/
theorem fwdVec_coeff (re res : Poly) (L : ℕ) (hL4 : 4 ≤ L) (hL7 : L ≤ 7)
    (hB : VBound re 30270)
    (hres : ∀ r < 16, ∀ l < 16, vecZ res r l =
      fwdVec re (fun g => zetaZ (2 ^ (7 - L) + g)) (2 ^ (L - 4)) r l) :
    ∀ n < 256, coeffQ res n = fwdLayer (7 - L) (coeffQ re) n := by
  intro n hn
  have hr : n / 16 < 16 := by omega
  have hl : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [coeffQ_eq, hres _ hr _ hl]
  unfold fwdVec fwdLayer twiddle
  simp only [coeffQ_eq]
  obtain ⟨sv, hsv⟩ : ∃ sv, sv = 2 ^ (L - 4) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ (7 - L) := ⟨_, rfl⟩
  obtain ⟨len, hlen⟩ : ∃ len, len = 2 ^ L := ⟨_, rfl⟩
  rw [← hsv, ← hs]
  have hsl : 2 ^ (7 - (7 - L)) = len := by rw [hlen]; congr 1; omega
  rw [hsl]
  interval_cases L <;> simp only [Nat.reducePow, Nat.reduceSub] at hlen hs hsv <;> subst hlen hs hsv
  · -- butterflies 1 vectors apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 16) / 16 = n / 16 + 1 := by omega
      have e2 : (n + 16) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 1) = n / (2 * 16) := by omega
      have hb := hB (n / 16 + 1) (by omega) (n % 16) hl
      rw [e1, e2, e3]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 16) / 16 = n / 16 - 1 := by omega
      have e2 : (n - 16) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 1) = n / (2 * 16) := by omega
      have hb := hB (n / 16) hr (n % 16) hl
      rw [e1, e2, e3]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
  · -- butterflies 2 vectors apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 32) / 16 = n / 16 + 2 := by omega
      have e2 : (n + 32) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 2) = n / (2 * 32) := by omega
      have hb := hB (n / 16 + 2) (by omega) (n % 16) hl
      rw [e1, e2, e3]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 32) / 16 = n / 16 - 2 := by omega
      have e2 : (n - 32) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 2) = n / (2 * 32) := by omega
      have hb := hB (n / 16) hr (n % 16) hl
      rw [e1, e2, e3]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
  · -- butterflies 4 vectors apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 64) / 16 = n / 16 + 4 := by omega
      have e2 : (n + 64) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 4) = n / (2 * 64) := by omega
      have hb := hB (n / 16 + 4) (by omega) (n % 16) hl
      rw [e1, e2, e3]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 64) / 16 = n / 16 - 4 := by omega
      have e2 : (n - 64) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 4) = n / (2 * 64) := by omega
      have hb := hB (n / 16) hr (n % 16) hl
      rw [e1, e2, e3]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
  · -- butterflies 8 vectors apart
    split_ifs with h1 h2 h2
    · have e1 : (n + 128) / 16 = n / 16 + 8 := by omega
      have e2 : (n + 128) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 8) = n / (2 * 128) := by omega
      have hb := hB (n / 16 + 8) (by omega) (n % 16) hl
      rw [e1, e2, e3]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]
    · exfalso; omega
    · exfalso; omega
    · have e1 : (n - 128) / 16 = n / 16 - 8 := by omega
      have e2 : (n - 128) % 16 = n % 16 := by omega
      have e3 : n / 16 / (2 * 8) = n / (2 * 128) := by omega
      have hb := hB (n / 16) hr (n % 16) hl
      rw [e1, e2, e3]; push_cast
      rw [montRed_twiddle (by omega) (by omega) (by omega)]

/-- The constant of layer 7 is the model's first twiddle. -/
theorem layer7_twiddle : ((-1600 : ℤ) : Coeff) = twiddle 0 0 := by
  have h : bitRev7 (2 ^ 0 + 0) = 64 := by decide +kernel
  have h2 : ((-1600 : ℤ) : Coeff) = 1729 := by decide
  unfold twiddle; rw [h, h2]; decide

/-- **Layer 7** is the model's layer 0, modulo `q`. -/
theorem layer7_coeff (re res : Poly)
    (hres : ∀ r < 16, ∀ l < 16, vecZ res r l =
      if r < 8 then vecZ re r l + vecZ re (r + 8) l * (-1600)
      else vecZ re (r - 8) l - vecZ re r l * (-1600)) :
    ∀ n < 256, coeffQ res n = fwdLayer 0 (coeffQ re) n := by
  intro n hn
  have hr : n / 16 < 16 := by omega
  have hl : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [coeffQ_eq, hres _ hr _ hl]
  unfold fwdLayer
  simp only [coeffQ_eq, Nat.reducePow, Nat.reduceSub, Nat.reduceMul]
  have hg : n / 256 = 0 := by omega
  rw [hg, ← layer7_twiddle]
  split_ifs with h1 h2 h2
  · have e1 : (n + 128) / 16 = n / 16 + 8 := by omega
    have e2 : (n + 128) % 16 = n % 16 := by omega
    rw [e1, e2]; push_cast; ring
  · exfalso; omega
  · exfalso; omega
  · have e1 : (n - 128) / 16 = n / 16 - 8 := by omega
    have e2 : (n - 128) % 16 = n % 16 := by omega
    rw [e1, e2]; push_cast; ring

/-! ## Bounds -/

/-- Every entry of the twiddle table, and the default past its end, lies in `[-1664, 1664]`. -/
theorem zetaZ_bound' (k : ℕ) : -1664 ≤ zetaZ k ∧ zetaZ k ≤ 1664 := by
  by_cases hk : k < 128
  · exact zetaZ_bound hk
  · have : zetaZ k = 0 := by
      unfold zetaZ; rw [List.getD_eq_default _ _ (by rw [zetaList_length]; omega)]
    omega

/-- A layer inside the vectors adds at most 2497 to the bound. -/
theorem fwdLane_bound {a zf : ℕ → ℤ} {len : ℕ} {B : ℤ} (hlen : len = 2 ∨ len = 4 ∨ len = 8)
    (hB : B ≤ 30270) (ha : ∀ l < 16, -B ≤ a l ∧ a l ≤ B) (hz : ∀ g, -1664 ≤ zf g ∧ zf g ≤ 1664) :
    ∀ l < 16, -(B + 2497) ≤ fwdLane a zf len l ∧ fwdLane a zf len l ≤ B + 2497 := by
  intro l hl
  unfold fwdLane
  have hz' := hz (l / (2 * len))
  split_ifs with h
  · have h1 := ha l hl
    have h2 := ha (l + len) (by rcases hlen with rfl | rfl | rfl <;> omega)
    have := montRed_mul_bound (b := a (l + len)) (by omega) (by omega) hz'.1 hz'.2
    omega
  · have h1 := ha l hl
    have h2 := ha (l - len) (by omega)
    have := montRed_mul_bound (b := a l) (by omega) (by omega) hz'.1 hz'.2
    omega

/-- A layer across the vectors adds at most 2497 to the bound. -/
theorem fwdVec_bound {re : Poly} {zf : ℕ → ℤ} {sv : ℕ} {B : ℤ}
    (hsv : sv = 1 ∨ sv = 2 ∨ sv = 4 ∨ sv = 8) (hB : B ≤ 30270) (ha : VBound re B)
    (hz : ∀ g, -1664 ≤ zf g ∧ zf g ≤ 1664) :
    ∀ r < 16, ∀ l < 16, -(B + 2497) ≤ fwdVec re zf sv r l ∧ fwdVec re zf sv r l ≤ B + 2497 := by
  intro r hr l hl
  unfold fwdVec
  have hz' := hz (r / (2 * sv))
  split_ifs with h
  · have h1 := ha r hr l hl
    have h2 := ha (r + sv) (by rcases hsv with rfl | rfl | rfl | rfl <;> omega) l hl
    have := montRed_mul_bound (b := vecZ re (r + sv) l) (by omega) (by omega) hz'.1 hz'.2
    omega
  · have h1 := ha r hr l hl
    have h2 := ha (r - sv) (by omega) l hl
    have := montRed_mul_bound (b := vecZ re r l) (by omega) (by omega) hz'.1 hz'.2
    omega

/-! ## Each layer, with its bound and its model layer -/

theorem fwd_layer_4_plus (re : Poly) (layer : Usize) (L : ℕ) (hL : layer.val = L)
    (hL4 : 4 ≤ L) (hL7 : L ≤ 7) (zi : Usize) (hzi : zi.val = 2 ^ (7 - L) - 1) (b : Usize)
    {B : ℤ} (hB : VBound re B) (hB' : B ≤ 30270) :
    ntt.ntt_at_layer_4_plus portableOps zi re layer b ⦃ res => res.1.val = 2 ^ (8 - L) - 1 ∧
      VBound res.2 (B + 2497) ∧ ∀ n < 256, coeffQ res.2 n = fwdLayer (7 - L) (coeffQ re) n ⦄ := by
  refine WP.spec_mono (ntt_at_layer_4_plus_spec re layer L hL hL4 hL7 zi hzi b (hB.mono hB')) ?_
  rintro res ⟨h1, h2⟩
  refine ⟨h1, fun r hr l hl => ?_, fwdVec_coeff re res.2 L hL4 hL7 (hB.mono hB') h2⟩
  rw [h2 r hr l hl]
  exact fwdVec_bound (by interval_cases L <;> simp) hB' hB (fun g => zetaZ_bound' _) r hr l hl

theorem fwd_layer_3 (re : Poly) (zi : Usize) (hzi : zi.val = 15) (b : Usize)
    {B : ℤ} (hB : VBound re B) (hB' : B ≤ 30270) :
    ntt.ntt_at_layer_3 portableOps zi re b ⦃ res => res.1.val = 31 ∧
      VBound res.2 (B + 2497) ∧ ∀ n < 256, coeffQ res.2 n = fwdLayer 4 (coeffQ re) n ⦄ := by
  refine WP.spec_mono (ntt_at_layer_3_spec re zi hzi b (hB.mono hB')) ?_
  rintro res ⟨h1, h2⟩
  refine ⟨h1, fun r hr l hl => ?_,
    fwdLane_coeff re res.2 3 (by norm_num) le_rfl (fun r _ => zetaZ (16 + r)) ?_ (hB.mono hB') h2⟩
  · rw [h2 r hr l hl]
    exact fwdLane_bound (by simp) hB' (fun l hl => hB r hr l hl) (fun g => zetaZ_bound' _) l hl
  · intro r _ g hg
    simp at hg; subst hg; simp

theorem fwd_layer_2 (re : Poly) (zi : Usize) (hzi : zi.val = 31) (b : Usize)
    {B : ℤ} (hB : VBound re B) (hB' : B ≤ 30270) :
    ntt.ntt_at_layer_2 portableOps zi re b ⦃ res => res.1.val = 63 ∧
      VBound res.2 (B + 2497) ∧ ∀ n < 256, coeffQ res.2 n = fwdLayer 5 (coeffQ re) n ⦄ := by
  refine WP.spec_mono (ntt_at_layer_2_spec re zi hzi b (hB.mono hB')) ?_
  rintro res ⟨h1, h2⟩
  refine ⟨h1, fun r hr l hl => ?_, fwdLane_coeff re res.2 2 (by norm_num) (by norm_num)
    (fun r g => if g = 0 then zetaZ (32 + 2 * r) else zetaZ (33 + 2 * r)) ?_ (hB.mono hB') h2⟩
  · rw [h2 r hr l hl]
    exact fwdLane_bound (by simp) hB' (fun l hl => hB r hr l hl)
      (fun g => by split_ifs <;> exact zetaZ_bound' _) l hl
  · intro r _ g hg
    simp at hg
    interval_cases g <;> simp <;> congr 1 <;> ring

theorem fwd_layer_1 (re : Poly) (zi : Usize) (hzi : zi.val = 63) (b : Usize)
    {B : ℤ} (hB : VBound re B) (hB' : B ≤ 30270) :
    ntt.ntt_at_layer_1 portableOps zi re b ⦃ res => res.1.val = 127 ∧
      VBound res.2 (B + 2497) ∧ ∀ n < 256, coeffQ res.2 n = fwdLayer 6 (coeffQ re) n ⦄ := by
  refine WP.spec_mono (ntt_at_layer_1_spec re zi hzi b (hB.mono hB')) ?_
  rintro res ⟨h1, h2⟩
  refine ⟨h1, fun r hr l hl => ?_, fwdLane_coeff re res.2 1 le_rfl (by norm_num)
    (fun r g => if g = 0 then zetaZ (64 + 4 * r) else if g = 1 then zetaZ (65 + 4 * r)
      else if g = 2 then zetaZ (66 + 4 * r) else zetaZ (67 + 4 * r)) ?_ (hB.mono hB') h2⟩
  · rw [h2 r hr l hl]
    exact fwdLane_bound (by simp) hB' (fun l hl => hB r hr l hl)
      (fun g => by split_ifs <;> exact zetaZ_bound' _) l hl
  · intro r _ g hg
    simp at hg
    interval_cases g <;> simp <;> congr 1 <;> ring

theorem fwd_layer_7 (re : Poly) (hB : VBound re 3) :
    ntt.ntt_at_layer_7 portableOps re ⦃ res =>
      VBound res 4803 ∧ ∀ n < 256, coeffQ res n = fwdLayer 0 (coeffQ re) n ⦄ := by
  refine WP.spec_mono (ntt_at_layer_7_spec re (hB.mono (by norm_num))) ?_
  intro res h
  refine ⟨fun r hr l hl => ?_, layer7_coeff re res h⟩
  rw [h r hr l hl]
  split_ifs
  · have := hB r hr l hl; have := hB (r + 8) (by omega) l hl; constructor <;> omega
  · have := hB r hr l hl; have := hB (r - 8) (by omega) l hl; constructor <;> omega

/-! ## The whole forward NTT -/

theorem nttZ_congr {a b : ℕ → Coeff} (h : ∀ m < 256, a m = b m) : ∀ n < 256, nttZ a n = nttZ b n := by
  intro n hn
  unfold nttZ
  refine fwdLayer_congr 6 (by norm_num) (fun m5 h5 => ?_) hn
  refine fwdLayer_congr 5 (by norm_num) (fun m4 h4 => ?_) h5
  refine fwdLayer_congr 4 (by norm_num) (fun m3 h3 => ?_) h4
  refine fwdLayer_congr 3 (by norm_num) (fun m2 h2 => ?_) h3
  refine fwdLayer_congr 2 (by norm_num) (fun m1 h1 => ?_) h2
  refine fwdLayer_congr 1 (by norm_num) (fun m0 h0 => ?_) h1
  exact fwdLayer_congr 0 (by norm_num) h h0

/-- **The NTT of a sampled polynomial** (coefficients in `[-3, 3]`) is the model's NTT, modulo `q`,
with every coefficient reduced to `[-1664, 1664]`. -/
theorem ntt_binomially_sampled_ring_element_spec (re : Poly) (hB : VBound re 3) :
    ntt.ntt_binomially_sampled_ring_element portableOps re ⦃ res =>
      VBound res 1664 ∧ ∀ n < 256, coeffQ res n = nttZ (coeffQ re) n ⦄ := by
  unfold ntt.ntt_binomially_sampled_ring_element
  step with fwd_layer_7 as ⟨re1, hb1, hc1⟩
  step with fwd_layer_4_plus (L := 6) as ⟨z2, re2, hz2, hb2, hc2⟩
  step as ⟨i, hi⟩
  step with fwd_layer_4_plus (L := 5) as ⟨z3, re3, hz3, hb3, hc3⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with fwd_layer_4_plus (L := 4) as ⟨z4, re4, hz4, hb4, hc4⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with fwd_layer_3 as ⟨z5, re5, hz5, hb5, hc5⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step with fwd_layer_2 as ⟨z6, re6, hz6, hb6, hc6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step with fwd_layer_1 as ⟨z7, re7, hz7, hb7, hc7⟩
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
    unfold nttZ
    refine fwdLayer_congr 6 (by norm_num) (fun m5 h5 => (hc6 m5 h5).trans ?_) hn
    refine fwdLayer_congr 5 (by norm_num) (fun m4 h4 => (hc5 m4 h4).trans ?_) h5
    refine fwdLayer_congr 4 (by norm_num) (fun m3 h3 => (hc4 m3 h3).trans ?_) h4
    refine fwdLayer_congr 3 (by norm_num) (fun m2 h2 => (hc3 m2 h2).trans ?_) h3
    refine fwdLayer_congr 2 (by norm_num) (fun m1 h1 => (hc2 m1 h1).trans ?_) h2
    exact fwdLayer_congr 1 (by norm_num) (fun m0 h0 => hc1 m0 h0) h1

/-- **The NTT of a decompressed polynomial** (coefficients in `[-3328, 3328]`) is the model's NTT,
modulo `q`, with every coefficient reduced to `[-1664, 1664]`. -/
theorem ntt_vector_u_spec (d : Usize) (re : Poly) (hB : VBound re 3328) :
    ntt.ntt_vector_u d portableOps re ⦃ res =>
      VBound res 1664 ∧ ∀ n < 256, coeffQ res n = nttZ (coeffQ re) n ⦄ := by
  unfold ntt.ntt_vector_u
  step with fwd_layer_4_plus (L := 7) as ⟨z1, re1, hz1, hb1, hc1⟩
  step as ⟨i, hi⟩
  step with fwd_layer_4_plus (L := 6) as ⟨z2, re2, hz2, hb2, hc2⟩
  step as ⟨i1, hi1⟩
  step with fwd_layer_4_plus (L := 5) as ⟨z3, re3, hz3, hb3, hc3⟩
  step as ⟨i2, hi2⟩
  step with fwd_layer_4_plus (L := 4) as ⟨z4, re4, hz4, hb4, hc4⟩
  step as ⟨i3, hi3⟩
  step with fwd_layer_3 as ⟨z5, re5, hz5, hb5, hc5⟩
  step as ⟨i4, hi4⟩
  step with fwd_layer_2 as ⟨z6, re6, hz6, hb6, hc6⟩
  step as ⟨i5, hi5⟩
  step with fwd_layer_1 as ⟨z7, re7, hz7, hb7, hc7⟩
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
    unfold nttZ
    refine fwdLayer_congr 6 (by norm_num) (fun m5 h5 => (hc6 m5 h5).trans ?_) hn
    refine fwdLayer_congr 5 (by norm_num) (fun m4 h4 => (hc5 m4 h4).trans ?_) h5
    refine fwdLayer_congr 4 (by norm_num) (fun m3 h3 => (hc4 m3 h3).trans ?_) h4
    refine fwdLayer_congr 3 (by norm_num) (fun m2 h2 => (hc3 m2 h2).trans ?_) h3
    refine fwdLayer_congr 2 (by norm_num) (fun m1 h1 => (hc2 m1 h1).trans ?_) h2
    exact fwdLayer_congr 1 (by norm_num) (fun m0 h0 => hc1 m0 h0) h1
