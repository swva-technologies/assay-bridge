module

public import Bridge.MlDsa.Keygen
public import Bridge.MlDsa.SigEncoding
import all LatticeCrypto.MLDSA.Concrete.Encoding
import all LatticeCrypto.MLDSA.Concrete.NTT
import all LatticeCrypto.MLDSA.Concrete.Rounding

/-!
# The rounding facts behind signing in `libcrux-ml-dsa`

The crate's signing attempt differs from FIPS 204, Algorithm 7, in three places, and the facts here
show that it decides and outputs the same, coefficient by coefficient:

* It checks `‖LowBits(w) - c s₂‖∞ < γ₂ - β` where FIPS 204 checks `‖LowBits(w - c s₂)‖∞ < γ₂ - β`.
  When `|c s₂| ≤ β` the two checks agree (`low_sub`, `low_sub_reject`), and when they pass,
  `w - c s₂` has the high part of `w` and the low part `LowBits(w) - c s₂`.
* It computes the hint from that low part and the high part of `w` (`oneHint`), where FIPS 204
  computes `MakeHint(-c t₀, w - c s₂ + c t₀)`; `hint_eq` shows these agree.
* Its norm checks read integers in a range of its own; `rep_eq_centered` and `exceeds_iff_not_lt`
  identify them with FIPS 204's centered representatives.

`decSpec_self` and `decSpec_unique` characterize `Decompose` by `DecSpec`, which `omega` can use, and
`l1Norm_ball` bounds the `ℓ₁` norm of the challenge by `τ` (`BallOk`, the invariant of the
shuffle), which with VCVio's `cInfNorm_mul_le` gives `|c s₂| ≤ τ η = β`.
-/

@[expose] public section

namespace Bridge.MlDsa

open Aeneas Aeneas.Std MLDSA MLDSA.Concrete LatticeCrypto.NTTCert Bridge.Refine


/-- FIPS 204's `Decompose` of a coefficient is the crate's `decomposeHigh` and `decomposeLow` of its
value. -/
theorem decomposeCoeff_eq (g : ℕ) (hg : g = 95232 ∨ g = 261888) (x : Coeff) :
    decomposeCoeff x g = ((decomposeHigh g x.val).toNat, decomposeLow g x.val) := by
  have hx : x.val < 8380417 := ZMod.val_lt x
  unfold decomposeCoeff decomposeLow decomposeHigh
  have hm : (modulus : ℕ) = 8380417 := rfl
  rcases hg with rfl | rfl <;> simp only [hm] <;> split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- `(h, l)` is `Decompose(R)`: `R = 2 γ₂ h + l` with `l ∈ (-γ₂, γ₂]` and `h` below the top, or the
corner case `R ≥ q - γ₂` with `h = 0` and `l = R - q`. -/
def DecSpec (g R h l : ℤ) : Prop :=
  (0 ≤ h ∧ 2 * g * h ≤ 8380416 - 2 * g ∧ -g < l ∧ l ≤ g ∧ R = 2 * g * h + l) ∨
    (h = 0 ∧ l = R - 8380417 ∧ 8380417 - g ≤ R ∧ R < 8380417)

/-- `Decompose` meets `DecSpec`. -/
theorem decSpec_self (g R : ℤ) (hg : g = 95232 ∨ g = 261888) (h0 : 0 ≤ R) (h1 : R < 8380417) :
    DecSpec g R (decomposeHigh g R) (decomposeLow g R) := by
  unfold DecSpec decomposeLow decomposeHigh
  rcases hg with rfl | rfl <;> split_ifs <;> omega

/-- `DecSpec` determines `Decompose`. -/
theorem decSpec_unique (g R h l : ℤ) (hg : g = 95232 ∨ g = 261888) (hs : DecSpec g R h l) :
    decomposeHigh g R = h ∧ decomposeLow g R = l := by
  unfold DecSpec at hs
  unfold decomposeLow decomposeHigh
  rcases hg with rfl | rfl <;> split_ifs <;> omega

/-- Reduction mod `q` of a value in `[-q, 2q)` adds `q`, subtracts it or does nothing. -/
theorem emod_cases (x : ℤ) (h1 : -8380417 ≤ x) (h2 : x < 2 * 8380417) :
    x % 8380417 = x ∨ x % 8380417 = x + 8380417 ∨ x % 8380417 = x - 8380417 := by
  omega

/-- **Shifting by `e`**: if `LowBits(X) - e` lies in `(-γ₂, γ₂)`, then `X - e` has the high part of
`X` and the low part `LowBits(X) - e`. -/
theorem low_sub (g X e : ℤ) (hg : g = 95232 ∨ g = 261888) (h0 : 0 ≤ X) (h1 : X < 8380417)
    (he : -g < decomposeLow g X - e ∧ decomposeLow g X - e < g) :
    decomposeHigh g ((X - e) % 8380417) = decomposeHigh g X ∧
      decomposeLow g ((X - e) % 8380417) = decomposeLow g X - e := by
  apply decSpec_unique _ _ _ _ hg
  have hs := decSpec_self g X hg h0 h1
  revert he hs
  generalize decomposeHigh g X = h
  generalize decomposeLow g X = l
  unfold DecSpec
  intro h1 h2
  have hk := emod_cases (X - e) (by rcases hg with rfl | rfl <;> omega) (by rcases hg with rfl | rfl <;> omega)
  have hb0 := Int.emod_nonneg (X - e) (b := 8380417) (by norm_num)
  have hb1 := Int.emod_lt_of_pos (X - e) (b := 8380417) (by norm_num)
  generalize (X - e) % 8380417 = R at *
  rcases hg with rfl | rfl <;> rcases hk with hk | hk | hk <;> omega

/-- **The rejections agree**: with `|e| ≤ β`, if `LowBits(X) - e` fails the check `|·| < γ₂ - β`, so
does `LowBits(X - e)`. -/
theorem low_sub_reject (g X e β : ℤ) (hg : g = 95232 ∨ g = 261888) (h0 : 0 ≤ X) (h1 : X < 8380417)
    (hb : 0 ≤ β ∧ 2 * β < g) (heb : -β ≤ e ∧ e ≤ β)
    (he : ¬(-(g - β) < decomposeLow g X - e ∧ decomposeLow g X - e < g - β)) :
    ¬(-(g - β) < decomposeLow g ((X - e) % 8380417) ∧ decomposeLow g ((X - e) % 8380417) < g - β) := by
  have hs := decSpec_self g X hg h0 h1
  have hs' := decSpec_self g ((X - e) % 8380417) hg (Int.emod_nonneg _ (by norm_num))
    (Int.emod_lt_of_pos _ (by norm_num))
  revert he hs hs'
  generalize decomposeHigh g X = h
  generalize decomposeLow g X = l
  generalize decomposeHigh g ((X - e) % 8380417) = h'
  generalize decomposeLow g ((X - e) % 8380417) = l'
  have hk := emod_cases (X - e) (by rcases hg with rfl | rfl <;> omega) (by rcases hg with rfl | rfl <;> omega)
  have hb0 := Int.emod_nonneg (X - e) (b := 8380417) (by norm_num)
  have hb1 := Int.emod_lt_of_pos (X - e) (b := 8380417) (by norm_num)
  generalize (X - e) % 8380417 = R at *
  unfold DecSpec
  rcases hg with rfl | rfl <;> rcases hk with hk | hk | hk <;> omega

/-- **The hint**: with `LowBits(R) ∈ (-γ₂, γ₂)` and `|t| < γ₂`, the high parts of `R + t` and `R`
differ exactly when the crate's `oneHint (LowBits(R) + t) (HighBits(R))` is one. -/
theorem hint_eq (g R t : ℤ) (hg : g = 95232 ∨ g = 261888) (h0 : 0 ≤ R) (h1 : R < 8380417)
    (ha : -g < decomposeLow g R ∧ decomposeLow g R < g) (ht : -g < t ∧ t < g) :
    (decomposeHigh g ((R + t) % 8380417) ≠ decomposeHigh g R) ↔
      oneHint (decomposeLow g R + t) (decomposeHigh g R) g = 1 := by
  have hs := decSpec_self g R hg h0 h1
  have hs' := decSpec_self g ((R + t) % 8380417) hg (Int.emod_nonneg _ (by norm_num))
    (Int.emod_lt_of_pos _ (by norm_num))
  unfold oneHint
  revert ha hs hs'
  generalize decomposeHigh g R = h
  generalize decomposeLow g R = l
  generalize decomposeHigh g ((R + t) % 8380417) = h'
  generalize decomposeLow g ((R + t) % 8380417) = l'
  have hk := emod_cases (R + t) (by rcases hg with rfl | rfl <;> omega) (by rcases hg with rfl | rfl <;> omega)
  have hb0 := Int.emod_nonneg (R + t) (b := 8380417) (by norm_num)
  have hb1 := Int.emod_lt_of_pos (R + t) (b := 8380417) (by norm_num)
  generalize (R + t) % 8380417 = R' at *
  unfold DecSpec
  rcases hg with rfl | rfl <;> rcases hk with hk | hk | hk <;> split_ifs <;> omega



/-- `List.set` then reading the same index. -/
theorem lset_get_self (L : List ℤ) (i : ℕ) (v : ℤ) (h : i < L.length) : (L.set i v)[i]! = v := by
  rw [getElem!_pos (L.set i v) i (by simpa)]; simp

/-- `List.set` then reading another index. -/
theorem lset_get_ne (L : List ℤ) (i k : ℕ) (v : ℤ) (h : i ≠ k) : (L.set i v)[k]! = L[k]! := by
  by_cases hk : k < L.length
  · rw [getElem!_pos _ k (by simpa), getElem!_pos L k hk]; simp [h]
  · rw [getElem!_neg _ k (by simp; omega), getElem!_neg L k hk]

/-- Reading the zero list. -/
theorem replicate_get (k : ℕ) : (List.replicate 256 (0 : ℤ))[k]! = 0 := by
  by_cases hk : k < 256
  · rw [getElem!_pos _ k (by rw [List.length_replicate]; exact hk), List.getElem_replicate]
  · rw [getElem!_neg _ k (by rw [List.length_replicate]; exact hk)]; rfl

/-- The sum of `|c_k|` over the 256 positions. -/
def absSum (L : List ℤ) : ℤ := ∑ k ∈ Finset.range 256, |L[k]!|

/-- `absSum` after setting one position. -/
theorem absSum_set (L : List ℤ) (i : ℕ) (v : ℤ) (hi : i < 256) (hl : L.length = 256) :
    absSum (L.set i v) = absSum L - |L[i]!| + |v| := by
  unfold absSum
  have hs : ∀ k ∈ Finset.range 256, |(L.set i v)[k]!| = |L[k]!| + if k = i then |v| - |L[i]!| else 0 := by
    intro k hk
    have hk' : k < 256 := Finset.mem_range.1 hk
    by_cases h : k = i
    · subst h; rw [lset_get_self _ _ _ (by omega)]; simp
    · rw [ite_eq_right (fun h' => absurd h' h), add_zero, lset_get_ne _ _ _ _ (Ne.symm h)]
  rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range 256) i,
    ite_eq_left (Finset.mem_range.2 hi)]
  ring

/-- The shuffle's invariant: `pos - (256 - τ)` of the coefficients are `±1`, the rest `0`, and none
from `pos` on is set. -/
def BallOk (tau : ℕ) (st : BallC) : Prop :=
  256 - tau ≤ st.1 ∧ st.1 ≤ 256 ∧ st.2.2.length = 256 ∧ (∀ v ∈ st.2.2, -1 ≤ v ∧ v ≤ 1) ∧
    (∀ k, st.1 ≤ k → st.2.2[k]! = 0) ∧ absSum st.2.2 = (st.1 : ℤ) - (256 - tau : ℕ)

/-- The shuffle's initial state meets `BallOk`. -/
theorem ballOk_init (tau sg : ℕ) (ht : tau ≤ 256) : BallOk tau (ballInit tau sg) := by
  refine ⟨le_rfl, show 256 - tau ≤ 256 by omega, List.length_replicate, fun v hv => ?_, fun k _ => replicate_get k, ?_⟩
  · rw [(List.mem_replicate.1 hv).2]; omega
  · show ∑ k ∈ Finset.range 256, |(List.replicate 256 (0 : ℤ))[k]!| =
      ((256 - tau : ℕ) : ℤ) - ((256 - tau : ℕ) : ℤ)
    simp only [replicate_get, abs_zero, Finset.sum_const_zero]; omega

/-- One byte of the shuffle keeps `BallOk`. -/
theorem ballOk_byte (tau : ℕ) (st : BallC) (j : ℕ) (h : BallOk tau st) : BallOk tau (ballByte st j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold ballByte
  split_ifs with ha hb
  · exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have hi : st.1 < 256 := by omega
    have hj : j < 256 := by omega
    have hcj : -1 ≤ st.2.2[j]! ∧ st.2.2[j]! ≤ 1 := h4 _ (by
      rw [getElem!_pos st.2.2 j (by omega)]; exact List.getElem_mem _)
    have hsg : -1 ≤ 1 - 2 * ((st.2.1 % 2 : ℕ) : ℤ) ∧ 1 - 2 * ((st.2.1 % 2 : ℕ) : ℤ) ≤ 1 := by omega
    have habs : |1 - 2 * ((st.2.1 % 2 : ℕ) : ℤ)| = 1 := by
      rcases Nat.mod_two_eq_zero_or_one st.2.1 with h | h <;> simp [h]
    refine ⟨by simp; omega, by simp; omega, by simp [h3], ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_or_eq_of_mem_set hv with hv | hv
      · rcases List.mem_or_eq_of_mem_set hv with hv | hv
        · exact h4 v hv
        · rw [hv]; exact hcj
      · rw [hv]; exact hsg
    · intro k hk
      simp only at hk
      rw [lset_get_ne _ _ _ _ (by omega), lset_get_ne _ _ _ _ (by omega)]
      exact h5 k (by omega)
    · simp only
      rw [absSum_set _ _ _ hj (by simp [h3]), absSum_set _ _ _ hi h3, habs, h5 _ le_rfl]
      by_cases hji : j = st.1
      · rw [← hji] at h5 ⊢
        rw [lset_get_self _ _ _ (by omega), h5 _ le_rfl]
        push_cast; rw [h6]; simp; omega
      · rw [lset_get_ne _ _ _ _ (Ne.symm hji), h6]; push_cast; simp; omega
  · exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- A run of bytes keeps `BallOk`. -/
theorem ballOk_feed (tau : ℕ) (st : BallC) (l : List Aeneas.Std.U8) (h : BallOk tau st) :
    BallOk tau (ballFeed st l) := by
  induction l generalizing st with
  | nil => exact h
  | cons b l ih => exact ih _ (ballOk_byte tau st b.val h)


/-- **The challenge has `ℓ₁` norm at most `τ`**, once the shuffle has filled all positions. -/
theorem l1Norm_ball (tau : ℕ) (st : BallC) (h : BallOk tau st) (h256 : st.1 = 256) (ht : tau ≤ 256) :
    LatticeCrypto.l1Norm (polyOf (ballArr st.2.2)) ≤ tau := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hsum : (LatticeCrypto.l1Norm (polyOf (ballArr st.2.2)) : ℤ) = absSum st.2.2 := by
    unfold LatticeCrypto.l1Norm LatticeCrypto.l1NormOf absSum
    rw [← Fin.sum_univ_eq_sum_range (fun k => |st.2.2[k]!|) 256]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hc : polyBackend.coeff (polyOf (ballArr st.2.2)) i = ((st.2.2[i.val]! : ℤ) : Coeff) := by
      rw [coeff_polyOf, ballArr_getD _ _ (by rw [h3]; exact i.isLt)]
    have hv := h4 (st.2.2[i.val]!) (by rw [getElem!_pos st.2.2 i.val (by rw [h3]; exact i.isLt)]; exact List.getElem_mem _)
    have hr : (LatticeCrypto.zmodCenteredCoeffView modulus).repr (Vector.get (polyOf (ballArr st.2.2)) i) =
        st.2.2[i.val]! := by
      rw [show (Vector.get (polyOf (ballArr st.2.2)) i) = polyBackend.coeff (polyOf (ballArr st.2.2)) i from rfl,
        hc]
      exact centeredRepr_intCast _ (by omega)
    rw [hr]
  have : (LatticeCrypto.l1Norm (polyOf (ballArr st.2.2)) : ℤ) ≤ tau := by
    rw [hsum, h6, h256]; omega
  exact_mod_cast this



/-- A value `x` of the crate with `|x| ≤ 4211198` that is `v` mod `q` is the centered
representative of `v` when that one is small. -/
theorem rep_eq_centered (x : ℤ) (hx : -4211198 ≤ x ∧ x ≤ 4211198) (v : Coeff) (h : (x : Coeff) = v)
    (hv : (LatticeCrypto.centeredRepr v).natAbs ≤ 4169218) : x = LatticeCrypto.centeredRepr v := by
  have h1 : ((LatticeCrypto.centeredRepr v : ℤ) : Coeff) = v := ZMod.coe_valMinAbs v
  have h2 : ((x - LatticeCrypto.centeredRepr v : ℤ) : Coeff) = 0 := by
    rw [Int.cast_sub, h, h1, sub_self]
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ modulus).1 h2
  obtain ⟨m, hm⟩ := h3
  have hq : ((modulus : ℕ) : ℤ) = 8380417 := rfl
  rw [hq] at hm
  omega

/-- **The crate's norm check** on integers `Z` that are the coefficients of `v` and lie in
`[-(q-1)/2, (q-1)/2]`: some coefficient reaches `B` exactly when `‖v‖∞ < B` fails. -/
theorem exceeds_iff_not_lt {k : ℕ} (v : RqVec k) (Z : ℕ → ℕ → ℤ)
    (hv : ∀ (j : Fin k) (n : Fin ringDegree), (v.get j).get n = (Z j.val n.val : Coeff))
    (hZ : ∀ j < k, ∀ n < 256, -4190208 ≤ Z j n ∧ Z j n ≤ 4190208) (B : ℕ) (hB : 0 < B) :
    (∃ j < k, ∃ n < 256, (B : ℤ) ≤ |Z j n|) ↔ ¬ polyVecNorm v < B := by
  have hc : ∀ (j : Fin k) (n : Fin ringDegree),
      LatticeCrypto.centeredRepr ((v.get j).get n) = Z j.val n.val := fun j n => by
    rw [hv]; exact centeredRepr_intCast _ (hZ j j.isLt n n.isLt)
  rw [Nat.not_lt, ← not_iff_not, not_le, Nat.lt_iff_le_pred hB, polyVecNorm_le_iff]
  push Not
  constructor
  · intro h j n
    have := h j.val j.isLt n.val n.isLt
    rw [hc]; rcases abs_cases (Z j.val n.val) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · intro h j hj n hn
    have := h ⟨j, hj⟩ ⟨n, hn⟩
    rw [hc] at this; rcases abs_cases (Z j n) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only at this <;> omega




/-- The value of an integer modulo `q`, as an integer. -/
theorem coeff_val_int (x : ℤ) : (((x : Coeff)).val : ℤ) = x % 8380417 := by
  rw [coeff_val_intCast]; have := Int.emod_nonneg x (b := 8380417) (by norm_num); omega

/-- The low part of `Decompose` lies in `[-γ₂, γ₂]`. -/
theorem decomposeLow_bounds (g R : ℤ) (hg : g = 95232 ∨ g = 261888) (h0 : 0 ≤ R) (h1 : R < 8380417) :
    -g ≤ decomposeLow g R ∧ decomposeLow g R ≤ g := by
  have := decSpec_self g R hg h0 h1
  unfold DecSpec at this; omega

/-- A coefficient of the model's `LowBits` of a coefficient given as an integer `x`. -/
theorem lowBits_get (p : Params) (hg : p.gamma2 = 95232 ∨ p.gamma2 = 261888) (r : Rq) (n : Fin ringDegree) (x : ℤ)
    (hx : r.get n = (x : Coeff)) :
    (lowBits p r).get n = ((decomposeLow p.gamma2 (x % 8380417) : ℤ) : Coeff) := by
  have hg' : p.gamma2 = 95232 ∨ p.gamma2 = 261888 := hg
  unfold lowBits lowBitsCoeff
  rw [Vector.get_ofFn, hx, decomposeCoeff_eq _ hg', coeff_val_int]

/-- A coefficient of a difference of vectors. -/
theorem rqVec_sub_get {k : ℕ} (u v : RqVec k) (j : Fin k) (n : Fin ringDegree) :
    ((u - v).get j).get n = (u.get j).get n - (v.get j).get n := by
  simp [Vector.get_eq_getElem]

/-- **The second check**: the crate rejects `LowBits(w) - c s₂` exactly when FIPS 204 rejects
`LowBits(w - c s₂)`, when `|c s₂| ≤ β`. -/
theorem r0_exceeds_iff (p : Params) (hg : p.gamma2 = 95232 ∨ p.gamma2 = 261888)
    (hb : 2 * p.beta < p.gamma2) {k : ℕ} (w cs2 : RqVec k) (W CS2 : ℕ → ℕ → ℤ)
    (hw : ∀ (j : Fin k) (n : Fin ringDegree), (w.get j).get n = (W j.val n.val : Coeff))
    (hc : ∀ (j : Fin k) (n : Fin ringDegree), (cs2.get j).get n = (CS2 j.val n.val : Coeff))
    (hC : ∀ j < k, ∀ n < 256, -(p.beta : ℤ) ≤ CS2 j n ∧ CS2 j n ≤ p.beta) :
    (∃ j < k, ∃ n < 256, ((p.gamma2 - p.beta : ℕ) : ℤ) ≤
        |decomposeLow p.gamma2 (W j n % 8380417) - CS2 j n|) ↔
      ¬ polyVecNorm (Vector.map (lowBits p) (w - cs2)) < p.gamma2 - p.beta := by
  have hg' : (p.gamma2 : ℤ) = 95232 ∨ (p.gamma2 : ℤ) = 261888 := by rcases hg with h | h <;> simp [h]
  rw [← exceeds_iff_not_lt _ (fun j n => decomposeLow p.gamma2 ((W j n - CS2 j n) % 8380417))
    (fun j n => by
      rw [Vector.get_map, lowBits_get p hg _ n (W j n - CS2 j n) (by rw [rqVec_sub_get, hw, hc]; push_cast; rfl)])
    (fun j _ n _ => by
      have := decomposeLow_bounds p.gamma2 ((W j n - CS2 j n) % 8380417) hg'
        (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))
      rcases hg' with h | h <;> omega) _ (by omega)]
  refine exists_congr fun j => and_congr_right fun hj => exists_congr fun n => and_congr_right fun hn => ?_
  have hX0 := Int.emod_nonneg (W j n) (b := 8380417) (by norm_num)
  have hX1 := Int.emod_lt_of_pos (W j n) (b := 8380417) (by norm_num)
  have hs : (W j n - CS2 j n) % 8380417 = (W j n % 8380417 - CS2 j n) % 8380417 := by omega
  rw [hs]
  have hcb := hC j hj n hn
  have hbg : (2 * p.beta : ℤ) < p.gamma2 := by exact_mod_cast hb
  have hcast : ((p.gamma2 - p.beta : ℕ) : ℤ) = p.gamma2 - p.beta := by omega
  rw [hcast]
  constructor
  · intro h
    have := low_sub_reject p.gamma2 (W j n % 8380417) (CS2 j n) p.beta hg' hX0 hX1 ⟨by omega, by omega⟩
      hcb (by rcases abs_cases (decomposeLow p.gamma2 (W j n % 8380417) - CS2 j n) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
    rcases abs_cases (decomposeLow p.gamma2 ((W j n % 8380417 - CS2 j n) % 8380417)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · intro h
    by_contra hn'
    have hlt : -(p.gamma2 : ℤ) < decomposeLow p.gamma2 (W j n % 8380417) - CS2 j n ∧
        decomposeLow p.gamma2 (W j n % 8380417) - CS2 j n < p.gamma2 := by
      rcases abs_cases (decomposeLow p.gamma2 (W j n % 8380417) - CS2 j n) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    rw [(low_sub p.gamma2 (W j n % 8380417) (CS2 j n) hg' hX0 hX1 hlt).2] at h
    exact hn' h

/-- A coefficient of a sum of vectors. -/
theorem rqVec_add_get {k : ℕ} (u v : RqVec k) (j : Fin k) (n : Fin ringDegree) :
    ((u + v).get j).get n = (u.get j).get n + (v.get j).get n := by
  simp [Vector.get_eq_getElem]

/-- A coefficient of a negated vector. -/
theorem rqVec_neg_get {k : ℕ} (u : RqVec k) (j : Fin k) (n : Fin ringDegree) :
    ((-u).get j).get n = -(u.get j).get n := by
  simp [Vector.get_eq_getElem]

/-- The model's `HighBits` of an integer is the crate's `decomposeHigh` of its value. -/
theorem highBitsCoeff_int (g : ℕ) (hg : g = 95232 ∨ g = 261888) (x : ℤ) :
    (highBitsCoeff (x : Coeff) g : ℤ) = decomposeHigh g (x % 8380417) := by
  unfold highBitsCoeff
  rw [decomposeCoeff_eq _ hg, coeff_val_int]
  have hg' : (g : ℤ) = 95232 ∨ (g : ℤ) = 261888 := by rcases hg with h | h <;> simp [h]
  have := decomposeHigh_bounds hg' (Int.emod_nonneg x (b := 8380417) (by norm_num))
    (Int.emod_lt_of_pos x (b := 8380417) (by norm_num))
  simp only; omega

/-- **The hint bit**: when the second and third checks pass, FIPS 204's `MakeHint(-c t₀, w - c s₂ + c t₀)` is
the crate's `oneHint` of `LowBits(w) - c s₂ + c t₀` and `HighBits(w)`. -/
theorem hint_get (p : Params) (hg : p.gamma2 = 95232 ∨ p.gamma2 = 261888) (hb : 2 * p.beta < p.gamma2)
    {k : ℕ} (w cs2 ct0 : RqVec k) (W CS2 CT0 : ℕ → ℕ → ℤ)
    (hw : ∀ (j : Fin k) (n : Fin ringDegree), (w.get j).get n = (W j.val n.val : Coeff))
    (hc : ∀ (j : Fin k) (n : Fin ringDegree), (cs2.get j).get n = (CS2 j.val n.val : Coeff))
    (ht : ∀ (j : Fin k) (n : Fin ringDegree), (ct0.get j).get n = (CT0 j.val n.val : Coeff))
    (j : Fin k) (n : Fin ringDegree)
    (hr : |decomposeLow p.gamma2 (W j n % 8380417) - CS2 j n| < ((p.gamma2 - p.beta : ℕ) : ℤ))
    (htb : |CT0 j n| < p.gamma2) :
    ((Vector.zipWith (makeHint p) (-ct0) (w - cs2 + ct0)).get j).get n =
      decide (oneHint (decomposeLow p.gamma2 (W j n % 8380417) - CS2 j n + CT0 j n)
        (decomposeHigh p.gamma2 (W j n % 8380417)) p.gamma2 = 1) := by
  have hg' : (p.gamma2 : ℤ) = 95232 ∨ (p.gamma2 : ℤ) = 261888 := by rcases hg with h | h <;> simp [h]
  have hbg : (2 * p.beta : ℤ) < p.gamma2 := by exact_mod_cast hb
  have hX0 := Int.emod_nonneg (W j n) (b := 8380417) (by norm_num)
  have hX1 := Int.emod_lt_of_pos (W j n) (b := 8380417) (by norm_num)
  have hlt : -(p.gamma2 : ℤ) < decomposeLow p.gamma2 (W j n % 8380417) - CS2 j n ∧
      decomposeLow p.gamma2 (W j n % 8380417) - CS2 j n < p.gamma2 := by
    rcases abs_cases (decomposeLow p.gamma2 (W j n % 8380417) - CS2 j n) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  obtain ⟨hH, hL⟩ := low_sub p.gamma2 (W j n % 8380417) (CS2 j n) hg' hX0 hX1 hlt
  set R := (W j n % 8380417 - CS2 j n) % 8380417 with hR
  have hR0 : 0 ≤ R := Int.emod_nonneg _ (by norm_num)
  have hR1 : R < 8380417 := Int.emod_lt_of_pos _ (by norm_num)
  have he := hint_eq p.gamma2 R (CT0 j n) hg' hR0 hR1 (by rw [hL]; exact hlt)
    (by rcases abs_cases (CT0 j n) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
  rw [hL, hH] at he
  have hz : (Vector.zipWith (makeHint p) (-ct0) (w - cs2 + ct0)).get j =
      makeHint p ((-ct0).get j) ((w - cs2 + ct0).get j) := by simp [Vector.get_eq_getElem]
  rw [hz]
  unfold makeHint makeHintCoeff
  rw [Vector.get_ofFn, rqVec_neg_get, rqVec_add_get, rqVec_sub_get, hw, hc, ht]
  have e1 : ((W j n : Coeff) - (CS2 j n : Coeff) + (CT0 j n : Coeff)) = ((W j n - CS2 j n + CT0 j n : ℤ) : Coeff) := by
    push_cast; ring
  have e2 : ((W j n : Coeff) - (CS2 j n : Coeff) + (CT0 j n : Coeff)) + -(CT0 j n : Coeff) =
      ((W j n - CS2 j n : ℤ) : Coeff) := by push_cast; ring
  rw [e2, e1]
  have h1 := highBitsCoeff_int p.gamma2 hg (W j n - CS2 j n + CT0 j n)
  have h2 := highBitsCoeff_int p.gamma2 hg (W j n - CS2 j n)
  have e3 : (W j n - CS2 j n + CT0 j n) % 8380417 = (R + CT0 j n) % 8380417 := by rw [hR]; omega
  have e4 : (W j n - CS2 j n) % 8380417 = R := by rw [hR]; omega
  rw [e3] at h1; rw [e4, hH] at h2
  rw [decide_eq_decide, ← he, ← h1, ← h2]
  constructor
  · intro h h'; exact h (by exact_mod_cast h')
  · intro h h'; exact h (by rw [h'])



/-- `onesBelow` as a sum. -/
theorem onesBelow_eq_sum (row : ℕ → Bool) (m : ℕ) :
    onesBelow row m = ∑ n ∈ Finset.range m, if row n then 1 else 0 := by
  induction m with
  | zero => simp [onesBelow]
  | succ m ih => rw [onesBelow_succ, ih, Finset.sum_range_succ]

/-- `hintTotal` as a sum. -/
theorem hintTotal_eq_sum (rows : ℕ → ℕ → Bool) (k : ℕ) :
    hintTotal rows k = ∑ i ∈ Finset.range k, onesBelow (rows i) 256 := by
  induction k with
  | zero => simp [hintTotal]
  | succ k ih => rw [hintTotal_succ, ih, Finset.sum_range_succ]

/-- Rows that agree have the same number of ones. -/
theorem hintTotal_congr (rows rows' : ℕ → ℕ → Bool) (k : ℕ)
    (h : ∀ i < k, ∀ j < 256, rows i j = rows' i j) : hintTotal rows k = hintTotal rows' k := by
  rw [hintTotal_eq_sum, hintTotal_eq_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [onesBelow_eq_sum, onesBelow_eq_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)]

/-- The crate's hint count is `hintTotal` of the rows where `oneHint` is one. -/
theorem vecHintCount_eq (low high : Aeneas.Std.Slice Poly) (g : ℤ) (k : ℕ) :
    vecHintCount low high g k = hintTotal (fun i j =>
      decide (oneHint (coeffZ (low[i]!).simd_units j) (coeffZ (high[i]!).simd_units j) g = 1)) k := by
  rw [hintTotal_eq_sum, vecHintCount]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [onesBelow_eq_sum, polyHintCount]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold oneHint; split_ifs <;> simp_all

/-- A sum written as a left fold. -/
theorem foldl_add_eq {α : Type} (f : α → ℕ) (L : List α) (a : ℕ) :
    L.foldl (fun acc x => acc + f x) a = a + (L.map f).sum := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => rw [List.foldl_cons, ih]; simp; ring

/-- A sum over a list by its indices. -/
theorem list_sum_map {α : Type} (f : α → ℕ) (d : α) (L : List α) :
    (L.map f).sum = ∑ i ∈ Finset.range L.length, f (L.getD i d) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

/-- A sum over a vector by its indices. -/
theorem vector_sum_map {α : Type} {k : ℕ} (f : α → ℕ) (d : α) (v : Vector α k) :
    (v.toList.map f).sum = ∑ i ∈ Finset.range k, f (v.toArray.getD i d) := by
  rw [list_sum_map f d, Vector.length_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Vector.toList, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- The model's hint weight is `hintTotal` of its rows. -/
theorem modelHintWeight_eq (p : Params) (s : Samplers) (h : Vector Hint p.k) :
    (s.prims p).hintWeight h = hintTotal (modelHintRows h) p.k := by
  show h.toList.foldl (fun acc hi => acc + hintWeight hi) 0 = _
  rw [foldl_add_eq, zero_add, vector_sum_map _ (Vector.ofFn fun _ => false), hintTotal_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold hintWeight modelHintRows
  rw [foldl_add_eq, zero_add, vector_sum_map _ false, onesBelow_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases (h.toArray.getD i (Vector.ofFn fun _ => false)).toArray.getD j false <;> rfl



/-- **Entry `j` of the model's `c s`**, coefficient by coefficient: `256⁻¹ invZ` of the products of
`nttZ` of `c` and of `s_j`. -/
theorem coeffScalarVecMul_coeff {k : ℕ} (c : Rq) (s : RqVec k) (j : Fin k)
    (n : Fin polyBackend.degree) :
    polyBackend.coeff ((concreteNTTRingOps.coeffScalarVecMul c s).get j) n =
      8347681 * invZ (fun m => nttZ (coeffAt (polyBackend.coeff c)) m *
        nttZ (coeffAt (polyBackend.coeff (s.get j))) m) n := by
  simp only [LatticeCrypto.TransformOps.coeffScalarVecMul, LatticeCrypto.TransformOps.unhatVec_get,
    LatticeCrypto.TransformOps.scalarVecMul, LatticeCrypto.TransformOps.hatVec_get, Vector.get_map]
  show polyBackend.coeff (invNTT _) n = _
  rw [invNTT_coeff]
  refine congrArg (8347681 * ·) (invZ_congr (fun m hm => ?_) n n.isLt)
  have hm' : m < polyBackend.degree := hm
  rw [coeffAt_of_lt _ hm']
  show polyBackend.coeff (multiplyNTTs _ _).coeffs ⟨m, hm'⟩ = _
  rw [coeff_multiplyNTTs]
  show polyBackend.coeff (ntt c).coeffs ⟨m, hm'⟩ * polyBackend.coeff (ntt (s.get j)).coeffs ⟨m, hm'⟩ = _
  rw [ntt_coeff, ntt_coeff]



/-- **The signature bytes**: windows holding `c̃`, the packed rows of `z` and the hint fold make up
`sigEncode`. -/
theorem sig_eq_sigEncode (p : Params) (cTilde : CommitHashBytes p) (z : RqVec p.l) (h : Vector Hint p.k)
    (W : ℕ) (hW : W = 32 * rangeWidth (-(p.gamma1 : ℤ) + 1) p.gamma1) (sig : List Std.U8)
    (hlen : sig.length = p.lambda / 4 + W * p.l + (p.omega + p.k))
    (h0 : toByteArray (window sig 0 (p.lambda / 4)) = vectorToByteArray cTilde)
    (hz : ∀ i (hi : i < p.l), PackedBits (rangeWidth (-(p.gamma1 : ℤ) + 1) p.gamma1)
      (shiftedNat p.gamma1 (z.get ⟨i, hi⟩)) ((window sig (p.lambda / 4 + W * i) W).map toUInt8))
    (hh : window sig (p.lambda / 4 + W * p.l) (p.omega + p.k) =
      (hintPackFold (modelHintRows h) 0 p.omega (List.replicate (p.omega + p.k) 0#u8, 0) p.k).1)
    (htot : hintTotal (modelHintRows h) p.k ≤ p.omega) :
    toByteArray sig = sigEncode p cTilde z h := by
  rw [toByteArray_eq_iff]
  rw [toByteArray_eq_iff] at h0
  have hsplit : sig = window sig 0 (p.lambda / 4) ++ window sig (p.lambda / 4) (W * p.l) ++
      window sig (p.lambda / 4 + W * p.l) (p.omega + p.k) := by
    conv_lhs => rw [← window_all sig, hlen]
    rw [window_add, window_add]
    simp only [Nat.zero_add]
  have hzW : ∀ f : Rq, (polyZPack p f).data.toList.length = W := fun f => by
    rw [Array.length_toList, hW]; exact bitPackPoly_size_eq _ _ _
  have hwl : ∀ off w, off + w ≤ sig.length → ((window sig off w).map toUInt8).length = w :=
    fun off w h => by simp [window]; omega
  have e1 := packMap_eq W sig (p.lambda / 4) p.l (fun f => (polyZPack p f).data.toList) z
    fun i hi => ⟨hzW _, PackedBits.eq (by
      have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt hi)
      rw [hzW, hwl _ _ (by rw [Nat.mul_succ] at this; omega)]) (hz i hi) (bitPackPoly_bits _ _ _)⟩
  rw [hsplit]
  simp only [List.map_append]
  rw [h0, e1, hh, ← hintBitPack_toList p h htot]
  simp only [sigEncode, ByteArray.data_append, Array.toList_append, vectorToByteArray]
  rw [packPolyVector_data_toList]

end Bridge.MlDsa
