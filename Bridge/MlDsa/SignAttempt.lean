module

public import Bridge.MlDsa.SignMath
import all LatticeCrypto.MLDSA.Concrete.Encoding
import all LatticeCrypto.MLDSA.Concrete.NTT

/-!
# One signing attempt of `libcrux-ml-dsa` against FIPS 204

`fipsSignAttempt_eq` restates FIPS 204's signing attempt (Algorithm 7, lines 11 to 31) on the
integers the crate computes: the mask, `A y`, and the products of the challenge with `s₁`, `s₂` and
`t₀`. The checks become the crate's checks, in the crate's order, and the hint weight becomes the
count of the crate's hint rows (`crateHintRows`).

The rest links the crate's values to the model's: the decoded secret key (`decodeSk_s1_get`,
`decodeSk_s2_get`, `decodeSk_t0_get`), the mask (`mask_coeff`), the challenge (`challenge_link`,
`l1Norm_sampleInBallWithin`), the products (`smul_rep_bound`) and the encoding of `w₁`
(`w1_eq_w1Encode`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result MLDSA MLDSA.Concrete LatticeCrypto.NTTCert Bridge.Refine libcrux_ml_dsa

namespace Bridge.MlDsa


/-- The rows of the crate's hint: where `oneHint` of `LowBits(w) - c s₂ + c t₀` and `HighBits(w)`
is one. -/
def crateHintRows (g : ℕ) (W CS2 CT0 : ℕ → ℕ → ℤ) (i j : ℕ) : Bool :=
  decide (oneHint (decomposeLow g (W i j % 8380417) - CS2 i j + CT0 i j)
    (decomposeHigh g (W i j % 8380417)) g = 1)

open Classical in
/-- **FIPS 204's signing attempt on the crate's integers**: with the mask `Y`, the commitment `W`
and the products `c s₁`, `c s₂`, `c t₀` as integers in the crate's ranges, the attempt rejects
exactly at the crate's checks, in the crate's order, and otherwise returns `c̃`, `y + c s₁` and the
hint. -/
theorem fipsSignAttempt_eq (p : Params) (s : Samplers) (hg2 : p.gamma2 = 95232 ∨ p.gamma2 = 261888)
    (hb : 2 * p.beta < p.gamma2) (hb1 : p.beta < p.gamma1) (hg1 : p.gamma1 ≤ 2 ^ 19)
    (sk : SecretKey p) (aHat : TqMatrix p.k p.l) (mu rho : Bytes 64) (kappa : ℕ)
    (Y W CS1 CS2 CT0 : ℕ → ℕ → ℤ)
    (hY : ∀ (j : Fin p.l) (n : Fin ringDegree),
      (((s.prims p).expandMask rho kappa).get j).get n = (Y j.val n.val : Coeff))
    (hYb : ∀ j < p.l, ∀ n < 256, -(p.gamma1 : ℤ) < Y j n ∧ Y j n ≤ p.gamma1)
    (hW : ∀ (r : Fin p.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffMatVecMul aHat ((s.prims p).expandMask rho kappa)).get r).get n =
        (W r.val n.val : Coeff))
    (hCS1 : ∀ (j : Fin p.l) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul ((s.prims p).sampleInBall
        (attemptHash p (s.prims p) aHat mu rho kappa)) sk.s1).get j).get n = (CS1 j.val n.val : Coeff))
    (hCS1b : ∀ j < p.l, ∀ n < 256, -2 ^ 20 ≤ CS1 j n ∧ CS1 j n ≤ 2 ^ 20)
    (hCS2 : ∀ (r : Fin p.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul ((s.prims p).sampleInBall
        (attemptHash p (s.prims p) aHat mu rho kappa)) sk.s2).get r).get n = (CS2 r.val n.val : Coeff))
    (hCS2b : ∀ r < p.k, ∀ n < 256, -(p.beta : ℤ) ≤ CS2 r n ∧ CS2 r n ≤ p.beta)
    (hCT0 : ∀ (r : Fin p.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul ((s.prims p).sampleInBall
        (attemptHash p (s.prims p) aHat mu rho kappa)) sk.t0).get r).get n = (CT0 r.val n.val : Coeff))
    (hCT0b : ∀ r < p.k, ∀ n < 256, -4190208 ≤ CT0 r n ∧ CT0 r n ≤ 4190208) :
    fipsSignAttempt p (s.prims p) concreteNTTRingOps sk aHat mu rho kappa =
      if (∃ j < p.l, ∃ n < 256, ((p.gamma1 - p.beta : ℕ) : ℤ) ≤ |Y j n + CS1 j n|) then none
      else if (∃ r < p.k, ∃ n < 256, ((p.gamma2 - p.beta : ℕ) : ℤ) ≤
          |decomposeLow p.gamma2 (W r n % 8380417) - CS2 r n|) then none
      else if (∃ r < p.k, ∃ n < 256, (p.gamma2 : ℤ) ≤ |CT0 r n|) then none
      else if p.omega < hintTotal (crateHintRows p.gamma2 W CS2 CT0) p.k then none
      else
        let c := (s.prims p).sampleInBall (attemptHash p (s.prims p) aHat mu rho kappa)
        let y := (s.prims p).expandMask rho kappa
        let w := concreteNTTRingOps.coeffMatVecMul aHat y
        let ct0 := concreteNTTRingOps.coeffScalarVecMul c sk.t0
        some (⟨attemptHash p (s.prims p) aHat mu rho kappa,
          y + concreteNTTRingOps.coeffScalarVecMul c sk.s1,
          (s.prims p).makeHintVec (-ct0) (w - concreteNTTRingOps.coeffScalarVecMul c sk.s2 + ct0)⟩ :
            FIPSSignature p (s.prims p)) := by
  -- Each check of the model is the crate's check by the lemmas of `SignMath`; the hint weight is
  -- the count of the crate's hint rows once the second and third checks pass.
  set c := (s.prims p).sampleInBall (attemptHash p (s.prims p) aHat mu rho kappa) with hc
  set y := (s.prims p).expandMask rho kappa with hy
  set w := concreteNTTRingOps.coeffMatVecMul aHat y with hw
  set cs1 := concreteNTTRingOps.coeffScalarVecMul c sk.s1 with hcs1
  set cs2 := concreteNTTRingOps.coeffScalarVecMul c sk.s2 with hcs2
  set ct0 := concreteNTTRingOps.coeffScalarVecMul c sk.t0 with hct0
  have hpos1 : 0 < p.gamma1 - p.beta := by omega
  have hpos2 : 0 < p.gamma2 - p.beta := by omega
  have hpos3 : 0 < p.gamma2 := by omega
  have e1 := exceeds_iff_not_lt (y + cs1) (fun j n => Y j n + CS1 j n)
    (fun j n => by rw [rqVec_add_get, hY, hCS1]; push_cast; rfl)
    (fun j hj n hn => by
      have := hYb j hj n hn; have := hCS1b j hj n hn
      have : (p.gamma1 : ℤ) ≤ 2 ^ 19 := by exact_mod_cast hg1
      constructor <;> omega) _ hpos1
  have e2 := r0_exceeds_iff p hg2 hb w cs2 W CS2 hW hCS2 hCS2b
  have e3 := exceeds_iff_not_lt ct0 CT0 hCT0 hCT0b _ hpos3
  have e4 : (¬ ∃ r < p.k, ∃ n < 256, ((p.gamma2 - p.beta : ℕ) : ℤ) ≤
        |decomposeLow p.gamma2 (W r n % 8380417) - CS2 r n|) →
      (¬ ∃ r < p.k, ∃ n < 256, (p.gamma2 : ℤ) ≤ |CT0 r n|) →
      (s.prims p).hintWeight ((s.prims p).makeHintVec (-ct0) (w - cs2 + ct0)) =
        hintTotal (crateHintRows p.gamma2 W CS2 CT0) p.k := by
    intro n2 n3
    refine (modelHintWeight_eq p s _).trans ?_
    refine hintTotal_congr _ _ _ fun i hi j hj => ?_
    unfold modelHintRows crateHintRows
    have hg : (Vector.zipWith (makeHint p) (-ct0) (w - cs2 + ct0)).toArray.getD i
        (Vector.ofFn fun _ => false) = (Vector.zipWith (makeHint p) (-ct0) (w - cs2 + ct0)).get ⟨i, hi⟩ := by
      simp [Array.getD_eq_getD_getElem?, hi, Vector.get_eq_getElem]
    show ((Vector.zipWith (makeHint p) (-ct0) (w - cs2 + ct0)).toArray.getD i
        (Vector.ofFn fun _ => false)).toArray.getD j false = _
    rw [hg]
    have hj' : (((Vector.zipWith (makeHint p) (-ct0) (w - cs2 + ct0)).get ⟨i, hi⟩).toArray.getD j false) =
        ((Vector.zipWith (makeHint p) (-ct0) (w - cs2 + ct0)).get ⟨i, hi⟩).get ⟨j, hj⟩ := by
      have hj2 : j < ringDegree := hj
      simp [Array.getD_eq_getD_getElem?, hj2, Vector.get_eq_getElem]
    rw [hj', hint_get p hg2 hb w cs2 ct0 W CS2 CT0 hW hCS2 hCT0 ⟨i, hi⟩ ⟨j, hj⟩
      (by push Not at n2; have := n2 i hi j hj; omega)
      (by push Not at n3; have := n3 i hi j hj; rcases abs_cases (CT0 i j) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)]
  have hu : fipsSignAttempt p (s.prims p) concreteNTTRingOps sk aHat mu rho kappa =
      if polyVecNorm (y + cs1) < p.gamma1 - p.beta ∧
          polyVecNorm (Vector.map (lowBits p) (w - cs2)) < p.gamma2 - p.beta then
        if polyVecNorm ct0 < p.gamma2 ∧
            (s.prims p).hintWeight ((s.prims p).makeHintVec (-ct0) (w - cs2 + ct0)) ≤ p.omega then
          some ⟨attemptHash p (s.prims p) aHat mu rho kappa, y + cs1,
            (s.prims p).makeHintVec (-ct0) (w - cs2 + ct0)⟩
        else none
      else none := rfl
  rw [hu]
  by_cases A : ∃ j < p.l, ∃ n < 256, ((p.gamma1 - p.beta : ℕ) : ℤ) ≤ |Y j n + CS1 j n|
  · rw [ite_eq_left_of_eq_true _ _ (eq_true A), ite_eq_right_of_eq_false _ _ (eq_false fun h => e1.1 A h.1)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false A)]
  by_cases B : ∃ r < p.k, ∃ n < 256, ((p.gamma2 - p.beta : ℕ) : ℤ) ≤
      |decomposeLow p.gamma2 (W r n % 8380417) - CS2 r n|
  · rw [ite_eq_left_of_eq_true _ _ (eq_true B), ite_eq_right_of_eq_false _ _ (eq_false fun h => e2.1 B h.2)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false B),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨not_not.1 (mt e1.2 A), not_not.1 (mt e2.2 B)⟩)]
  by_cases C : ∃ r < p.k, ∃ n < 256, (p.gamma2 : ℤ) ≤ |CT0 r n|
  · rw [ite_eq_left_of_eq_true _ _ (eq_true C), ite_eq_right_of_eq_false _ _ (eq_false fun h => e3.1 C h.1)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false C), e4 B C]
  by_cases D : p.omega < hintTotal (crateHintRows p.gamma2 W CS2 CT0) p.k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true D), ite_eq_right_of_eq_false _ _ (eq_false fun h => by omega)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false D),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨not_not.1 (mt e3.2 C), by omega⟩)]



/-- **The crate's `c v` is small**: a crate value of `c v` within `±4211198` is the centered one, and
so at most `τ V` in size, when `‖c‖₁ ≤ τ` and `‖v‖∞ ≤ V`. -/
theorem smul_rep_bound {k : ℕ} (c : Rq) (v : RqVec k) (tau V : ℕ) (hc : LatticeCrypto.l1Norm c ≤ tau)
    (E : ℕ → ℕ → ℤ) (hE : ∀ (j : Fin k) (n : Fin ringDegree), (v.get j).get n = (E j.val n.val : Coeff))
    (hEb : ∀ j < k, ∀ n < 256, -(V : ℤ) ≤ E j n ∧ E j n ≤ V) (hV : V ≤ 4190208) (htV : tau * V ≤ 4169218)
    (X : ℕ → ℕ → ℤ)
    (hX : ∀ (j : Fin k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul c v).get j).get n = (X j.val n.val : Coeff))
    (hXb : ∀ j < k, ∀ n < 256, -4211198 ≤ X j n ∧ X j n ≤ 4211198) :
    ∀ j < k, ∀ n < 256, -((tau * V : ℕ) : ℤ) ≤ X j n ∧ X j n ≤ (tau * V : ℕ) := by
  intro j hj n hn
  have hvj : LatticeCrypto.cInfNorm (v.get ⟨j, hj⟩) ≤ V := by
    rw [LatticeCrypto.cInfNorm_le_iff]
    intro i
    have := hEb j hj i.val i.isLt
    rw [show (v.get ⟨j, hj⟩).get i = (E j i.val : Coeff) from hE ⟨j, hj⟩ i,
      centeredRepr_intCast _ (by omega)]
    omega
  have hmul : LatticeCrypto.cInfNorm (c * v.get ⟨j, hj⟩) ≤ tau * V :=
    (LatticeCrypto.cInfNorm_mul_le c (v.get ⟨j, hj⟩)).trans (Nat.mul_le_mul hc hvj)
  have hget : (concreteNTTRingOps.coeffScalarVecMul c v).get ⟨j, hj⟩ = c * v.get ⟨j, hj⟩ :=
    LatticeCrypto.TransformOps.coeffScalarVecMul_get (ops := concreteNTTRingOps)
      (laws := concreteNTTRingLaws) c v ⟨j, hj⟩
  have hco := LatticeCrypto.coeff_le_cInfNorm (c * v.get ⟨j, hj⟩) ⟨n, hn⟩
  have hx : (c * v.get ⟨j, hj⟩).get ⟨n, hn⟩ = (X j n : Coeff) := by
    rw [← hget]; exact hX ⟨j, hj⟩ ⟨n, hn⟩
  rw [hx] at hco
  have hre := rep_eq_centered (X j n) (hXb j hj n hn) _ rfl (by omega)
  rw [← hre] at hco
  omega



/-- The model's bounded `SampleInBall` has `ℓ₁` norm at most `τ`. -/
theorem l1Norm_sampleInBallWithin (tau n : ℕ) (htau : 0 < tau ∧ tau ≤ 256) (hn : 8 ≤ n)
    (seed : List Std.U8) :
    LatticeCrypto.l1Norm ((sampleInBallWithin tau n (toByteArray seed)).getD 0) ≤ tau := by
  rw [sampleInBallWithin_eq tau htau seed n hn]
  split
  · rename_i h
    rw [Option.getD_some]
    exact l1Norm_ball tau _ (ballOk_feed _ _ _ (ballOk_init _ _ htau.2)) h htau.2
  · rw [Option.getD_none]
    have h0 : LatticeCrypto.l1Norm (0 : Rq) = 0 := by
      unfold LatticeCrypto.l1Norm LatticeCrypto.l1NormOf
      refine Finset.sum_eq_zero fun i _ => ?_
      show (LatticeCrypto.centeredRepr ((0 : Rq).get i)).natAbs = 0
      rw [Rq.get_zero]; rfl
    rw [h0]; exact Nat.zero_le _



/-- A coefficient of `BitUnpack` on the crate's bytes. -/
theorem bitUnpackPoly_toByteArray_get (l : List Std.U8) (a b : ℤ) (n : ℕ) (hn : n < 256) :
    (bitUnpackPoly (toByteArray l) a b).get ⟨n, hn⟩ =
      ((b - (bitsNat (rangeWidth a b) fun t => byteBit l (rangeWidth a b * n + t) : ℕ) : ℤ) : Coeff) := by
  refine bitUnpackPoly_get_eq _ _ _ n hn _ (bitsNat_lt _ _) fun t ht => ?_
  rw [bitsNat_testBit, decide_eq_true ht, Bool.true_and,
    ← byteBit_bytesU8, ← eq_bytesU8 l _ rfl]

/-- A slice of the crate's bytes is a window. -/
theorem sliceByteArray_toByteArray (l : List Std.U8) (off len : ℕ) (h : off + len ≤ l.length) :
    sliceByteArray (toByteArray l) off len = toByteArray (window l off len) := by
  apply ByteArray.ext
  show (Array.ofFn fun i : Fin len => ((toByteArray l)[off + i.val]?).getD 0) =
    ((window l off len).map toUInt8).toArray
  apply Array.ext (by simp [window]; omega)
  intro i h1 h2
  simp only [Array.getElem_ofFn, List.getElem_toArray, List.getElem_map]
  have hs : (toByteArray l).size = l.length := by simp [toByteArray, ByteArray.size]
  have h1' : i < len := by simpa using h1
  have hi : off + i < (toByteArray l).size := by omega
  rw [getElem?_pos (toByteArray l) (off + i) hi, Option.getD_some]
  have hw : (window l off len)[i]'(by simp [window]; omega) = l[off + i]'(by omega) := by
    simp [window]
  simp only [hw]
  show ((l.map toUInt8).toArray)[off + i]'(by simp; omega) = _
  simp

/-- A window of a window. -/
theorem window_window (l : List Std.U8) (a b c d : ℕ) (h : c + d ≤ b) :
    window (window l a b) c d = window l (a + c) d := by
  simp only [window, List.drop_take, List.drop_drop, List.take_take]
  rw [show min d (b - c) = d by omega, Nat.add_comm]



/-- A coefficient of `s₁` in the model's decoded secret key. -/
theorem decodeSk_s1_get (p : Params) (sk : List Std.U8) (W : ℕ) (hW : W = polyEtaPackedBytes p)
    (hlen : 128 + W * p.l ≤ sk.length) (i : ℕ) (hi : i < p.l) (m : ℕ) (hm : m < 256) :
    ((decodeSk p (toByteArray sk)).s1.get ⟨i, hi⟩).get ⟨m, hm⟩ =
      (((p.eta : ℤ) - (bitsNat (rangeWidth (-(p.eta : ℤ)) p.eta) fun t =>
        byteBit (window sk (128 + W * i) W) (rangeWidth (-(p.eta : ℤ)) p.eta * m + t) : ℕ) : ℤ) : Coeff) := by
  show ((unpackPolyVector p.l (polyEtaPackedBytes p)
    (sliceByteArray (toByteArray sk) 128 (p.l * polyEtaPackedBytes p)) (polyEtaUnpack p)).get ⟨i, hi⟩).get
      ⟨m, hm⟩ = _
  subst hW
  set W := polyEtaPackedBytes p
  rw [sliceByteArray_toByteArray _ _ _ (by rw [Nat.mul_comm]; omega)]
  simp only [unpackPolyVector, Vector.get_ofFn]
  have hiW : i * W + W ≤ p.l * W := by
    have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; exact this
  rw [sliceByteArray_toByteArray _ _ _ (by simp [window]; rw [Nat.mul_comm] at hlen; omega),
    window_window _ _ _ _ _ hiW, polyEtaUnpack, bitUnpackPoly_toByteArray_get, Nat.mul_comm i W]

/-- A coefficient of `s₂` in the model's decoded secret key. -/
theorem decodeSk_s2_get (p : Params) (sk : List Std.U8) (W : ℕ) (hW : W = polyEtaPackedBytes p)
    (hlen : 128 + W * p.l + W * p.k ≤ sk.length) (i : ℕ) (hi : i < p.k) (m : ℕ) (hm : m < 256) :
    ((decodeSk p (toByteArray sk)).s2.get ⟨i, hi⟩).get ⟨m, hm⟩ =
      (((p.eta : ℤ) - (bitsNat (rangeWidth (-(p.eta : ℤ)) p.eta) fun t =>
        byteBit (window sk (128 + W * p.l + W * i) W) (rangeWidth (-(p.eta : ℤ)) p.eta * m + t) : ℕ) : ℤ) :
          Coeff) := by
  show ((unpackPolyVector p.k (polyEtaPackedBytes p)
    (sliceByteArray (toByteArray sk) (128 + p.l * polyEtaPackedBytes p) (p.k * polyEtaPackedBytes p))
      (polyEtaUnpack p)).get ⟨i, hi⟩).get ⟨m, hm⟩ = _
  subst hW
  set W := polyEtaPackedBytes p
  have hl2 : 128 + p.l * W + p.k * W ≤ sk.length := by rw [Nat.mul_comm p.l, Nat.mul_comm p.k]; omega
  rw [sliceByteArray_toByteArray _ _ _ hl2]
  simp only [unpackPolyVector, Vector.get_ofFn]
  have hiW : i * W + W ≤ p.k * W := by
    have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; exact this
  rw [sliceByteArray_toByteArray _ _ _ (by simp [window]; omega),
    window_window _ _ _ _ _ hiW, polyEtaUnpack, bitUnpackPoly_toByteArray_get, Nat.mul_comm i W,
    Nat.mul_comm p.l W]

/-- A coefficient of `t₀` in the model's decoded secret key. -/
theorem decodeSk_t0_get (p : Params) (sk : List Std.U8) (W : ℕ) (hW : W = polyEtaPackedBytes p)
    (hlen : 128 + W * p.l + W * p.k + 416 * p.k ≤ sk.length) (i : ℕ) (hi : i < p.k) (m : ℕ)
    (hm : m < 256) :
    ((decodeSk p (toByteArray sk)).t0.get ⟨i, hi⟩).get ⟨m, hm⟩ =
      (((4096 : ℤ) - (bitsNat 13 fun t =>
        byteBit (window sk (128 + W * p.l + W * p.k + 416 * i) 416) (13 * m + t) : ℕ) : ℤ) : Coeff) := by
  show ((unpackPolyVector p.k polyT0PackedBytes
    (sliceByteArray (toByteArray sk) (128 + p.l * polyEtaPackedBytes p + p.k * polyEtaPackedBytes p)
      (p.k * polyT0PackedBytes)) polyT0Unpack).get ⟨i, hi⟩).get ⟨m, hm⟩ = _
  have h416 : polyT0PackedBytes = 416 := rfl
  subst hW
  set W := polyEtaPackedBytes p
  have hl2 : 128 + p.l * W + p.k * W + p.k * 416 ≤ sk.length := by
    rw [Nat.mul_comm p.l, Nat.mul_comm p.k W, Nat.mul_comm p.k 416]; omega
  rw [h416, sliceByteArray_toByteArray _ _ _ hl2]
  simp only [unpackPolyVector, Vector.get_ofFn]
  have hiW : i * 416 + 416 ≤ p.k * 416 := by
    have := Nat.mul_le_mul_right 416 (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; exact this
  rw [sliceByteArray_toByteArray _ _ _ (by simp [window]; omega),
    window_window _ _ _ _ _ hiW, polyT0Unpack, bitUnpackPoly_toByteArray_get]
  have hw : rangeWidth (-(2 ^ (droppedBits - 1) - 1 : ℤ)) (2 ^ (droppedBits - 1) : ℤ) = 13 := by decide
  rw [hw, Nat.mul_comm i 416, Nat.mul_comm p.l W, Nat.mul_comm p.k W]
  rfl



/-- Cloning an array of polynomials gives it back. -/
theorem poly_array_clone {n : Usize} (a : Std.Array Poly n) :
    core.array.CloneArray.clone
      (polynomial.PolynomialRingElement.Insts.CoreCloneClone
        portableOps.corecloneCloneInst portableOps) a = ok a := by
  apply array_clone_eq
  intro x
  simp only [polynomial.PolynomialRingElement.Insts.CoreCloneClone.clone]
  rw [array_clone_eq _ (fun _ => rfl)]
  simp only [bind_ok]



/-- **`w1Encode`**: bytes whose windows hold the rows of `w₁` packed are `w1Encode`. -/
theorem w1_eq_w1Encode (p : Params) (w : ℕ) (hw : simpleWidth ((modulus - 1) / (2 * p.gamma2) - 1) = w)
    (w1 : Vector High p.k) (ser : List Std.U8) (hlen : ser.length = 32 * w * p.k)
    (h : ∀ i (hi : i < p.k), PackedBits w (coeffNat (w1.get ⟨i, hi⟩))
      ((window ser (32 * w * i) (32 * w)).map toUInt8)) :
    ser.map toUInt8 = w1Encode p w1 := by
  rw [w1Encode_eq, eq_window_append ser 0 (32 * w) p.k (by omega), List.map_append, List.map_flatten,
    List.map_map]
  simp only [window, List.take_zero, List.drop_zero, List.map_nil, List.nil_append, Nat.zero_add]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Vector.getElem_toList]
  have hb := simpleBitPackPoly_bits (w1[i]) ((modulus - 1) / (2 * p.gamma2) - 1)
  have hs := simpleBitPackPoly_size_eq (w1[i]) ((modulus - 1) / (2 * p.gamma2) - 1)
  rw [hw] at hb hs
  refine PackedBits.eq ?_ (h i hi1) hb
  have hiw : 32 * w * i + 32 * w ≤ ser.length := by
    have := Nat.mul_le_mul_left (32 * w) (Nat.succ_le_of_lt hi1); rw [Nat.mul_succ] at this; omega
  rw [Array.length_toList]
  show _ = (simpleBitPackPoly (w1[i]) ((modulus - 1) / (2 * p.gamma2) - 1)).size
  rw [hs]; simp; omega



/-- **The mask**: row `k` of the crate's mask is row `k` of the model's `ExpandMask`. -/
theorem mask_coeff (s : Samplers) (p : Params) (ge : ℕ) (hge : ge = 17 ∨ ge = 19) (hg : p.gamma1 = 2 ^ ge)
    (hpz : polyZPackedBytes p = 32 * (ge + 1)) (rho : Bytes 64) (seed : List Std.U8)
    (hseed : toByteArray seed = vectorToByteArray rho) (ds k : ℕ) (P : Poly)
    (h : MaskRow seed ds ge k P) (hk : k < p.l) (n : ℕ) (hn : n < 256) :
    ((((s.prims p).expandMask rho ds).get ⟨k, hk⟩).get ⟨n, hn⟩) =
      (coeffZ P.simd_units n : Coeff) := by
  have hr : ((s.prims p).expandMask rho ds).get ⟨k, hk⟩ =
      polyZUnpack p (VCVio.Algorithms.Keccak.shake256 (vectorToByteArray rho ++ twoBytes (ds + k))
        (polyZPackedBytes p)) := Vector.get_ofFn _ _
  rw [hr, polyZUnpack_get p ge hge hg _ n hn, h n hn, ← etaSeed_eq rho seed hseed, hpz]
  rfl



/-- **The challenge**: when the model's bounded `SampleInBall` succeeds, the crate's shuffle fills all
positions, and its coefficients, in `[-1, 1]`, are the model's. -/
theorem challenge_link (tau n : ℕ) (htau : 0 < tau ∧ tau ≤ 256) (hn : 8 ≤ n) (seed : List Std.U8)
    (h : (sampleInBallWithin tau n (toByteArray seed)).isSome) :
    (ballFeed (ballInit tau (leVal (ballStr seed 8))) ((ballStr seed (8 + (n - 8))).drop 8)).1 = 256 ∧
      ∀ m (hm : m < 256), ((sampleInBallWithin tau n (toByteArray seed)).getD 0).get ⟨m, hm⟩ =
        (((ballFeed (ballInit tau (leVal (ballStr seed 8)))
          ((ballStr seed (8 + (n - 8))).drop 8)).2.2[m]! : ℤ) : Coeff) ∧
        -1 ≤ (ballFeed (ballInit tau (leVal (ballStr seed 8)))
          ((ballStr seed (8 + (n - 8))).drop 8)).2.2[m]! ∧
        (ballFeed (ballInit tau (leVal (ballStr seed 8)))
          ((ballStr seed (8 + (n - 8))).drop 8)).2.2[m]! ≤ 1 := by
  rw [show 8 + (n - 8) = n by omega]
  rw [sampleInBallWithin_eq tau htau seed n hn] at h ⊢
  have hok := ballOk_feed tau _ ((ballStr seed n).drop 8) (ballOk_init tau (leVal (ballStr seed 8)) htau.2)
  obtain ⟨-, -, hl, hv, -, -⟩ := hok
  split at h
  · rename_i h256
    refine ⟨h256, fun m hm => ?_⟩
    rw [ite_eq_left h256, Option.getD_some]
    have hmem := hv ((ballFeed (ballInit tau (leVal (ballStr seed 8))) ((ballStr seed n).drop 8)).2.2[m]!) (by rw [getElem!_pos _ m (by rw [hl]; exact hm)]; exact List.getElem_mem _)
    refine ⟨?_, hmem⟩
    rw [show (polyOf _).get ⟨m, hm⟩ = polyBackend.coeff (polyOf (ballArr
      (ballFeed (ballInit tau (leVal (ballStr seed 8))) ((ballStr seed n).drop 8)).2.2)) ⟨m, hm⟩ from rfl,
      coeff_polyOf, ballArr_getD _ _ (by rw [hl]; exact hm)]
  · simp at h

end Bridge.MlDsa
