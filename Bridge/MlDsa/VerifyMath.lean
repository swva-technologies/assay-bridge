module

public import Bridge.MlDsa.SignLoop
import all LatticeCrypto.MLDSA.Concrete.Encoding
import all LatticeCrypto.MLDSA.Concrete.NTT
import all LatticeCrypto.MLDSA.Concrete.Rounding

/-!
# Verification in `libcrux-ml-dsa` against FIPS 204

The pieces of `verify_internal` shared by the three parameter sets. The crate's `w'_approx`
against the model's `computeWApprox` (`wapprox_link`), its `t₁` (`pkDecode_t1_get`) and the hash
of the verification key (`hashPublicKey_decode`); the crate's `UseHint` and the hash of the packed
`w'₁` against the model's commitment hash (`verify_hash_link`); the weight of well-formed hints
(`hintWeight_le`); and the model's `sigDecode` on the signature bytes (`sigDecode_cases`). They
give the model's verdict in each of the crate's cases: malformed hints (`verify_reject_hints`),
a response too large (`verify_reject_norm`), and otherwise acceptance exactly when the
recomputed hash is the signature's `c̃` (`verify_accept`). The sampling bounds of the crate give
the model's (`verifyWithin_of`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result MLDSA MLDSA.Concrete LatticeCrypto.NTTCert Bridge.Refine libcrux_ml_dsa
  VCVio.Algorithms

namespace Bridge.MlDsa

/-- A layer of the inverse NTT commutes with differences. -/
theorem invLayer_sub (s : ℕ) (a b : ℕ → Coeff) :
    invLayer s (fun m => a m - b m) = fun n => invLayer s a n - invLayer s b n := by
  funext n; unfold invLayer; split_ifs <;> ring

/-- `invZ` commutes with differences. -/
theorem invZ_sub (a b : ℕ → Coeff) (n : ℕ) :
    invZ (fun m => a m - b m) n = invZ a n - invZ b n := by
  simp only [invZ, invLayer_sub]

/-- A coefficient of an entry of a difference of vectors in the NTT domain. -/
theorem tqVec_sub_coeff {k : ℕ} (u v : Vector Tq k) (r : Fin k) (m : Fin polyBackend.degree) :
    polyBackend.coeff ((u - v).get r).coeffs m =
      polyBackend.coeff (u.get r).coeffs m - polyBackend.coeff (v.get r).coeffs m := by
  simp only [Vector.get_eq_getElem, Vector.getElem_sub]
  exact LatticeCrypto.NegacyclicRing.coeff_sub coeffRing _ _ m

/-- **`w'_approx`**: the crate's `compute_w_approx`, on the model's `Â`, the NTT of the model's `z`
and challenge, and the model's `t₁`, gives the model's `NTT⁻¹(Â ẑ - ĉ NTT(t₁ 2^d))`. -/
theorem wapprox_link (p : Params) (s : Samplers) (aHat : TqMatrix p.k p.l) (c : Rq) (z : RqVec p.l)
    (t1 : Vector Power2High p.k) (A Zn T1 res : Slice Poly) (Cn : Poly)
    (hA : ∀ (r : Fin p.k) (j : Fin p.l) (m : Fin polyBackend.degree),
      polyBackend.coeff ((aHat.get r).get j).coeffs m = coeffQ (A[r.val * p.l + j.val]!).simd_units m.val)
    (hZn : ∀ j (hj : j < p.l), ∀ m < 256, coeffQ (Zn[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (z.get ⟨j, hj⟩))) m)
    (hC : ∀ m < 256, coeffQ Cn.simd_units m = nttZ (coeffAt (polyBackend.coeff c)) m)
    (hT1 : ∀ r (hr : r < p.k) (m : Fin ringDegree), (t1.get ⟨r, hr⟩).get m = coeffQ (T1[r]!).simd_units m.val)
    (hres : ∀ r < p.k, ∀ n < 256, coeffQ (res[r]!).simd_units n = wApproxRow A Zn T1 Cn p.l r n)
    (r : Fin p.k) (n : Fin ringDegree) :
    ((computeWApprox p (s.prims p) concreteNTTRingOps aHat c z t1).get r).get n =
      (coeffZ (res[r.val]!).simd_units n.val : Coeff) := by
  have e1 : polyBackend.coeff ((computeWApprox p (s.prims p) concreteNTTRingOps aHat c z t1).get r) n =
      polyBackend.coeff ((concreteNTTRingOps.coeffMatVecMul aHat z).get r) n -
        polyBackend.coeff ((concreteNTTRingOps.coeffScalarVecMul c ((s.prims p).power2RoundShiftVec t1)).get r) n := by
    simp only [computeWApprox, LatticeCrypto.TransformOps.coeffMatVecMul,
      LatticeCrypto.TransformOps.coeffScalarVecMul, LatticeCrypto.TransformOps.unhatVec_get]
    show polyBackend.coeff (invNTT _) n = polyBackend.coeff (invNTT _) n - polyBackend.coeff (invNTT _) n
    rw [invNTT_coeff, invNTT_coeff, invNTT_coeff, ← mul_sub, ← invZ_sub]
    refine congrArg (8347681 * ·) (invZ_congr (fun m hm => ?_) n.val n.isLt)
    have hm' : m < polyBackend.degree := hm
    rw [coeffAt_of_lt _ hm', coeffAt_of_lt _ hm', coeffAt_of_lt _ hm']
    generalize LatticeCrypto.TransformOps.matVecMul concreteNTTRingOps aHat _ = u
    generalize LatticeCrypto.TransformOps.scalarVecMul concreteNTTRingOps _ _ = v
    exact tqVec_sub_coeff u v r ⟨m, hm'⟩
  rw [show ((coeffZ (res[r.val]!).simd_units n.val : ℤ) : Coeff) =
    coeffQ (res[r.val]!).simd_units n.val from rfl, hres r.val r.isLt n.val n.isLt]
  show polyBackend.coeff ((computeWApprox p (s.prims p) concreteNTTRingOps aHat c z t1).get r) n = _
  rw [e1]
  rw [coeffMatVecMul_coeff, coeffScalarVecMul_coeff, wApproxRow, invZ_sub, mul_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine congrArg (8347681 * ·) (invZ_congr (fun m hm => ?_) n.val n.isLt)
    unfold rowDot
    rw [← Fin.sum_univ_eq_sum_range (fun j => coeffQ (A[r.val * p.l + j]!).simd_units m * coeffQ (Zn[j]!).simd_units m)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeffAt_of_lt _ (show m < polyBackend.degree from hm), hA r j ⟨m, hm⟩, hZn j.val j.isLt m hm]
  · refine congrArg (8347681 * ·) (invZ_congr (fun m hm => ?_) n.val n.isLt)
    rw [hC m hm, mul_comm]
    refine congrArg (· * _) (nttZ_congr (fun m' hm' => ?_) m hm)
    rw [coeffAt_of_lt _ (show m' < polyBackend.degree from hm')]
    show ((s.prims p).power2RoundShiftVec t1 |>.get r).get ⟨m', hm'⟩ = _
    have hv : ((s.prims p).power2RoundShiftVec t1).get r = power2RoundShift (t1.get r) := Vector.get_map _ _ _
    erw [hv]
    unfold power2RoundShift
    have hv2 := Vector.get_map (t1.get r) (fun x => (power2Scale : Coeff) * x) ⟨m', hm'⟩
    erw [hv2]
    have h1 := hT1 r.val r.isLt ⟨m', hm'⟩
    erw [h1, mul_comm]
    rfl

/-- A coefficient of `t₁` in the model's decoded public key. -/
theorem pkDecode_t1_get (p : Params) (vk : List Std.U8) (hlen : 32 + 320 * p.k ≤ vk.length) (i : ℕ)
    (hi : i < p.k) (m : ℕ) (hm : m < 256) :
    ((pkDecode p (toByteArray vk)).2.get ⟨i, hi⟩).get ⟨m, hm⟩ =
      ((bitsNat 10 fun t => byteBit (window vk (32 + 320 * i) 320) (10 * m + t) : ℕ) : Coeff) := by
  show ((unpackPolyVector p.k polyT1PackedBytes
    (sliceByteArray (toByteArray vk) 32 (p.k * polyT1PackedBytes)) polyT1Unpack).get ⟨i, hi⟩).get ⟨m, hm⟩ = _
  have h320 : polyT1PackedBytes = 320 := rfl
  rw [h320, sliceByteArray_toByteArray _ _ _ (by rw [Nat.mul_comm]; omega)]
  simp only [unpackPolyVector, Vector.get_ofFn]
  have hiW : i * 320 + 320 ≤ p.k * 320 := by
    have := Nat.mul_le_mul_right 320 (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; exact this
  rw [sliceByteArray_toByteArray _ _ _ (by simp [window]; omega), window_window _ _ _ _ _ hiW, polyT1Unpack]
  have hw : simpleWidth (2 ^ (Nat.log2 (modulus - 1) + 1 - droppedBits) - 1) = 10 := by decide
  refine simpleBitUnpackPoly_get _ _ m hm _ (by rw [hw]; exact bitsNat_lt _ _) fun t ht => ?_
  rw [hw] at ht ⊢
  rw [bitsNat_testBit, decide_eq_true ht, Bool.true_and, Nat.mul_comm i 320,
    ← byteBit_bytesU8, ← eq_bytesU8 _ _ rfl]

/-- Bytes whose numbers are read off their own bits hold those numbers. -/
theorem packedBits_of_bits (w : ℕ) (hw : 0 < w) (l : List Std.U8) (vals : ℕ → ℕ)
    (h : ∀ n, n * w < 8 * l.length → vals n = bitsNat w fun t => byteBit l (w * n + t)) :
    PackedBits w vals (l.map toUInt8) := by
  intro i hi j hj
  simp only [List.length_map] at hi
  have hn : (8 * i + j) / w * w < 8 * l.length := by
    have := Nat.div_mul_le_self (8 * i + j) w; omega
  rw [h _ hn, bitsNat_testBit, decide_eq_true (Nat.mod_lt _ hw), Bool.true_and,
    Nat.div_add_mod]
  unfold byteBit
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some, getElem!_pos l i hi]
  simp only [toUInt8]
  simp
  exact BitVec.testBit_toNat _

/-- **`tr`**: the model's hash of the decoded public key is the hash of the public key's bytes. -/
theorem hashPublicKey_decode (p : Params) (s : Samplers) (vk : List Std.U8) (hlen : vk.length = 32 + 320 * p.k) :
    (s.prims p).hashPublicKey (pkDecode p (toByteArray vk)).1 (pkDecode p (toByteArray vk)).2 =
      hashBytes (toByteArray vk) 64 := by
  show hashBytes (pkEncode p _ _) 64 = _
  rw [← vk_eq_pkEncode p (pkDecode p (toByteArray vk)).1 (pkDecode p (toByteArray vk)).2 vk hlen
    (byteArrayToVector_window vk 0 32 (by omega)).symm fun i hi =>
    packedBits_of_bits 10 (by norm_num) _ _ fun n hn => ?_]
  have hn' : n < 256 := by simp [window] at hn; omega
  simp only [coeffNat, dite_eq_left hn']
  rw [pkDecode_t1_get p vk (by omega) i hi n hn', ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_trans (bitsNat_lt _ _) (by decide))]

/-- The model's `UseHint` coefficient is the crate's `useOneHint` of its value. -/
theorem useHintCoeff_int (g : ℕ) (hg : g = 95232 ∨ g = 261888) (hb : Bool) (x : ℤ) :
    (useHintCoeff hb (x : Coeff) g : ℤ) = useOneHint g (x % 8380417) (if hb then 1 else 0) := by
  have hg' : (g : ℤ) = 95232 ∨ (g : ℤ) = 261888 := by rcases hg with h | h <;> simp [h]
  have hx0 := Int.emod_nonneg x (b := 8380417) (by norm_num)
  have hx1 := Int.emod_lt_of_pos x (b := 8380417) (by norm_num)
  have hb2 := decomposeHigh_bounds hg' hx0 hx1
  unfold useHintCoeff useOneHint
  rw [decomposeCoeff_eq _ hg, coeff_val_int]
  have hm : (modulus - 1) / (2 * g) = 8380416 / (2 * g) := rfl
  rcases hg with rfl | rfl <;> push_cast at hb2 <;>
    generalize decomposeHigh _ (x % 8380417) = H at * <;> generalize decomposeLow _ (x % 8380417) = Lo at * <;>
    cases hb <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] <;> (try split_ifs) <;> push_cast <;> omega

/-- `UseHint` gives a value below `(q - 1) / (2 γ₂)`: `44` for `γ₂ = 95232`, `16` for `γ₂ = 261888`. -/
theorem useOneHint_lt_width (g R h : ℤ) (hg : g = 95232 ∨ g = 261888) (h0 : 0 ≤ R) (h1 : R < 8380417) :
    0 ≤ useOneHint g R h ∧ useOneHint g R h < 8380416 / (2 * g) := by
  have hb2 := decomposeHigh_bounds hg h0 h1
  unfold useOneHint
  rcases hg with rfl | rfl <;> split_ifs <;> omega

/-- `UseHint` gives a number below `(q - 1) / (2 γ₂)`. -/
theorem useOneHint_bounds (g R h : ℤ) (hg : g = 95232 ∨ g = 261888) (h0 : 0 ≤ R) (h1 : R < 8380417) :
    0 ≤ useOneHint g R h ∧ useOneHint g R h < 44 := by
  have hb2 := decomposeHigh_bounds hg h0 h1
  unfold useOneHint
  rcases hg with rfl | rfl <;> split_ifs <;> omega

/-- A coefficient of the model's `UseHint` as the crate computes it. -/
theorem coeffNat_useHint (p : Params) (hg : p.gamma2 = 95232 ∨ p.gamma2 = 261888) (hb : Hint) (f : Rq)
    (x : ℤ) (m : ℕ) (hm : m < 256) (hf : f.get ⟨m, hm⟩ = (x : Coeff)) :
    coeffNat (useHint p hb f) m =
      (useOneHint p.gamma2 (x % 8380417) (if hb.get ⟨m, hm⟩ then 1 else 0)).toNat := by
  have hi := useHintCoeff_int p.gamma2 hg (hb.get ⟨m, hm⟩) x
  have hg' : (p.gamma2 : ℤ) = 95232 ∨ (p.gamma2 : ℤ) = 261888 := by rcases hg with h | h <;> simp [h]
  have hu := useOneHint_bounds _ (x % 8380417) (if hb.get ⟨m, hm⟩ then 1 else 0) hg'
    (Int.emod_nonneg x (b := 8380417) (by norm_num)) (Int.emod_lt_of_pos x (b := 8380417) (by norm_num))
  have hlt : useHintCoeff (hb.get ⟨m, hm⟩) (x : Coeff) p.gamma2 < modulus := by
    have hq : (modulus : ℤ) = 8380417 := rfl
    have : (useHintCoeff (hb.get ⟨m, hm⟩) (x : Coeff) p.gamma2 : ℤ) < modulus := by rw [hq]; omega
    exact_mod_cast this
  simp only [coeffNat, dite_eq_left hm, useHint]
  rw [Vector.get_ofFn, hf, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  omega

/-- **The recomputed commitment hash**: the crate hashes `μ` with the packed `UseHint` of `w'_approx`,
which is FIPS 204's `H(μ ‖ w1Encode(w'₁))`. -/
theorem verify_hash_link (p : Params) (s : Samplers) (w : ℕ)
    (hw : simpleWidth ((modulus - 1) / (2 * p.gamma2) - 1) = w) (hg : p.gamma2 = 95232 ∨ p.gamma2 = 261888)
    (h : Vector Hint p.k) (v : RqVec p.k) (W H : ℕ → ℕ → ℤ)
    (hW : ∀ (r : Fin p.k) (n : Fin ringDegree), (v.get r).get n = (W r.val n.val : Coeff))
    (hH : ∀ (r : Fin p.k) (n : Fin ringDegree), H r.val n.val = if (h.get r).get n then 1 else 0)
    (mu : Bytes 64) (mr ser out : List Std.U8) (hmr : toByteArray mr = vectorToByteArray mu)
    (hlen : ser.length = 32 * w * p.k)
    (hser : ∀ i < p.k, PackedBits w (fun n => (useOneHint p.gamma2 (W i n % 8380417) (H i n)).toNat)
      ((window ser (32 * w * i) (32 * w)).map toUInt8))
    (hout : toByteArray out = Keccak.shake256 ⟨(mr.map toUInt8 ++ ser.map toUInt8).toArray⟩ (p.lambda / 4)) :
    toByteArray out = vectorToByteArray ((s.prims p).hashCommitment mu
      ((s.prims p).w1Encode ((s.prims p).useHintVec h v))) := by
  have hw0 : 0 < w := by rw [← hw]; unfold simpleWidth; omega
  have he := w1_eq_w1Encode p w hw ((s.prims p).useHintVec h v) ser hlen (fun i hi => by
    refine PackedBits.congr hw0 (N := 256) ?_ (fun n hn => ?_) (hser i hi)
    · simp only [List.length_map, window, List.length_take]; omega
    · have hv : ((s.prims p).useHintVec h v).get ⟨i, hi⟩ = useHint p (h.get ⟨i, hi⟩) (v.get ⟨i, hi⟩) := by
        show (Vector.zipWith (useHint p) h v).get _ = _
        simp only [Vector.get_eq_getElem, Vector.getElem_zipWith]
      erw [hv]
      rw [coeffNat_useHint p hg _ _ (W i n) n hn (hW ⟨i, hi⟩ ⟨n, hn⟩), hH ⟨i, hi⟩ ⟨n, hn⟩])
  show _ = vectorToByteArray (hashBytes _ _)
  unfold hashBytes
  rw [vectorToByteArray_byteArrayToVector _ _ (Keccak.shake256_size _ _), hout]
  congr 1
  apply ByteArray.ext
  rw [ByteArray.data_append, ← hmr]
  show _ = (mr.map toUInt8).toArray ++ (w1Encode p ((s.prims p).useHintVec h v)).toArray
  rw [← he]; simp

/-- A hint row of the encoding sets at most as many bits as the row has bytes. -/
theorem onesBelow_hint_le (b : ℕ → ℕ) (ω i : ℕ) (row : ℕ → Bool)
    (hrow : ∀ j < 256, row j = true → hintBit b ω i j) :
    onesBelow row 256 ≤ hEnd b ω i - hStart b ω i := by
  unfold onesBelow
  have hnd : ((List.range 256).filter row).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc ((List.range 256).filter row).toFinset.card
      ≤ ((Finset.Ico (hStart b ω i) (hEnd b ω i)).image b).card := by
        refine Finset.card_le_card fun j hj => ?_
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
        obtain ⟨t, h1, h2, h3⟩ := hrow j hj.1 hj.2
        exact Finset.mem_image.2 ⟨t, Finset.mem_Ico.2 ⟨h1, h2⟩, h3⟩
    _ ≤ (Finset.Ico (hStart b ω i) (hEnd b ω i)).card := Finset.card_image_le
    _ = hEnd b ω i - hStart b ω i := Nat.card_Ico _ _

open Classical in
/-- **The hint weight**: hints of a well-formed encoding set at most `ω` bits. -/
theorem hintWeight_le (p : Params) (s : Samplers) (b : ℕ → ℕ) (h : RowsOk b p.omega p.k) :
    (s.prims p).hintWeight (Vector.ofFn fun i : Fin p.k => hintRowVec b p.omega i.val) ≤ p.omega := by
  refine le_trans (le_of_eq (modelHintWeight_eq p s _)) ?_
  have key : ∀ n ≤ p.k, hintTotal (modelHintRows (Vector.ofFn fun i : Fin p.k => hintRowVec b p.omega i.val)) n ≤
      hStart b p.omega n := by
    intro n
    induction n with
    | zero => intro _; simp [hintTotal]
    | succ n ih =>
      intro hn
      rw [hintTotal_succ]
      have h1 := ih (by omega)
      have h2 := onesBelow_hint_le b p.omega n
        (modelHintRows (Vector.ofFn fun i : Fin p.k => hintRowVec b p.omega i.val) n) fun j hj hr => by
        rw [modelHintRows_get _ n (by omega) j hj] at hr
        simp only [Vector.get_ofFn, hintRowVec] at hr
        exact of_decide_eq_true (by convert hr)
      have h3 := (h n (by omega)).1
      show _ ≤ hEnd b p.omega n
      omega
  have hs : ∀ n ≤ p.k, hStart b p.omega n ≤ p.omega := by
    intro n hn
    cases n with
    | zero => simp [hStart]
    | succ n => exact (h n (by omega)).2.1
  exact le_trans (key p.k le_rfl) (hs p.k le_rfl)

/-- A byte of the crate's bytes, as a number. -/
theorem getByteD_toByteArray (l : List Std.U8) (t : ℕ) : (getByteD (toByteArray l) t).toNat = lbyte l t := by
  unfold getByteD lbyte
  by_cases h : t < l.length
  · have hs : t < (toByteArray l).size := by simp [toByteArray, ByteArray.size, h]
    rw [getElem?_pos (toByteArray l) t hs, Option.getD_some, getElem!_pos l t h]
    show ((List.map toUInt8 l).toArray[t]'(by simpa using h)).toNat = _
    simp only [List.getElem_toArray, List.getElem_map, toUInt8]
    simp
  · have hs : ¬ t < (toByteArray l).size := by simp [toByteArray, ByteArray.size]; omega
    rw [getElem?_neg (toByteArray l) t hs, getElem!_neg l t h]
    rfl

/-- **Decoding a signature of the right length**: it fails exactly when the hints are not well formed;
otherwise `c̃` is the first bytes, `z` the unpacked rows, and the hints the rows of the encoding. -/
theorem sigDecode_cases (p : Params) (ge : ℕ) (hge : ge = 17 ∨ ge = 19) (hg1 : p.gamma1 = 2 ^ ge) (W : ℕ)
    (hW : W = 32 * (ge + 1)) (hpz : polyZPackedBytes p = W) (sig : List Std.U8)
    (hlen : sig.length = p.lambda / 4 + W * p.l + (p.omega + p.k)) :
    match sigDecode p (toByteArray sig) with
    | none => ¬ HintsOk (lbyte (sig.drop (p.lambda / 4 + W * p.l))) p.omega p.k
    | some (cT, z, h) => HintsOk (lbyte (sig.drop (p.lambda / 4 + W * p.l))) p.omega p.k ∧
        vectorToByteArray cT = toByteArray (window sig 0 (p.lambda / 4)) ∧
        (∀ (j : Fin p.l) (n : Fin ringDegree), (z.get j).get n = (((2 ^ ge : ℤ) - (bitsNat (ge + 1) fun t =>
          byteBit (window sig (p.lambda / 4 + W * j.val) W) ((ge + 1) * n.val + t) : ℕ) : ℤ) : Coeff)) ∧
        h = Vector.ofFn fun i : Fin p.k => hintRowVec (lbyte (sig.drop (p.lambda / 4 + W * p.l))) p.omega i.val := by
  have hsz : (toByteArray sig).size = sig.length := by simp [toByteArray, ByteArray.size]
  have hb : (fun t => (getByteD (sliceByteArray (toByteArray sig) (p.lambda / 4 + W * p.l)
      (p.omega + p.k)) t).toNat) = lbyte (sig.drop (p.lambda / 4 + W * p.l)) := by
    funext t
    rw [sliceByteArray_toByteArray _ _ _ (by omega), getByteD_toByteArray]
    have : window sig (p.lambda / 4 + W * p.l) (p.omega + p.k) = sig.drop (p.lambda / 4 + W * p.l) := by
      simp only [window]; exact List.take_of_length_le (by simp; omega)
    rw [this]
  unfold sigDecode
  simp only [hsz, hpz, Nat.mul_comm p.l W, show ¬ (sig.length ≠ p.lambda / 4 + W * p.l + (p.omega + p.k)) by omega,
    ↓reduceIte]
  rw [hintBitUnpack_eq, hb]
  by_cases hok : HintsOk (lbyte (sig.drop (p.lambda / 4 + W * p.l))) p.omega p.k
  · rw [ite_eq_left hok]
    refine ⟨hok, byteArrayToVector_window sig 0 _ (by omega), fun j n => ?_, rfl⟩
    rw [sliceByteArray_toByteArray _ _ _ (by omega)]
    simp only [unpackPolyVector, Vector.get_ofFn]
    have hjW : j.val * W + W ≤ W * p.l := by
      have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt j.isLt); rw [Nat.succ_mul] at this; linarith
    rw [sliceByteArray_toByteArray _ _ _ (by simp [window]; omega), window_window _ _ _ _ _ hjW,
      polyZUnpack_get p ge hge hg1 _ n.val n.isLt, ← eq_bytesU8 _ _ rfl, Nat.mul_comm j.val W]
  · rw [ite_eq_right hok]
    exact hok

/-- Byte vectors are equal exactly when their byte arrays are. -/
theorem vectorToByteArray_inj {n : ℕ} (a b : Bytes n) : vectorToByteArray a = vectorToByteArray b ↔ a = b :=
  ⟨fun h => Vector.toArray_inj.1 (congrArg ByteArray.data h), congrArg _⟩

/-- **A signature whose hints are not well formed** is rejected by FIPS 204. -/
theorem verify_reject_hints (p : Params) (s : Samplers) (ge : ℕ) (hge : ge = 17 ∨ ge = 19)
    (hg1 : p.gamma1 = 2 ^ ge) (W : ℕ) (hW : W = 32 * (ge + 1)) (hpz : polyZPackedBytes p = W)
    (pk : ByteArray) (M : List MLDSA.Byte) (sig : List Std.U8)
    (hlen : sig.length = p.lambda / 4 + W * p.l + (p.omega + p.k))
    (hok : ¬ HintsOk (lbyte (sig.drop (p.lambda / 4 + W * p.l))) p.omega p.k) :
    verifyInternal s p pk M (toByteArray sig) = false := by
  have hd := sigDecode_cases p ge hge hg1 W hW hpz sig hlen
  unfold verifyInternal
  rcases hD : sigDecode p (toByteArray sig) with _ | ⟨cT, z, h⟩
  · rfl
  · rw [hD] at hd; exact absurd hd.1 hok

/-- **A signature whose response is too large** is rejected by FIPS 204: the crate's `z`, read
off the signature, has a coefficient of size at least `γ₁ - β`. -/
theorem verify_reject_norm (p : Params) (s : Samplers) (ge : ℕ) (hge : ge = 17 ∨ ge = 19)
    (hg1 : p.gamma1 = 2 ^ ge) (hb1 : p.beta < p.gamma1) (W : ℕ) (hW : W = 32 * (ge + 1))
    (hpz : polyZPackedBytes p = W) (pk : ByteArray) (M : List MLDSA.Byte) (sig : List Std.U8)
    (hlen : sig.length = p.lambda / 4 + W * p.l + (p.omega + p.k))
    (Z : ℕ → ℕ → ℤ) (hZ : ∀ j < p.l, ∀ n < 256, Z j n = 2 ^ ge - bitsNat (ge + 1) fun t =>
      byteBit (window sig (p.lambda / 4 + W * j) W) ((ge + 1) * n + t))
    (hex : ∃ j < p.l, ∃ n < 256, ((p.gamma1 - p.beta : ℕ) : ℤ) ≤ |Z j n|) :
    verifyInternal s p pk M (toByteArray sig) = false := by
  have hd := sigDecode_cases p ge hge hg1 W hW hpz sig hlen
  unfold verifyInternal
  rcases hD : sigDecode p (toByteArray sig) with _ | ⟨cT, z, h⟩
  · rfl
  rw [hD] at hd
  obtain ⟨-, -, hz, -⟩ := hd
  have hzb : ∀ j < p.l, ∀ n < 256, -4190208 ≤ Z j n ∧ Z j n ≤ 4190208 := by
    intro j hj n hn
    rw [hZ j hj n hn]
    have := bitsNat_lt (ge + 1) fun t => byteBit (window sig (p.lambda / 4 + W * j) W) ((ge + 1) * n + t)
    rcases hge with rfl | rfl <;> norm_num at this ⊢ <;> omega
  have hv : ∀ (j : Fin p.l) (n : Fin ringDegree), (z.get j).get n = (Z j.val n.val : Coeff) := fun j n => by
    rw [hz j n, hZ j.val j.isLt n.val n.isLt]
  have hn := (exceeds_iff_not_lt z Z hv hzb (p.gamma1 - p.beta) (by omega)).1 hex
  simp only [fipsVerify, hn, decide_false, Bool.false_and]

open Classical in
/-- **The crate's verification against FIPS 204**: for a signature with well-formed hints and a
small response, the model accepts exactly when the crate's recomputed commitment hash `out` is the
signature's `c̃`. The crate's values are linked to the model's: the matrix, `μ`, the challenge in
the NTT domain (found within `N` bytes), the NTT of `z`, `t₁`, `w'_approx`, its `UseHint` and the
packed `w'₁` that is hashed. -/
theorem verify_accept (p : Params) (N : ℕ) (hg2 : p.gamma2 = 95232 ∨ p.gamma2 = 261888)
    (ge : ℕ) (hge : ge = 17 ∨ ge = 19) (hg1 : p.gamma1 = 2 ^ ge) (hb1 : p.beta < p.gamma1)
    (W : ℕ) (hW : W = 32 * (ge + 1)) (hpz : polyZPackedBytes p = W)
    (w : ℕ) (hw : simpleWidth ((modulus - 1) / (2 * p.gamma2) - 1) = w)
    (vk sig : List Std.U8) (hvk : vk.length = 32 + 320 * p.k)
    (hlen : sig.length = p.lambda / 4 + W * p.l + (p.omega + p.k)) (M : List MLDSA.Byte)
    (hok : HintsOk (lbyte (sig.drop (p.lambda / 4 + W * p.l))) p.omega p.k)
    (Z : ℕ → ℕ → ℤ) (hZ : ∀ j < p.l, ∀ n < 256, Z j n = 2 ^ ge - bitsNat (ge + 1) fun t =>
      byteBit (window sig (p.lambda / 4 + W * j) W) ((ge + 1) * n + t))
    (hnorm : ¬ ∃ j < p.l, ∃ n < 256, ((p.gamma1 - p.beta : ℕ) : ℤ) ≤ |Z j n|)
    (A : Slice Poly) (hA : ∀ (r : Fin p.k) (j : Fin p.l) (m : Fin polyBackend.degree),
      polyBackend.coeff (((((within N).prims p).expandA (pkDecode p (toByteArray vk)).1).get r).get j).coeffs m =
        coeffQ (A[r.val * p.l + j.val]!).simd_units m.val)
    (mr : List Std.U8) (hmr : toByteArray mr = vectorToByteArray (((within N).prims p).hashMessage
      (((within N).prims p).hashPublicKey (pkDecode p (toByteArray vk)).1 (pkDecode p (toByteArray vk)).2) M))
    (Cn : Poly) (hCn : ∀ m < 256, coeffQ Cn.simd_units m = nttZ (coeffAt (polyBackend.coeff
      ((sampleInBallWithin p.tau N (toByteArray (window sig 0 (p.lambda / 4)))).getD 0))) m)
    (Zn : Slice Poly) (hZn : ∀ j < p.l, ∀ m < 256, coeffQ (Zn[j]!).simd_units m = nttZ (fun m' => (Z j m' : Coeff)) m)
    (T1 : Slice Poly) (hT1 : ∀ r < p.k, ∀ m < 256, coeffZ (T1[r]!).simd_units m =
      bitsNat 10 (fun t => byteBit (window vk (32 + 320 * r) 320) (10 * m + t)))
    (res : Slice Poly) (hres : ∀ r < p.k, ∀ n < 256, coeffQ (res[r]!).simd_units n = wApproxRow A Zn T1 Cn p.l r n)
    (ser out : List Std.U8) (hser_len : ser.length = 32 * w * p.k)
    (hser : ∀ i < p.k, PackedBits w (fun n => (useOneHint p.gamma2 (coeffZ (res[i]!).simd_units n % 8380417)
      (if hintBit (lbyte (sig.drop (p.lambda / 4 + W * p.l))) p.omega i n then 1 else 0)).toNat)
      ((window ser (32 * w * i) (32 * w)).map toUInt8))
    (hout : toByteArray out = Keccak.shake256 ⟨(mr.map toUInt8 ++ ser.map toUInt8).toArray⟩ (p.lambda / 4)) :
    verifyInternal (within N) p (toByteArray vk) M (toByteArray sig) =
      decide (toByteArray out = toByteArray (window sig 0 (p.lambda / 4))) := by
  have hd := sigDecode_cases p ge hge hg1 W hW hpz sig hlen
  unfold verifyInternal
  rcases hD : sigDecode p (toByteArray sig) with _ | ⟨cT, z, h⟩
  · rw [hD] at hd; exact absurd hok hd
  rw [hD] at hd
  obtain ⟨-, hcT, hz, rfl⟩ := hd
  set b := lbyte (sig.drop (p.lambda / 4 + W * p.l)) with hb
  set P := (within N).prims p with hP
  -- The norm check.
  have hzb : ∀ j < p.l, ∀ n < 256, -4190208 ≤ Z j n ∧ Z j n ≤ 4190208 := by
    intro j hj n hn
    rw [hZ j hj n hn]
    have := bitsNat_lt (ge + 1) fun t => byteBit (window sig (p.lambda / 4 + W * j) W) ((ge + 1) * n + t)
    rcases hge with rfl | rfl <;> norm_num at this ⊢ <;> omega
  have hv : ∀ (j : Fin p.l) (n : Fin ringDegree), (z.get j).get n = (Z j.val n.val : Coeff) := fun j n => by
    rw [hz j n, hZ j.val j.isLt n.val n.isLt]
  have hn : polyVecNorm z < p.gamma1 - p.beta := by
    by_contra hc
    exact hnorm ((exceeds_iff_not_lt z Z hv hzb (p.gamma1 - p.beta) (by omega)).2 hc)
  -- The hint weight.
  have hwt := hintWeight_le p (within N) b hok.1
  -- The challenge.
  have hc : P.sampleInBall cT = (sampleInBallWithin p.tau N (toByteArray (window sig 0 (p.lambda / 4)))).getD 0 := by
    rw [← hcT]; rfl
  -- `w'_approx`.
  have hWA := wapprox_link p (within N) (P.expandA (pkDecode p (toByteArray vk)).1) (P.sampleInBall cT) z
    (pkDecode p (toByteArray vk)).2 A Zn T1 res Cn hA
    (fun j hj m hm => by
      rw [hZn j hj m hm]
      refine nttZ_congr (fun m' hm' => ?_) m hm
      rw [coeffAt_of_lt _ (show m' < polyBackend.degree from hm')]
      exact (hv ⟨j, hj⟩ ⟨m', hm'⟩).symm)
    (fun m hm => by rw [hCn m hm, hc])
    (fun r hr m => by
      rw [pkDecode_t1_get p vk (by omega) r hr m.val m.isLt]
      show _ = ((coeffZ (T1[r]!).simd_units m.val : ℤ) : Coeff)
      rw [hT1 r hr m.val m.isLt]; push_cast; rfl)
    hres
  have hhash := verify_hash_link p (within N) w hw hg2
    (Vector.ofFn fun i : Fin p.k => hintRowVec b p.omega i.val)
    (computeWApprox p P concreteNTTRingOps (P.expandA (pkDecode p (toByteArray vk)).1) (P.sampleInBall cT) z
      (pkDecode p (toByteArray vk)).2)
    (fun r n => coeffZ (res[r]!).simd_units n) (fun r n => if hintBit b p.omega r n then 1 else 0)
    hWA (fun r n => by simp [hintRowVec]) _ mr ser out hmr hser_len hser hout
  simp only [fipsVerify, decide_eq_true hn, Bool.true_and]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [← hcT, hhash, vectorToByteArray_inj]
  exact ⟨fun h => h.1, fun h => ⟨h, hwt⟩⟩

/-- **The bounds of verification**: the lanes of the matrix (every one the crate samples, padding
included) and the challenge of the signature's `c̃` within `3 L` bytes give the model's
`verifyWithin`. -/
theorem verifyWithin_of (p : Params) (ge : ℕ) (hge : ge = 17 ∨ ge = 19) (hg1 : p.gamma1 = 2 ^ ge)
    (W : ℕ) (hW : W = 32 * (ge + 1)) (hpz : polyZPackedBytes p = W) (hl : 0 < p.l) (L K : ℕ)
    (hK : p.k * p.l ≤ K) (vk sig : List Std.U8)
    (hlen : sig.length = p.lambda / 4 + W * p.l + (p.omega + p.k))
    (hlanes : ∀ idx < K, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode p (toByteArray vk)).1 (idx / p.l) (idx % p.l))).isSome)
    (hball : (sampleInBallWithin p.tau (3 * L) (toByteArray (window sig 0 (p.lambda / 4)))).isSome) :
    verifyWithin p (3 * L) (toByteArray vk) (toByteArray sig) := by
  have hd := sigDecode_cases p ge hge hg1 W hW hpz sig hlen
  simp only [verifyWithin, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp only [matrixWithin, List.all_eq_true, List.mem_range]
    intro r hr s hs
    have hidx : r * p.l + s < p.k * p.l := by
      have := Nat.mul_le_mul_right p.l (Nat.succ_le_of_lt hr); rw [Nat.succ_mul] at this; omega
    have e := hlanes (r * p.l + s) (by omega)
    rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hs, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs] at e
  · rcases hD : sigDecode p (toByteArray sig) with _ | ⟨cT, z, h⟩
    · rfl
    · rw [hD] at hd
      dsimp only
      rw [hd.2.1]; exact hball

end Bridge.MlDsa
