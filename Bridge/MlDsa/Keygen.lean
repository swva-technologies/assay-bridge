module

public import Bridge.MlDsa.Matrix
public import Bridge.MlDsa.Model
public import Bridge.MlDsa.SampleModel
import all LatticeCrypto.MLDSA.Concrete.Encoding
import all LatticeCrypto.MLDSA.Concrete.Rounding
import all LatticeCrypto.MLDSA.Concrete.NTT

/-!
# Key generation of `libcrux-ml-dsa`: the crate's values give the model's key bytes

`keygen_bytes` is the shared step of the key-generation proofs: given the bytes the crate squeezes
from the seed, its matrix and secret polynomials as the samplers leave them, the NTT of `s₁`,
`t = NTT⁻¹(Â ŝ₁) + s₂`, and the bytes it writes for both keys, the bytes are `keygen (within (3 L))`
of the model, where `L` is the number of three-byte groups a matrix entry may read. The
per-parameter-set proofs step through the crate's `generate_key_pair` to supply these facts.

The links to the model, coefficient by coefficient:

* `coeffMatVecMul_coeff`: the model's `Â s` is `8347681 · invZ` of the pointwise products;
* `expandA_within_coeff`, `rejBounded_within_coeff`: the model's samplers read the crate's streams;
* `power2RoundCoeff_eq`: the model's `Power2Round` is the crate's `p2High` and `p2Low`;
* `vk_eq_pkEncode`, `sk_eq_skEncode`: packed bytes in the crate's layout are `pkEncode` and
  `skEncode`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa

open libcrux_ml_dsa MLDSA MLDSA.Concrete LatticeCrypto.NTTCert Bridge.Refine Bridge.Keccak VCVio.Algorithms

/-- A coefficient of a sum in the NTT domain is the sum of the coefficients. -/
theorem coeff_tq_sum {k : ℕ} (f : Fin k → Tq) (i : Fin polyBackend.degree) :
    polyBackend.coeff (∑ j, f j).coeffs i = ∑ j, polyBackend.coeff (f j).coeffs i := by
  let g : Tq →+ Coeff :=
    { toFun := fun x => polyBackend.coeff x.coeffs i
      map_zero' := LatticeCrypto.NegacyclicRing.coeff_zero coeffRing i
      map_add' := fun x y => LatticeCrypto.NegacyclicRing.coeff_add coeffRing x.coeffs y.coeffs i }
  exact map_sum g f Finset.univ

/-- **Row `r` of the model's `A s`**, coefficient by coefficient: `256⁻¹ invZ` of the sum of the
products of the entries with `nttZ` of `s`. -/
theorem coeffMatVecMul_coeff {k l : ℕ} (A : TqMatrix k l) (s : RqVec l) (r : Fin k)
    (n : Fin polyBackend.degree) :
    polyBackend.coeff ((concreteNTTRingOps.coeffMatVecMul A s).get r) n =
      8347681 * invZ (fun m => ∑ j : Fin l, coeffAt (polyBackend.coeff ((A.get r).get j).coeffs) m *
        nttZ (coeffAt (polyBackend.coeff (s.get j))) m) n := by
  rw [LatticeCrypto.TransformOps.coeffMatVecMul_get]
  show polyBackend.coeff (invNTT _) n = _
  rw [invNTT_coeff]
  refine congrArg (8347681 * ·) (invZ_congr (fun m hm => ?_) n n.isLt)
  have hm' : m < polyBackend.degree := hm
  rw [coeffAt_of_lt _ hm', coeff_tq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show polyBackend.coeff (multiplyNTTs _ (ntt _)).coeffs ⟨m, hm'⟩ = _
  rw [coeff_multiplyNTTs, ntt_coeff, coeffAt_of_lt _ hm']

/-- The value of an integer modulo `q`. -/
theorem coeff_val_intCast (x : ℤ) : ((x : Coeff)).val = (x % 8380417).toNat := by
  have h := ZMod.val_intCast (n := 8380417) x
  show ((x : ZMod 8380417)).val = _
  push_cast at h
  omega

/-- **`Power2Round` of the crate's value**: the model's high and low parts of `x mod q` are the
crate's `p2High` and `p2Low`. -/
theorem power2RoundCoeff_eq (x : ℤ) :
    power2RoundCoeff (x : Coeff) = ((p2High x).toNat, p2Low x) := by
  unfold power2RoundCoeff power2Scale droppedBits
  rw [coeff_val_intCast]
  have h0 : 0 ≤ x % 8380417 := Int.emod_nonneg _ (by norm_num)
  have h1 : x % 8380417 < 8380417 := Int.emod_lt_of_pos _ (by norm_num)
  simp only [p2High, p2Low]
  split_ifs with h
  · ext
    · simp only; omega
    · simp only; omega
  · ext
    · simp only; omega
    · simp only; push_cast; omega

/-- `toByteArray` of a concatenation. -/
theorem toByteArray_append (a b : List Std.U8) : toByteArray (a ++ b) = toByteArray a ++ toByteArray b := by
  apply ByteArray.ext; simp [toByteArray]

/-- The crate's seed of matrix entry `idx` is the model's seed of row `idx / cols`, column
`idx % cols`. -/
theorem dsaSeed_eq (rho : Bytes 32) (rhoL : List Std.U8) (hrho : toByteArray rhoL = vectorToByteArray rho)
    (idx cols : ℕ) :
    toByteArray (dsaSeed rhoL idx cols) = entrySeed rho (idx / cols) (idx % cols) := by
  unfold dsaSeed entrySeed
  rw [toByteArray_append, hrho]
  apply ByteArray.ext
  simp only [toByteArray, ByteArray.data_append, ByteArray.push, List.map_cons,
    List.map_nil, toUInt8_byteOf]
  apply Array.ext'
  simp

/-- The crate's seed of secret polynomial `r` is the model's. -/
theorem etaSeed_eq (rhoP : Bytes 64) (rhoL : List Std.U8) (hrho : toByteArray rhoL = vectorToByteArray rhoP)
    (r : ℕ) : toByteArray (etaSeed rhoL r) = vectorToByteArray rhoP ++ twoBytes r := by
  unfold etaSeed twoBytes
  rw [toByteArray_append, hrho]
  congr 1
  apply ByteArray.ext
  simp [toByteArray, toUInt8_byteOf]
  apply UInt8.toNat_inj.mp
  simp

/-- Coefficient `m` of `polyOf`. -/
theorem coeff_polyOf (a : Array Coeff) (m : Fin polyBackend.degree) :
    polyBackend.coeff (polyOf a) m = a.getD m.val 0 := by
  simp [polyOf, LatticeCrypto.Poly.ofPi]

/-- A coefficient of `nttCoeffs` below the accepted count. -/
theorem nttCoeffs_getD' (str : List Std.U8) (t i : ℕ) (hi : i < (accD str t).length) :
    (nttCoeffs str t).getD i 0 = (((accD str t)[i]! : ℕ) : Coeff) := by
  simp [nttCoeffs, Array.getD_eq_getD_getElem?, hi]

/-- A coefficient of `etaCoeffs` below the accepted count. -/
theorem etaCoeffs_getD (eta : ℕ) (str : List Std.U8) (t i : ℕ) (hi : i < (etaAcc eta str t).length) :
    (etaCoeffs eta str t).getD i 0 = (((etaAcc eta str t)[i]! : ℤ) : Coeff) := by
  simp [etaCoeffs, Array.getD_eq_getD_getElem?, hi]

/-- **An entry of the model's matrix** read from `3 L` bytes is the crate's, when `L` groups give
256 numbers. -/
theorem expandA_within_coeff (p : Params) (L : ℕ) (rho : Bytes 32) (rhoL : List Std.U8)
    (hrho : toByteArray rhoL = vectorToByteArray rho) (r : Fin p.k) (s : Fin p.l)
    (h256 : 256 ≤ (accD (dsaStream rhoL p.l L (r.val * p.l + s.val)) L).length)
    (m : Fin polyBackend.degree) :
    polyBackend.coeff (((((within (3 * L)).prims p).expandA rho).get r).get s).coeffs m =
      (((accD (dsaStream rhoL p.l L (r.val * p.l + s.val)) L)[m.val]! : ℕ) : Coeff) := by
  have hs := s.isLt
  have hdiv : (r.val * p.l + s.val) / p.l = r.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, zero_add]
  have hmod : (r.val * p.l + s.val) % p.l = s.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  simp only [Samplers.prims, primitivesWith, within, Vector.get_ofFn]
  rw [show entrySeed rho r.val s.val = toByteArray (dsaSeed rhoL (r.val * p.l + s.val) p.l) by
    rw [dsaSeed_eq rho rhoL hrho, hdiv, hmod]]
  rw [rejNTTPolyWithin_eq _ (dsaStream rhoL p.l L (r.val * p.l + s.val)) (3 * L)
    (fun i hi => getElem!_dsaStream _ _ _ _ _ (by omega)), show 3 * L / 3 = L by omega,
    ite_eq_left h256, Option.getD_some, coeff_polyOf, nttCoeffs_getD' _ _ _ (by have : m.val < 256 := m.isLt; omega)]

/-- **A secret polynomial of the model** read from `n` bytes is the crate's, when `n` bytes give
256 values. -/
theorem rejBounded_within_coeff (eta n : ℕ) (heta : eta = 2 ∨ eta = 4) (rhoP : Bytes 64)
    (rhoL : List Std.U8) (hrho : toByteArray rhoL = vectorToByteArray rhoP) (r : ℕ)
    (h256 : 256 ≤ (etaAcc eta (etaStream rhoL n r) n).length) (m : Fin polyBackend.degree) :
    polyBackend.coeff ((rejBoundedPolyWithin eta n (vectorToByteArray rhoP ++ twoBytes r)).getD 0) m =
      (((etaAcc eta (etaStream rhoL n r) n)[m.val]! : ℤ) : Coeff) := by
  rw [← etaSeed_eq rhoP rhoL hrho r, rejBoundedPolyWithin_eq eta heta _ (etaStream rhoL n r) n
    (fun i hi => getElem!_etaStream _ _ _ _ (by omega)), ite_eq_left h256, Option.getD_some,
    coeff_polyOf, etaCoeffs_getD _ _ _ _ (by have : m.val < 256 := m.isLt; omega)]

/-- A window of `w · k` items is the concatenation of its `k` windows of `w`. -/
theorem window_flatten {α : Type} (l : List α) (a w : ℕ) : ∀ k : ℕ,
    window l a (w * k) = ((List.range k).map fun i => window l (a + w * i) w).flatten
  | 0 => by simp [window]
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, ← window_flatten l a w k]
    simp only [window, Nat.mul_succ, List.take_add, List.drop_drop, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]

/-- A list is its prefix window followed by the windows after it. -/
theorem eq_window_append {α : Type} (l : List α) (a w k : ℕ) (hl : l.length = a + w * k) :
    l = window l 0 a ++ ((List.range k).map fun i => window l (a + w * i) w).flatten := by
  rw [← window_flatten]
  simp only [window, List.drop_zero]
  rw [List.take_of_length_le (l := l.drop a) (by simp; omega), List.take_append_drop]

/-- Equality with `toByteArray` as equality of byte lists. -/
theorem toByteArray_eq_iff (l : List Std.U8) (b : ByteArray) :
    toByteArray l = b ↔ l.map toUInt8 = b.data.toList := by
  constructor
  · rintro rfl; simp [toByteArray]
  · intro h; apply ByteArray.ext; simp [toByteArray, h]

/-- A packed `t₁` polynomial holds its coefficients in ten bits each, in 320 bytes. -/
theorem polyT1Pack_bits (f : Power2High) :
    PackedBits 10 (coeffNat f) (polyT1Pack f).data.toList ∧ (polyT1Pack f).data.toList.length = 320 := by
  have hw : simpleWidth (2 ^ (Nat.log2 (modulus - 1) + 1 - droppedBits) - 1) = 10 := by decide
  refine ⟨?_, ?_⟩
  · have := simpleBitPackPoly_bits f (2 ^ (Nat.log2 (modulus - 1) + 1 - droppedBits) - 1)
    rw [hw] at this; exact this
  · have := simpleBitPackPoly_size_eq f (2 ^ (Nat.log2 (modulus - 1) + 1 - droppedBits) - 1)
    rw [hw] at this
    show (simpleBitPackPoly f _).data.toList.length = 320
    rw [Array.length_toList]; exact this

/-- **The public key**: bytes with `ρ` first and each polynomial of `t₁` packed with ten bits are
`pkEncode`. -/
theorem vk_eq_pkEncode (p : Params) (rho : Bytes 32) (t1 : Vector Power2High p.k) (vk : List Std.U8)
    (hlen : vk.length = 32 + 320 * p.k) (h0 : toByteArray (window vk 0 32) = vectorToByteArray rho)
    (h1 : ∀ i (hi : i < p.k), PackedBits 10 (coeffNat (t1.get ⟨i, hi⟩))
      ((window vk (32 + 320 * i) 320).map toUInt8)) :
    toByteArray vk = pkEncode p rho t1 := by
  rw [toByteArray_eq_iff, pkEncode_toList, eq_window_append vk 32 320 p.k hlen, List.map_append,
    List.map_flatten, List.map_map]
  rw [toByteArray_eq_iff] at h0
  rw [h0]
  congr 1
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Vector.getElem_toList]
  have hb := polyT1Pack_bits (t1[i])
  refine PackedBits.eq (by rw [hb.2]; simp [window]; omega) (h1 i hi1) ?_
  exact hb.1

/-- A window of `b + c` items is the window of `b` followed by the next `c`. -/
theorem window_add {α : Type} (l : List α) (a b c : ℕ) :
    window l a (b + c) = window l a b ++ window l (a + b) c := by
  simp only [window, List.take_add, List.drop_drop]

/-- The window of the whole list is the list. -/
theorem window_all {α : Type} (l : List α) : window l 0 l.length = l := by
  simp [window]

/-- The centred representative of a small integer is the integer. -/
theorem centeredRepr_intCast (c : ℤ) (h : -4190208 ≤ c ∧ c ≤ 4190208) :
    LatticeCrypto.centeredRepr ((c : ℤ) : Coeff) = c :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by
    rw [Set.mem_Ioc]; have : ((modulus : ℕ) : ℤ) = 8380417 := rfl; constructor <;> omega⟩

/-- Windows that each hold a packed item make up the concatenation of the packed items. -/
theorem packMap_eq {β : Type} (W : ℕ) (vk : List Std.U8) (a k : ℕ) (g : β → List UInt8)
    (v : Vector β k)
    (h : ∀ i (hi : i < k), (g (v.get ⟨i, hi⟩)).length = W ∧
      (window vk (a + W * i) W).map toUInt8 = g (v.get ⟨i, hi⟩)) :
    (window vk a (W * k)).map toUInt8 = (v.toList.map g).flatten := by
  rw [window_flatten, List.map_flatten, List.map_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Vector.getElem_toList]
  exact (h i hi1).2

/-- **The secret key**: bytes with `ρ`, `K`, `tr`, then `s₁`, `s₂` packed in `η`-width and `t₀` in
13 bits, are `skEncode`. -/
theorem sk_eq_skEncode (p : Params) (rho key : Bytes 32) (tr : Bytes 64) (s1 : RqVec p.l)
    (s2 t0 : RqVec p.k) (W : ℕ) (hW : W = 32 * rangeWidth (-(p.eta : ℤ)) p.eta) (sk : List Std.U8)
    (hlen : sk.length = 128 + W * p.l + W * p.k + 416 * p.k)
    (h0 : toByteArray (window sk 0 32) = vectorToByteArray rho)
    (h1 : toByteArray (window sk 32 32) = vectorToByteArray key)
    (h2 : toByteArray (window sk 64 64) = vectorToByteArray tr)
    (hs1 : ∀ i (hi : i < p.l), PackedBits (rangeWidth (-(p.eta : ℤ)) p.eta)
      (shiftedNat p.eta (s1.get ⟨i, hi⟩)) ((window sk (128 + W * i) W).map toUInt8))
    (hs2 : ∀ i (hi : i < p.k), PackedBits (rangeWidth (-(p.eta : ℤ)) p.eta)
      (shiftedNat p.eta (s2.get ⟨i, hi⟩)) ((window sk (128 + W * p.l + W * i) W).map toUInt8))
    (ht0 : ∀ i (hi : i < p.k), PackedBits 13 (shiftedNat 4096 (t0.get ⟨i, hi⟩))
      ((window sk (128 + W * p.l + W * p.k + 416 * i) 416).map toUInt8)) :
    toByteArray sk = skEncode p rho key tr s1 s2 t0 := by
  rw [toByteArray_eq_iff, skEncode_toList]
  rw [toByteArray_eq_iff] at h0 h1 h2
  have hsplit : sk = window sk 0 32 ++ window sk 32 32 ++ window sk 64 64 ++ window sk 128 (W * p.l) ++
      window sk (128 + W * p.l) (W * p.k) ++ window sk (128 + W * p.l + W * p.k) (416 * p.k) := by
    conv_lhs => rw [← window_all sk, hlen]
    rw [window_add, window_add, window_add, show (128 : ℕ) = 32 + 32 + 64 from rfl, window_add,
      window_add]
    simp only [Nat.zero_add]
  have hetaW : ∀ f : Rq, (polyEtaPack p f).data.toList.length = W := fun f => by
    rw [Array.length_toList, hW]; exact bitPackPoly_size_eq _ _ _
  have ht0W : ∀ f : Rq, (polyT0Pack f).data.toList.length = 416 := fun f => by
    rw [Array.length_toList]; exact bitPackPoly_size_eq _ _ _
  rw [hsplit]
  simp only [List.map_append]
  have hwl : ∀ off w, off + w ≤ sk.length → ((window sk off w).map toUInt8).length = w :=
    fun off w h => by simp [window]; omega
  have e1 := packMap_eq W sk 128 p.l (fun f => (polyEtaPack p f).data.toList) s1
    fun i hi => ⟨hetaW _, PackedBits.eq (by
      have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt hi)
      rw [hetaW, hwl _ _ (by rw [Nat.mul_succ] at this; omega)]) (hs1 i hi) (bitPackPoly_bits _ _ _)⟩
  have e2 := packMap_eq W sk (128 + W * p.l) p.k (fun f => (polyEtaPack p f).data.toList) s2
    fun i hi => ⟨hetaW _, PackedBits.eq (by
      have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt hi)
      rw [hetaW, hwl _ _ (by rw [Nat.mul_succ] at this; omega)]) (hs2 i hi) (bitPackPoly_bits _ _ _)⟩
  have e3 := packMap_eq 416 sk (128 + W * p.l + W * p.k) p.k (fun f => (polyT0Pack f).data.toList)
    t0 fun i hi => ⟨ht0W _, PackedBits.eq (by
      rw [ht0W, hwl _ _ (by omega)]) (ht0 i hi) (bitPackPoly_bits _ _ _)⟩
  rw [h0, h1, h2, e1, e2, e3]
  simp only [vectorToByteArray, List.append_assoc]
  rfl

/-- Accepted matrix coefficients are below `q`. -/
theorem accD_lt (b : List Std.U8) (n : ℕ) : ∀ x ∈ accD b n, x < 8380417 := by
  intro x hx
  simp only [accD, List.mem_flatMap, List.mem_range, candD] at hx
  obtain ⟨t, _, ht⟩ := hx
  split at ht
  · simp at ht; omega
  · simp at ht

/-- An accepted matrix coefficient is below `q`. -/
theorem accD_getElem!_lt (b : List Std.U8) (n i : ℕ) (hi : i < (accD b n).length) :
    (accD b n)[i]! < 8380417 := by
  rw [getElem!_pos (accD b n) i hi]; exact accD_lt b n _ (List.getElem_mem hi)

/-- Accepted secret coefficients lie in `[-η, η]`. -/
theorem etaAcc_bound (eta : ℕ) (heta : eta = 2 ∨ eta = 4) (b : List Std.U8) (n : ℕ) :
    ∀ x ∈ etaAcc eta b n, -(eta : ℤ) ≤ x ∧ x ≤ eta := by
  have hc : ∀ z, ∀ x ∈ etaCand eta z, -(eta : ℤ) ≤ x ∧ x ≤ eta := by
    intro z x hx
    rcases heta with rfl | rfl <;>
    · simp only [etaCand] at hx
      split_ifs at hx <;> simp at hx <;> omega
  intro x hx
  simp only [etaAcc, List.mem_flatMap, List.mem_range, List.mem_append] at hx
  obtain ⟨t, _, ht | ht⟩ := hx
  · exact hc _ x ht
  · exact hc _ x ht

/-- An accepted secret coefficient lies in `[-η, η]`. -/
theorem etaAcc_getElem!_bound (eta : ℕ) (heta : eta = 2 ∨ eta = 4) (b : List Std.U8) (n i : ℕ)
    (hi : i < (etaAcc eta b n).length) :
    -(eta : ℤ) ≤ (etaAcc eta b n)[i]! ∧ (etaAcc eta b n)[i]! ≤ eta := by
  rw [getElem!_pos (etaAcc eta b n) i hi]; exact etaAcc_bound eta heta b n _ (List.getElem_mem hi)

/-- Reading a vector out of a byte list is taking its window. -/
theorem byteArrayToVector_window (l : List Std.U8) (off w : ℕ) (h : off + w ≤ l.length) :
    vectorToByteArray (byteArrayToVector (toByteArray l) off w) = toByteArray (window l off w) := by
  apply ByteArray.ext
  show (Vector.ofFn fun i : Fin w => ((toByteArray l)[off + i.val]?).getD 0).toArray =
    ((window l off w).map toUInt8).toArray
  unfold window
  apply Array.ext
  · simp only [Vector.size_toArray, List.size_toArray, List.length_map]
    simp only [List.length_take, List.length_drop]; omega
  intro i h1 h2
  simp only [Vector.toArray_ofFn, Array.getElem_ofFn, List.getElem_toArray,
    List.getElem_map, List.getElem_take, List.getElem_drop]
  have hi : i < w := by simpa using h1
  rw [getElem?_pos (toByteArray l) (off + i) (by simp; omega), Option.getD_some]
  simp only [toByteArray]
  show ((l.map toUInt8).toArray)[off + i]'(by simp; omega) = _
  simp

/-- A coefficient of a sum of polynomial vectors. -/
theorem rqVec_add_coeff {k : ℕ} (u v : RqVec k) (r : Fin k) (n : Fin polyBackend.degree) :
    polyBackend.coeff ((u + v).get r) n = polyBackend.coeff (u.get r) n + polyBackend.coeff (v.get r) n := by
  simp [Vector.get_eq_getElem]

/-- The high part of Power2Round lies in `[0, 1023]`. -/
theorem p2High_bounds (x : ℤ) : 0 ≤ p2High x ∧ p2High x ≤ 1023 := by
  unfold p2High; omega

/-- The low part of Power2Round lies in `[-4095, 4096]`. -/
theorem p2Low_bounds (x : ℤ) : -4095 ≤ p2Low x ∧ p2Low x ≤ 4096 := by
  unfold p2Low p2High; omega

/-- The model's `t = Â s₁ + s₂`, coefficient by coefficient, from the crate's numbers. -/
theorem t_coeff (p : Params) (Amat : TqMatrix p.k p.l) (S1 : RqVec p.l) (S2 : RqVec p.k)
    (a e sh t : ℕ → ℕ → ℤ)
    (hA : ∀ (r : Fin p.k) (s : Fin p.l) (m : Fin polyBackend.degree),
      polyBackend.coeff ((Amat.get r).get s).coeffs m = (a (r.val * p.l + s.val) m.val : Coeff))
    (hS1 : ∀ (j : Fin p.l) (m : Fin polyBackend.degree), polyBackend.coeff (S1.get j) m = (e j m.val : Coeff))
    (hS2 : ∀ (r : Fin p.k) (m : Fin polyBackend.degree),
      polyBackend.coeff (S2.get r) m = (e (p.l + r.val) m.val : Coeff))
    (hsh : ∀ j < p.l, ∀ m < 256, (sh j m : Coeff) = nttZ (fun m' => (e j m' : Coeff)) m)
    (ht : ∀ r < p.k, ∀ m < 256, (t r m : Coeff) = 8347681 * invZ (fun m' =>
      ∑ j ∈ Finset.range p.l, (a (r * p.l + j) m' : Coeff) * (sh j m' : Coeff)) m + (e (p.l + r) m : Coeff))
    (r : Fin p.k) (m : Fin polyBackend.degree) :
    polyBackend.coeff ((concreteNTTRingOps.coeffMatVecMul Amat S1 + S2).get r) m = (t r m : Coeff) := by
  have hm : m.val < 256 := m.isLt
  rw [rqVec_add_coeff, coeffMatVecMul_coeff, ht r r.isLt m hm, hS2]
  refine congrArg (· + _) (congrArg (8347681 * ·) (invZ_congr (fun m' hm' => ?_) m hm))
  have hm'' : m' < polyBackend.degree := hm'
  rw [← Fin.sum_univ_eq_sum_range (fun j => (a (r * p.l + j) m' : Coeff) * (sh j m' : Coeff))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeffAt_of_lt _ hm'', hA, hsh j j.isLt m' hm']
  refine congrArg (_ * ·) (nttZ_congr (fun m'' hm''' => ?_) m' hm')
  rw [coeffAt_of_lt _ (show m'' < polyBackend.degree from hm'''), hS1]

/-- The model's `t₁` coefficient is the crate's high part. -/
theorem coeffNat_power2RoundHigh (f : Rq) (x : ℤ) (m : ℕ) (hm : m < 256)
    (hf : f.get ⟨m, hm⟩ = (x : Coeff)) : coeffNat (power2RoundHigh f) m = (p2High x).toNat := by
  have hb := p2High_bounds x
  simp only [coeffNat, dite_eq_left hm, power2RoundHigh, Vector.get_ofFn]
  rw [hf, power2RoundCoeff_eq]
  simp only [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt; have : modulus = 8380417 := rfl; omega

/-- The number the model packs for a `t₀` coefficient is the crate's. -/
theorem shiftedNat_power2RoundLow (f : Rq) (x : ℤ) (m : ℕ) (hm : m < 256)
    (hf : f.get ⟨m, hm⟩ = (x : Coeff)) : shiftedNat 4096 (power2RoundLow f) m = (4096 - p2Low x).toNat := by
  have hb := p2Low_bounds x
  simp only [shiftedNat, dite_eq_left hm, power2RoundLow, Vector.get_ofFn]
  rw [hf, power2RoundCoeff_eq, centeredRepr_intCast _ (by omega)]

/-- The number the model packs for a secret coefficient is the crate's. -/
theorem shiftedNat_eta (f : Rq) (eta : ℕ) (x : ℤ) (hx : -(eta : ℤ) ≤ x ∧ x ≤ eta) (heta : eta ≤ 4)
    (m : ℕ) (hm : m < 256) (hf : f.get ⟨m, hm⟩ = (x : Coeff)) :
    shiftedNat eta f m = ((eta : ℤ) - x).toNat := by
  simp only [shiftedNat, dite_eq_left hm]
  rw [hf, centeredRepr_intCast _ (by omega)]

/-- The model's `η` packing width is the crate's. -/
theorem rangeWidth_eta (eta : constants.Eta) :
    rangeWidth (-((etaNat eta : ℕ) : ℤ)) (etaNat eta : ℕ) = etaWidth eta := by
  cases eta <;> decide

/-- `η` is 2 or 4. -/
theorem etaNat_cases (eta : constants.Eta) : etaNat eta = 2 ∨ etaNat eta = 4 := by
  cases eta <;> simp [etaNat]

/-- The crate's `η` as an integer. -/
theorem etaInt_eq (eta : constants.Eta) : etaInt eta = (etaNat eta : ℤ) := by
  cases eta <;> rfl

/-- Reading all `n` bytes of an array of `n` bytes into a vector and back gives the array. -/
theorem vectorToByteArray_byteArrayToVector (B : ByteArray) (n : ℕ) (h : B.size = n) :
    vectorToByteArray (byteArrayToVector B 0 n) = B := by
  apply ByteArray.ext
  show (Vector.ofFn fun i : Fin n => (B[0 + i.val]?).getD 0).toArray = B.data
  apply Array.ext (by simp; exact h.symm)
  intro i h1 h2
  simp only [Vector.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add]
  rw [getElem?_pos B i h2, Option.getD_some]
  rfl

/-- **The crate's key bytes are the model's.** Given the 128 bytes squeezed from the seed, the
crate's matrix entries `a` and secret coefficients `e` as the samplers give them (reading `L` groups
for an entry and `3 L` bytes for a secret polynomial), the NTT `sh` of `s₁`, `t = NTT⁻¹(Â ŝ₁) + s₂`
and the packed bytes of both keys, the keys are `keygen (within (3 L))` of the model. -/
theorem keygen_bytes (p : Params) (eta : constants.Eta) (hpe : p.eta = etaNat eta) (L : ℕ)
    (seed : Bytes 32) (out : List Std.U8) (houtl : out.length = 128)
    (hout : toByteArray out =
      Keccak.shake256 (((vectorToByteArray seed).push p.k.toUInt8).push p.l.toUInt8) 128)
    (a e sh t : ℕ → ℕ → ℤ)
    (ha : ∀ idx < p.k * p.l, ∀ m < 256,
      a idx m = (accD (dsaStream (window out 0 32) p.l L idx) L)[m]!)
    (ha256 : ∀ idx < p.k * p.l, 256 ≤ (accD (dsaStream (window out 0 32) p.l L idx) L).length)
    (he : ∀ r < p.l + p.k, ∀ m < 256,
      e r m = (etaAcc (etaNat eta) (etaStream (window out 32 64) (3 * L) r) (3 * L))[m]!)
    (he256 : ∀ r < p.l + p.k,
      256 ≤ (etaAcc (etaNat eta) (etaStream (window out 32 64) (3 * L) r) (3 * L)).length)
    (hsh : ∀ j < p.l, ∀ m < 256, (sh j m : Coeff) = nttZ (fun m' => (e j m' : Coeff)) m)
    (ht : ∀ r < p.k, ∀ m < 256, (t r m : Coeff) = 8347681 * invZ (fun m' =>
      ∑ j ∈ Finset.range p.l, (a (r * p.l + j) m' : Coeff) * (sh j m' : Coeff)) m + (e (p.l + r) m : Coeff))
    (vk : List Std.U8) (hvkl : vk.length = 32 + 320 * p.k) (hvk0 : window vk 0 32 = window out 0 32)
    (hvk1 : ∀ i < p.k, PackedBits 10 (fun m => (p2High (t i m)).toNat)
      ((window vk (32 + 320 * i) 320).map toUInt8))
    (sk : List Std.U8)
    (hskl : sk.length = 128 + 32 * etaWidth eta * p.l + 32 * etaWidth eta * p.k + 416 * p.k)
    (hsk0 : window sk 0 32 = window out 0 32) (hsk1 : window sk 32 32 = window out 96 32)
    (hsk2 : toByteArray (window sk 64 64) = Keccak.shake256 (toByteArray vk) 64)
    (hsk3 : ∀ i < p.l + p.k, PackedBits (etaWidth eta) (fun m => (etaInt eta - e i m).toNat)
      ((window sk (128 + 32 * etaWidth eta * i) (32 * etaWidth eta)).map toUInt8))
    (hsk4 : ∀ i < p.k, PackedBits 13 (fun m => (4096 - p2Low (t i m)).toNat)
      ((window sk (128 + 32 * etaWidth eta * (p.l + p.k) + 416 * i) 416).map toUInt8)) :
    (toByteArray vk, toByteArray sk) = keygen (within (3 * L)) p seed := by
  -- The model's matrix, secrets and `t` agree with the crate's numbers coefficient by
  -- coefficient; the key bytes then follow from the packing lemmas.
  have hrho := byteArrayToVector_window out 0 32 (by omega)
  have hrhoP := byteArrayToVector_window out 32 64 (by omega)
  have hkey := byteArrayToVector_window out 96 32 (by omega)
  have heta := etaNat_cases eta
  have hA : ∀ (r : Fin p.k) (s : Fin p.l) (m : Fin polyBackend.degree),
      polyBackend.coeff ((within (3 * L)).ntt
        (entrySeed (byteArrayToVector (toByteArray out) 0 32) r s)).coeffs m =
        (a (r.val * p.l + s.val) m.val : Coeff) := by
    intro r s m
    have hidx : r.val * p.l + s.val < p.k * p.l := by
      have := Nat.mul_le_mul_right p.l (Nat.succ_le_of_lt r.isLt); rw [Nat.succ_mul] at this
      have := s.isLt; omega
    have e1 := expandA_within_coeff p L _ (window out 0 32) hrho.symm r s (ha256 _ hidx) m
    simp only [Samplers.prims, primitivesWith, Vector.get_ofFn] at e1
    rw [e1, ha _ hidx m.val m.isLt]
    push_cast; rfl
  have hS : ∀ (j : ℕ) (hj : j < p.l + p.k) (m : Fin polyBackend.degree),
      polyBackend.coeff ((within (3 * L)).eta p.eta
        (vectorToByteArray (byteArrayToVector (toByteArray out) 32 64) ++ twoBytes j)) m =
        (e j m.val : Coeff) := by
    intro j hj m
    have e1 := rejBounded_within_coeff (etaNat eta) (3 * L) heta _ (window out 32 64) hrhoP.symm j
      (he256 j hj) m
    simp only [within]
    rw [hpe, e1, he j hj m.val m.isLt]
  have hT := t_coeff p _ _ _ a e sh t (fun r s m => by rw [Vector.get_ofFn, Vector.get_ofFn]; exact hA r s m)
    (fun j m => by rw [Vector.get_ofFn]; exact hS j (by omega) m)
    (fun r m => by rw [Vector.get_ofFn]; exact hS (p.l + r) (by omega) m) hsh ht
  have hpk : toByteArray vk = (keygen (within (3 * L)) p seed).1 := by
    unfold keygen keyGenFromSeed
    simp only [Samplers.prims, primitivesWith]
    rw [← hout]
    apply vk_eq_pkEncode p _ _ vk hvkl (by rw [hvk0, hrho])
    intro i hi
    refine PackedBits.congr (N := 256) (by norm_num) (by simp [window]; omega) (fun m hm => ?_) (hvk1 i hi)
    simp only [Primitives.power2RoundVec, Vector.get_map, power2Round]
    exact (coeffNat_power2RoundHigh _ (t i m) m hm (hT ⟨i, hi⟩ ⟨m, hm⟩)).symm
  refine Prod.ext hpk ?_
  unfold keygen keyGenFromSeed at hpk ⊢
  simp only [Samplers.prims, primitivesWith] at hpk ⊢
  rw [← hout] at hpk ⊢
  have hrw : rangeWidth (-(p.eta : ℤ)) p.eta = etaWidth eta := by rw [hpe, rangeWidth_eta]
  have hW : 32 * etaWidth eta = 32 * rangeWidth (-(p.eta : ℤ)) p.eta := by rw [hpe, rangeWidth_eta]
  have hwl : ∀ off w, off + w ≤ sk.length → ((window sk off w).map toUInt8).length = w :=
    fun off w h => by simp [window]; omega
  apply sk_eq_skEncode p _ _ _ _ _ _ _ hW sk hskl (by rw [hsk0, hrho]) (by rw [hsk1, hkey])
  · simp only [hashBytes]
    rw [hsk2, hpk, vectorToByteArray_byteArrayToVector _ _ (Keccak.shake256_size _ _)]
    rfl
  · intro i hi
    rw [hrw]
    have hm := Nat.mul_le_mul_left (32 * etaWidth eta) (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hm
    refine PackedBits.congr (N := 256) (by cases eta <;> decide)
      (by rw [hwl _ _ (by omega)]; cases eta <;> simp [etaWidth]) (fun m hm => ?_) (hsk3 i (by omega))
    simp only [Vector.get_ofFn]
    rw [shiftedNat_eta _ _ (e i m) ?_ (by rw [hpe]; omega) m hm, etaInt_eq, ← hpe]
    · exact hS i (by omega) ⟨m, hm⟩
    · rw [hpe, he i (by omega) m hm]
      exact etaAcc_getElem!_bound _ heta _ _ _ (by have := he256 i (by omega); omega)
  · intro i hi
    rw [hrw]
    have hm := Nat.mul_le_mul_left (32 * etaWidth eta) (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hm
    have hidx : 128 + 32 * etaWidth eta * p.l + 32 * etaWidth eta * i =
        128 + 32 * etaWidth eta * (p.l + i) := by rw [Nat.mul_add]; omega
    rw [hidx]
    refine PackedBits.congr (N := 256) (by cases eta <;> decide)
      (by rw [hwl _ _ (by rw [Nat.mul_add]; omega)]; cases eta <;> simp [etaWidth]) (fun m hm => ?_)
      (hsk3 (p.l + i) (by omega))
    simp only [Vector.get_ofFn]
    rw [shiftedNat_eta _ _ (e (p.l + i) m) ?_ (by rw [hpe]; omega) m hm, etaInt_eq, ← hpe]
    · exact hS (p.l + i) (by omega) ⟨m, hm⟩
    · rw [hpe, he _ (by omega) m hm]
      exact etaAcc_getElem!_bound _ heta _ _ _ (by have := he256 (p.l + i) (by omega); omega)
  · intro i hi
    have hidx : 128 + 32 * etaWidth eta * p.l + 32 * etaWidth eta * p.k + 416 * i =
        128 + 32 * etaWidth eta * (p.l + p.k) + 416 * i := by rw [Nat.mul_add]; omega
    rw [hidx]
    refine PackedBits.congr (N := 256) (by norm_num) (by rw [hwl _ _ (by rw [Nat.mul_add] at *; omega)])
      (fun m hm => ?_) (hsk4 i hi)
    simp only [Primitives.power2RoundVec, Vector.get_map, power2Round]
    exact (shiftedNat_power2RoundLow _ (t i m) m hm (hT ⟨i, hi⟩ ⟨m, hm⟩)).symm

/-! ## When `L` groups suffice for every lane the crate runs -/

/-- The 128 bytes key generation squeezes from the seed. -/
def keygenSeedBytes (p : Params) (seed : Bytes 32) : ByteArray :=
  Keccak.shake256 (((vectorToByteArray seed).push p.k.toUInt8).push p.l.toUInt8) 128

/-- Whether `L` three-byte groups suffice for every matrix lane and `3 L` bytes for every secret
lane that the crate runs. The crate samples four lanes at a time, so this covers the entries up to
the next multiple of four, past the `k l` entries of the matrix and the `l + k` secret polynomials:
the model needs only those (`keygenWithin`), but the crate does not stop before. -/
def keygenLanes (p : Params) (L : ℕ) (seed : Bytes 32) : Prop :=
  (∀ idx < 4 * ((p.k * p.l + 3) / 4), (rejNTTPolyWithin (3 * L)
    (entrySeed (byteArrayToVector (keygenSeedBytes p seed) 0 32) (idx / p.l) (idx % p.l))).isSome) ∧
  ∀ r < 4 * ((p.l + p.k + 3) / 4), (rejBoundedPolyWithin p.eta (3 * L)
    (vectorToByteArray (byteArrayToVector (keygenSeedBytes p seed) 32 64) ++ twoBytes r)).isSome

/-- The lanes hypothesis covers the model's bounded samplers. -/
theorem keygenWithin_of_lanes {p : Params} {L : ℕ} {seed : Bytes 32} (hl : 0 < p.l)
    (h : keygenLanes p L seed) : keygenWithin p (3 * L) seed := by
  simp only [keygenWithin, Samplers.prims, primitivesWith, matrixWithin, secretsWithin,
    Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun r hr s hs => ?_, fun r hr => h.2 r (by omega)⟩
  have hidx : r * p.l + s < p.k * p.l := by
    have := Nat.mul_le_mul_right p.l (Nat.succ_le_of_lt hr); rw [Nat.succ_mul] at this; omega
  have e := h.1 (r * p.l + s) (by omega)
  rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hs, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs] at e

/-- The lanes hypothesis, as the crate's matrix sampler needs it. -/
theorem lanes_matrix {p : Params} {L : ℕ} {seed : Bytes 32} (h : keygenLanes p L seed)
    (out : List Std.U8) (hl : out.length = 128) (hout : toByteArray out = keygenSeedBytes p seed) :
    ∀ idx < 4 * ((p.k * p.l + 3) / 4),
      256 ≤ (accD (dsaStream (window out 0 32) p.l L idx) L).length := by
  intro idx hidx
  have hrho := byteArrayToVector_window out 0 32 (by omega)
  rw [hout] at hrho
  have e := h.1 idx hidx
  rw [← dsaSeed_eq _ _ hrho.symm, rejNTTPolyWithin_eq _ (dsaStream (window out 0 32) p.l L idx) (3 * L)
    (fun i hi => getElem!_dsaStream _ _ _ _ _ (by omega)), show 3 * L / 3 = L by omega] at e
  by_contra hc
  rw [ite_eq_right (by omega)] at e
  exact absurd e (by simp)

/-- The lanes hypothesis, as the crate's secret sampler needs it. -/
theorem lanes_secret {p : Params} {L : ℕ} {seed : Bytes 32} (h : keygenLanes p L seed)
    (heta : p.eta = 2 ∨ p.eta = 4)
    (out : List Std.U8) (hl : out.length = 128) (hout : toByteArray out = keygenSeedBytes p seed) :
    ∀ r < 4 * ((p.l + p.k + 3) / 4),
      256 ≤ (etaAcc p.eta (etaStream (window out 32 64) (3 * L) r) (3 * L)).length := by
  intro r hr
  have hrho := byteArrayToVector_window out 32 64 (by omega)
  rw [hout] at hrho
  have e := h.2 r hr
  rw [← etaSeed_eq _ (window out 32 64) hrho.symm r, rejBoundedPolyWithin_eq _ heta _ (etaStream (window out 32 64) (3 * L) r)
    (3 * L) (fun i hi => getElem!_etaStream _ _ _ _ (by omega))] at e
  by_contra hc
  rw [ite_eq_right (by omega)] at e
  exact absurd e (by simp)

end Bridge.MlDsa
