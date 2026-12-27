module

public import Bridge.MlKem.IndCpaKeys
public import Bridge.MlKem.Noise
import all LatticeCrypto.MLKEM.Concrete.NTT
import all LatticeCrypto.Ring.NTTSplitCert

/-!
# IND-CPA key generation in `libcrux-ml-kem`

`generate_keypair_unpacked` hashes the seed `d ‖ K` with `G` into `(ρ, σ)`, samples the matrix `Â`
from `ρ`, the secret and error vectors from `σ` with domain separators `0, …, 2K - 1`, and computes
`t̂ = Â ∘ ŝ + ê`.

* `cpa_keygen_seed_spec`: the hash `G (d ‖ K)`;
* `asPlusE_coeffQ`, `matVecMul_coeff`: `compute_As_plus_e` modulo `q` is the model's `Â ∘ ŝ + ê`;
* `generate_keypair_unpacked_spec`: the matrix, `ŝ`, `t̂` and `ρ`, coefficient by coefficient, are
  those of the model's `K-PKE.KeyGen` (FIPS 203, Algorithm 13) (`CpaKeysAs`);
* `generate_keypair_spec`: the serialized keys are `ByteEncode₁₂ (ŝ)` and `ByteEncode₁₂ (t̂) ‖ ρ`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLKEM MLKEM.Concrete
namespace Bridge.MlKem
open libcrux_ml_kem Bridge.Keccak VCVio.Algorithms Bridge.Refine

/-- `into_padded_array`: the slice followed by zeros. -/
theorem into_padded_array_spec (LEN : Usize) (sl : Slice Std.U8) (h : sl.length ≤ LEN.val) :
    utils.into_padded_array LEN sl ⦃ r => r.val = sl.val ++ List.replicate (LEN.val - sl.length) 0#u8 ⦄ := by
  unfold utils.into_padded_array
  simp only []
  rw [array_index_mut_range _ 0#usize sl.len (by simp) (by simp; scalar_tac)]
  simp only [bind_ok]
  show WP.spec (do
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Slice.from (List.slice (0#usize).val sl.len.val (Std.Array.repeat LEN 0#u8).val) (by simp)) sl
    ok (Array.from ((Std.Array.repeat LEN 0#u8).val.setSlice! (0#usize).val s1.val) (by simp) : Std.Array Std.U8 LEN)) _
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice]; scalar_tac)]
  simp only [bind_ok, WP.spec_ok, Array.from_val]
  have := setSlice!_append ([] : List Std.U8) (List.replicate LEN.val 0#u8) sl.val (by simpa using h)
  simp only [List.length_nil, List.nil_append] at this
  rw [show (0#usize).val = 0 from rfl, Std.Array.repeat_val, this, List.drop_replicate]

/-- `cpa_keygen_seed`: `G (d ‖ K)`, SHA3-512 of the seed followed by the byte `K`. -/
theorem cpa_keygen_seed_spec {K : Usize} (d : Slice Std.U8) (hd : d.length = 32) :
    variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.cpa_keygen_seed
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) d
      ⦃ h => toByteArray h.val = Keccak.sha3Digest512 ((toByteArray d.val).push K.val.toUInt8) ⦄ := by
  unfold variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.cpa_keygen_seed
  rw [constants.CPA_PKE_KEY_GENERATION_SEED_SIZE]
  simp only []
  rw [array_index_mut_range _ 0#usize 32#usize (by simp) (by simp)]
  erw [bind_ok]
  show WP.spec (do
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Slice.from (List.slice (0#usize).val (32#usize).val (Std.Array.repeat 33#usize 0#u8).val) (by simp; scalar_tac)) d
    let seed1 := (Array.from ((Std.Array.repeat 33#usize 0#u8).val.setSlice! (0#usize).val s1.val) (by simp) : Std.Array Std.U8 33#usize)
    let i ← lift (UScalar.cast .U8 K)
    let seed2 ← Std.Array.update seed1 32#usize i
    let s2 ← lift (Std.Array.to_slice seed2)
    let hashed ← hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.G K s2
    let _ ← libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
      U8.Insts.Libcrux_secretsZeroizationZeroize seed2
    ok hashed) _
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice]; exact hd)]
  simp only [bind_ok, lift, hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.G,
    hash_functions.portable.G]
  step*
  simp only [Std.Array.to_slice_mut]
  obtain ⟨o, ho, hov⟩ := sha512_eq (Std.Array.repeat 64#usize 0#u8).to_slice seed2.to_slice (by simp)
  show WP.spec (do
    let hashed ← (do
      let s1 ← libcrux_sha3.portable.sha512 (Std.Array.repeat 64#usize 0#u8).to_slice seed2.to_slice
      ok ((Std.Array.repeat 64#usize 0#u8).from_slice s1))
    let _ ← libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
      U8.Insts.Libcrux_secretsZeroizationZeroize seed2
    ok hashed) _
  rw [ho, bind_ok, bind_ok, bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), WP.spec_ok]
  have hol : o.val.length = 64 := by
    have := congrArg ByteArray.size hov
    simp only [size_toByteArray] at this
    rw [this, Keccak.sha3Digest512, Keccak.squeeze_size]
  rw [Array.from_slice_val _ _ (by simpa using hol), hov, Array.val_to_slice, seed2_post]
  congr 1
  have h1 := setSlice!_append ([] : List Std.U8) (List.replicate 33 0#u8) d.val (by simp; scalar_tac)
  simp only [List.length_nil, List.nil_append] at h1
  have hd' : d.val.length = 32 := hd
  simp only [Std.Array.set_val_eq, Array.from_val, Std.Array.repeat_val, show (33#usize).val = 33 from rfl, h1,
    List.drop_replicate, hd', show (32#usize).val = 32 from rfl]
  rw [show 33 - 32 = 1 from rfl, show List.replicate 1 (0#u8) = [0#u8] from rfl, ← hd',
    List.set_append_right _ _ (by omega), Nat.sub_self, List.set_cons_zero, cast_u8_eq]
  simp [toByteArray, ByteArray.push, toUInt8_byteOf]

/-! ## `t̂ = Â ∘ ŝ + ê`, coefficient by coefficient -/

/-- The model's product in the NTT domain reads its factors only below `256`. -/
theorem mulZ_congr {a a' b b' : ℕ → Coeff} (ha : ∀ m < 256, a m = a' m) (hb : ∀ m < 256, b m = b' m)
    {n : ℕ} (hn : n < 256) : mulZ a b n = mulZ a' b' n := by
  unfold mulZ
  rw [ha _ (by omega), ha (n / 2 * 2 + 1) (by omega), hb _ (by omega), hb (n / 2 * 2 + 1) (by omega)]

/-- A coefficient of a sum in the NTT domain is the sum of the coefficients. -/
theorem coeff_tq_sum {k : ℕ} (f : Fin k → MLKEM.Tq) (i : Fin MLKEM.polyBackend.degree) :
    MLKEM.polyBackend.coeff (∑ j, f j).coeffs i = ∑ j, MLKEM.polyBackend.coeff (f j).coeffs i := by
  let g : MLKEM.Tq →+ Coeff :=
    { toFun := fun x => MLKEM.polyBackend.coeff x.coeffs i
      map_zero' := LatticeCrypto.NegacyclicRing.coeff_zero MLKEM.coeffRing i
      map_add' := fun x y => LatticeCrypto.NegacyclicRing.coeff_add MLKEM.coeffRing x.coeffs y.coeffs i }
  exact map_sum g f Finset.univ

/-- **Row `i` of the model's `Â ∘ v`**, coefficient by coefficient. -/
theorem matVecMul_coeff {k : ℕ} (A : MLKEM.TqMatrix k k) (v : MLKEM.TqVec k) (i : Fin k)
    (n : Fin MLKEM.polyBackend.degree) :
    MLKEM.polyBackend.coeff ((concreteNTTRingOps.matVecMul A v).get i).coeffs n =
      ∑ j : Fin k, mulZ (LatticeCrypto.NTTCert.coeffAt (MLKEM.polyBackend.coeff ((A.get i).get j).coeffs))
        (LatticeCrypto.NTTCert.coeffAt (MLKEM.polyBackend.coeff (v.get j).coeffs)) n := by
  rw [LatticeCrypto.TransformOps.matVecMul, Vector.get_map, LatticeCrypto.TransformOps.dot_eq_sum, coeff_tq_sum]
  exact Finset.sum_congr rfl fun j _ => multiplyNTTs_coeff ((A.get i).get j) (v.get j) n

/-- `asPlusE` modulo `q`: the sum of the model's products plus the error, and its bound. -/
theorem asPlusE_coeffQ {K : ℕ} (hK : K ≤ 4) (A : ℕ → ℕ → Poly) (s e : ℕ → Poly) (i : ℕ)
    (hA : ∀ j < K, VBound (A i j) 4096) (hs : ∀ j < K, VBound (s j) 4096) (he : VBound (e i) 1664)
    (n : ℕ) (hn : n < 256) :
    (-1664 ≤ asPlusE K A s e i (n / 16) (n % 16) ∧ asPlusE K A s e i (n / 16) (n % 16) ≤ 1664) ∧
    ((asPlusE K A s e i (n / 16) (n % 16) : ℤ) : Coeff) =
      ∑ j ∈ Finset.range K, mulZ (coeffQ (A i j)) (coeffQ (s j)) n + coeffQ (e i) n := by
  have hr : n / 16 < 16 := by omega
  have hl : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have hb := rowSum_bound (row := A i) (s := s) (j := K) hA hs hr hl
  have hv1 : -(13312 * 1353) ≤ rowSum (A i) s K (n / 16) (n % 16) * 1353 := by nlinarith
  have hv2 : rowSum (A i) s K (n / 16) (n % 16) * 1353 ≤ 13312 * 1353 := by nlinarith
  have hm := montRed_bound hv1 hv2 (by norm_num)
  have hev := he _ hr _ hl
  norm_num at hm
  unfold asPlusE
  refine ⟨barRed_bound (by omega) (by omega), ?_⟩
  have hbz : ((barRed (montRed (rowSum (A i) s K (n / 16) (n % 16) * 1353) + vecZ (e i) (n / 16) (n % 16)) : ℤ)
      : Coeff) = ((montRed (rowSum (A i) s K (n / 16) (n % 16) * 1353) + vecZ (e i) (n / 16) (n % 16) : ℤ)
      : Coeff) := barRed_zmod _
  have hmz : ((montRed (rowSum (A i) s K (n / 16) (n % 16) * 1353) : ℤ) : Coeff) =
      ((rowSum (A i) s K (n / 16) (n % 16) * 1353 : ℤ) : Coeff) * 169 := montRed_zmod _ (by omega) (by omega)
  rw [hbz, Int.cast_add, hmz, Int.cast_mul]
  have hq : ((rowSum (A i) s K (n / 16) (n % 16) : ℤ) : Coeff) = rowSumQ (A i) s K n := rfl
  rw [hq, rowSumQ_eq (fun j hj => hA j hj) hs n hn, ← coeffQ_eq]
  rw [show ((169 * ∑ j ∈ Finset.range K, mulZ (coeffQ (A i j)) (coeffQ (s j)) n) * ((1353 : ℤ) : Coeff) * 169)
      = ((169 : Coeff) * 1353 * 169) * ∑ j ∈ Finset.range K, mulZ (coeffQ (A i j)) (coeffQ (s j)) n by
    push_cast; ring]
  rw [show ((169 : Coeff) * 1353 * 169) = 1 by decide, one_mul]

/-! ## The model's keys for a seed -/

/-- The model's matrix `Â` of `ρ`, with at most `limit` iterations of `SampleNTT` per entry. -/
def aHatOf (k limit : ℕ) (rho : Seed32) : TqMatrix k k :=
  Vector.ofFn fun i => Vector.ofFn fun j => (sampleNTTWithin limit (entrySeed rho j.val i.val)).getD 0

/-- The model's noise vector `(PRF_η (σ, N + i))ᵢ` sampled by CBD. -/
def noiseOf (k eta : ℕ) (sigma : Seed32) (N : ℕ) : RqVec k :=
  Vector.ofFn fun i => samplePRF eta sigma (N + i.val)

/-- The model's `t̂ = Â ∘ NTT(s) + NTT(e)`. -/
def tHatOf (k eta limit : ℕ) (rho sigma : Seed32) : TqVec k :=
  concreteNTTRingOps.matVecMul (aHatOf k limit rho) (concreteNTTRingOps.nttVec (noiseOf k eta sigma 0)) +
    concreteNTTRingOps.nttVec (noiseOf k eta sigma k)

/-- A coefficient of a sum of vectors in the NTT domain. -/
theorem tqVec_add_get {k : ℕ} (v w : TqVec k) (i : Fin k) (n : Fin 256) :
    ((v + w).get i).coeffs.get n = (v.get i).coeffs.get n + (w.get i).coeffs.get n := by
  rw [show (v + w).get i = v.get i + w.get i from by simp [Vector.get_eq_getElem]]
  exact LatticeCrypto.NegacyclicRing.coeff_add coeffRing _ _ n

/-- The unpacked IND-CPA keys are the model's for `(ρ, σ)`: the matrix `Â`, the secret `ŝ`, the vector
`t̂` and the seed `ρ`, with the bounds the later computations need. -/
structure CpaKeysAs {K : Usize} (eta limit : ℕ) (rho sigma : Seed32)
    (sk : ind_cpa.unpacked.IndCpaPrivateKeyUnpacked PV K) (pk : ind_cpa.unpacked.IndCpaPublicKeyUnpacked PV K) :
    Prop where
  /-- Entry `(r, c)` of the matrix is `SampleNTT (ρ ‖ c ‖ r)`. -/
  matrix : ∀ r < K.val, ∀ c < K.val, SampledAs limit (entrySeed rho c r) ((pk.A[r]!)[c]!)
  /-- Entry `k` of `ŝ` is `NTT (SamplePolyCBD (PRF (σ, k)))`. -/
  secret : ∀ k < K.val, NoiseNtt eta (Keccak.shake256 ((ofVector sigma).push k.toUInt8) (64 * eta))
    (sk.secret_as_ntt[k]!)
  /-- The entries of `t̂` lie in `[-1664, 1664]`. -/
  tBound : ∀ i < K.val, VBound (pk.t_as_ntt[i]!) 1664
  /-- `t̂` is the model's. -/
  tHat : ∀ i (hi : i < K.val), ∀ n (hn : n < 256),
    coeffQ (pk.t_as_ntt[i]!) n = ((tHatOf K.val eta limit rho sigma).get ⟨i, hi⟩).coeffs.get ⟨n, hn⟩
  /-- The stored seed is `ρ`. -/
  seed : ∀ t (ht : t < 32), toUInt8 (pk.seed_for_A.val[t]!) = rho.get ⟨t, ht⟩

/-- The bytes of `toVector` of a list's bytes. -/
theorem toVector_get (l : List Std.U8) (o n t : ℕ) (ht : t < n) (h : o + t < l.length) :
    (toVector (toByteArray l) o n).get ⟨t, ht⟩ = toUInt8 (l[o + t]!) := by
  simp [toVector, toByteArray, Array.getD_eq_getD_getElem?, h]

/-- The PRF input of the noise: `σ ‖ N` when the first 32 bytes are those of `σ`. -/
theorem prfBytes_eq (l : List Std.U8) (hl : l.length = 33) (sigma : Seed32)
    (hs : ∀ t (ht : t < 32), toUInt8 (l[t]!) = sigma.get ⟨t, ht⟩) (N : ℕ) :
    toByteArray (l.set 32 (byteOf N)) = (ofVector sigma).push N.toUInt8 := by
  simp only [toByteArray, ofVector, ByteArray.push]
  congr 1
  apply Array.ext (by simp [hl])
  intro t h1 h2
  have ht : t < 33 := by simpa [hl] using h1
  simp only [List.getElem_toArray, List.getElem_map, Array.getElem_push, List.getElem_set]
  by_cases h32 : t = 32
  · subst h32; simp [toUInt8_byteOf]
  have h32' : t < 32 := by omega
  rw [ite_eq_right (Ne.symm h32), dite_eq_left (by simpa using h32'), ← getElem!_pos l t (by omega), hs t h32']
  rfl

/-- An entry of the left part of an append. -/
theorem getElem!_append_left'' {α : Type} [Inhabited α] (l c : List α) (n : ℕ) (h : n < l.length) :
    (l ++ c)[n]! = l[n]! := by
  rw [getElem!_pos (l ++ c) n (by simp; omega), getElem!_pos l n h, List.getElem_append_left]

/-- Zeroizing a polynomial succeeds. -/
theorem poly_zeroize_ok (p : Poly) :
    ∃ y, polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize portableOps p = ok y := by
  have hv : ∀ v : PV, ∃ y,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_secretsZeroizationZeroize.zeroize v = ok y := by
    intro v
    simp only [vector.portable.vector_type.PortableVector.Insts.Libcrux_secretsZeroizationZeroize.zeroize]
    obtain ⟨y, hy⟩ := array_zeroize_ok I16.Insts.Libcrux_secretsZeroizationZeroize (fun _ => ⟨_, rfl⟩) v.elements
    rw [hy, bind_ok]
    exact ⟨_, rfl⟩
  simp only [polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize]
  obtain ⟨y, hy⟩ := array_zeroize_ok portableOps.libcrux_secretszeroizationZeroizeInst hv p.coefficients
  rw [hy, bind_ok]
  exact ⟨_, rfl⟩

/-- **`generate_keypair_unpacked`** computes the model's keys for `(ρ, σ) = G (d ‖ K)`. -/
theorem generate_keypair_unpacked_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (ETA1 ETA1_RANDOMNESS_SIZE : Usize) (heta : ETA1.val = 2 ∨ ETA1.val = 3)
    (hR : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val) (d : Slice Std.U8) (hd : d.length = 32)
    (sk0 : ind_cpa.unpacked.IndCpaPrivateKeyUnpacked PV K) (pk0 : ind_cpa.unpacked.IndCpaPublicKeyUnpacked PV K)
    (limit : ℕ)
    (hlim : ∀ a < K.val, ∀ b < K.val,
      (sampleNTTWithin limit (entrySeed (hashG ((toByteArray d.val).push K.val.toUInt8)).1 a b)).isSome) :
    ind_cpa.generate_keypair_unpacked ETA1 ETA1_RANDOMNESS_SIZE portableOps
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      variant.MlKem.Insts.Libcrux_ml_kemVariantVariant d sk0 pk0 ⦃ r =>
      CpaKeysAs ETA1.val limit (hashG ((toByteArray d.val).push K.val.toUInt8)).1
        (hashG ((toByteArray d.val).push K.val.toUInt8)).2 r.1 r.2 ⦄ := by
  unfold ind_cpa.generate_keypair_unpacked
  step with cpa_keygen_seed_spec d hd as ⟨hashed, hh⟩
  have hhl : hashed.val.length = 64 := by simp
  simp only [lift, bind_ok]
  step with core.slice.Slice.split_at.spec as ⟨sA, sE, hsA1, hsE1, hsA2, hsE2⟩
  generalize hD : (hashG ((toByteArray d.val).push K.val.toUInt8)) = D at hlim ⊢
  have hrho : ∀ t (ht : t < 32), toUInt8 (hashed.val[t]!) = D.1.get ⟨t, ht⟩ := by
    intro t ht
    rw [← hD, hashG, ← hh, toVector_get _ _ _ _ ht (by omega), Nat.zero_add]
  have hsig : ∀ t (ht : t < 32), toUInt8 (hashed.val[32 + t]!) = D.2.get ⟨t, ht⟩ := by
    intro t ht
    rw [← hD, hashG, ← hh, toVector_get _ _ _ _ ht (by omega)]
  have hsAv : ∀ t < 32, sA.val[t]! = hashed.val[t]! := by
    intro t ht
    rw [hsA2, Std.Array.val_to_slice, getElem!_pos _ t (by simp; omega), getElem!_pos hashed.val t (by omega),
      List.getElem_take]
  have hsEv : ∀ t < 32, sE.val[t]! = hashed.val[32 + t]! := by
    intro t ht
    rw [hsE2, Std.Array.val_to_slice, getElem!_pos _ t (by simp; omega), getElem!_pos hashed.val _ (by omega),
      List.getElem_drop]
  step with into_padded_array_spec 34#usize sA (by simp [hsA1]) as ⟨a, ha⟩
  have hrhoA : ∀ t (ht : t < 32), toUInt8 (a.val[t]!) = D.1.get ⟨t, ht⟩ := by
    intro t ht
    have hsl : sA.val.length = 32 := hsA1
    rw [ha, getElem!_append_left'' _ _ _ (by omega), hsAv t ht, hrho t ht]
  step with sample_matrix_A_eq hK pk0.A a D.1 hrhoA true limit hlim as ⟨A1, hA1⟩
  step with into_padded_array_spec 33#usize sE (by simp [hsE1]) as ⟨prf, hprf⟩
  have hsE : sE.val.length = 32 := by have : sE.length = 32 := by simp [hsE1]
                                      exact this
  have hprfl : prf.val.length = 33 := by simp
  have hsigP : ∀ t (ht : t < 32), toUInt8 (prf.val[t]!) = D.2.get ⟨t, ht⟩ := by
    intro t ht
    rw [hprf, getElem!_append_left'' _ _ _ (by omega), hsEv t ht, hsig t ht]
  step with sample_vector_cbd_then_ntt_spec hK ETA1 ETA1_RANDOMNESS_SIZE heta hR sk0.secret_as_ntt prf 0#u8
    (by simp; omega) as ⟨ds, sv, hds, hsv⟩
  step with core.array.from_fn.spec_stateless_getElem! K
      (ind_cpa.generate_keypair_unpacked.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement ETA1
        ETA1_RANDOMNESS_SIZE portableOps (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
        variant.MlKem.Insts.Libcrux_ml_kemVariantVariant) ()
      (fun _ _ => True) (fun i _ => by
        simp only [ind_cpa.generate_keypair_unpacked.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement.call_mut]
        step with poly_zero_spec as ⟨z, _⟩) as ⟨e0, he0⟩
  step with sample_vector_cbd_then_ntt_spec hK ETA1 ETA1_RANDOMNESS_SIZE heta hR e0 prf ds
    (by simp only [hds]; simp; omega) as ⟨ds2, ev, hds2, hev⟩
  have hAb : ∀ i < K.val, ∀ j < K.val, VBound ((A1[i]!)[j]!) 4096 := by
    intro i hi j hj
    obtain ⟨p, -, hp⟩ := hA1 i hi j hj
    exact vBound_of_coeffZ _ _ (fun n hn => ⟨by have := (hp n hn).2.1; omega, by have := (hp n hn).2.2; omega⟩)
  step with compute_As_plus_e_spec K (by omega) pk0.t_as_ntt A1 sv ev hAb
    (fun j hj => (hsv j hj).1.mono (by norm_num)) (fun i hi => (hev i hi).1.mono (by norm_num)) as ⟨t, ht⟩
  have htry : core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 sA =
      ok (.Ok (Std.Array.from sA.val (by simpa using hsA1))) := by
    simp [core.array.TryFromArrayCopySlice.try_from, hsA1]
  rw [htry, bind_ok]
  simp only [core.result.Result.unwrap, bind_ok]
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _),
    bind_zeroize_ok (array_zeroize_ok _ poly_zeroize_ok _), WP.spec_ok]
  have hdsK : ds.val = K.val := by simpa using hds
  have hsv' : ∀ j < K.val, NoiseNtt ETA1.val (Keccak.shake256 ((ofVector D.2).push j.toUInt8) (64 * ETA1.val))
      (sv[j]!) := fun j hj => by
    have := hsv j hj
    rwa [prfBytes_eq prf.val hprfl D.2 hsigP, Nat.zero_add] at this
  have hev' : ∀ j < K.val, NoiseNtt ETA1.val
      (Keccak.shake256 ((ofVector D.2).push (K.val + j).toUInt8) (64 * ETA1.val)) (ev[j]!) := fun j hj => by
    have := hev j hj
    rwa [prfBytes_eq prf.val hprfl D.2 hsigP, hdsK] at this
  refine ⟨fun r hr c hc => ?_, hsv', fun i hi => ?_, fun i hi n hn => ?_, fun t' ht' => ?_⟩
  · simpa [rowIndex, sampleIndex] using hA1 r hr c hc
  · intro r' hr' l hl
    rw [ht i hi r' hr' l hl]
    have := (asPlusE_coeffQ (K := K.val) (by omega) (fun i j => (A1[i]!)[j]!) (fun j => sv[j]!)
      (fun i => ev[i]!) i (fun j hj => hAb i hi j hj) (fun j hj => (hsv j hj).1.mono (by norm_num))
      (hev i hi).1 (16 * r' + l) (by omega)).1
    rwa [show (16 * r' + l) / 16 = r' by omega, show (16 * r' + l) % 16 = l by omega] at this
  · have hp := asPlusE_coeffQ (K := K.val) (by omega) (fun i j => (A1[i]!)[j]!) (fun j => sv[j]!)
      (fun i => ev[i]!) i (fun j hj => hAb i hi j hj) (fun j hj => (hsv j hj).1.mono (by norm_num))
      (hev i hi).1 n hn
    rw [coeffQ_eq, ht i hi _ (by omega) _ (Nat.mod_lt _ (by norm_num)), hp.2]
    unfold tHatOf
    refine Eq.trans ?_ (tqVec_add_get _ _ ⟨i, hi⟩ ⟨n, hn⟩).symm
    congr 1
    · refine Eq.trans ?_ (matVecMul_coeff _ _ ⟨i, hi⟩ ⟨n, hn⟩).symm
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => mulZ_congr (fun m hm => ?_) (fun m hm => ?_) hn
      · obtain ⟨p, hp1, hp2⟩ := hA1 i hi j j.isLt
        simp only [rowIndex, sampleIndex, ite_true] at hp1
        simp only [aHatOf, Vector.get_ofFn, hp1, Option.getD_some, LatticeCrypto.NTTCert.coeffAt,
          dite_eq_left (show m < polyBackend.degree from hm)]
        exact (hp2 m hm).1
      · simp only [LatticeCrypto.NTTCert.coeffAt, dite_eq_left (show m < polyBackend.degree from hm),
          LatticeCrypto.TransformOps.nttVec, LatticeCrypto.TransformOps.hatVec_get, noiseOf, Vector.get_ofFn,
          samplePRF, Nat.zero_add]
        exact (hsv' j j.isLt).2 m hm
    · simp only [LatticeCrypto.TransformOps.nttVec, LatticeCrypto.TransformOps.hatVec_get, noiseOf, Vector.get_ofFn,
        samplePRF]
      exact (hev' i hi).2 n hn
  · simp only [Std.Array.from_val]
    rw [hsAv t' ht', hrho t' ht']

/-! ## The serialized keys -/

/-- The bytes of a list: its first `m` bytes, then the rest. -/
theorem toByteArray_take_drop (l : List Std.U8) (m : ℕ) :
    toByteArray l = toByteArray (l.take m) ++ toByteArray (l.drop m) := by
  apply ByteArray.ext
  simp [toByteArray]

/-- `ByteEncode₁₂` of a model vector from the bits the crate wrote. -/
theorem encodedVec_eq_get {K : Usize} {k : ℕ} (hk : K.val = k) (key : Std.Array Poly K) (v : TqVec k)
    (hrel : ∀ p (hp : p < k), ∀ n (hn : n < 256), coeffQ (key[p]!) n = (v.get ⟨p, hp⟩).coeffs.get ⟨n, hn⟩)
    (out : List Std.U8) (hlen : out.length = 384 * k) (hout : EncodedVec key out) :
    toByteArray out = byteEncode12Vec v := by
  refine encodedVec_eq hk key v (fun p hp n hn => ?_) out hlen hout
  rw [hrel p hp n hn, getElem!_pos (v[p]'hp).coeffs n hn]
  rfl

/-- **`generate_keypair`**: the IND-CPA keys as bytes are `ByteEncode₁₂ (ŝ)` and `ByteEncode₁₂ (t̂) ‖ ρ`,
those of the model's `K-PKE.KeyGen` for `(ρ, σ) = G (d ‖ K)`. -/
theorem generate_keypair_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE : Usize) (hS : PRIVATE_KEY_SIZE.val = 384 * K.val)
    (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32)
    (ETA1 ETA1_RANDOMNESS_SIZE : Usize) (heta : ETA1.val = 2 ∨ ETA1.val = 3)
    (hR : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val) (d : Slice Std.U8) (hd : d.length = 32) (limit : ℕ)
    (hlim : ∀ a < K.val, ∀ b < K.val,
      (sampleNTTWithin limit (entrySeed (hashG ((toByteArray d.val).push K.val.toUInt8)).1 a b)).isSome) :
    ind_cpa.generate_keypair PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE ETA1 ETA1_RANDOMNESS_SIZE portableOps
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      variant.MlKem.Insts.Libcrux_ml_kemVariantVariant d ⦃ r =>
      toByteArray r.1.val = byteEncode12Vec (concreteNTTRingOps.nttVec
        (noiseOf K.val ETA1.val (hashG ((toByteArray d.val).push K.val.toUInt8)).2 0)) ∧
      toByteArray r.2.val = byteEncode12Vec (tHatOf K.val ETA1.val limit
        (hashG ((toByteArray d.val).push K.val.toUInt8)).1 (hashG ((toByteArray d.val).push K.val.toUInt8)).2) ++
        ofVector (hashG ((toByteArray d.val).push K.val.toUInt8)).1 ⦄ := by
  unfold ind_cpa.generate_keypair ind_cpa.unpacked.IndCpaPrivateKeyUnpacked.Insts.CoreDefaultDefault.default
    ind_cpa.unpacked.IndCpaPublicKeyUnpacked.Insts.CoreDefaultDefault.default
  step with poly_zero_spec as ⟨z, hz⟩
  step with poly_zero_spec as ⟨z', hz'⟩
  step with generate_keypair_unpacked_spec hK ETA1 ETA1_RANDOMNESS_SIZE heta hR d hd _ _ limit hlim as ⟨sk, pk, hk⟩
  generalize hD : hashG ((toByteArray d.val).push K.val.toUInt8) = D at hk ⊢
  apply WP.spec_mono (serialize_unpacked_secret_key_spec (by omega) PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE hS hP pk sk
    (fun p hp => (hk.tBound p hp).mono (by norm_num)) (fun p hp => (hk.secret p hp).1.mono (by norm_num)))
  rintro ⟨skb, pkb⟩ ⟨hs1, ht1, hseed⟩
  have hskl : skb.val.length = 384 * K.val := by simp [hS]
  have hpkl : pkb.val.length = 384 * K.val + 32 := by simp [hP]
  refine ⟨encodedVec_eq_get rfl _ _ (fun p hp n hn => ?_) _ hskl hs1, ?_⟩
  · simp only [LatticeCrypto.TransformOps.nttVec, LatticeCrypto.TransformOps.hatVec_get, noiseOf, Vector.get_ofFn,
      samplePRF, Nat.zero_add]
    exact (hk.secret p hp).2 n hn
  rw [toByteArray_take_drop pkb.val (384 * K.val)]
  congr 1
  · refine encodedVec_eq_get rfl _ _ (fun p hp n hn => hk.tHat p hp n hn) _ (by simp [hpkl])
      (fun p hp k hk' j hj => ?_)
    have hm : 384 * p + k < 384 * K.val := by nlinarith
    rw [getElem!_pos _ _ (by simp [hpkl]; omega), List.getElem_take, ← getElem!_pos pkb.val _ (by omega)]
    exact ht1 p hp k hk' j hj
  · apply ByteArray.ext
    apply Array.ext (by simp [toByteArray, ofVector, hpkl])
    intro t h1 h2
    have ht : t < 32 := by simpa [toByteArray, hpkl] using h1
    simp only [toByteArray, ofVector, List.getElem_toArray, List.getElem_map, List.getElem_drop]
    rw [← getElem!_pos pkb.val _ (by omega), hseed t ht, hk.seed t ht]
    rfl

end Bridge.MlKem
