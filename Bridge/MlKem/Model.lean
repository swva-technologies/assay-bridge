module

public import LatticeCrypto.MLKEM.Concrete.CBD
public import LatticeCrypto.MLKEM.Concrete.Encoding
public import LatticeCrypto.MLKEM.Concrete.NTT
public import LatticeCrypto.MLKEM.KEM
public import VCVio.Algorithms.Keccak
import VCVio.Algorithms.KeccakPrefix

/-!
# The ML-KEM model

VCVio's model of FIPS 203 leaves the hash functions and the samplers to a structure `Primitives`.
Its own executable instance calls C code for the hashes, and samples a matrix entry from a fixed
840 bytes of SHAKE128. This file gives an instance in pure Lean that samples as the standard says,
and the model on byte strings, which is what the translated code is compared with.

**Sampling a matrix entry.** `SampleNTT` (FIPS 203, Algorithm 7) reads three bytes of
`SHAKE128(ρ ‖ j ‖ i)` at a time, takes two numbers below 4096 from them, keeps those below
`q = 3329`, and stops at the 256th. Nothing bounds the number of bytes it reads, and that every
seed yields 256 numbers at all is not known, only overwhelmingly likely. So there are two versions:

* `sampleNTT` has no bound. It is the value the loop returns if it returns, and zero otherwise. It
  is the definition theorems are about, and Lean cannot run it.
* `sampleNTTWithin limit` runs at most `limit` iterations and says if they were too few.

`sampleNTT_eq` says that they agree whenever the second one finds enough numbers. The model takes
either: `primitives` the first and `primitivesWithin limit` the second, and
`keygen_within`, `encaps_within` and `decaps_within` say that the
algorithms return the same with both, if `limit` iterations suffice for the matrix.
-/

@[expose] public section

open MLKEM MLKEM.Concrete VCVio.Algorithms

namespace Bridge.MlKem

/-! ## Byte strings -/

/-- The bytes of a vector. -/
def ofVector {n : ℕ} (v : Vector UInt8 n) : ByteArray := ⟨v.toArray⟩

/-- The `n` bytes of `b` from `offset` on; a byte past the end is `0`. -/
def toVector (b : ByteArray) (offset n : ℕ) : Vector UInt8 n :=
  Vector.ofFn fun i => b.data.getD (offset + i) 0

/-! ## Sampling a matrix entry -/

/-- The numbers below `q` that iteration `i` of Algorithm 7 takes from the bytes `stream`. -/
def candidates (stream : ByteArray) (i : ℕ) : List Coeff :=
  let byte (j : ℕ) : ℕ := (stream.data.getD (3 * i + j) 0).toNat
  let d1 := byte 0 + 256 * (byte 1 % 16)
  let d2 := byte 1 / 16 + 16 * byte 2
  ([d1, d2].filter (· < modulus)).map (↑)

/-- The numbers that the first `n` iterations of Algorithm 7 take from SHAKE128 of `input`. -/
def accepted (input : ByteArray) (n : ℕ) : List Coeff :=
  let stream := Keccak.shake128 input (3 * n)
  (List.range n).flatMap (candidates stream)

/-- `SampleNTT` (FIPS 203, Algorithm 7) with at most `limit` iterations: the first 256 numbers,
or `none` if there are fewer. -/
def sampleNTTWithin (limit : ℕ) (input : ByteArray) : Option Tq :=
  let found := (accepted input limit).toArray
  if ringDegree ≤ found.size then some ⟨Vector.ofFn fun i => found.getD i 0⟩ else none

open Classical in
/-- `SampleNTT` (FIPS 203, Algorithm 7): what its loop returns, and zero if it runs forever. -/
noncomputable def sampleNTT (input : ByteArray) : Tq :=
  if h : ∃ limit, (sampleNTTWithin limit input).isSome then
    (sampleNTTWithin h.choose input).get h.choose_spec
  else 0

/-! ### More iterations change nothing -/

/-- A byte of SHAKE128's output does not depend on how much output is asked for. -/
theorem getD_shake128 (input : ByteArray) {n m k : ℕ} (hnm : n ≤ m) (hk : k < n) :
    (Keccak.shake128 input m).data.getD k 0 = (Keccak.shake128 input n).data.getD k 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
    ← Array.getElem?_toList, ← Keccak.take_toList_shake128 input hnm, List.getElem?_take_of_lt hk]

/-- The numbers of the first iterations come first among those of more iterations. -/
theorem accepted_prefix (input : ByteArray) {n m : ℕ} (hnm : n ≤ m) :
    accepted input n <+: accepted input m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine ⟨((List.range r).map (n + ·)).flatMap
    (candidates (Keccak.shake128 input (3 * (n + r)))), ?_⟩
  rw [accepted, accepted, List.range_add, List.flatMap_append]
  congr 1
  refine List.flatMap_congr fun i hi => ?_
  have hi : i < n := List.mem_range.1 hi
  have byte (j : ℕ) (hj : j < 3) :
      (Keccak.shake128 input (3 * (n + r))).data.getD (3 * i + j) 0 =
        (Keccak.shake128 input (3 * n)).data.getD (3 * i + j) 0 :=
    getD_shake128 input (by omega) (by omega)
  simp only [candidates, byte 0 (by omega), byte 1 (by omega), byte 2 (by omega)]

/-- A matrix entry found within a number of iterations is found within any larger number. -/
theorem sampleNTTWithin_mono {input : ByteArray} {n m : ℕ} {p : Tq} (hnm : n ≤ m)
    (h : sampleNTTWithin n input = some p) : sampleNTTWithin m input = some p := by
  have hpre := accepted_prefix input hnm
  simp only [sampleNTTWithin, List.size_toArray] at h ⊢
  split at h
  next hn =>
    have hm := hn.trans hpre.length_le
    simp only [hm, ↓reduceIte, ← h]
    congr 3
    funext i
    have hi : i.val < (accepted input n).length := i.isLt.trans_le hn
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.getElem?_append_left hi]
  next => exact absurd h (by simp)

/-- A matrix entry found within some number of iterations is the one that FIPS 203 means. -/
theorem sampleNTT_eq {input : ByteArray} {limit : ℕ} {p : Tq}
    (h : sampleNTTWithin limit input = some p) : sampleNTT input = p := by
  have hex : ∃ limit, (sampleNTTWithin limit input).isSome := ⟨limit, by simp [h]⟩
  simp only [sampleNTT, hex, ↓reduceDIte]
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hex.choose_spec
  rw [Option.get_of_eq_some _ hq]
  rcases le_total limit hex.choose with hle | hle
  · exact Option.some_injective _ (hq.symm.trans (sampleNTTWithin_mono hle h))
  · exact Option.some_injective _ ((sampleNTTWithin_mono hle hq).symm.trans h)

/-! ## The hash functions and the other samplers -/

/-- `PRF_η(σ, N)` followed by `SamplePolyCBD_η` (FIPS 203, § 4.1 and Algorithm 8). -/
def samplePRF (eta : ℕ) (sigma : Seed32) (n : ℕ) : Rq :=
  samplePolyCBD eta (Keccak.shake256 ((ofVector sigma).push n.toUInt8) (64 * eta))

/-- `G` (FIPS 203, § 4.1): SHA3-512, split in two halves. -/
def hashG (input : ByteArray) : Seed32 × Seed32 :=
  let digest := Keccak.sha3Digest512 input
  (toVector digest 0 32, toVector digest 32 32)

/-- The input of `SampleNTT` for the matrix entry in row `i` and column `j`: `ρ ‖ j ‖ i`. -/
def entrySeed (rho : Seed32) (j i : ℕ) : ByteArray :=
  ((ofVector rho).push j.toUInt8).push i.toUInt8

/-- The hash functions and samplers of FIPS 203, with `sample` for `SampleNTT`. -/
def primitivesWith (sample : ByteArray → Tq) (params : Params) :
    Primitives params (concreteEncoding params) where
  gKeygen d := hashG ((ofVector d).push params.k.toUInt8)
  sampleNTT rho j i := sample (entrySeed rho j i)
  prfEta1 := samplePRF params.eta1
  prfEta2 := samplePRF params.eta2
  gEncaps m h := hashG (ofVector m ++ ofVector h)
  hEncapsulationKey (tHat : ByteArray) rho :=
    toVector (Keccak.sha3Digest256 (tHat ++ ofVector rho)) 0 32
  jReject z (u v : ByteArray) := toVector (Keccak.shake256 (ofVector z ++ (u ++ v)) 32) 0 32

/-- The hash functions and samplers of FIPS 203. -/
noncomputable def primitives : (params : Params) → Primitives params (concreteEncoding params) :=
  primitivesWith sampleNTT

/-- The same with at most `limit` iterations of `SampleNTT` for a matrix entry, which is then zero
if they are too few. Lean can run this one; `publicMatrix_within` says when it agrees with
`primitives`. -/
def primitivesWithin (limit : ℕ) : (params : Params) →
    Primitives params (concreteEncoding params) :=
  primitivesWith fun input => (sampleNTTWithin limit input).getD 0

/-- Whether `limit` iterations of `SampleNTT` suffice for every entry of the matrix of `ρ`. -/
def matrixWithin (params : Params) (limit : ℕ) (rho : Seed32) : Bool :=
  (List.finRange params.k).all fun i => (List.finRange params.k).all fun j =>
    (sampleNTTWithin limit (entrySeed rho j i)).isSome

/-- If `limit` iterations suffice, the matrix is the one that FIPS 203 means. -/
theorem publicMatrix_within {params : Params} {limit : ℕ} {rho : Seed32}
    (h : matrixWithin params limit rho) :
    (primitives params).publicMatrix rho = (primitivesWithin limit params).publicMatrix rho := by
  simp only [matrixWithin, List.all_eq_true, List.mem_finRange, true_implies] at h
  unfold Primitives.publicMatrix
  congr 1; funext i; congr 1; funext j
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (h i j)
  change sampleNTT _ = (sampleNTTWithin limit _).getD 0
  rw [sampleNTT_eq hp, hp, Option.getD_some]

/-! ## The algorithms of FIPS 203, § 6 and § 7, on byte strings -/

section Bytes

variable {params : Params}

/-- An encapsulation key as bytes: the vector `t̂` and the seed `ρ`. -/
def encodeEk (ek : EncapsulationKey params (concreteEncoding params)) : ByteArray :=
  (show ByteArray from ek.tHatEncoded) ++ ofVector ek.rho

/-- The encapsulation key in a byte string. -/
def decodeEk (params : Params) (b : ByteArray) :
    EncapsulationKey params (concreteEncoding params) :=
  { tHatEncoded := b.extract 0 (384 * params.k), rho := toVector b (384 * params.k) 32 }

/-- A decapsulation key as bytes: `dk_PKE ‖ ek ‖ H(ek) ‖ z` (FIPS 203, Algorithm 16). -/
def encodeDk (dk : DecapsulationKey params (concreteEncoding params)) : ByteArray :=
  (show ByteArray from dk.dkPKE.sHatEncoded) ++ encodeEk dk.ekPKE ++ ofVector dk.ekHash ++
    ofVector dk.z

/-- The decapsulation key in a byte string (FIPS 203, Algorithm 18, lines 1 to 4). -/
def decodeDk (params : Params) (b : ByteArray) :
    DecapsulationKey params (concreteEncoding params) :=
  { dkPKE := { sHatEncoded := b.extract 0 (384 * params.k) }
    ekPKE := decodeEk params (b.extract (384 * params.k) (768 * params.k + 32))
    ekHash := toVector b (768 * params.k + 32) 32
    z := toVector b (768 * params.k + 64) 32 }

/-- A ciphertext as bytes. -/
def encodeCiphertext (c : Ciphertext params (concreteEncoding params)) : ByteArray :=
  (show ByteArray from c.uEncoded) ++ (show ByteArray from c.vEncoded)

/-- The ciphertext in a byte string. -/
def decodeCiphertext (params : Params) (b : ByteArray) :
    Ciphertext params (concreteEncoding params) :=
  { uEncoded := b.extract 0 (32 * params.du * params.k)
    vEncoded := b.extract (32 * params.du * params.k) params.ciphertextBytes }

end Bytes

/-- `ML-KEM.KeyGen_internal` (FIPS 203, Algorithm 16): the encapsulation and decapsulation key. -/
def keygen {params : Params} (prims : Primitives params (concreteEncoding params))
    (d z : Seed32) : ByteArray × ByteArray :=
  let (ek, dk) := keygenInternal concreteNTTRingOps _ prims d z
  (encodeEk ek, encodeDk dk)

/-- `ML-KEM.Encaps_internal` (FIPS 203, Algorithm 17): the shared secret and the ciphertext. -/
def encaps {params : Params} (prims : Primitives params (concreteEncoding params))
    (ek : ByteArray) (m : Message) : SharedSecret × ByteArray :=
  let (key, c) := encapsInternal concreteNTTRingOps _ prims (decodeEk params ek) m
  (key, encodeCiphertext c)

/-- `ML-KEM.Decaps_internal` (FIPS 203, Algorithm 18): the shared secret. -/
def decaps {params : Params} (prims : Primitives params (concreteEncoding params))
    (dk c : ByteArray) : SharedSecret :=
  decapsInternal concreteNTTRingOps _ prims (decodeDk params dk) (decodeCiphertext params c)

/-- The check of an encapsulation key (FIPS 203, § 7.2): its length, and that every number in it is
below `q`. -/
def checkEk (params : Params) (ek : ByteArray) : Bool :=
  ek.size == params.publicKeyBytes &&
    encapsulationKeyCheck (concreteEncoding params) (decodeEk params ek)

/-- The check of a decapsulation key (FIPS 203, § 7.3): its length, and the hash in it. -/
def checkDk {params : Params} (prims : Primitives params (concreteEncoding params))
    (dk : ByteArray) : Bool :=
  dk.size == params.secretKeyBytes &&
    decapsulationKeyCheck (concreteEncoding params) prims (decodeDk params dk)

/-! ### A bounded sampler gives the same results -/

/-- Key generation is that of FIPS 203 if `limit` iterations suffice for the matrix. -/
theorem keygen_within {params : Params} {limit : ℕ} {d : Seed32}
    (h : matrixWithin params limit (hashG ((ofVector d).push params.k.toUInt8)).1) (z : Seed32) :
    keygen (primitives params) d z = keygen (primitivesWithin limit params) d z := by
  have hK : KPKE.keygenFromSeed concreteNTTRingOps _ (primitives params) d =
      KPKE.keygenFromSeed concreteNTTRingOps _ (primitivesWithin limit params) d :=
    congrArg (fun aHat =>
      let prims := primitivesWithin limit params
      let seeds := prims.gKeygen d
      let keys := KPKE.keygenCore concreteNTTRingOps _ aHat (prims.sampleVecEta1 seeds.2 0)
        (prims.sampleVecEta1 seeds.2 params.k)
      (({ tHatEncoded := keys.1, rho := seeds.1 }, keys.2) :
        KPKE.PublicKey params (concreteEncoding params) × KPKE.SecretKey params _))
      (publicMatrix_within h)
  unfold keygen keygenInternal
  rw [hK]
  rfl

/-- Encryption is that of FIPS 203 if `limit` iterations suffice for the matrix. -/
theorem encrypt_within {params : Params} {limit : ℕ}
    {ek : EncapsulationKey params (concreteEncoding params)} (h : matrixWithin params limit ek.rho)
    (m : Message) (r : Coins) :
    KPKE.encrypt concreteNTTRingOps _ (primitives params) ek m r =
      KPKE.encrypt concreteNTTRingOps _ (primitivesWithin limit params) ek m r :=
  congrArg (fun aHat =>
    let prims := primitivesWithin limit params
    KPKE.encryptCore concreteNTTRingOps _ aHat
      ((concreteEncoding params).byteDecode12Vec ek.tHatEncoded) (prims.sampleVecEta1 r 0)
      (prims.sampleVecEta2 r params.k) (prims.prfEta2 r (2 * params.k)) m)
    (publicMatrix_within h)

/-- Encapsulation is that of FIPS 203 if `limit` iterations suffice for the matrix. -/
theorem encaps_within {params : Params} {limit : ℕ} {ek : ByteArray}
    (h : matrixWithin params limit (decodeEk params ek).rho) (m : Message) :
    encaps (primitives params) ek m = encaps (primitivesWithin limit params) ek m := by
  unfold encaps encapsInternal
  simp only [encrypt_within h]
  rfl

/-- Decapsulation is that of FIPS 203 if `limit` iterations suffice for the matrix. -/
theorem decaps_within {params : Params} {limit : ℕ} {dk : ByteArray}
    (h : matrixWithin params limit (decodeDk params dk).ekPKE.rho) (c : ByteArray) :
    decaps (primitives params) dk c = decaps (primitivesWithin limit params) dk c := by
  unfold decaps decapsInternal
  simp only [encrypt_within h]
  rfl

end Bridge.MlKem
