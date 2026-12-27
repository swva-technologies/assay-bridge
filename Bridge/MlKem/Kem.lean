module

public import Bridge.MlKem.IndCca
import all LatticeCrypto.MLKEM.Concrete.Encoding
import all LatticeCrypto.MLKEM.Concrete.NTT

/-!
# The IND-CCA bytes are those of FIPS 203

`Bridge.MlKem.IndCca` gives the crate's keys, ciphertexts and shared keys as byte expressions,
`ekOf`, `dkOf`, `encapsOf` and `decapsOf`. Here they are the model's `keygen`, `encaps` and `decaps`
of `Bridge.MlKem.Model`, with `primitivesWithin limit` for the samplers, and the crate's key checks
are the model's `checkEk` and `checkDk`.
-/

@[expose] public section

open Aeneas Aeneas.Std Bridge.Refine MLKEM MLKEM.Concrete
namespace Bridge.MlKem


/-- The bytes of `toVector b o n` are those of `b` from `o` to `o + n`. -/
theorem ofVector_toVector (b : ByteArray) (o n : ℕ) (h : o + n ≤ b.size) :
    ofVector (toVector b o n) = b.extract o (o + n) := by
  apply ByteArray.ext
  apply Array.ext
  · simp [ofVector, toVector, ByteArray.extract, ByteArray.copySlice]
    omega
  · intro i h1 h2
    simp [ofVector, toVector, ByteArray.extract, ByteArray.copySlice] at h1 ⊢
    change o + n ≤ b.data.size at h
    rw [Array.getElem?_eq_getElem (by omega)]
    rfl

/-- `K-PKE.KeyGen`'s core with the bounded samplers: the bytes of `tHatOf` and of `NTT(s)`. -/
theorem keygenCore_eq (params : Params) (limit : ℕ) (rho sigma : Seed32) :
    KPKE.keygenCore concreteNTTRingOps (concreteEncoding params)
      ((primitivesWithin limit params).publicMatrix rho)
      ((primitivesWithin limit params).sampleVecEta1 sigma 0)
      ((primitivesWithin limit params).sampleVecEta1 sigma params.k) =
    (byteEncode12Vec (tHatOf params.k params.eta1 limit rho sigma),
      { sHatEncoded := byteEncode12Vec (concreteNTTRingOps.nttVec (noiseOf params.k params.eta1 sigma 0)) }) := by
  rfl

/-- `G` of key generation: SHA3-512 of `d ‖ k`, split in two. -/
theorem gKeygen_eq (params : Params) (limit : ℕ) (d : Seed32) :
    (primitivesWithin limit params).gKeygen d = hashG ((ofVector d).push params.k.toUInt8) := rfl

/-- The bytes of `H(ek)`. -/
theorem hEk_eq (params : Params) (limit : ℕ) (t : ByteArray) (rho : Seed32) :
    ofVector ((primitivesWithin limit params).hEncapsulationKey t rho) =
      VCVio.Algorithms.Keccak.sha3Digest256 (t ++ ofVector rho) := by
  show ofVector (toVector _ 0 32) = _
  rw [ofVector_toVector _ _ _ (by simp)]
  have := ByteArray.extract_zero_size (b := VCVio.Algorithms.Keccak.sha3Digest256 (t ++ ofVector rho))
  rwa [VCVio.Algorithms.Keccak.sha3Digest256_size] at this

/-- **Key generation**: the model's keys are `ekOf` and `dkOf`. -/
theorem keygen_eq (params : Params) (limit : ℕ) (d z : Seed32) :
    keygen (primitivesWithin limit params) d z =
      (ekOf params.k params.eta1 limit (ofVector d), dkOf params.k params.eta1 limit (ofVector d) (ofVector z)) := by
  unfold keygen keygenInternal KPKE.keygenFromSeed encapsulationKeyHash
  simp only [gKeygen_eq, keygenCore_eq, encodeEk, encodeDk, ekOf, dkOf, hEk_eq]

/-- **K-PKE encryption**: the model's ciphertext bytes are `cipherOf`. -/
theorem encrypt_eq (params : Params) (limit : ℕ) (ek : EncapsulationKey params (concreteEncoding params))
    (m : Message) (r : Coins) :
    encodeCiphertext (KPKE.encrypt concreteNTTRingOps _ (primitivesWithin limit params) ek m r) =
      cipherOf params.k params.du params.dv params.eta1 params.eta2 limit ek.tHatEncoded ek.rho r (ofVector m) := by
  unfold KPKE.encrypt KPKE.encryptCore KPKE.ciphertextOfUV encodeCiphertext cipherOf
  rw [show byteDecode 1 (ofVector m) = byteDecode1Msg m from (byteDecode1Msg_eq_byteDecode1 m).symm]
  rfl

/-- An encapsulation key is its `t̂` bytes followed by `ρ`. -/
theorem decodeEk_bytes (params : Params) (ek : ByteArray) (h : ek.size = 384 * params.k + 32) :
    ek.extract 0 (384 * params.k) ++ ofVector (decodeEk params ek).rho = ek := by
  show _ ++ ofVector (toVector _ _ _) = _
  rw [ofVector_toVector _ _ _ (by omega), ByteArray.extract_append_extract, ← h]
  simp

/-- **Encapsulation**: the model's shared key and ciphertext are those of `encapsOf`. -/
theorem encaps_eq (params : Params) (limit : ℕ) (ek : ByteArray) (hek : ek.size = 384 * params.k + 32)
    (m : Message) :
    ofVector (encaps (primitivesWithin limit params) ek m).1 =
        (encapsOf params.k params.du params.dv params.eta1 params.eta2 limit ek (ofVector m)).2 ∧
      (encaps (primitivesWithin limit params) ek m).2 =
        (encapsOf params.k params.du params.dv params.eta1 params.eta2 limit ek (ofVector m)).1 := by
  have hH : ofVector (encapsulationKeyHash (concreteEncoding params) (primitivesWithin limit params)
      (decodeEk params ek)) = VCVio.Algorithms.Keccak.sha3Digest256 ek := by
    unfold encapsulationKeyHash
    refine (hEk_eq params limit _ _).trans ?_
    congr 1
    exact decodeEk_bytes params ek hek
  unfold encaps encapsInternal encapsOf
  refine ⟨?_, ?_⟩
  · show ofVector (toVector (VCVio.Algorithms.Keccak.sha3Digest512 (ofVector m ++ ofVector _)) 0 32) = _
    rw [hH, ofVector_toVector _ _ _ (by simp)]
  · show encodeCiphertext (KPKE.encrypt _ _ _ _ m (toVector (VCVio.Algorithms.Keccak.sha3Digest512 (ofVector m ++ ofVector _)) 32 32)) = _
    rw [hH, encrypt_eq]
    rfl

/-- A ciphertext in bytes decodes to `c'` exactly when it is the encoding of `c'`. -/
theorem decodeCiphertext_eq_iff (params : Params) (c : ByteArray) (hc : c.size = params.ciphertextBytes)
    (c' : Ciphertext params (concreteEncoding params))
    (hu : (show ByteArray from c'.uEncoded).size = 32 * params.du * params.k)
    (hv : (show ByteArray from c'.vEncoded).size = 32 * params.dv) :
    decodeCiphertext params c = c' ↔ c = encodeCiphertext c' := by
  have hCT : params.ciphertextBytes = 32 * params.du * params.k + 32 * params.dv := by
    unfold Params.ciphertextBytes
    ring
  constructor
  · rintro rfl
    show c = c.extract 0 _ ++ c.extract _ _
    rw [ByteArray.extract_append_extract, ← hc]
    simp
  · rintro rfl
    cases c' with
    | mk u v =>
      simp only [decodeCiphertext, encodeCiphertext]
      congr 1
      · exact ByteArray.extract_append_eq_left hu.symm
      · exact ByteArray.extract_append_eq_right hu.symm (by rw [hCT, hu, hv])

/-- A ciphertext in bytes decodes to a re-encryption exactly when it is `cipherOf`'s bytes. -/
theorem decode_eq_encrypt_iff (params : Params) (limit : ℕ) (c : ByteArray) (hc : c.size = params.ciphertextBytes)
    (ek : EncapsulationKey params (concreteEncoding params)) (m : Message) (r : Coins) :
    decodeCiphertext params c = KPKE.encrypt concreteNTTRingOps _ (primitivesWithin limit params) ek m r ↔
      c = cipherOf params.k params.du params.dv params.eta1 params.eta2 limit ek.tHatEncoded ek.rho r (ofVector m) := by
  rw [decodeCiphertext_eq_iff params c hc _ (byteEncodeVec_size _ _) (byteEncode_size _ _), encrypt_eq]

/-- **Decapsulation**: the model's shared key is `decapsOf`. -/
theorem decaps_eq (params : Params) (limit : ℕ) (dk c : ByteArray) (hdk : dk.size = 768 * params.k + 96)
    (hc : c.size = params.ciphertextBytes) :
    ofVector (decaps (primitivesWithin limit params) dk c) =
      decapsOf params.k params.du params.dv params.eta1 params.eta2 limit dk c := by
  have hkc : params.k * (32 * params.du) = 32 * params.du * params.k := by ring
  have hCT : params.ciphertextBytes = 32 * params.du * params.k + 32 * params.dv := by
    unfold Params.ciphertextBytes
    ring
  have hm : ofVector (KPKE.decrypt concreteNTTRingOps (concreteEncoding params) (decodeDk params dk).dkPKE
      (decodeCiphertext params c)) = messageOf params.k params.du params.dv (dk.extract 0 (384 * params.k))
        (c.extract 0 (params.k * (32 * params.du))) (c.extract (params.k * (32 * params.du)) c.size) := by
    unfold KPKE.decrypt
    refine (byteArray_byteEncode1Msg _).trans ?_
    rw [hkc, hc]
    rfl
  have huv : (show ByteArray from (decodeCiphertext params c).uEncoded) ++
      (show ByteArray from (decodeCiphertext params c).vEncoded) = c := by
    show c.extract 0 _ ++ c.extract _ _ = c
    rw [ByteArray.extract_append_extract, ← hc]
    simp
  unfold decaps decapsInternal decapsOf
  generalize hM : KPKE.decrypt concreteNTTRingOps (concreteEncoding params) (decodeDk params dk).dkPKE
      (decodeCiphertext params c) = M at hm
  rw [← hm]
  show ofVector (if decodeCiphertext params c = KPKE.encrypt concreteNTTRingOps (concreteEncoding params)
      (primitivesWithin limit params) (decodeDk params dk).ekPKE M
        (toVector (VCVio.Algorithms.Keccak.sha3Digest512 (ofVector M ++ ofVector (toVector dk (768 * params.k + 32) 32))) 32 32)
    then toVector (VCVio.Algorithms.Keccak.sha3Digest512 (ofVector M ++ ofVector (toVector dk (768 * params.k + 32) 32))) 0 32
    else toVector (VCVio.Algorithms.Keccak.shake256 (ofVector (toVector dk (768 * params.k + 64) 32) ++
      ((show ByteArray from (decodeCiphertext params c).uEncoded) ++
        (show ByteArray from (decodeCiphertext params c).vEncoded))) 32) 0 32) = _
  rw [huv, ofVector_toVector dk _ _ (by omega), ofVector_toVector dk _ _ (by omega),
    show 768 * params.k + 32 + 32 = 768 * params.k + 64 by omega,
    show 768 * params.k + 64 + 32 = 768 * params.k + 96 by omega]
  simp only [decode_eq_encrypt_iff params limit c hc]
  refine (apply_ite ofVector _ _ _).trans (if_congr Iff.rfl ?_ ?_)
  · exact ofVector_toVector _ _ _ (by simp)
  · refine (ofVector_toVector _ _ _ (by simp)).trans ?_
    have := ByteArray.extract_zero_size
      (b := VCVio.Algorithms.Keccak.shake256 (dk.extract (768 * params.k + 64) (768 * params.k + 96) ++ c) 32)
    rwa [VCVio.Algorithms.Keccak.shake256_size] at this

/-- `ofVector` is injective. -/
theorem ofVector_inj {n : ℕ} {v w : Vector UInt8 n} : ofVector v = ofVector w ↔ v = w := by
  constructor
  · intro h
    exact Vector.toArray_inj.mp (congrArg ByteArray.data h)
  · rintro rfl
    rfl

/-- The encapsulation-key check of a key of the right length: `ByteEncode₁₂ (ByteDecode₁₂ (t̂)) = t̂`. -/
theorem checkEk_eq (params : Params) (ek : ByteArray) (h : ek.size = 384 * params.k + 32) :
    checkEk params ek = decide (byteEncode12Vec (byteDecode12Vec params.k (ek.extract 0 (384 * params.k))) =
      ek.extract 0 (384 * params.k)) := by
  unfold checkEk encapsulationKeyCheck Encoding.publicKeyCanonical
  simp only [Params.publicKeyBytes, h, beq_self_eq_true, Bool.true_and]
  rfl

/-- The decapsulation-key check of a key of the right length: the hash in it is `H(ek)`. -/
theorem checkDk_eq (params : Params) (limit : ℕ) (dk : ByteArray) (h : dk.size = 768 * params.k + 96) :
    checkDk (primitivesWithin limit params) dk = decide
      (VCVio.Algorithms.Keccak.sha3Digest256 (dk.extract (384 * params.k) (768 * params.k + 32)) =
        dk.extract (768 * params.k + 32) (768 * params.k + 64)) := by
  unfold checkDk decapsulationKeyCheck
  simp only [Params.secretKeyBytes, h, beq_self_eq_true, Bool.true_and]
  have hek : (dk.extract (384 * params.k) (768 * params.k + 32)).size = 384 * params.k + 32 := by
    simp [h]
    omega
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← ofVector_inj]
  unfold encapsulationKeyHash
  rw [show ofVector ((primitivesWithin limit params).hEncapsulationKey (decodeDk params dk).ekPKE.tHatEncoded
      (decodeDk params dk).ekPKE.rho) = VCVio.Algorithms.Keccak.sha3Digest256
        (dk.extract (384 * params.k) (768 * params.k + 32)) from
    (hEk_eq params limit _ _).trans (congrArg _ (decodeEk_bytes params _ hek))]
  show _ = ofVector (toVector dk _ 32) ↔ _
  rw [ofVector_toVector _ _ _ (by omega)]

end Bridge.MlKem
