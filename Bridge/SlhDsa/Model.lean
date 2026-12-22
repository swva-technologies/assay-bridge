module

public import Bridge.SlhDsa.Keys
public import Bridge.SlhDsa.PreHash

/-!
# The model on byte strings

VCVio's SLH-DSA model works on structured keys and signatures. The functions here put its wire
format around it, so that they take and return byte strings, as the crate's public functions do.
They mention no translated code. Each is given for any parameters and wire format, and for a named
parameter set of FIPS 205.
-/

@[expose] public section

open SLHDSA SLHDSA.Concrete

namespace Bridge.SlhDsa

section General

variable (vp : ValidatedParams) (prims : Primitives vp.params)
  (atomic : CoreWireCodec vp.params prims.core)

/-- Key generation, FIPS 205's Algorithm 18, from three seeds: the public and the private key.
`none` if a seed has the wrong length. -/
def keygenBytes (skSeed skPrf pkSeed : List UInt8) : Option (List UInt8 × List UInt8) :=
  match atomic.skSeed.decode skSeed, atomic.skPrf.decode skPrf, atomic.pkSeed.decode pkSeed with
  | .ok a, .ok b, .ok c =>
    let keys := GeneralScheme.keygenInternal vp prims a b c
    some (encodePublicKey atomic keys.1, encodeSecretKey atomic keys.2)
  | _, _, _ => none

/-- `keygenBytes` from the results of the three decoders. -/
theorem keygenBytes_eq (skSeed skPrf pkSeed : List UInt8) (a : prims.SkSeed) (b : prims.SkPrf)
    (c : prims.PkSeed) (ha : atomic.skSeed.decode skSeed = .ok a)
    (hb : atomic.skPrf.decode skPrf = .ok b) (hc : atomic.pkSeed.decode pkSeed = .ok c) :
    keygenBytes vp prims atomic skSeed skPrf pkSeed =
      some (encodePublicKey atomic (GeneralScheme.keygenInternal vp prims a b c).1,
        encodeSecretKey atomic (GeneralScheme.keygenInternal vp prims a b c).2) := by
  rw [keygenBytes, ha, hb, hc]

/-- `slh_sign`, FIPS 205's Algorithm 22. The randomizer is `rnd`, or `PK.seed` if there is none.
`none` if the context is too long or an input has the wrong length. -/
def signBytes (toY : prims.PkSeed → prims.Y) (sk msg ctx : List UInt8) (rnd : Option (List UInt8)) :
    Option (List UInt8) :=
  match decodeSecretKey atomic sk, rnd.map atomic.y.decode with
  | .ok sk, none =>
    (External.signPureDeterministic vp prims toY msg ctx sk).toOption.map
      (encodeSignature vp atomic)
  | .ok sk, some (.ok y) =>
    (External.signPureWithRandomizer vp prims msg ctx sk y).toOption.map
      (encodeSignature vp atomic)
  | _, _ => none

/-- `signBytes` with a context that is not too long, from the results of the decoders. -/
theorem signBytes_eq_some (toY : prims.PkSeed → prims.Y) (skb msg ctx : List UInt8)
    (rnd : Option (List UInt8)) (sk : SecretKeyCore prims.core) (y : prims.Y)
    (hsk : decodeSecretKey atomic skb = .ok sk)
    (hy : (rnd = none ∧ y = toY sk.pkSeed) ∨ ∃ r, rnd = some r ∧ atomic.y.decode r = .ok y)
    (hc : ctx.length ≤ 255) :
    signBytes vp prims atomic toY skb msg ctx rnd =
      some (encodeSignature vp atomic (GeneralScheme.signInternal vp prims
        ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg) sk y)) := by
  rw [signBytes, hsk]
  rcases hy with ⟨rfl, rfl⟩ | ⟨r, rfl, hr⟩
  · simp only [Option.map_none, External.signPureDeterministic, External.signPureWithRandomizer]
    rw [External.encodePureMessage_eq_ok _ _ hc]
    rfl
  · simp only [Option.map_some, hr, External.signPureWithRandomizer]
    rw [External.encodePureMessage_eq_ok _ _ hc]
    rfl

/-- `signBytes` with a context that is too long. -/
theorem signBytes_eq_none (toY : prims.PkSeed → prims.Y) (skb msg ctx : List UInt8)
    (rnd : Option (List UInt8)) (hc : ¬ ctx.length ≤ 255) :
    signBytes vp prims atomic toY skb msg ctx rnd = none := by
  rw [signBytes]
  split
  · simp only [External.signPureDeterministic, External.signPureWithRandomizer,
      External.encodePureMessage, External.encodeMessage]
    rw [External.requireContext_eq_error _ (by omega)]
    rfl
  · simp only [External.signPureWithRandomizer, External.encodePureMessage, External.encodeMessage]
    rw [External.requireContext_eq_error _ (by omega)]
    rfl
  · rfl

/-- A hash function of which one digest is known, given by its identifier and that digest. -/
def callerDigest (oid hash : List UInt8) : External.PrehashDescriptor where
  oidDer := oid
  outputLength := hash.length
  digest _ := .ok ⟨hash.toArray, by simp⟩

/-- `hash_slh_sign`, FIPS 205's Algorithm 23, on the digest of the message. -/
def hashSignBytes (toY : prims.PkSeed → prims.Y) (prehash : External.PrehashDescriptor)
    (sk msg ctx : List UInt8) (rnd : Option (List UInt8)) : Option (List UInt8) :=
  match decodeSecretKey atomic sk, rnd.map atomic.y.decode with
  | .ok sk, none =>
    (External.signPrehashWithDescriptorDeterministic vp prims toY prehash msg ctx sk).toOption.map
      (encodeSignature vp atomic)
  | .ok sk, some (.ok y) =>
    (External.signPrehashWithDescriptorAndRandomizer vp prims prehash msg ctx sk y).toOption.map
      (encodeSignature vp atomic)
  | _, _ => none

/-- `hashSignBytes` with a digest from the caller and a context that is not too long, from the
results of the decoders. -/
theorem hashSignBytes_eq_some (toY : prims.PkSeed → prims.Y) (oid hash skb msg ctx : List UInt8)
    (rnd : Option (List UInt8)) (sk : SecretKeyCore prims.core) (y : prims.Y)
    (hsk : decodeSecretKey atomic skb = .ok sk)
    (hy : (rnd = none ∧ y = toY sk.pkSeed) ∨ ∃ r, rnd = some r ∧ atomic.y.decode r = .ok y)
    (hc : ctx.length ≤ 255) :
    hashSignBytes vp prims atomic toY (callerDigest oid hash) skb msg ctx rnd =
      some (encodeSignature vp atomic (GeneralScheme.signInternal vp prims
        ([1, UInt8.ofNat ctx.length] ++ ctx ++ (oid ++ hash)) sk y)) := by
  rw [hashSignBytes, hsk]
  rcases hy with ⟨rfl, rfl⟩ | ⟨r, rfl, hr⟩
  · simp only [Option.map_none, External.signPrehashWithDescriptorDeterministic,
      External.signPrehashWithDescriptorAndRandomizer]
    rw [External.encodePrehashMessageWithDescriptor_eq_ok _ _ _ hc rfl]
    rfl
  · simp only [Option.map_some, hr, External.signPrehashWithDescriptorAndRandomizer]
    rw [External.encodePrehashMessageWithDescriptor_eq_ok _ _ _ hc rfl]
    rfl

/-- `hashSignBytes` with a context that is too long. -/
theorem hashSignBytes_eq_none (toY : prims.PkSeed → prims.Y) (prehash : External.PrehashDescriptor)
    (skb msg ctx : List UInt8) (rnd : Option (List UInt8)) (hc : ¬ ctx.length ≤ 255) :
    hashSignBytes vp prims atomic toY prehash skb msg ctx rnd = none := by
  rw [hashSignBytes]
  split
  · simp only [External.signPrehashWithDescriptorDeterministic,
      External.signPrehashWithDescriptorAndRandomizer, External.encodePrehashMessageWithDescriptor]
    rw [External.requireContext_eq_error _ (by omega)]
    rfl
  · simp only [External.signPrehashWithDescriptorAndRandomizer,
      External.encodePrehashMessageWithDescriptor]
    rw [External.requireContext_eq_error _ (by omega)]
    rfl
  · rfl

/-- `hash_slh_verify`, FIPS 205's Algorithm 25. -/
def hashVerifyBytes [DecidableEq prims.Y] (prehash : External.PrehashDescriptor)
    (pk msg sig ctx : List UInt8) : Bool :=
  match decodePublicKey atomic pk, decodeSignature vp atomic sig with
  | .ok pk, .ok sig => External.verifyPrehashWithDescriptor vp prims prehash msg sig ctx pk
  | _, _ => false

/-- `hashVerifyBytes` from the results of the two decoders. -/
theorem hashVerifyBytes_eq [DecidableEq prims.Y] (prehash : External.PrehashDescriptor)
    (pkb msg sigb ctx : List UInt8) (pk : PublicKeyCore prims.core)
    (sig : GeneralScheme.SignatureCore vp prims.core) (hpk : decodePublicKey atomic pkb = .ok pk)
    (hsig : decodeSignature vp atomic sigb = .ok sig) :
    hashVerifyBytes vp prims atomic prehash pkb msg sigb ctx =
      External.verifyPrehashWithDescriptor vp prims prehash msg sig ctx pk := by
  rw [hashVerifyBytes, hpk, hsig]

end General

/-! ## Digests from the caller -/

/-- The bytes of a digest of the model. -/
def digestBytes (a : Prehash.Algorithm) (msg : List UInt8) : List UInt8 :=
  (a.digestRaw msg).data.toList

/-- Encoding a message with its digest from the caller, or with the hash function itself. -/
theorem encode_callerDigest (a : Prehash.Algorithm) (ctx msg msg' : List UInt8) :
    External.encodePrehashMessageWithDescriptor (callerDigest a.oidDer (digestBytes a msg)) ctx
      msg' = External.encodePrehashMessageWithDescriptor a.descriptor ctx msg := by
  have h : ∃ d : Bytes a.outputLength, a.digest msg = .ok d ∧ d.toList = digestBytes a msg := by
    refine ⟨_, a.digest_eq_ok msg, ?_⟩
    apply List.ext_getElem
    · rw [Vector.length_toList]
      exact (a.digestRaw_size msg).symm
    · intro i h₁ h₂
      rw [Vector.getElem_toList, Vector.getElem_ofFn]
      rfl
  obtain ⟨d, hd, hl⟩ := h
  by_cases hc : ctx.length ≤ 255
  · rw [External.encodePrehashMessageWithDescriptor_eq_ok a.descriptor _ _ hc hd,
      External.encodePrehashMessageWithDescriptor_eq_ok _ _ _ hc rfl]
    exact congrArg (fun l => Except.ok (_ ++ ctx ++ (a.oidDer ++ l))) hl.symm
  · unfold External.encodePrehashMessageWithDescriptor
    rw [External.requireContext_eq_error _ (by omega)]
    rfl

/-- The digest has the output length of its hash function. -/
theorem length_digestBytes (a : Prehash.Algorithm) (msg : List UInt8) :
    (digestBytes a msg).length = a.outputLength := a.digestRaw_size msg

/-! ## The parameter sets of FIPS 205 -/

/-- The nodes of an approved parameter set are byte vectors, so their equality is decidable. -/
instance decidableEqApprovedNode : (set : FipsParameterSet) → DecidableEq (approvedPrimitives set).Y
  | .SLHDSA_SHA2_128s | .SLHDSA_SHA2_128f | .SLHDSA_SHA2_192s | .SLHDSA_SHA2_192f
  | .SLHDSA_SHA2_256s | .SLHDSA_SHA2_256f => inferInstanceAs (DecidableEq (sha2Primitives _).Y)
  | .SLHDSA_SHAKE_128s | .SLHDSA_SHAKE_128f | .SLHDSA_SHAKE_192s | .SLHDSA_SHAKE_192f
  | .SLHDSA_SHAKE_256s | .SLHDSA_SHAKE_256f => inferInstanceAs (DecidableEq (shakePrimitives _).Y)

variable (set : FipsParameterSet)

/-- Key generation from three seeds in VCVio's model of a parameter set: the public and the private
key, or `none` if a seed has the wrong length. -/
def modelKeygen (skSeed skPrf pkSeed : List UInt8) : Option (List UInt8 × List UInt8) :=
  keygenBytes set.validatedParams (approvedPrimitives set) (approvedWireCodec set) skSeed skPrf
    pkSeed

/-- Whether the public root in a private key is that of its seeds, in VCVio's model of a parameter
set. -/
def modelSecretKeyConsistent (sk : List UInt8) : Bool :=
  secretKeyConsistent set.validatedParams (approvedPrimitives set) (approvedWireCodec set) sk

/-- `slh_sign`, FIPS 205's Algorithm 22, on byte strings in VCVio's model of a parameter set: with
the randomizer `rnd`, or the deterministic variant if there is none. -/
def modelSign (sk msg ctx : List UInt8) (rnd : Option (List UInt8)) : Option (List UInt8) :=
  signBytes set.validatedParams (approvedPrimitives set) (approvedWireCodec set)
    (approvedRandomizerOfPkSeed set) sk msg ctx rnd

/-- `slh_verify`, FIPS 205's Algorithm 24, on byte strings in VCVio's model of a parameter set. -/
def modelVerify (pk msg sig ctx : List UInt8) : Bool :=
  verifyBytes set.validatedParams (approvedPrimitives set) (approvedWireCodec set) pk msg sig ctx

/-- `hash_slh_sign`, FIPS 205's Algorithm 23, on byte strings in VCVio's model of a parameter set,
with the digest and the identifier of its hash function given instead of the message. `none` if
`preHashAccepts` rejects them. -/
def modelSignDigest (sk hash ctx oid : List UInt8) (rnd : Option (List UInt8)) :
    Option (List UInt8) :=
  if preHashAccepts oid hash then
    hashSignBytes set.validatedParams (approvedPrimitives set) (approvedWireCodec set)
      (approvedRandomizerOfPkSeed set) (callerDigest oid hash) sk [] ctx rnd
  else none

/-- `hash_slh_verify`, FIPS 205's Algorithm 25, on byte strings in VCVio's model of a parameter
set, with the digest and the identifier of its hash function given instead of the message. -/
def modelVerifyDigest (pk hash sig ctx oid : List UInt8) : Bool :=
  preHashAccepts oid hash &&
    hashVerifyBytes set.validatedParams (approvedPrimitives set) (approvedWireCodec set)
      (callerDigest oid hash) pk [] sig ctx

/-- **`modelSignDigest` is the model's `hash_slh_sign`** if the caller hashes the message with one
of the twelve hash functions that the model names. -/
theorem modelSignDigest_eq (a : Prehash.Algorithm) (sk msg ctx : List UInt8)
    (rnd : Option (List UInt8)) :
    modelSignDigest set sk (digestBytes a msg) ctx a.oidDer rnd =
      hashSignBytes set.validatedParams (approvedPrimitives set) (approvedWireCodec set)
        (approvedRandomizerOfPkSeed set) a.descriptor sk msg ctx rnd := by
  rw [modelSignDigest, ite_eq_left (preHashAccepts_oidDer a _ (length_digestBytes a msg))]
  simp only [hashSignBytes, External.signPrehashWithDescriptorDeterministic,
    External.signPrehashWithDescriptorAndRandomizer, encode_callerDigest]

/-- **`modelVerifyDigest` is the model's `hash_slh_verify`** if the caller hashes the message with
one of the twelve hash functions that the model names. -/
theorem modelVerifyDigest_eq (a : Prehash.Algorithm) (pk msg sig ctx : List UInt8) :
    modelVerifyDigest set pk (digestBytes a msg) sig ctx a.oidDer =
      hashVerifyBytes set.validatedParams (approvedPrimitives set) (approvedWireCodec set)
        a.descriptor pk msg sig ctx := by
  rw [modelVerifyDigest, preHashAccepts_oidDer a _ (length_digestBytes a msg), Bool.true_and]
  simp only [hashVerifyBytes, External.verifyPrehashWithDescriptor, encode_callerDigest]

/-- `Prehash.verify` adds one check to the model's `hash_slh_verify`: FIPS 205 § 10.2 wants digests
of at least `2 n` bytes. The crate leaves this check to its caller. -/
theorem prehash_verify_eq (a : Prehash.Algorithm) (h : a.ValidFor set.params) (msg ctx : List UInt8)
    (sig : GeneralScheme.SignatureCore set.validatedParams (approvedPrimitives set).core)
    (pk : PublicKeyCore (approvedPrimitives set).core) :
    Prehash.verify set.validatedParams (approvedPrimitives set) a msg sig ctx pk =
      External.verifyPrehashWithDescriptor set.validatedParams (approvedPrimitives set)
        a.descriptor msg sig ctx pk := by
  unfold Prehash.verify
  by_cases hc : ctx.length ≤ 255
  · rw [External.requireContext_eq_ok _ hc,
      Prehash.requireStrength_eq_ok set.validatedParams.params a h]
  · rw [External.requireContext_eq_error _ (by omega)]
    exact (External.verifyPrehashWithDescriptor_eq_false_of_contextTooLong set.validatedParams
      (approvedPrimitives set) a.descriptor msg sig ctx pk (by omega)).symm

end Bridge.SlhDsa
