module

public import Bridge.SlhDsa.Model
public import SlhDsa

/-!
# The model of assay-slhdsa

`Bridge.SlhDsa.Model` puts VCVio's SLH-DSA on byte strings in the shape of the crate's functions.
[assay-slhdsa](https://github.com/swva-technologies/assay-slhdsa) puts it on byte strings in the
shape of NIST's test vectors: `SlhDsa.keygen`, `SlhDsa.sign` and `SlhDsa.verify`. The theorems here
say that the two are the same functions at all twelve parameter sets, so what is proved about the
crate against the one holds against the other. They mention no translated code.

The two differ on inputs of the wrong length only. assay-slhdsa pads or cuts seeds and randomizers
to `n` bytes, and `Bridge.SlhDsa.Model` refuses them. The crate's types do not allow either.
-/

@[expose] public section

open SLHDSA SLHDSA.Concrete

namespace Bridge.SlhDsa

/-- On `n` bytes, the decoder of an atomic value reads what assay-slhdsa reads. -/
theorem decode_eq_toBytes {α : Type} {n : ℕ} (codec : WireCodec α n) (l : List UInt8)
    (h : l.length = n) : codec.decode l = .ok (codec.equiv.symm (_root_.SlhDsa.toBytes n l)) := by
  rw [WireCodec.decode_eq_ok_iff]
  have : (_root_.SlhDsa.toBytes n l).toList = l := by
    subst h
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp [_root_.SlhDsa.toBytes]
  simpa [WireCodec.encode, encodeExact] using this.symm

variable (set : FipsParameterSet)

/-- **Key generation of the two models is the same**, on seeds of `n` bytes. -/
theorem modelKeygen_eq (skSeed skPrf pkSeed : List UInt8) (h₁ : skSeed.length = set.params.n)
    (h₂ : skPrf.length = set.params.n) (h₃ : pkSeed.length = set.params.n) :
    modelKeygen set skSeed skPrf pkSeed = some (_root_.SlhDsa.keygen set skSeed skPrf pkSeed) :=
  keygenBytes_eq _ _ _ _ _ _ _ _ _ (decode_eq_toBytes _ _ h₁) (decode_eq_toBytes _ _ h₂)
    (decode_eq_toBytes _ _ h₃)

/-! ## The shape that both models share

The functions of both models decode the key and the signature, encode the message, and call VCVio's
algorithm. These lemmas write each of them so. -/

section General

variable (vp : ValidatedParams) (prims : Primitives vp.params)
  (atomic : CoreWireCodec vp.params prims.core)

/-- `signBytes` as decoding, encoding the message, and signing. -/
theorem signBytes_eq_bind (toY : prims.PkSeed → prims.Y) (skb msg ctx : List UInt8)
    (rnd : Option (List UInt8)) (read : List UInt8 → prims.Y)
    (h : ∀ r ∈ rnd, atomic.y.decode r = .ok (read r)) :
    signBytes vp prims atomic toY skb msg ctx rnd =
      (decodeSecretKey atomic skb).toOption.bind fun sk =>
        (External.encodePureMessage ctx msg).toOption.map fun m =>
          encodeSignature vp atomic (GeneralScheme.signInternal vp prims m sk
            (rnd.elim (toY sk.pkSeed) read)) := by
  rw [signBytes]
  simp only [External.signPureDeterministic, External.signPureWithRandomizer]
  cases rnd with
  | none =>
    cases decodeSecretKey atomic skb <;> cases External.encodePureMessage ctx msg <;> rfl
  | some r =>
    rw [Option.map_some, h r rfl]
    cases decodeSecretKey atomic skb <;> cases External.encodePureMessage ctx msg <;> rfl

/-- `hashSignBytes` as decoding, encoding the message, and signing. -/
theorem hashSignBytes_eq_bind (toY : prims.PkSeed → prims.Y) (prehash : External.PrehashDescriptor)
    (skb msg ctx : List UInt8) (rnd : Option (List UInt8)) (read : List UInt8 → prims.Y)
    (h : ∀ r ∈ rnd, atomic.y.decode r = .ok (read r)) :
    hashSignBytes vp prims atomic toY prehash skb msg ctx rnd =
      (decodeSecretKey atomic skb).toOption.bind fun sk =>
        (External.encodePrehashMessageWithDescriptor prehash ctx msg).toOption.map fun m =>
          encodeSignature vp atomic (GeneralScheme.signInternal vp prims m sk
            (rnd.elim (toY sk.pkSeed) read)) := by
  rw [hashSignBytes]
  simp only [External.signPrehashWithDescriptorDeterministic,
    External.signPrehashWithDescriptorAndRandomizer]
  cases rnd with
  | none =>
    cases decodeSecretKey atomic skb <;>
      cases External.encodePrehashMessageWithDescriptor prehash ctx msg <;> rfl
  | some r =>
    rw [Option.map_some, h r rfl]
    cases decodeSecretKey atomic skb <;>
      cases External.encodePrehashMessageWithDescriptor prehash ctx msg <;> rfl

/-- `verifyBytes` as decoding, encoding the message, and verifying. -/
theorem verifyBytes_eq_elim [DecidableEq prims.Y] (pkb msg sigb ctx : List UInt8) :
    verifyBytes vp prims atomic pkb msg sigb ctx =
      (decodePublicKey atomic pkb).toOption.elim false fun pk =>
        (decodeSignature vp atomic sigb).toOption.elim false fun sig =>
          (External.encodePureMessage ctx msg).toOption.elim false fun m =>
            GeneralScheme.verifyInternal vp prims m sig pk := by
  rw [verifyBytes]
  simp only [External.verifyPure]
  cases decodePublicKey atomic pkb <;> cases decodeSignature vp atomic sigb <;>
    cases External.encodePureMessage ctx msg <;> rfl

/-- `hashVerifyBytes` as decoding, encoding the message, and verifying. -/
theorem hashVerifyBytes_eq_elim [DecidableEq prims.Y] (prehash : External.PrehashDescriptor)
    (pkb msg sigb ctx : List UInt8) :
    hashVerifyBytes vp prims atomic prehash pkb msg sigb ctx =
      (decodePublicKey atomic pkb).toOption.elim false fun pk =>
        (decodeSignature vp atomic sigb).toOption.elim false fun sig =>
          (External.encodePrehashMessageWithDescriptor prehash ctx msg).toOption.elim false fun m =>
            GeneralScheme.verifyInternal vp prims m sig pk := by
  rw [hashVerifyBytes]
  simp only [External.verifyPrehashWithDescriptor]
  cases decodePublicKey atomic pkb <;> cases decodeSignature vp atomic sigb <;>
    cases External.encodePrehashMessageWithDescriptor prehash ctx msg <;> rfl

end General

/-- `SlhDsa.sign` as decoding, encoding the message, and signing. -/
theorem sign_eq_bind (framing : _root_.SlhDsa.Framing) (skb msg : List UInt8)
    (rnd : Option (List UInt8)) :
    (_root_.SlhDsa.sign set framing skb msg rnd).toOption =
      (decodeApprovedSecretKey set skb).toOption.bind fun sk =>
        (framing.encode msg).toOption.map fun m =>
          encodeApprovedSignature set (GeneralScheme.signInternal set.validatedParams
            (approvedPrimitives set) m sk (rnd.elim (approvedRandomizerOfPkSeed set sk.pkSeed)
              fun r => (approvedWireCodec set).y.equiv.symm (_root_.SlhDsa.toBytes _ r))) := by
  rw [_root_.SlhDsa.sign]
  cases decodeApprovedSecretKey set skb <;> cases framing.encode msg <;> cases rnd <;> rfl

/-- `SlhDsa.verify` as decoding, encoding the message, and verifying. -/
theorem verify_eq_elim (framing : _root_.SlhDsa.Framing) (pkb msg sigb : List UInt8) :
    _root_.SlhDsa.verify set framing pkb msg sigb =
      (decodeApprovedPublicKey set pkb).toOption.elim false fun pk =>
        (decodeApprovedSignature set sigb).toOption.elim false fun sig =>
          (framing.encode msg).toOption.elim false fun m =>
            GeneralScheme.verifyInternal set.validatedParams (approvedPrimitives set) m sig pk := by
  rw [_root_.SlhDsa.verify,
    Subsingleton.elim (decidableEqApprovedNode set) (approvedWireCodec set).y.equiv.decidableEq]
  cases decodeApprovedPublicKey set pkb <;> cases decodeApprovedSignature set sigb <;>
    cases framing.encode msg <;> rfl

/-- Dropping the text of an error does not change the value. -/
theorem toOption_mapError {ε ε' α : Type} (f : ε → ε') (x : Except ε α) :
    (x.mapError f).toOption = x.toOption := by
  cases x <;> rfl

/-- **Signing of the two models is the same**: a message with a context (FIPS 205's Algorithm 22),
deterministic or with a randomizer of `n` bytes. Both refuse the same private keys and contexts. -/
theorem modelSign_eq (sk msg ctx : List UInt8) (rnd : Option (List UInt8))
    (h : ∀ r ∈ rnd, r.length = set.params.n) :
    modelSign set sk msg ctx rnd =
      (_root_.SlhDsa.sign set (.pure ctx) sk msg rnd).toOption := by
  refine (signBytes_eq_bind _ _ _ _ _ _ _ _ _ fun r hr => decode_eq_toBytes _ _ (h r hr)).trans
    (Eq.trans ?_ (sign_eq_bind set _ _ _ _).symm)
  rw [_root_.SlhDsa.Framing.encode, toOption_mapError]
  rfl

/-- **Verification of the two models is the same** (FIPS 205's Algorithm 24), on all byte
strings. -/
theorem modelVerify_eq (pk msg sig ctx : List UInt8) :
    modelVerify set pk msg sig ctx = _root_.SlhDsa.verify set (.pure ctx) pk msg sig := by
  refine (verifyBytes_eq_elim _ _ _ _ _ _ _).trans (Eq.trans ?_ (verify_eq_elim set _ _ _ _).symm)
  rw [_root_.SlhDsa.Framing.encode, toOption_mapError]
  rfl

/-- **Signing a digest of the message is the same in the two models** (FIPS 205's Algorithm 23), for
each of the twelve hash functions, deterministic or with a randomizer of `n` bytes. -/
theorem modelSignDigest_eq_sign (a : Prehash.Algorithm) (sk msg ctx : List UInt8)
    (rnd : Option (List UInt8)) (h : ∀ r ∈ rnd, r.length = set.params.n) :
    modelSignDigest set sk (digestBytes a msg) ctx a.oidDer rnd =
      (_root_.SlhDsa.sign set (.prehash a ctx) sk msg rnd).toOption := by
  rw [modelSignDigest_eq]
  refine (hashSignBytes_eq_bind _ _ _ _ _ _ _ _ _ _ fun r hr =>
    decode_eq_toBytes _ _ (h r hr)).trans (Eq.trans ?_ (sign_eq_bind set _ _ _ _).symm)
  rw [_root_.SlhDsa.Framing.encode, toOption_mapError]
  rfl

/-- **Verifying a digest of the message is the same in the two models** (FIPS 205's Algorithm 25),
for each of the twelve hash functions, on all byte strings. -/
theorem modelVerifyDigest_eq_verify (a : Prehash.Algorithm) (pk msg sig ctx : List UInt8) :
    modelVerifyDigest set pk (digestBytes a msg) sig ctx a.oidDer =
      _root_.SlhDsa.verify set (.prehash a ctx) pk msg sig := by
  rw [modelVerifyDigest_eq]
  refine (hashVerifyBytes_eq_elim _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (verify_eq_elim set _ _ _ _).symm)
  rw [_root_.SlhDsa.Framing.encode, toOption_mapError]
  rfl

end Bridge.SlhDsa
