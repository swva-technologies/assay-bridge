import Bridge

/-!
# Headline statement freeze

Each `example` below restates a headline theorem and proves it by the theorem itself.
Propositions are written out in full, without this repository's own definitions, so that
weakening one of those also breaks this file. If a pull request changes what a headline theorem
claims, this file stops compiling, and the edit to it is where reviewers see the change of claim.
Run with `lake env lean scripts/HeadlineStatements.lean` (CI does).

In the status vocabulary of `docs/API_SURFACE.md`, the theorems about `libcrux-sha3` are **Proved**
and those about `fips205` are **Proved for modelled SHAKE256**. The only hypotheses say
what is given: the bytes that a random generator returns, and which message a digest is of.
-/

open Aeneas Aeneas.Std Result
open libcrux_sha3 libcrux_sha3.generic_keccak

-- `libcrux-sha3` 0.0.13, portable: on every state, the Keccak permutation returns, and its lanes
-- are VCVio's Keccak-f[1600] of the input lanes.
example (s : KeccakState U64 1#usize) :
    ∃ t : KeccakState U64 1#usize,
      KeccakState.keccakf1600 U64.Insts.Libcrux_sha3TraitsKeccakItem1 s = ok t ∧
      (t.st.val.map fun x => UInt64.ofBitVec x.bv).toArray =
        VCVio.Algorithms.Keccak.f1600 (s.st.val.map fun x => UInt64.ofBitVec x.bv).toArray :=
  Bridge.Keccak.lanes_keccakf1600 s

-- `libcrux-sha3` 0.0.13, portable: on every message, the four SHA-3 functions return on a digest
-- buffer of the right length, and the digest is VCVio's. A `Slice` holds at most `Usize.max` bytes.
example (digest data : Slice U8) (h : digest.val.length = 28) :
    ∃ out : Slice U8, portable.sha224 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.sha3Digest224
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ :=
  Bridge.Keccak.sha224_eq digest data h

example (digest data : Slice U8) (h : digest.val.length = 32) :
    ∃ out : Slice U8, portable.sha256 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.sha3Digest256
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ :=
  Bridge.Keccak.sha256_eq digest data h

example (digest data : Slice U8) (h : digest.val.length = 48) :
    ∃ out : Slice U8, portable.sha384 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.sha3Digest384
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ :=
  Bridge.Keccak.sha384_eq digest data h

example (digest data : Slice U8) (h : digest.val.length = 64) :
    ∃ out : Slice U8, portable.sha512 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.sha3Digest512
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ :=
  Bridge.Keccak.sha512_eq digest data h

-- `libcrux-sha3` 0.0.13, portable: on every message and every output buffer, SHAKE128 and SHAKE256
-- return, and fill the buffer with VCVio's output of that length.
example (digest data : Slice U8) :
    ∃ out : Slice U8, portable.shake128 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.shake128
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ digest.val.length :=
  Bridge.Keccak.shake128_eq digest data

example (digest data : Slice U8) :
    ∃ out : Slice U8, portable.shake256 digest data = ok out ∧
      (⟨(out.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ : ByteArray) =
        VCVio.Algorithms.Keccak.shake256
          ⟨(data.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩ digest.val.length :=
  Bridge.Keccak.shake256_eq digest data

/-- FIPS 205's `slh_verify` in VCVio's model, on byte strings: decode the public key and the
signature strictly, and verify. A byte string of the wrong length is rejected. -/
def slhVerify (set : SLHDSA.FipsParameterSet) (pk message signature context : List UInt8) : Bool :=
  match SLHDSA.Concrete.decodeApprovedPublicKey set pk,
      SLHDSA.Concrete.decodeApprovedSignature set signature with
  | .ok pk, .ok signature =>
    SLHDSA.External.verifyPure set.validatedParams (SLHDSA.Concrete.approvedPrimitives set) message
      signature context pk
  | _, _ => false

/-- `slhVerify` is the function that the theorems of this repository name. -/
theorem slhVerify_eq : slhVerify = Bridge.SlhDsa.modelVerify := by
  funext set pk message signature context
  have h := Bridge.SlhDsa.verifyBytes_eq set.validatedParams
    (SLHDSA.Concrete.approvedPrimitives set) (SLHDSA.Concrete.approvedWireCodec set) pk message
    signature context
  unfold slhVerify
  rcases h₁ : SLHDSA.Concrete.decodeApprovedPublicKey set pk with e | k <;>
    rcases h₂ : SLHDSA.Concrete.decodeApprovedSignature set signature with e' | s <;>
    exact (h _ _ h₁ h₂).symm

-- `fips205` 0.5.0 with our changes: on every public key, message, signature and context, parsing
-- the key and verifying return, and the verdict is that of VCVio's SLH-DSA model. The crate's calls
-- to the `sha3` crate are modelled as VCVio's SHAKE256. One statement per SHAKE parameter set.
example (pk : Array U8 32#usize) (message : Slice U8) (signature : Array U8 7856#usize)
    (context : Slice U8) :
    ∃ key, fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHAKE_128s (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_shake_128s pk message signature context

example (pk : Array U8 32#usize) (message : Slice U8) (signature : Array U8 17088#usize)
    (context : Slice U8) :
    ∃ key, fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHAKE_128f (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_shake_128f pk message signature context

example (pk : Array U8 48#usize) (message : Slice U8) (signature : Array U8 16224#usize)
    (context : Slice U8) :
    ∃ key, fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHAKE_192s (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_shake_192s pk message signature context

example (pk : Array U8 48#usize) (message : Slice U8) (signature : Array U8 35664#usize)
    (context : Slice U8) :
    ∃ key, fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHAKE_192f (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_shake_192f pk message signature context

example (pk : Array U8 64#usize) (message : Slice U8) (signature : Array U8 29792#usize)
    (context : Slice U8) :
    ∃ key, fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHAKE_256s (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_shake_256s pk message signature context

example (pk : Array U8 64#usize) (message : Slice U8) (signature : Array U8 49856#usize)
    (context : Slice U8) :
    ∃ key, fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHAKE_256f (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_shake_256f pk message signature context

/-- The bytes of a list of Rust `u8`s. -/
def bytes (l : List U8) : List UInt8 := l.map fun x => UInt8.ofBitVec x.bv

/-- FIPS 205's `slh_keygen_internal` in VCVio's model, on byte strings: the encoded public and
private keys of three seeds. -/
def slhKeygen (set : SLHDSA.FipsParameterSet) (skSeed skPrf pkSeed : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  match (SLHDSA.Concrete.approvedWireCodec set).skSeed.decode skSeed,
      (SLHDSA.Concrete.approvedWireCodec set).skPrf.decode skPrf,
      (SLHDSA.Concrete.approvedWireCodec set).pkSeed.decode pkSeed with
  | .ok skSeed, .ok skPrf, .ok pkSeed =>
    let keys := SLHDSA.GeneralScheme.keygenInternal set.validatedParams
      (SLHDSA.Concrete.approvedPrimitives set) skSeed skPrf pkSeed
    some (SLHDSA.encodePublicKey (SLHDSA.Concrete.approvedWireCodec set) keys.1,
      SLHDSA.encodeSecretKey (SLHDSA.Concrete.approvedWireCodec set) keys.2)
  | _, _, _ => none

/-- FIPS 205's `slh_sign` in VCVio's model, on byte strings: with the randomizer `rnd`, or the
deterministic variant if there is none. `none` if the model reports an error. -/
def slhSign (set : SLHDSA.FipsParameterSet) (sk message context : List UInt8)
    (rnd : Option (List UInt8)) : Option (List UInt8) :=
  match SLHDSA.decodeSecretKey (SLHDSA.Concrete.approvedWireCodec set) sk,
      rnd.map (SLHDSA.Concrete.approvedWireCodec set).y.decode with
  | .ok sk, none =>
    (SLHDSA.External.signPureDeterministic set.validatedParams
      (SLHDSA.Concrete.approvedPrimitives set) (SLHDSA.Concrete.approvedRandomizerOfPkSeed set)
      message context sk).toOption.map
      (SLHDSA.encodeSignature set.validatedParams (SLHDSA.Concrete.approvedWireCodec set))
  | .ok sk, some (.ok rnd) =>
    (SLHDSA.External.signPureWithRandomizer set.validatedParams
      (SLHDSA.Concrete.approvedPrimitives set) message context sk rnd).toOption.map
      (SLHDSA.encodeSignature set.validatedParams (SLHDSA.Concrete.approvedWireCodec set))
  | _, _ => none

/-- FIPS 205's `hash_slh_sign` in VCVio's model, on byte strings, with the randomizer `rnd` or the
deterministic variant if there is none. -/
def slhHashSign (set : SLHDSA.FipsParameterSet) (hash : SLHDSA.Concrete.Prehash.Algorithm)
    (sk message context : List UInt8) (rnd : Option (List UInt8)) : Option (List UInt8) :=
  match SLHDSA.decodeSecretKey (SLHDSA.Concrete.approvedWireCodec set) sk,
      rnd.map (SLHDSA.Concrete.approvedWireCodec set).y.decode with
  | .ok sk, none =>
    (SLHDSA.External.signPrehashWithDescriptorDeterministic set.validatedParams
      (SLHDSA.Concrete.approvedPrimitives set) (SLHDSA.Concrete.approvedRandomizerOfPkSeed set)
      hash.descriptor message context sk).toOption.map
      (SLHDSA.encodeSignature set.validatedParams (SLHDSA.Concrete.approvedWireCodec set))
  | .ok sk, some (.ok rnd) =>
    (SLHDSA.External.signPrehashWithDescriptorAndRandomizer set.validatedParams
      (SLHDSA.Concrete.approvedPrimitives set) hash.descriptor message context sk rnd).toOption.map
      (SLHDSA.encodeSignature set.validatedParams (SLHDSA.Concrete.approvedWireCodec set))
  | _, _ => none

/-- FIPS 205's `hash_slh_verify` in VCVio's model, on byte strings. -/
def slhHashVerify (set : SLHDSA.FipsParameterSet) (hash : SLHDSA.Concrete.Prehash.Algorithm)
    (pk message signature context : List UInt8) : Bool :=
  match SLHDSA.Concrete.decodeApprovedPublicKey set pk,
      SLHDSA.Concrete.decodeApprovedSignature set signature with
  | .ok pk, .ok signature =>
    SLHDSA.External.verifyPrehashWithDescriptor set.validatedParams
      (SLHDSA.Concrete.approvedPrimitives set) hash.descriptor message signature context pk
  | _, _ => false

/-- How signing uses its random generator: not at all if the caller asks for the deterministic
variant, and otherwise one successful call of `try_fill_bytes` that returns the `n` bytes `rnd`. -/
def Randomizer {G : Type} (inst : fips205.rand_core.CryptoRngCore G) (n : ℕ) (rng : G)
    (hedged : Bool) (rnd : Option (List UInt8)) (rng' : G) : Prop :=
  match rnd with
  | none => hedged = false ∧ rng' = rng
  | some r => hedged = true ∧ r.length = n ∧
    ∀ s : Slice U8, s.val.length = r.length → ∃ out : Slice U8,
      out.val = r.map (fun x => (⟨x.toBitVec⟩ : U8)) ∧
        inst.RngCoreInst.try_fill_bytes rng s = ok (.Ok (), rng', out)

/-- The bytes that a call returns, `none` if it is an error. -/
def returned {n : Usize} (r : core.result.Result (Array U8 n) Str) : Option (List UInt8) :=
  match r with
  | .Ok a => some (bytes a.val)
  | .Err _ => none

/-- `slhKeygen` is the function that the theorems of this repository name. -/
theorem slhKeygen_eq (set : SLHDSA.FipsParameterSet) (skSeed skPrf pkSeed : List UInt8) :
    slhKeygen set skSeed skPrf pkSeed = Bridge.SlhDsa.modelKeygen set skSeed skPrf pkSeed := by
  unfold slhKeygen Bridge.SlhDsa.modelKeygen Bridge.SlhDsa.keygenBytes
  dsimp only [SLHDSA.FipsParameterSet.validatedParams]
  generalize (SLHDSA.Concrete.approvedWireCodec set).skSeed.decode skSeed = a
  generalize (SLHDSA.Concrete.approvedWireCodec set).skPrf.decode skPrf = b
  generalize (SLHDSA.Concrete.approvedWireCodec set).pkSeed.decode pkSeed = c
  cases a <;> cases b <;> cases c <;> rfl

/-- `slhSign` is the function that the theorems of this repository name. -/
theorem slhSign_eq : slhSign = Bridge.SlhDsa.modelSign := by
  funext set sk message context rnd
  unfold slhSign Bridge.SlhDsa.modelSign Bridge.SlhDsa.signBytes
  dsimp only [SLHDSA.FipsParameterSet.validatedParams]
  generalize SLHDSA.decodeSecretKey (SLHDSA.Concrete.approvedWireCodec set) sk = a
  generalize rnd.map (SLHDSA.Concrete.approvedWireCodec set).y.decode = b
  rcases a with _ | _ <;> rcases b with _ | _ | _ <;> rfl

/-- `slhHashSign` is the function that the theorems of this repository name, on the digest and the
identifier of a hash function of the model. -/
theorem slhHashSign_eq (set : SLHDSA.FipsParameterSet) (a : SLHDSA.Concrete.Prehash.Algorithm)
    (sk message context : List UInt8) (rnd : Option (List UInt8)) {hash oid : List UInt8}
    (hhash : hash = (a.digestRaw message).data.toList) (hoid : oid = a.oidDer) :
    Bridge.SlhDsa.modelSignDigest set sk hash context oid rnd =
      slhHashSign set a sk message context rnd := by
  subst hhash hoid
  refine (Bridge.SlhDsa.modelSignDigest_eq set a sk message context rnd).trans ?_
  unfold slhHashSign Bridge.SlhDsa.hashSignBytes
  dsimp only [SLHDSA.FipsParameterSet.validatedParams]
  generalize SLHDSA.decodeSecretKey (SLHDSA.Concrete.approvedWireCodec set) sk = k
  generalize rnd.map (SLHDSA.Concrete.approvedWireCodec set).y.decode = b
  rcases k with _ | _ <;> rcases b with _ | _ | _ <;> rfl

/-- `slhHashVerify` is the function that the theorems of this repository name, on the digest and the
identifier of a hash function of the model. -/
theorem slhHashVerify_eq (set : SLHDSA.FipsParameterSet) (a : SLHDSA.Concrete.Prehash.Algorithm)
    (pk message signature context : List UInt8) {hash oid : List UInt8}
    (hhash : hash = (a.digestRaw message).data.toList) (hoid : oid = a.oidDer) :
    Bridge.SlhDsa.modelVerifyDigest set pk hash signature context oid =
      slhHashVerify set a pk message signature context := by
  subst hhash hoid
  refine (Bridge.SlhDsa.modelVerifyDigest_eq set a pk message signature context).trans ?_
  unfold slhHashVerify Bridge.SlhDsa.hashVerifyBytes SLHDSA.Concrete.decodeApprovedPublicKey
    SLHDSA.Concrete.decodeApprovedSignature
  generalize SLHDSA.decodeSignature set.validatedParams (SLHDSA.Concrete.approvedWireCodec set)
    signature = s
  dsimp only [SLHDSA.FipsParameterSet.validatedParams] at s ⊢
  generalize SLHDSA.decodePublicKey (SLHDSA.Concrete.approvedWireCodec set) pk = k
  cases k <;> cases s <;> rfl

/-- The digests of the model's hash functions, with their identifiers, are accepted. -/
theorem accepted (a : SLHDSA.Concrete.Prehash.Algorithm) {message hash oid : List UInt8}
    (hhash : hash = (a.digestRaw message).data.toList) (hoid : oid = a.oidDer) :
    Bridge.SlhDsa.preHashAccepts oid hash = true := by
  subst hhash hoid
  exact Bridge.SlhDsa.preHashAccepts_oidDer a _ (Bridge.SlhDsa.length_digestBytes a message)

-- `fips205` 0.5.0 with our changes: on every three seeds, key generation returns, and the keys have
-- the bytes of VCVio's. One statement per SHAKE parameter set.
example (skSeed skPrf pkSeed : Array U8 16#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHAKE_128s (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_shake_128s skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

example (skSeed skPrf pkSeed : Array U8 16#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHAKE_128f (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_shake_128f skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

example (skSeed skPrf pkSeed : Array U8 24#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHAKE_192s (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_shake_192s skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

example (skSeed skPrf pkSeed : Array U8 24#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHAKE_192f (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_shake_192f skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

example (skSeed skPrf pkSeed : Array U8 32#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHAKE_256s (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_shake_256s skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

example (skSeed skPrf pkSeed : Array U8 32#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHAKE_256f (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_shake_256f skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

-- `fips205` 0.5.0 with our changes: on every private key, message and context, signing returns
-- VCVio's signature, or an error exactly where VCVio's model reports one: deterministic, or with
-- the randomizer that any generator returns.
example (key : fips205.slh_dsa_shake_128s.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 16 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHAKE_128s (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_shake_128s key message context inst h

example (key : fips205.slh_dsa_shake_128f.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 16 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHAKE_128f (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_shake_128f key message context inst h

example (key : fips205.slh_dsa_shake_192s.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 24 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHAKE_192s (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_shake_192s key message context inst h

example (key : fips205.slh_dsa_shake_192f.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 24 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHAKE_192f (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_shake_192f key message context inst h

example (key : fips205.slh_dsa_shake_256s.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 32 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHAKE_256s (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_shake_256s key message context inst h

example (key : fips205.slh_dsa_shake_256f.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 32 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHAKE_256f (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_shake_256f key message context inst h

-- `fips205` 0.5.0 with our changes: `hash_sign` and `hash_verify` take the digest of the message
-- and the identifier of the hash function. For each of the twelve hash functions that VCVio's model
-- names, on every message, they return the signature and the verdict of VCVio's model.
example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_shake_128s.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 16 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHAKE_128s a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_shake_128s key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 32#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 7856#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHAKE_128s a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_shake_128s pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_shake_128f.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 16 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHAKE_128f a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_shake_128f key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 32#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 17088#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHAKE_128f a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_shake_128f pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_shake_192s.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 24 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHAKE_192s a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_shake_192s key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 48#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 16224#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHAKE_192s a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_shake_192s pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_shake_192f.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 24 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHAKE_192f a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_shake_192f key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 48#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 35664#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHAKE_192f a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_shake_192f pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_shake_256s.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 32 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHAKE_256s a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_shake_256s key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 64#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 29792#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHAKE_256s a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_shake_256s pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_shake_256f.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 32 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHAKE_256f a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_shake_256f key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 64#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 49856#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHAKE_256f a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_shake_256f pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩
