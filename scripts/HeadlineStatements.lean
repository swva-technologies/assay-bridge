import Bridge
import Bridge.Sha2.Lean256
import Bridge.SlhDsa.LeanBoot

/-!
# Headline statement freeze

Each `example` below restates a headline theorem and proves it by the theorem itself.
Propositions are written out in full, without this repository's own definitions, so that
weakening one of those also breaks this file. If a pull request changes what a headline theorem
claims, this file stops compiling, and the edit to it is where reviewers see the change of claim.
Run with `lake env lean scripts/HeadlineStatements.lean` (CI does).

In the status vocabulary of `docs/API_SURFACE.md`, every theorem here is **Proved**: `fips205`
hashes with the translated `libcrux` code, so no hash function is modelled. The only hypotheses say
what is given: the bytes that a random generator returns, which message a digest is of, and for the
SHA-2 sets of `fips205` a message shorter than `2 ^ 59 - 257` bytes.

The functions named here are translated from a build with overflow checks and debug assertions, so
that a function returns says that no check fails. The section on the release build, at the end,
carries every result over to the build without the checks.

The unforgeability statements are about the random-oracle scheme: that the bound
carries over to SHAKE256 is the random-oracle heuristic, which they name and do not prove.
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

-- `libcrux-sha2` 0.0.11 with our changes, portable: on every message of fewer than `2 ^ 32` bytes,
-- SHA-256 and SHA-512 return, and the digest is VCVio's.
example (payload : Slice U8) (h : payload.val.length < 2 ^ 32) :
    ∃ d : Array U8 32#usize, libcrux_sha2.impl_hacl.sha256 payload = ok d ∧
      ByteArray.mk (d.val.map fun x => UInt8.ofBitVec x.bv).toArray =
        VCVio.Algorithms.Sha2.sha256
          (ByteArray.mk (payload.val.map fun x => UInt8.ofBitVec x.bv).toArray) :=
  Bridge.Sha2.sha256_eq payload h

example (payload : Slice U8) (h : payload.val.length < 2 ^ 32) :
    ∃ d : Array U8 64#usize, libcrux_sha2.impl_hacl.sha512 payload = ok d ∧
      ByteArray.mk (d.val.map fun x => UInt8.ofBitVec x.bv).toArray =
        VCVio.Algorithms.Sha2.sha512
          (ByteArray.mk (payload.val.map fun x => UInt8.ofBitVec x.bv).toArray) :=
  Bridge.Sha2.sha512_eq payload h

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
-- the key and verifying return, and the verdict is that of VCVio's SLH-DSA model. The crate hashes
-- through `libcrux-sha3`'s incremental SHAKE256, translated and proved too. One statement per
-- SHAKE parameter set.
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
def Randomizer {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (n : ℕ) (rng : G)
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
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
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

-- `fips205` 0.5.0 with our changes, the six SHA-2 parameter sets: the same statements, on messages
-- of fewer than `2 ^ 59 - 257` bytes. The crate hashes through `libcrux-sha2`'s streaming SHA-256
-- and SHA-512, translated and proved too; that code drops input past `2 ^ 61 - 1` bytes in all.
example (pk : Array U8 32#usize) (message : Slice U8) (signature : Array U8 7856#usize)
    (context : Slice U8) (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ key, fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHA2_128s (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_sha2_128s pk message signature context hm

example (pk : Array U8 32#usize) (message : Slice U8) (signature : Array U8 17088#usize)
    (context : Slice U8) (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ key, fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHA2_128f (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_sha2_128f pk message signature context hm

example (pk : Array U8 48#usize) (message : Slice U8) (signature : Array U8 16224#usize)
    (context : Slice U8) (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ key, fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHA2_192s (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_sha2_192s pk message signature context hm

example (pk : Array U8 48#usize) (message : Slice U8) (signature : Array U8 35664#usize)
    (context : Slice U8) (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ key, fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHA2_192f (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_sha2_192f pk message signature context hm

example (pk : Array U8 64#usize) (message : Slice U8) (signature : Array U8 29792#usize)
    (context : Slice U8) (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ key, fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHA2_256s (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_sha2_256s pk message signature context hm

example (pk : Array U8 64#usize) (message : Slice U8) (signature : Array U8 49856#usize)
    (context : Slice U8) (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ key, fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify key message
          signature context =
        ok (slhVerify .SLHDSA_SHA2_256f (pk.val.map fun x => UInt8.ofBitVec x.bv)
          (message.val.map fun x => UInt8.ofBitVec x.bv)
          (signature.val.map fun x => UInt8.ofBitVec x.bv)
          (context.val.map fun x => UInt8.ofBitVec x.bv)) :=
  slhVerify_eq ▸ Bridge.SlhDsa.verify_sha2_256f pk message signature context hm


-- `fips205` 0.5.0 with our changes: on every three seeds, key generation returns, and the keys have
-- the bytes of VCVio's. One statement per SHA-2 parameter set.
example (skSeed skPrf pkSeed : Array U8 16#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHA2_128s (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_sha2_128s skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

example (skSeed skPrf pkSeed : Array U8 16#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHA2_128f (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_sha2_128f skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

example (skSeed skPrf pkSeed : Array U8 24#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHA2_192s (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_sha2_192s skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

example (skSeed skPrf pkSeed : Array U8 24#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHA2_192f (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_sha2_192f skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

example (skSeed skPrf pkSeed : Array U8 32#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHA2_256s (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_sha2_256s skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

example (skSeed skPrf pkSeed : Array U8 32#usize) :
    ∃ keyP keyS pk sk,
      fips205.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyP = ok pk ∧
      fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes keyS = ok sk ∧
      slhKeygen .SLHDSA_SHA2_256f (bytes skSeed.val) (bytes skPrf.val) (bytes pkSeed.val) =
        some (bytes pk.val, bytes sk.val) :=
  let ⟨keyP, keyS, pk, sk, h, hp, hs, hm, _⟩ :=
    Bridge.SlhDsa.keygen_sha2_256f skSeed skPrf pkSeed
  ⟨keyP, keyS, pk, sk, h, hp, hs, (slhKeygen_eq _ _ _ _).trans hm⟩

-- `fips205` 0.5.0 with our changes: on every private key, message and context, signing returns
-- VCVio's signature, or an error exactly where VCVio's model reports one: deterministic, or with
-- the randomizer that any generator returns.
example (key : fips205.slh_dsa_sha2_128s.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 16 rng hedged rnd rng')
    (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ sk r, fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHA2_128s (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_sha2_128s key message context inst h hm

example (key : fips205.slh_dsa_sha2_128f.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 16 rng hedged rnd rng')
    (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ sk r, fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHA2_128f (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_sha2_128f key message context inst h hm

example (key : fips205.slh_dsa_sha2_192s.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 24 rng hedged rnd rng')
    (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ sk r, fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHA2_192s (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_sha2_192s key message context inst h hm

example (key : fips205.slh_dsa_sha2_192f.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 24 rng hedged rnd rng')
    (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ sk r, fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHA2_192f (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_sha2_192f key message context inst h hm

example (key : fips205.slh_dsa_sha2_256s.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 32 rng hedged rnd rng')
    (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ sk r, fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHA2_256s (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_sha2_256s key message context inst h hm

example (key : fips205.slh_dsa_sha2_256f.PrivateKey) (message context : Slice U8) {G : Type}
    (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 32 rng hedged rnd rng')
    (hm : message.val.length < 2 ^ 59 - 257) :
    ∃ sk r, fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key =
        ok sk ∧
      fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
        inst key rng message context hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhSign .SLHDSA_SHA2_256f (bytes sk.val) (bytes message.val) (bytes context.val) rnd :=
  slhSign_eq ▸ Bridge.SlhDsa.sign_sha2_256f key message context inst h hm

-- `fips205` 0.5.0 with our changes: `hash_sign` and `hash_verify` take the digest of the message
-- and the identifier of the hash function. For each of the twelve hash functions that VCVio's model
-- names, on every message, they return the signature and the verdict of VCVio's model.
example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_sha2_128s.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 16 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHA2_128s a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_sha2_128s key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 32#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 7856#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHA2_128s a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_sha2_128s pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_sha2_128f.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 16 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHA2_128f a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_sha2_128f key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 32#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 17088#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHA2_128f a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_sha2_128f pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_sha2_192s.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 24 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHA2_192s a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_sha2_192s key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 48#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 16224#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHA2_192s a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_sha2_192s pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_sha2_192f.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 24 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHA2_192f a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_sha2_192f key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 48#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 35664#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHA2_192f a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_sha2_192f pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_sha2_256s.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 32 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHA2_256s a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_sha2_256s key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 64#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 29792#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHA2_256s a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_sha2_256s pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (key : fips205.slh_dsa_sha2_256f.PrivateKey)
    (message : List UInt8) (hash context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList) (hoid : bytes oid.val = a.oidDer)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (h : Randomizer inst 32 rng hedged rnd rng') :
    ∃ sk r, fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key = ok sk ∧
      fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng
        inst key rng hash context oid hedged =
          ok (r, if context.val.length ≤ 255 then rng' else rng) ∧
      returned r =
        slhHashSign .SLHDSA_SHA2_256f a (bytes sk.val) message (bytes context.val) rnd :=
  let ⟨sk, r, hk, hr, hm⟩ :=
    Bridge.SlhDsa.hash_sign_sha2_256f key hash context oid inst h
  ⟨sk, r, hk, hr.trans (congrArg (fun g => ok (r, g))
      (if_congr (and_iff_left (accepted a hhash hoid)) rfl rfl)),
    hm.trans (slhHashSign_eq _ _ _ _ _ _ hhash hoid)⟩

example (a : SLHDSA.Concrete.Prehash.Algorithm) (pk : Array U8 64#usize) (message : List UInt8)
    (hash : Slice U8) (signature : Array U8 49856#usize) (context oid : Slice U8)
    (hhash : bytes hash.val = (a.digestRaw message).data.toList)
    (hoid : bytes oid.val = a.oidDer) :
    ∃ key, fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify key hash
          signature context oid =
        ok (slhHashVerify .SLHDSA_SHA2_256f a (bytes pk.val) message (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, h⟩ := Bridge.SlhDsa.hash_verify_sha2_256f pk hash signature context oid
  ⟨key, hk, h.trans (congrArg ok (slhHashVerify_eq _ _ _ _ _ _ hhash hoid))⟩


/-! ## Unforgeability -/

/-- A byte string of length `n` as a Rust array of length `N`. -/
def array {N : Usize} {n : ℕ} (h : N.val = n) (v : Vector UInt8 n) : Array U8 N :=
  Array.from (v.toList.map fun x => (⟨x.toBitVec⟩ : U8)) (by simp [h])

/-- A Rust array of length `N` as a byte string of length `n`. -/
def vector {N : Usize} {n : ℕ} (h : N.val = n) (a : Array U8 N) : Vector UInt8 n :=
  ⟨(bytes a.val).toArray, by simp [bytes, h]⟩

/-- VCVio's random-oracle SLH-DSA over SHAKE256 (`SLHDSA.Security.shakeRomScheme`, with hedged
signing), with the crate's formats: public keys and signatures are byte strings in FIPS 205's
encoding, private keys are the crate's type, and messages are slices, signed with the context `ctx`
as FIPS 205's pure `slh_sign` does. -/
noncomputable def romScheme (set : SLHDSA.FipsParameterSet) {N : Usize}
    (hn : N.val = set.params.n) (ctx : SLHDSA.Security.PureContext) :
    SignatureAlg (OracleComp (unifSpec + SLHDSA.Security.shakeSpec set.validatedParams))
      (Slice U8) (List UInt8) (fips205.types.SlhPrivateKey N) (List UInt8) :=
  let vp := set.validatedParams
  let alg := SLHDSA.Security.shakeRomScheme vp (fun _ => $ᵗ (SLHDSA.Security.shakeCore vp).Y)
    ($ᵗ (SLHDSA.Security.shakeCore vp).PkSeed)
  let pkCodec := (SLHDSA.publicKeyCodec (SLHDSA.Concrete.shakeWireCodec vp.params)).canonicalEncoding
  let sigCodec :=
    (SLHDSA.signatureCodec vp (SLHDSA.Concrete.shakeWireCodec vp.params)).canonicalEncoding
  { keygen := (fun keys => (pkCodec.encode keys.1,
      ⟨array hn keys.2.skSeed, array hn keys.2.skPrf, array hn keys.2.pkSeed,
        array hn keys.2.pkRoot⟩)) <$> alg.keygen
    sign := fun pk sk msg => sigCodec.encode <$> alg.sign (pkCodec.read pk)
      ⟨vector hn sk.sk_seed, vector hn sk.sk_prf, vector hn sk.pk_seed, vector hn sk.pk_root⟩
      (ctx.encode (bytes msg.val))
    verify := fun pk msg sig => match pkCodec.decode pk, sigCodec.decode sig with
      | some pk, some sig => alg.verify pk (ctx.encode (bytes msg.val)) sig
      | _, _ => pure false }

/-- `romScheme` is the scheme that the theorems of this repository name. -/
theorem romScheme_eq (set : SLHDSA.FipsParameterSet) {N : Usize} (hn : N.val = set.params.n)
    (ctx : SLHDSA.Security.PureContext) :
    romScheme set hn ctx = Bridge.SlhDsa.romWireScheme set.validatedParams hn ctx := by
  apply SignatureAlg.ext
  · simp only [romScheme, Bridge.SlhDsa.romWireScheme, Bridge.withSecretKey, SignatureAlg.Wire.scheme,
      Functor.map_map]
    rfl
  · rfl
  · funext pk msg sig
    simp only [romScheme, Bridge.SlhDsa.romWireScheme, Bridge.withSecretKey,
      SignatureAlg.Wire.scheme]
    cases (SLHDSA.publicKeyCodec _).canonicalEncoding.decode pk <;>
      cases (SLHDSA.signatureCodec _ _).canonicalEncoding.decode sig <;> rfl

/-- The value of a call that returns, and `d` otherwise. -/
noncomputable def value {α : Type} (r : Result α) (d : α) : α :=
  open Classical in if h : ∃ x, r = ok x then h.choose else d

/-- A byte string as a Rust array of length `n`, if it has that length. -/
def array? (n : Usize) (l : List UInt8) : Option (Array U8 n) :=
  if h : l.length = n.val then some (Array.from (l.map fun x => (⟨x.toBitVec⟩ : U8)) (by simp [h]))
  else none

/-- The crate's public functions of a parameter set as a signature scheme, with the context `ctx`:
key generation draws three seeds uniformly and calls `keygen_from_seed` (`keygen`) and the public
key's `into_bytes` (`publicKeyBytes`); signing draws `n` uniformly random bytes and calls
`try_sign_with_rng` (`sign`) for hedged signing, with a generator that returns them; verification
calls `try_from_bytes` (`readPublicKey`) and `verify`, and rejects byte strings of the wrong length,
which the crate's types rule out. The defaults (an empty key, an empty signature, `false`) are those
of calls that do not return, and the theorems below show that every call returns. -/
noncomputable def crateScheme (set : SLHDSA.FipsParameterSet) {N PL SL : Usize} {PK : Type}
    (hn : N.val = set.params.n)
    (keygen : Array U8 N → Array U8 N → Array U8 N → Result (PK × fips205.types.SlhPrivateKey N))
    (publicKeyBytes : PK → Result (Array U8 PL))
    (readPublicKey : Array U8 PL → Result (core.result.Result PK Str))
    (sign : fips205.types.SlhPrivateKey N → (ℕ → UInt8) → Slice U8 → Slice U8 → Bool →
      Result (core.result.Result (Array U8 SL) Str × (ℕ → UInt8)))
    (verify : PK → Slice U8 → Array U8 SL → Slice U8 → Result Bool)
    (ctx : SLHDSA.Security.PureContext) :
    SignatureAlg ProbComp (Slice U8) (List UInt8) (fips205.types.SlhPrivateKey N) (List UInt8) :=
  let ctxSlice : Slice U8 := Slice.from (ctx.bytes.map fun x => (⟨x.toBitVec⟩ : U8))
    (by have := ctx.length_le; simp only [List.length_map]; scalar_tac)
  let zero := Array.repeat N 0#u8
  { keygen := do
      let pkSeed ← $ᵗ Vector UInt8 set.params.n
      let skSeed ← $ᵗ Vector UInt8 set.params.n
      let skPrf ← $ᵗ Vector UInt8 set.params.n
      pure (value (do
          let (keyP, keyS) ← keygen (array hn skSeed) (array hn skPrf) (array hn pkSeed)
          let pk ← publicKeyBytes keyP
          ok (bytes pk.val, keyS))
        ([], ⟨zero, zero, zero, zero⟩))
    sign := fun _ key msg => do
      let rnd ← $ᵗ Vector UInt8 set.params.n
      pure (match (value (sign key (fun i => rnd.toList.getD i 0) msg ctxSlice true)
          (.Err (toStr ""), fun _ => 0)).1 with
        | .Ok sig => bytes sig.val
        | .Err _ => [])
    verify := fun pk msg sig => pure (match array? PL pk, array? SL sig with
      | some pk, some sig =>
        value (readPublicKey pk >>= fun r => match r with
          | .Ok key => verify key msg sig ctxSlice
          | .Err _ => ok false) false
      | _, _ => false) }

/-- `crateScheme` is the scheme that the theorems of this repository name. -/
theorem crateScheme_eq (set : SLHDSA.FipsParameterSet) {N PL SL : Usize} {PK : Type}
    (hn : N.val = set.params.n) keygen publicKeyBytes readPublicKey sign verify
    (ctx : SLHDSA.Security.PureContext) :
    crateScheme set (PL := PL) (SL := SL) (PK := PK) hn keygen publicKeyBytes readPublicKey sign
        verify ctx =
      Bridge.SlhDsa.Api.scheme ⟨keygen, publicKeyBytes, readPublicKey, sign, verify⟩
        set.validatedParams hn ctx := rfl

-- `fips205` 0.5.0 with our changes, under the random-oracle heuristic: for every context, the
-- crate's public functions, as a signature scheme with hedged signing, are VCVio's random-oracle
-- SLH-DSA with every query answered by SHAKE256; and against every adversary that makes at most
-- `qh` oracle queries and `qs` signing queries, the random-oracle scheme's strong unforgeability
-- advantage is at most VCVio's bound. One statement per SHAKE parameter set.
example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (romScheme .SLHDSA_SHAKE_128s (N := 16#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateScheme .SLHDSA_SHAKE_128s (by decide)
        fips205.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify ctx =
      (romScheme .SLHDSA_SHAKE_128s (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl (SLHDSA.Security.shakeAnswer _))) ∧
    SignatureAlg.strongUnforgeableAdvantage
        (SLHDSA.Security.shakeRuntime SLHDSA.FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams) adv ≤
      SLHDSA.Security.byteBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams qh qs +
        SLHDSA.Security.honestAdrsCount SLHDSA.FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams / 2 ^ 256 *
          SLHDSA.Security.weakSeedFactor SLHDSA.FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams
            (SLHDSA.Security.everySeedBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams qh
              qs) := by
  rw [crateScheme_eq]
  revert adv
  rw [romScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_shake_128s ctx adv hadv

example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (romScheme .SLHDSA_SHAKE_128f (N := 16#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateScheme .SLHDSA_SHAKE_128f (by decide)
        fips205.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify ctx =
      (romScheme .SLHDSA_SHAKE_128f (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl (SLHDSA.Security.shakeAnswer _))) ∧
    SignatureAlg.strongUnforgeableAdvantage
        (SLHDSA.Security.shakeRuntime SLHDSA.FipsParameterSet.SLHDSA_SHAKE_128f.validatedParams) adv ≤
      SLHDSA.Security.byteBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_128f.validatedParams qh qs +
        SLHDSA.Security.honestAdrsCount SLHDSA.FipsParameterSet.SLHDSA_SHAKE_128f.validatedParams / 2 ^ 256 *
          SLHDSA.Security.weakSeedFactor SLHDSA.FipsParameterSet.SLHDSA_SHAKE_128f.validatedParams
            (SLHDSA.Security.everySeedBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_128f.validatedParams qh
              qs) := by
  rw [crateScheme_eq]
  revert adv
  rw [romScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_shake_128f ctx adv hadv

example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (romScheme .SLHDSA_SHAKE_192s (N := 24#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateScheme .SLHDSA_SHAKE_192s (by decide)
        fips205.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify ctx =
      (romScheme .SLHDSA_SHAKE_192s (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl (SLHDSA.Security.shakeAnswer _))) ∧
    SignatureAlg.strongUnforgeableAdvantage
        (SLHDSA.Security.shakeRuntime SLHDSA.FipsParameterSet.SLHDSA_SHAKE_192s.validatedParams) adv ≤
      SLHDSA.Security.byteBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_192s.validatedParams qh qs +
        SLHDSA.Security.honestAdrsCount SLHDSA.FipsParameterSet.SLHDSA_SHAKE_192s.validatedParams / 2 ^ 256 *
          SLHDSA.Security.weakSeedFactor SLHDSA.FipsParameterSet.SLHDSA_SHAKE_192s.validatedParams
            (SLHDSA.Security.everySeedBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_192s.validatedParams qh
              qs) := by
  rw [crateScheme_eq]
  revert adv
  rw [romScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_shake_192s ctx adv hadv

example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (romScheme .SLHDSA_SHAKE_192f (N := 24#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateScheme .SLHDSA_SHAKE_192f (by decide)
        fips205.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify ctx =
      (romScheme .SLHDSA_SHAKE_192f (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl (SLHDSA.Security.shakeAnswer _))) ∧
    SignatureAlg.strongUnforgeableAdvantage
        (SLHDSA.Security.shakeRuntime SLHDSA.FipsParameterSet.SLHDSA_SHAKE_192f.validatedParams) adv ≤
      SLHDSA.Security.byteBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_192f.validatedParams qh qs +
        SLHDSA.Security.honestAdrsCount SLHDSA.FipsParameterSet.SLHDSA_SHAKE_192f.validatedParams / 2 ^ 256 *
          SLHDSA.Security.weakSeedFactor SLHDSA.FipsParameterSet.SLHDSA_SHAKE_192f.validatedParams
            (SLHDSA.Security.everySeedBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_192f.validatedParams qh
              qs) := by
  rw [crateScheme_eq]
  revert adv
  rw [romScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_shake_192f ctx adv hadv

example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (romScheme .SLHDSA_SHAKE_256s (N := 32#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateScheme .SLHDSA_SHAKE_256s (by decide)
        fips205.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify ctx =
      (romScheme .SLHDSA_SHAKE_256s (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl (SLHDSA.Security.shakeAnswer _))) ∧
    SignatureAlg.strongUnforgeableAdvantage
        (SLHDSA.Security.shakeRuntime SLHDSA.FipsParameterSet.SLHDSA_SHAKE_256s.validatedParams) adv ≤
      SLHDSA.Security.byteBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_256s.validatedParams qh qs +
        SLHDSA.Security.honestAdrsCount SLHDSA.FipsParameterSet.SLHDSA_SHAKE_256s.validatedParams / 2 ^ 256 *
          SLHDSA.Security.weakSeedFactor SLHDSA.FipsParameterSet.SLHDSA_SHAKE_256s.validatedParams
            (SLHDSA.Security.everySeedBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_256s.validatedParams qh
              qs) := by
  rw [crateScheme_eq]
  revert adv
  rw [romScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_shake_256s ctx adv hadv

example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (romScheme .SLHDSA_SHAKE_256f (N := 32#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateScheme .SLHDSA_SHAKE_256f (by decide)
        fips205.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify ctx =
      (romScheme .SLHDSA_SHAKE_256f (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl (SLHDSA.Security.shakeAnswer _))) ∧
    SignatureAlg.strongUnforgeableAdvantage
        (SLHDSA.Security.shakeRuntime SLHDSA.FipsParameterSet.SLHDSA_SHAKE_256f.validatedParams) adv ≤
      SLHDSA.Security.byteBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_256f.validatedParams qh qs +
        SLHDSA.Security.honestAdrsCount SLHDSA.FipsParameterSet.SLHDSA_SHAKE_256f.validatedParams / 2 ^ 256 *
          SLHDSA.Security.weakSeedFactor SLHDSA.FipsParameterSet.SLHDSA_SHAKE_256f.validatedParams
            (SLHDSA.Security.everySeedBoundHedged SLHDSA.FipsParameterSet.SLHDSA_SHAKE_256f.validatedParams qh
              qs) := by
  rw [crateScheme_eq]
  revert adv
  rw [romScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_shake_256f ctx adv hadv

/-! ## The SHA-2 sets -/

/-- A slice of fewer than `2 ^ 59 - 257` bytes. -/
abbrev Short : Type := {m : Slice U8 // m.val.length < 2 ^ 59 - 257}

/-- The codec of VCVio's SHA-2 random-oracle model that writes every field as its bytes. -/
def sha2RomCodec (vp : SLHDSA.ValidatedParams) :
    SLHDSA.CoreWireCodec vp.params (SLHDSA.Security.sha2Core vp) where
  pkSeed := SLHDSA.WireCodec.bytes vp.params.n
  skSeed := SLHDSA.WireCodec.bytes vp.params.n
  skPrf := SLHDSA.WireCodec.bytes vp.params.n
  y := SLHDSA.WireCodec.bytes vp.params.n
  y_toBytes := fun _ => rfl

/-- VCVio's SLH-DSA-SHA2 over SHA-256 and SHA-512 random oracles with hedged signing, in the
crate's formats: public keys and signatures as byte strings in FIPS 205's format, secret keys of the
crate's type, and messages of fewer than `2 ^ 59 - 257` bytes signed in the context `ctx`. -/
noncomputable def sha2RomScheme (vp : SLHDSA.ValidatedParams) {N : Usize}
    (hn : N.val = vp.params.n) (ctx : SLHDSA.Security.PureContext) :
    SignatureAlg (OracleComp (unifSpec + SLHDSA.Security.sha2Spec))
      Short (List UInt8) (fips205.types.SlhPrivateKey N) (List UInt8) :=
  let alg := SLHDSA.Security.sha2RomScheme vp (fun _ => $ᵗ (SLHDSA.Security.sha2Core vp).Y)
    ($ᵗ (SLHDSA.Security.sha2Core vp).PkSeed)
  let pkCodec := (SLHDSA.publicKeyCodec (sha2RomCodec vp)).canonicalEncoding
  let sigCodec := (SLHDSA.signatureCodec vp (sha2RomCodec vp)).canonicalEncoding
  { keygen := (fun keys => (pkCodec.encode keys.1,
      ⟨array hn keys.2.skSeed, array hn keys.2.skPrf, array hn keys.2.pkSeed,
        array hn keys.2.pkRoot⟩)) <$> alg.keygen
    sign := fun pk sk msg => sigCodec.encode <$> alg.sign (pkCodec.read pk)
      ⟨vector hn sk.sk_seed, vector hn sk.sk_prf, vector hn sk.pk_seed, vector hn sk.pk_root⟩
      (ctx.encode (bytes msg.val.val))
    verify := fun pk msg sig => match pkCodec.decode pk, sigCodec.decode sig with
      | some pk, some sig => alg.verify pk (ctx.encode (bytes msg.val.val)) sig
      | _, _ => pure false }

set_option maxHeartbeats 2000000 in
/-- `sha2RomScheme` is the scheme that the theorems of this repository name. -/
theorem sha2RomScheme_eq (vp : SLHDSA.ValidatedParams) {N : Usize} (hn : N.val = vp.params.n)
    (ctx : SLHDSA.Security.PureContext) :
    sha2RomScheme vp hn ctx = Bridge.SlhDsa.sha2RomWireScheme vp hn ctx := by
  apply SignatureAlg.ext
  · simp only [sha2RomScheme, Bridge.SlhDsa.sha2RomWireScheme, Bridge.SlhDsa.byteWireScheme,
      Bridge.withSecretKey, SignatureAlg.Wire.scheme, Functor.map_map]
    rfl
  · rfl
  · funext pk msg sig
    simp only [sha2RomScheme, Bridge.SlhDsa.sha2RomWireScheme, Bridge.SlhDsa.byteWireScheme,
      Bridge.withSecretKey, SignatureAlg.Wire.scheme]
    have h₁ : (SLHDSA.publicKeyCodec
        (Bridge.SlhDsa.sha2RomHashes vp.params).codec).canonicalEncoding.decode pk =
        (SLHDSA.publicKeyCodec (sha2RomCodec vp)).canonicalEncoding.decode pk := rfl
    have h₂ : (SLHDSA.signatureCodec vp
        (Bridge.SlhDsa.sha2RomHashes vp.params).codec).canonicalEncoding.decode sig =
        (SLHDSA.signatureCodec vp (sha2RomCodec vp)).canonicalEncoding.decode sig := rfl
    rw [h₁, h₂]
    cases (SLHDSA.publicKeyCodec _).canonicalEncoding.decode pk <;>
      cases (SLHDSA.signatureCodec _ _).canonicalEncoding.decode sig <;> rfl

/-- `crateScheme` on messages of fewer than `2 ^ 59 - 257` bytes. -/
noncomputable def crateSchemeShort (set : SLHDSA.FipsParameterSet) {N PL SL : Usize} {PK : Type}
    (hn : N.val = set.params.n)
    (keygen : Array U8 N → Array U8 N → Array U8 N → Result (PK × fips205.types.SlhPrivateKey N))
    (publicKeyBytes : PK → Result (Array U8 PL))
    (readPublicKey : Array U8 PL → Result (core.result.Result PK Str))
    (sign : fips205.types.SlhPrivateKey N → (ℕ → UInt8) → Slice U8 → Slice U8 → Bool →
      Result (core.result.Result (Array U8 SL) Str × (ℕ → UInt8)))
    (verify : PK → Slice U8 → Array U8 SL → Slice U8 → Result Bool)
    (ctx : SLHDSA.Security.PureContext) :
    SignatureAlg ProbComp Short (List UInt8) (fips205.types.SlhPrivateKey N) (List UInt8) :=
  let s := crateScheme set hn keygen publicKeyBytes readPublicKey sign verify ctx
  { keygen := s.keygen
    sign := fun pk key msg => s.sign pk key msg.val
    verify := fun pk msg sig => s.verify pk msg.val sig }

/-- `crateSchemeShort` is the scheme that the theorems of this repository name. -/
theorem crateSchemeShort_eq (set : SLHDSA.FipsParameterSet) {N PL SL : Usize} {PK : Type}
    (hn : N.val = set.params.n) keygen publicKeyBytes readPublicKey sign verify
    (ctx : SLHDSA.Security.PureContext) :
    crateSchemeShort set (PL := PL) (SL := SL) (PK := PK) hn keygen publicKeyBytes readPublicKey
        sign verify ctx =
      Bridge.SlhDsa.Api.byteScheme set.validatedParams (Bridge.SlhDsa.sha2RomHashes _) hn
        ⟨keygen, publicKeyBytes, readPublicKey, sign, verify⟩ Subtype.val ctx := rfl

-- `fips205` 0.5.0 with our changes, with SHA-256 and SHA-512 as random oracles: for every context,
-- the crate's public functions, as a signature scheme with hedged signing on messages of fewer than
-- `2 ^ 59 - 257` bytes, are VCVio's SLH-DSA-SHA2 over SHA-256 and SHA-512 random oracles with
-- every query answered by SHA-256 and SHA-512; and against every adversary that makes at most `qh`
-- oracle queries and `qs` signing queries, the random-oracle scheme's strong unforgeability
-- advantage is at most VCVio's bound. One statement per SHA-2 parameter set.
example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.validatedParams (N := 16#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateSchemeShort .SLHDSA_SHA2_128s (by decide)
        fips205.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify ctx =
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.validatedParams (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl SLHDSA.Security.sha2Answer)) ∧
    SignatureAlg.strongUnforgeableAdvantage SLHDSA.Security.sha2Runtime adv ≤
      SLHDSA.Security.securityBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.validatedParams.params
          (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.validatedParams.params.n) 2 1 qh qs +
        SLHDSA.Security.sha2BadBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.validatedParams qh qs +
        3 / (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.validatedParams.params.n : ℕ) := by
  rw [crateSchemeShort_eq]
  revert adv
  rw [sha2RomScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_sha2_128s ctx adv hadv

example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_128f.validatedParams (N := 16#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateSchemeShort .SLHDSA_SHA2_128f (by decide)
        fips205.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify ctx =
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_128f.validatedParams (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl SLHDSA.Security.sha2Answer)) ∧
    SignatureAlg.strongUnforgeableAdvantage SLHDSA.Security.sha2Runtime adv ≤
      SLHDSA.Security.securityBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_128f.validatedParams.params
          (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_128f.validatedParams.params.n) 2 1 qh qs +
        SLHDSA.Security.sha2BadBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_128f.validatedParams qh qs +
        3 / (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_128f.validatedParams.params.n : ℕ) := by
  rw [crateSchemeShort_eq]
  revert adv
  rw [sha2RomScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_sha2_128f ctx adv hadv

example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_192s.validatedParams (N := 24#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateSchemeShort .SLHDSA_SHA2_192s (by decide)
        fips205.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify ctx =
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_192s.validatedParams (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl SLHDSA.Security.sha2Answer)) ∧
    SignatureAlg.strongUnforgeableAdvantage SLHDSA.Security.sha2Runtime adv ≤
      SLHDSA.Security.securityBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_192s.validatedParams.params
          (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_192s.validatedParams.params.n) 2 1 qh qs +
        SLHDSA.Security.sha2BadBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_192s.validatedParams qh qs +
        3 / (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_192s.validatedParams.params.n : ℕ) := by
  rw [crateSchemeShort_eq]
  revert adv
  rw [sha2RomScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_sha2_192s ctx adv hadv

example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_192f.validatedParams (N := 24#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateSchemeShort .SLHDSA_SHA2_192f (by decide)
        fips205.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify ctx =
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_192f.validatedParams (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl SLHDSA.Security.sha2Answer)) ∧
    SignatureAlg.strongUnforgeableAdvantage SLHDSA.Security.sha2Runtime adv ≤
      SLHDSA.Security.securityBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_192f.validatedParams.params
          (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_192f.validatedParams.params.n) 2 1 qh qs +
        SLHDSA.Security.sha2BadBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_192f.validatedParams qh qs +
        3 / (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_192f.validatedParams.params.n : ℕ) := by
  rw [crateSchemeShort_eq]
  revert adv
  rw [sha2RomScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_sha2_192f ctx adv hadv

example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_256s.validatedParams (N := 32#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateSchemeShort .SLHDSA_SHA2_256s (by decide)
        fips205.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify ctx =
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_256s.validatedParams (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl SLHDSA.Security.sha2Answer)) ∧
    SignatureAlg.strongUnforgeableAdvantage SLHDSA.Security.sha2Runtime adv ≤
      SLHDSA.Security.securityBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_256s.validatedParams.params
          (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_256s.validatedParams.params.n) 2 1 qh qs +
        SLHDSA.Security.sha2BadBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_256s.validatedParams qh qs +
        3 / (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_256s.validatedParams.params.n : ℕ) := by
  rw [crateSchemeShort_eq]
  revert adv
  rw [sha2RomScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_sha2_256s ctx adv hadv

example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_256f.validatedParams (N := 32#usize) (by decide) ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    crateSchemeShort .SLHDSA_SHA2_256f (by decide)
        fips205.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify ctx =
      (sha2RomScheme SLHDSA.FipsParameterSet.SLHDSA_SHA2_256f.validatedParams (by decide) ctx).map (simulateQ'
        (OracleComp.unifFwdAnswerImpl SLHDSA.Security.sha2Answer)) ∧
    SignatureAlg.strongUnforgeableAdvantage SLHDSA.Security.sha2Runtime adv ≤
      SLHDSA.Security.securityBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_256f.validatedParams.params
          (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_256f.validatedParams.params.n) 2 1 qh qs +
        SLHDSA.Security.sha2BadBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_256f.validatedParams qh qs +
        3 / (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_256f.validatedParams.params.n : ℕ) := by
  rw [crateSchemeShort_eq]
  revert adv
  rw [sha2RomScheme_eq]
  exact fun adv hadv => Bridge.SlhDsa.unforgeable_sha2_256f ctx adv hadv

/-! ## `libcrux-ml-kem` 0.0.13, portable

Every public function of the three parameter sets returns the bytes of the model of
`Bridge/MlKem/Model.lean` (FIPS 203 on VCVio's `MLKEM` specification; its definitions are listed in
`docs/API_SURFACE.md`). Key generation, encapsulation and decapsulation assume that rejection
sampling for the matrix ends within `limit` rounds (`matrixWithin`). The second half of each group
is the release build.
-/

section MlKem

open Bridge.Refine MLKEM MLKEM.Concrete Bridge.MlKem libcrux_ml_kem

example (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem512 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem512.k.toUInt8)).1) :
    ∃ kp, mlkem512.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem512) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) :=
  generate_key_pair_512 randomness limit h

example (pk : types.MlKemPublicKey 800#usize) (randomness : Std.Array Std.U8 32#usize)
    (limit : ℕ) (h : matrixWithin mlkem512 limit (decodeEk mlkem512 (toByteArray pk.value.val)).rho) :
    ∃ r, mlkem512.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val =
          (encaps (primitives mlkem512) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector
          (encaps (primitives mlkem512) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).1 :=
  encapsulate_512 pk randomness limit h

example (sk : types.MlKemPrivateKey 1632#usize) (ct : types.MlKemCiphertext 768#usize)
    (limit : ℕ) (h : matrixWithin mlkem512 limit (decodeDk mlkem512 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, mlkem512.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val = ofVector (decaps (primitives mlkem512) (toByteArray sk.value.val) (toByteArray ct.value.val)) :=
  decapsulate_512 sk ct limit h

example (pk : types.MlKemPublicKey 800#usize) :
    mlkem512.portable.validate_public_key pk = ok (checkEk mlkem512 (toByteArray pk.value.val)) :=
  validate_public_key_512 pk

example (sk : types.MlKemPrivateKey 1632#usize)
    (ct : types.MlKemCiphertext 768#usize) :
    mlkem512.portable.validate_private_key sk ct = ok (checkDk (primitives mlkem512) (toByteArray sk.value.val)) :=
  validate_private_key_512 sk ct

example (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem768 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem768.k.toUInt8)).1) :
    ∃ kp, mlkem768.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem768) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) :=
  generate_key_pair_768 randomness limit h

example (pk : types.MlKemPublicKey 1184#usize) (randomness : Std.Array Std.U8 32#usize)
    (limit : ℕ) (h : matrixWithin mlkem768 limit (decodeEk mlkem768 (toByteArray pk.value.val)).rho) :
    ∃ r, mlkem768.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val =
          (encaps (primitives mlkem768) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector
          (encaps (primitives mlkem768) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).1 :=
  encapsulate_768 pk randomness limit h

example (sk : types.MlKemPrivateKey 2400#usize) (ct : types.MlKemCiphertext 1088#usize)
    (limit : ℕ) (h : matrixWithin mlkem768 limit (decodeDk mlkem768 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, mlkem768.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val = ofVector (decaps (primitives mlkem768) (toByteArray sk.value.val) (toByteArray ct.value.val)) :=
  decapsulate_768 sk ct limit h

example (pk : types.MlKemPublicKey 1184#usize) :
    mlkem768.portable.validate_public_key pk = ok (checkEk mlkem768 (toByteArray pk.value.val)) :=
  validate_public_key_768 pk

example (sk : types.MlKemPrivateKey 2400#usize)
    (ct : types.MlKemCiphertext 1088#usize) :
    mlkem768.portable.validate_private_key sk ct = ok (checkDk (primitives mlkem768) (toByteArray sk.value.val)) :=
  validate_private_key_768 sk ct

example (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem1024 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem1024.k.toUInt8)).1) :
    ∃ kp, mlkem1024.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem1024) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) :=
  generate_key_pair_1024 randomness limit h

example (pk : types.MlKemPublicKey 1568#usize) (randomness : Std.Array Std.U8 32#usize)
    (limit : ℕ) (h : matrixWithin mlkem1024 limit (decodeEk mlkem1024 (toByteArray pk.value.val)).rho) :
    ∃ r, mlkem1024.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val =
          (encaps (primitives mlkem1024) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector
          (encaps (primitives mlkem1024) (toByteArray pk.value.val) (toVector (toByteArray randomness.val) 0 32)).1 :=
  encapsulate_1024 pk randomness limit h

example (sk : types.MlKemPrivateKey 3168#usize) (ct : types.MlKemCiphertext 1568#usize)
    (limit : ℕ) (h : matrixWithin mlkem1024 limit (decodeDk mlkem1024 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, mlkem1024.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val = ofVector (decaps (primitives mlkem1024) (toByteArray sk.value.val) (toByteArray ct.value.val)) :=
  decapsulate_1024 sk ct limit h

example (pk : types.MlKemPublicKey 1568#usize) :
    mlkem1024.portable.validate_public_key pk = ok (checkEk mlkem1024 (toByteArray pk.value.val)) :=
  validate_public_key_1024 pk

example (sk : types.MlKemPrivateKey 3168#usize)
    (ct : types.MlKemCiphertext 1568#usize) :
    mlkem1024.portable.validate_private_key sk ct = ok (checkDk (primitives mlkem1024) (toByteArray sk.value.val)) :=
  validate_private_key_1024 sk ct

example (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem512 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem512.k.toUInt8)).1) :
    ∃ kp, unchecked.mlkem512.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem512) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) :=
  release_generate_key_pair_512 randomness limit h

example (pk : types.MlKemPublicKey 800#usize)
    (randomness : Std.Array Std.U8 32#usize) (limit : ℕ)
    (h : matrixWithin mlkem512 limit (decodeEk mlkem512 (toByteArray pk.value.val)).rho) :
    ∃ r, unchecked.mlkem512.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val = (encaps (primitives mlkem512) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector (encaps (primitives mlkem512) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).1 :=
  release_encapsulate_512 pk randomness limit h

example (sk : types.MlKemPrivateKey 1632#usize)
    (ct : types.MlKemCiphertext 768#usize) (limit : ℕ)
    (h : matrixWithin mlkem512 limit (decodeDk mlkem512 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, unchecked.mlkem512.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val =
        ofVector (decaps (primitives mlkem512) (toByteArray sk.value.val) (toByteArray ct.value.val)) :=
  release_decapsulate_512 sk ct limit h

example (pk : types.MlKemPublicKey 800#usize) :
    unchecked.mlkem512.portable.validate_public_key pk =
      ok (checkEk mlkem512 (toByteArray pk.value.val)) :=
  release_validate_public_key_512 pk

example (sk : types.MlKemPrivateKey 1632#usize)
    (ct : types.MlKemCiphertext 768#usize) :
    unchecked.mlkem512.portable.validate_private_key sk ct =
      ok (checkDk (primitives mlkem512) (toByteArray sk.value.val)) :=
  release_validate_private_key_512 sk ct

example (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem768 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem768.k.toUInt8)).1) :
    ∃ kp, unchecked.mlkem768.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem768) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) :=
  release_generate_key_pair_768 randomness limit h

example (pk : types.MlKemPublicKey 1184#usize)
    (randomness : Std.Array Std.U8 32#usize) (limit : ℕ)
    (h : matrixWithin mlkem768 limit (decodeEk mlkem768 (toByteArray pk.value.val)).rho) :
    ∃ r, unchecked.mlkem768.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val = (encaps (primitives mlkem768) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector (encaps (primitives mlkem768) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).1 :=
  release_encapsulate_768 pk randomness limit h

example (sk : types.MlKemPrivateKey 2400#usize)
    (ct : types.MlKemCiphertext 1088#usize) (limit : ℕ)
    (h : matrixWithin mlkem768 limit (decodeDk mlkem768 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, unchecked.mlkem768.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val =
        ofVector (decaps (primitives mlkem768) (toByteArray sk.value.val) (toByteArray ct.value.val)) :=
  release_decapsulate_768 sk ct limit h

example (pk : types.MlKemPublicKey 1184#usize) :
    unchecked.mlkem768.portable.validate_public_key pk =
      ok (checkEk mlkem768 (toByteArray pk.value.val)) :=
  release_validate_public_key_768 pk

example (sk : types.MlKemPrivateKey 2400#usize)
    (ct : types.MlKemCiphertext 1088#usize) :
    unchecked.mlkem768.portable.validate_private_key sk ct =
      ok (checkDk (primitives mlkem768) (toByteArray sk.value.val)) :=
  release_validate_private_key_768 sk ct

example (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (h : matrixWithin mlkem1024 limit
      (hashG ((ofVector (toVector (toByteArray randomness.val) 0 32)).push mlkem1024.k.toUInt8)).1) :
    ∃ kp, unchecked.mlkem1024.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.pk.value.val, toByteArray kp.sk.value.val) =
        keygen (primitives mlkem1024) (toVector (toByteArray randomness.val) 0 32)
          (toVector (toByteArray randomness.val) 32 32) :=
  release_generate_key_pair_1024 randomness limit h

example (pk : types.MlKemPublicKey 1568#usize)
    (randomness : Std.Array Std.U8 32#usize) (limit : ℕ)
    (h : matrixWithin mlkem1024 limit (decodeEk mlkem1024 (toByteArray pk.value.val)).rho) :
    ∃ r, unchecked.mlkem1024.portable.encapsulate pk randomness = ok r ∧
      toByteArray r.1.value.val = (encaps (primitives mlkem1024) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).2 ∧
        toByteArray r.2.val = ofVector (encaps (primitives mlkem1024) (toByteArray pk.value.val)
          (toVector (toByteArray randomness.val) 0 32)).1 :=
  release_encapsulate_1024 pk randomness limit h

example (sk : types.MlKemPrivateKey 3168#usize)
    (ct : types.MlKemCiphertext 1568#usize) (limit : ℕ)
    (h : matrixWithin mlkem1024 limit (decodeDk mlkem1024 (toByteArray sk.value.val)).ekPKE.rho) :
    ∃ r, unchecked.mlkem1024.portable.decapsulate sk ct = ok r ∧
      toByteArray r.val =
        ofVector (decaps (primitives mlkem1024) (toByteArray sk.value.val) (toByteArray ct.value.val)) :=
  release_decapsulate_1024 sk ct limit h

example (pk : types.MlKemPublicKey 1568#usize) :
    unchecked.mlkem1024.portable.validate_public_key pk =
      ok (checkEk mlkem1024 (toByteArray pk.value.val)) :=
  release_validate_public_key_1024 pk

example (sk : types.MlKemPrivateKey 3168#usize)
    (ct : types.MlKemCiphertext 1568#usize) :
    unchecked.mlkem1024.portable.validate_private_key sk ct =
      ok (checkDk (primitives mlkem1024) (toByteArray sk.value.val)) :=
  release_validate_private_key_1024 sk ct

end MlKem

/-! ## `libcrux-ml-dsa` 0.0.13, portable

Key generation, signing and verification of the three parameter sets return what the model of
`Bridge/MlDsa/Model.lean` (FIPS 204 on VCVio's `MLDSA` specification) returns with its unbounded
samplers. Each assumes that the samplers it runs finish within `3 L` bytes of SHAKE, counting the
lanes that the crate samples past the last entry; signing also assumes a secret key whose `s₁` and
`s₂` lie in `[-η, η]` (`skInRange`). `SignsAs` (`Bridge/MlDsa/SignLoop.lean`) is the `match` on
the message `M'` and on `signInternal`. The second group is the release build.
-/

section MlDsa

open Bridge.Refine MLDSA MLDSA.Concrete Bridge.MlDsa libcrux_ml_dsa

set_option maxRecDepth 8000

example (randomness : Std.Array Std.U8 32#usize) (L : ℕ) (hL : keygenLanes mldsa44 L (seedOf randomness)) :
    ml_dsa_44.portable.generate_key_pair randomness ⦃ kp =>
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa44 (seedOf randomness) ⦄ :=
  generate_key_pair_44_eq randomness L hL

example (sk : types.MLDSASigningKey 2560#usize) (msg ctx : Slice Std.U8)
    (randomness : Std.Array Std.U8 32#usize) (hrange : skInRange mldsa44 (toByteArray sk.value.val)) (L : ℕ)
    (hlanes : ∀ idx < 16, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa44 (toByteArray sk.value.val)).rho (idx / 4) (idx % 4))).isSome)
    (hatt : signWithin mldsa44 (3 * L) (toByteArray sk.value.val) (msgRep (some ⟨ctx, none⟩) msg.val)
      (seedOf randomness)) :
    ml_dsa_44.portable.sign sk msg ctx randomness ⦃ r =>
      SignsAs mldsa44 (toByteArray sk.value.val) (seedOf randomness)
        (formatPure (toByteArray ctx.val) (toByteArray msg.val)) r ⦄ :=
  sign44_eq sk msg ctx randomness hrange L hlanes hatt

example (vk : types.MLDSAVerificationKey 1312#usize) (msg ctx : Slice Std.U8)
    (sig : types.MLDSASignature 2420#usize) (L : ℕ)
    (hlanes : ∀ idx < 16, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa44 (toByteArray vk.value.val)).1 (idx / 4) (idx % 4))).isSome)
    (hball : (sampleInBallWithin mldsa44.tau (3 * L) (toByteArray (window sig.value.val 0 32))).isSome) :
    ml_dsa_44.portable.verify vk msg ctx sig ⦃ r =>
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .VerificationContextTooLongError
      | some M => (r = .Ok () ↔
          verifyInternal exact mldsa44 (toByteArray vk.value.val) M (toByteArray sig.value.val) = true) ⦄ :=
  verify44_eq vk msg ctx sig L hlanes hball

example (randomness : Std.Array Std.U8 32#usize) (L : ℕ) (hL : keygenLanes mldsa65 L (seedOf randomness)) :
    ml_dsa_65.portable.generate_key_pair randomness ⦃ kp =>
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa65 (seedOf randomness) ⦄ :=
  generate_key_pair_65_eq randomness L hL

example (sk : types.MLDSASigningKey 4032#usize) (msg ctx : Slice Std.U8)
    (randomness : Std.Array Std.U8 32#usize) (hrange : skInRange mldsa65 (toByteArray sk.value.val)) (L : ℕ)
    (hlanes : ∀ idx < 32, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa65 (toByteArray sk.value.val)).rho (idx / 5) (idx % 5))).isSome)
    (hatt : signWithin mldsa65 (3 * L) (toByteArray sk.value.val) (msgRep (some ⟨ctx, none⟩) msg.val)
      (seedOf randomness)) :
    ml_dsa_65.portable.sign sk msg ctx randomness ⦃ r =>
      SignsAs mldsa65 (toByteArray sk.value.val) (seedOf randomness)
        (formatPure (toByteArray ctx.val) (toByteArray msg.val)) r ⦄ :=
  sign65_eq sk msg ctx randomness hrange L hlanes hatt

example (vk : types.MLDSAVerificationKey 1952#usize) (msg ctx : Slice Std.U8)
    (sig : types.MLDSASignature 3309#usize) (L : ℕ)
    (hlanes : ∀ idx < 32, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa65 (toByteArray vk.value.val)).1 (idx / 5) (idx % 5))).isSome)
    (hball : (sampleInBallWithin mldsa65.tau (3 * L) (toByteArray (window sig.value.val 0 48))).isSome) :
    ml_dsa_65.portable.verify vk msg ctx sig ⦃ r =>
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .VerificationContextTooLongError
      | some M => (r = .Ok () ↔
          verifyInternal exact mldsa65 (toByteArray vk.value.val) M (toByteArray sig.value.val) = true) ⦄ :=
  verify65_eq vk msg ctx sig L hlanes hball

example (randomness : Std.Array Std.U8 32#usize) (L : ℕ) (hL : keygenLanes mldsa87 L (seedOf randomness)) :
    ml_dsa_87.portable.generate_key_pair randomness ⦃ kp =>
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa87 (seedOf randomness) ⦄ :=
  generate_key_pair_87_eq randomness L hL

example (sk : types.MLDSASigningKey 4896#usize) (msg ctx : Slice Std.U8)
    (randomness : Std.Array Std.U8 32#usize) (hrange : skInRange mldsa87 (toByteArray sk.value.val)) (L : ℕ)
    (hlanes : ∀ idx < 56, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa87 (toByteArray sk.value.val)).rho (idx / 7) (idx % 7))).isSome)
    (hatt : signWithin mldsa87 (3 * L) (toByteArray sk.value.val) (msgRep (some ⟨ctx, none⟩) msg.val)
      (seedOf randomness)) :
    ml_dsa_87.portable.sign sk msg ctx randomness ⦃ r =>
      SignsAs mldsa87 (toByteArray sk.value.val) (seedOf randomness)
        (formatPure (toByteArray ctx.val) (toByteArray msg.val)) r ⦄ :=
  sign87_eq sk msg ctx randomness hrange L hlanes hatt

example (vk : types.MLDSAVerificationKey 2592#usize) (msg ctx : Slice Std.U8)
    (sig : types.MLDSASignature 4627#usize) (L : ℕ)
    (hlanes : ∀ idx < 56, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa87 (toByteArray vk.value.val)).1 (idx / 7) (idx % 7))).isSome)
    (hball : (sampleInBallWithin mldsa87.tau (3 * L) (toByteArray (window sig.value.val 0 64))).isSome) :
    ml_dsa_87.portable.verify vk msg ctx sig ⦃ r =>
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .VerificationContextTooLongError
      | some M => (r = .Ok () ↔
          verifyInternal exact mldsa87 (toByteArray vk.value.val) M (toByteArray sig.value.val) = true) ⦄ :=
  verify87_eq vk msg ctx sig L hlanes hball

example (randomness : Std.Array Std.U8 32#usize) (L : ℕ) (hL : keygenLanes mldsa44 L (seedOf randomness)) :
    ∃ kp, unchecked.ml_dsa_44.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa44 (seedOf randomness) :=
  release_generate_key_pair_44 randomness L hL

example (sk : types.MLDSASigningKey 2560#usize) (msg ctx : Slice Std.U8)
    (randomness : Std.Array Std.U8 32#usize) (hrange : skInRange mldsa44 (toByteArray sk.value.val)) (L : ℕ)
    (hlanes : ∀ idx < 16, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa44 (toByteArray sk.value.val)).rho (idx / 4) (idx % 4))).isSome)
    (hatt : signWithin mldsa44 (3 * L) (toByteArray sk.value.val) (msgRep (some ⟨ctx, none⟩) msg.val)
      (seedOf randomness)) :
    ∃ r, unchecked.ml_dsa_44.portable.sign sk msg ctx randomness = ok r ∧
      SignsAs mldsa44 (toByteArray sk.value.val) (seedOf randomness)
        (formatPure (toByteArray ctx.val) (toByteArray msg.val)) r :=
  release_sign_44 sk msg ctx randomness hrange L hlanes hatt

example (vk : types.MLDSAVerificationKey 1312#usize) (msg ctx : Slice Std.U8)
    (sig : types.MLDSASignature 2420#usize) (L : ℕ)
    (hlanes : ∀ idx < 16, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa44 (toByteArray vk.value.val)).1 (idx / 4) (idx % 4))).isSome)
    (hball : (sampleInBallWithin mldsa44.tau (3 * L) (toByteArray (window sig.value.val 0 32))).isSome) :
    ∃ r, unchecked.ml_dsa_44.portable.verify vk msg ctx sig = ok r ∧
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .VerificationContextTooLongError
      | some M => (r = .Ok () ↔
          verifyInternal exact mldsa44 (toByteArray vk.value.val) M (toByteArray sig.value.val) = true) :=
  release_verify_44 vk msg ctx sig L hlanes hball

example (randomness : Std.Array Std.U8 32#usize) (L : ℕ) (hL : keygenLanes mldsa65 L (seedOf randomness)) :
    ∃ kp, unchecked.ml_dsa_65.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa65 (seedOf randomness) :=
  release_generate_key_pair_65 randomness L hL

example (sk : types.MLDSASigningKey 4032#usize) (msg ctx : Slice Std.U8)
    (randomness : Std.Array Std.U8 32#usize) (hrange : skInRange mldsa65 (toByteArray sk.value.val)) (L : ℕ)
    (hlanes : ∀ idx < 32, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa65 (toByteArray sk.value.val)).rho (idx / 5) (idx % 5))).isSome)
    (hatt : signWithin mldsa65 (3 * L) (toByteArray sk.value.val) (msgRep (some ⟨ctx, none⟩) msg.val)
      (seedOf randomness)) :
    ∃ r, unchecked.ml_dsa_65.portable.sign sk msg ctx randomness = ok r ∧
      SignsAs mldsa65 (toByteArray sk.value.val) (seedOf randomness)
        (formatPure (toByteArray ctx.val) (toByteArray msg.val)) r :=
  release_sign_65 sk msg ctx randomness hrange L hlanes hatt

example (vk : types.MLDSAVerificationKey 1952#usize) (msg ctx : Slice Std.U8)
    (sig : types.MLDSASignature 3309#usize) (L : ℕ)
    (hlanes : ∀ idx < 32, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa65 (toByteArray vk.value.val)).1 (idx / 5) (idx % 5))).isSome)
    (hball : (sampleInBallWithin mldsa65.tau (3 * L) (toByteArray (window sig.value.val 0 48))).isSome) :
    ∃ r, unchecked.ml_dsa_65.portable.verify vk msg ctx sig = ok r ∧
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .VerificationContextTooLongError
      | some M => (r = .Ok () ↔
          verifyInternal exact mldsa65 (toByteArray vk.value.val) M (toByteArray sig.value.val) = true) :=
  release_verify_65 vk msg ctx sig L hlanes hball

example (randomness : Std.Array Std.U8 32#usize) (L : ℕ) (hL : keygenLanes mldsa87 L (seedOf randomness)) :
    ∃ kp, unchecked.ml_dsa_87.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa87 (seedOf randomness) :=
  release_generate_key_pair_87 randomness L hL

example (sk : types.MLDSASigningKey 4896#usize) (msg ctx : Slice Std.U8)
    (randomness : Std.Array Std.U8 32#usize) (hrange : skInRange mldsa87 (toByteArray sk.value.val)) (L : ℕ)
    (hlanes : ∀ idx < 56, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa87 (toByteArray sk.value.val)).rho (idx / 7) (idx % 7))).isSome)
    (hatt : signWithin mldsa87 (3 * L) (toByteArray sk.value.val) (msgRep (some ⟨ctx, none⟩) msg.val)
      (seedOf randomness)) :
    ∃ r, unchecked.ml_dsa_87.portable.sign sk msg ctx randomness = ok r ∧
      SignsAs mldsa87 (toByteArray sk.value.val) (seedOf randomness)
        (formatPure (toByteArray ctx.val) (toByteArray msg.val)) r :=
  release_sign_87 sk msg ctx randomness hrange L hlanes hatt

example (vk : types.MLDSAVerificationKey 2592#usize) (msg ctx : Slice Std.U8)
    (sig : types.MLDSASignature 4627#usize) (L : ℕ)
    (hlanes : ∀ idx < 56, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa87 (toByteArray vk.value.val)).1 (idx / 7) (idx % 7))).isSome)
    (hball : (sampleInBallWithin mldsa87.tau (3 * L) (toByteArray (window sig.value.val 0 64))).isSome) :
    ∃ r, unchecked.ml_dsa_87.portable.verify vk msg ctx sig = ok r ∧
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .VerificationContextTooLongError
      | some M => (r = .Ok () ↔
          verifyInternal exact mldsa87 (toByteArray vk.value.val) M (toByteArray sig.value.val) = true) :=
  release_verify_87 vk msg ctx sig L hlanes hball

end MlDsa

/-! ## The release build

Cargo's release profile leaves out the overflow checks and the debug assertions. The same source
translated from such a build is in the namespaces `libcrux_sha3.unchecked`,
`libcrux_sha2.unchecked` and `fips205.unchecked`. -/

/-- Whenever the first computation returns, the second returns the same value. -/
def SameWhenReturned {α : Type} (checked unchecked : Result α) : Prop :=
  ∀ v, checked = ok v → unchecked = ok v

-- `libcrux-sha3` 0.0.13, portable: the release build of the hash functions returns what the build
-- with checks returns.
example (digest data : Slice U8) :
    SameWhenReturned (libcrux_sha3.portable.sha224 digest data)
      (libcrux_sha3.unchecked.portable.sha224 digest data) ∧
    SameWhenReturned (libcrux_sha3.portable.sha256 digest data)
      (libcrux_sha3.unchecked.portable.sha256 digest data) ∧
    SameWhenReturned (libcrux_sha3.portable.sha384 digest data)
      (libcrux_sha3.unchecked.portable.sha384 digest data) ∧
    SameWhenReturned (libcrux_sha3.portable.sha512 digest data)
      (libcrux_sha3.unchecked.portable.sha512 digest data) ∧
    SameWhenReturned (libcrux_sha3.portable.shake128 digest data)
      (libcrux_sha3.unchecked.portable.shake128 digest data) ∧
    SameWhenReturned (libcrux_sha3.portable.shake256 digest data)
      (libcrux_sha3.unchecked.portable.shake256 digest data) :=
  ⟨libcrux_sha3.portable.sha224.agrees digest data,
    libcrux_sha3.portable.sha256.agrees digest data,
    libcrux_sha3.portable.sha384.agrees digest data,
    libcrux_sha3.portable.sha512.agrees digest data,
    libcrux_sha3.portable.shake128.agrees digest data,
    libcrux_sha3.portable.shake256.agrees digest data⟩

-- `libcrux-sha2` 0.0.11 with our changes, portable: the same for SHA-256 and SHA-512.
example (payload : Slice U8) :
    SameWhenReturned (libcrux_sha2.impl_hacl.sha256 payload)
      (libcrux_sha2.unchecked.impl_hacl.sha256 payload) ∧
    SameWhenReturned (libcrux_sha2.impl_hacl.sha512 payload)
      (libcrux_sha2.unchecked.impl_hacl.sha512 payload) :=
  ⟨libcrux_sha2.impl_hacl.sha256.agrees payload, libcrux_sha2.impl_hacl.sha512.agrees payload⟩

-- `fips205` 0.5.0 with our changes: on every input, the release build of the crate's public
-- functions returns what the build with checks returns: key generation from seeds and from a
-- generator, signing, `hash_sign`, `verify`, `hash_verify`, the public key of a private key, and
-- reading and writing both keys. One statement per parameter set.
example (skSeed skPrf pkSeed : Array U8 16#usize) (key : fips205.slh_dsa_shake_128s.PrivateKey)
    (publicKey : fips205.slh_dsa_shake_128s.PublicKey) (pk : Array U8 32#usize)
    (sk : Array U8 64#usize) (message context oid : Slice U8) (signature : Array U8 7856#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key)
      (fips205.unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key) :=
  ⟨fips205.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 16#usize) (key : fips205.slh_dsa_shake_128f.PrivateKey)
    (publicKey : fips205.slh_dsa_shake_128f.PublicKey) (pk : Array U8 32#usize)
    (sk : Array U8 64#usize) (message context oid : Slice U8) (signature : Array U8 17088#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key)
      (fips205.unchecked.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key) :=
  ⟨fips205.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 24#usize) (key : fips205.slh_dsa_shake_192s.PrivateKey)
    (publicKey : fips205.slh_dsa_shake_192s.PublicKey) (pk : Array U8 48#usize)
    (sk : Array U8 96#usize) (message context oid : Slice U8) (signature : Array U8 16224#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key)
      (fips205.unchecked.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key) :=
  ⟨fips205.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 24#usize) (key : fips205.slh_dsa_shake_192f.PrivateKey)
    (publicKey : fips205.slh_dsa_shake_192f.PublicKey) (pk : Array U8 48#usize)
    (sk : Array U8 96#usize) (message context oid : Slice U8) (signature : Array U8 35664#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key)
      (fips205.unchecked.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key) :=
  ⟨fips205.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 32#usize) (key : fips205.slh_dsa_shake_256s.PrivateKey)
    (publicKey : fips205.slh_dsa_shake_256s.PublicKey) (pk : Array U8 64#usize)
    (sk : Array U8 128#usize) (message context oid : Slice U8) (signature : Array U8 29792#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key)
      (fips205.unchecked.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key) :=
  ⟨fips205.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 32#usize) (key : fips205.slh_dsa_shake_256f.PrivateKey)
    (publicKey : fips205.slh_dsa_shake_256f.PublicKey) (pk : Array U8 64#usize)
    (sk : Array U8 128#usize) (message context oid : Slice U8) (signature : Array U8 49856#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key)
      (fips205.unchecked.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key) :=
  ⟨fips205.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 16#usize) (key : fips205.slh_dsa_sha2_128s.PrivateKey)
    (publicKey : fips205.slh_dsa_sha2_128s.PublicKey) (pk : Array U8 32#usize)
    (sk : Array U8 64#usize) (message context oid : Slice U8) (signature : Array U8 7856#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key)
      (fips205.unchecked.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key) :=
  ⟨fips205.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 16#usize) (key : fips205.slh_dsa_sha2_128f.PrivateKey)
    (publicKey : fips205.slh_dsa_sha2_128f.PublicKey) (pk : Array U8 32#usize)
    (sk : Array U8 64#usize) (message context oid : Slice U8) (signature : Array U8 17088#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key)
      (fips205.unchecked.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        key) :=
  ⟨fips205.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 24#usize) (key : fips205.slh_dsa_sha2_192s.PrivateKey)
    (publicKey : fips205.slh_dsa_sha2_192s.PublicKey) (pk : Array U8 48#usize)
    (sk : Array U8 96#usize) (message context oid : Slice U8) (signature : Array U8 16224#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key)
      (fips205.unchecked.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key) :=
  ⟨fips205.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 24#usize) (key : fips205.slh_dsa_sha2_192f.PrivateKey)
    (publicKey : fips205.slh_dsa_sha2_192f.PublicKey) (pk : Array U8 48#usize)
    (sk : Array U8 96#usize) (message context oid : Slice U8) (signature : Array U8 35664#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key)
      (fips205.unchecked.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes
        key) :=
  ⟨fips205.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 32#usize) (key : fips205.slh_dsa_sha2_256s.PrivateKey)
    (publicKey : fips205.slh_dsa_sha2_256s.PublicKey) (pk : Array U8 64#usize)
    (sk : Array U8 128#usize) (message context oid : Slice U8) (signature : Array U8 29792#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key)
      (fips205.unchecked.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key) :=
  ⟨fips205.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes.agrees
      key⟩

example (skSeed skPrf pkSeed : Array U8 32#usize) (key : fips205.slh_dsa_sha2_256f.PrivateKey)
    (publicKey : fips205.slh_dsa_sha2_256f.PublicKey) (pk : Array U8 64#usize)
    (sk : Array U8 128#usize) (message context oid : Slice U8) (signature : Array U8 49856#usize)
    {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G) (rng : G) (hedged : Bool) :
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed)
      (fips205.unchecked.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng)
      (fips205.unchecked.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng
        inst rng) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
        inst key rng message context hedged)
      (fips205.unchecked.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
        inst key rng message context hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged)
      (fips205.unchecked.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng
        inst key rng message context oid hedged) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify
        publicKey message signature context)
      (fips205.unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify
        publicKey message signature context) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify
        publicKey message signature context oid)
      (fips205.unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify
        publicKey message signature context oid) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.get_public_key
        key)
      (fips205.unchecked.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.get_public_key
        key) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        pk)
      (fips205.unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        pk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        publicKey)
      (fips205.unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        publicKey) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes
        sk)
      (fips205.unchecked.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes
        sk) ∧
    SameWhenReturned
      (fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key)
      (fips205.unchecked.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes
        key) :=
  ⟨fips205.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees
      skSeed skPrf pkSeed,
    fips205.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng.agrees
      inst (.refl inst) rng,
    fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng.agrees
      inst (.refl inst) key rng message context hedged,
    fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng.agrees
      inst (.refl inst) key rng message context oid hedged,
    fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify.agrees
      publicKey message signature context,
    fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify.agrees
      publicKey message signature context oid,
    fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.get_public_key.agrees
      key,
    fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees
      pk,
    fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees
      publicKey,
    fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes.agrees
      sk,
    fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes.agrees
      key⟩

-- So each result above holds for the release build. For one: parsing a public key and verifying
-- return, and the verdict is that of VCVio's SLH-DSA model.
example (pk : Array U8 32#usize) (message : Slice U8) (signature : Array U8 7856#usize)
    (context : Slice U8) :
    ∃ key, fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        pk = ok (.Ok key) ∧
      fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify key
          message signature context =
        ok (slhVerify .SLHDSA_SHAKE_128s (bytes pk.val) (bytes message.val) (bytes signature.val)
          (bytes context.val)) :=
  let ⟨key, hk, hv⟩ := Bridge.SlhDsa.verify_shake_128s pk message signature context
  ⟨key,
    fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees
      _ _ hk,
    slhVerify_eq ▸
      fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify.agrees
        _ _ _ _ _ hv⟩

-- `fips205` 0.5.0 with our changes: the signature scheme that the release build's public functions
-- make is the one of the unforgeability statements above. One statement per SHAKE parameter set.
example (ctx : SLHDSA.Security.PureContext) :
    crateScheme .SLHDSA_SHAKE_128s (by decide)
        fips205.unchecked.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify ctx =
      crateScheme .SLHDSA_SHAKE_128s (by decide)
        fips205.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify ctx := by
  rw [crateScheme_eq, crateScheme_eq]
  exact congrArg (fun api => Bridge.SlhDsa.Api.scheme api _ _ ctx)
    Bridge.Unchecked.uncheckedApi_shake_128s_eq

example (ctx : SLHDSA.Security.PureContext) :
    crateScheme .SLHDSA_SHAKE_128f (by decide)
        fips205.unchecked.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify ctx =
      crateScheme .SLHDSA_SHAKE_128f (by decide)
        fips205.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify ctx := by
  rw [crateScheme_eq, crateScheme_eq]
  exact congrArg (fun api => Bridge.SlhDsa.Api.scheme api _ _ ctx)
    Bridge.Unchecked.uncheckedApi_shake_128f_eq

example (ctx : SLHDSA.Security.PureContext) :
    crateScheme .SLHDSA_SHAKE_192s (by decide)
        fips205.unchecked.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify ctx =
      crateScheme .SLHDSA_SHAKE_192s (by decide)
        fips205.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify ctx := by
  rw [crateScheme_eq, crateScheme_eq]
  exact congrArg (fun api => Bridge.SlhDsa.Api.scheme api _ _ ctx)
    Bridge.Unchecked.uncheckedApi_shake_192s_eq

example (ctx : SLHDSA.Security.PureContext) :
    crateScheme .SLHDSA_SHAKE_192f (by decide)
        fips205.unchecked.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify ctx =
      crateScheme .SLHDSA_SHAKE_192f (by decide)
        fips205.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify ctx := by
  rw [crateScheme_eq, crateScheme_eq]
  exact congrArg (fun api => Bridge.SlhDsa.Api.scheme api _ _ ctx)
    Bridge.Unchecked.uncheckedApi_shake_192f_eq

example (ctx : SLHDSA.Security.PureContext) :
    crateScheme .SLHDSA_SHAKE_256s (by decide)
        fips205.unchecked.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify ctx =
      crateScheme .SLHDSA_SHAKE_256s (by decide)
        fips205.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify ctx := by
  rw [crateScheme_eq, crateScheme_eq]
  exact congrArg (fun api => Bridge.SlhDsa.Api.scheme api _ _ ctx)
    Bridge.Unchecked.uncheckedApi_shake_256s_eq

example (ctx : SLHDSA.Security.PureContext) :
    crateScheme .SLHDSA_SHAKE_256f (by decide)
        fips205.unchecked.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify ctx =
      crateScheme .SLHDSA_SHAKE_256f (by decide)
        fips205.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify ctx := by
  rw [crateScheme_eq, crateScheme_eq]
  exact congrArg (fun api => Bridge.SlhDsa.Api.scheme api _ _ ctx)
    Bridge.Unchecked.uncheckedApi_shake_256f_eq

-- The same for the SHA-2 sets, on messages of fewer than `2 ^ 59 - 257` bytes: the release build's
-- public functions make the scheme of the unforgeability statements above.
example (ctx : SLHDSA.Security.PureContext) :
    crateSchemeShort .SLHDSA_SHA2_128s (by decide)
        fips205.unchecked.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify ctx =
      crateSchemeShort .SLHDSA_SHA2_128s (by decide)
        fips205.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify ctx := by
  rw [crateSchemeShort_eq, crateSchemeShort_eq]
  exact Bridge.Unchecked.uncheckedScheme_sha2_128s_eq ctx

example (ctx : SLHDSA.Security.PureContext) :
    crateSchemeShort .SLHDSA_SHA2_128f (by decide)
        fips205.unchecked.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify ctx =
      crateSchemeShort .SLHDSA_SHA2_128f (by decide)
        fips205.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify ctx := by
  rw [crateSchemeShort_eq, crateSchemeShort_eq]
  exact Bridge.Unchecked.uncheckedScheme_sha2_128f_eq ctx

example (ctx : SLHDSA.Security.PureContext) :
    crateSchemeShort .SLHDSA_SHA2_192s (by decide)
        fips205.unchecked.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify ctx =
      crateSchemeShort .SLHDSA_SHA2_192s (by decide)
        fips205.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify ctx := by
  rw [crateSchemeShort_eq, crateSchemeShort_eq]
  exact Bridge.Unchecked.uncheckedScheme_sha2_192s_eq ctx

example (ctx : SLHDSA.Security.PureContext) :
    crateSchemeShort .SLHDSA_SHA2_192f (by decide)
        fips205.unchecked.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify ctx =
      crateSchemeShort .SLHDSA_SHA2_192f (by decide)
        fips205.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
        fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify ctx := by
  rw [crateSchemeShort_eq, crateSchemeShort_eq]
  exact Bridge.Unchecked.uncheckedScheme_sha2_192f_eq ctx

example (ctx : SLHDSA.Security.PureContext) :
    crateSchemeShort .SLHDSA_SHA2_256s (by decide)
        fips205.unchecked.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify ctx =
      crateSchemeShort .SLHDSA_SHA2_256s (by decide)
        fips205.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify ctx := by
  rw [crateSchemeShort_eq, crateSchemeShort_eq]
  exact Bridge.Unchecked.uncheckedScheme_sha2_256s_eq ctx

example (ctx : SLHDSA.Security.PureContext) :
    crateSchemeShort .SLHDSA_SHA2_256f (by decide)
        fips205.unchecked.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.unchecked.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify ctx =
      crateSchemeShort .SLHDSA_SHA2_256f (by decide)
        fips205.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
        fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
        (fun key rng message context hedged =>
          fips205.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
            Bridge.SlhDsa.streamRng key rng message context hedged)
        fips205.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify ctx := by
  rw [crateSchemeShort_eq, crateSchemeShort_eq]
  exact Bridge.Unchecked.uncheckedScheme_sha2_256f_eq ctx

section AssaySlhDsa

/-! ### assay-slhdsa

The functions `slhKeygen`, `slhSign`, `slhVerify`, `slhHashSign` and `slhHashVerify`, which the
statements above equate with the crate's, are those of Assay's public model of SLH-DSA at every
parameter set. -/

-- Key generation, on seeds of `n` bytes.
example (set : SLHDSA.FipsParameterSet) (skSeed skPrf pkSeed : List UInt8)
    (h₁ : skSeed.length = set.params.n) (h₂ : skPrf.length = set.params.n)
    (h₃ : pkSeed.length = set.params.n) :
    slhKeygen set skSeed skPrf pkSeed = some (_root_.SlhDsa.keygen set skSeed skPrf pkSeed) :=
  (slhKeygen_eq ..).trans (Bridge.SlhDsa.modelKeygen_eq set _ _ _ h₁ h₂ h₃)

-- Signing a message, deterministic or with a randomizer of `n` bytes.
example (set : SLHDSA.FipsParameterSet) (sk message context : List UInt8)
    (rnd : Option (List UInt8)) (h : ∀ r ∈ rnd, r.length = set.params.n) :
    slhSign set sk message context rnd =
      (_root_.SlhDsa.sign set (.pure context) sk message rnd).toOption :=
  slhSign_eq ▸ Bridge.SlhDsa.modelSign_eq set _ _ _ _ h

-- Verifying a message.
example (set : SLHDSA.FipsParameterSet) (pk message signature context : List UInt8) :
    slhVerify set pk message signature context =
      _root_.SlhDsa.verify set (.pure context) pk message signature :=
  slhVerify_eq ▸ Bridge.SlhDsa.modelVerify_eq set _ _ _ _

-- Signing the digest of a message.
example (set : SLHDSA.FipsParameterSet) (a : SLHDSA.Concrete.Prehash.Algorithm)
    (sk message context : List UInt8) (rnd : Option (List UInt8))
    (h : ∀ r ∈ rnd, r.length = set.params.n) :
    slhHashSign set a sk message context rnd =
      (_root_.SlhDsa.sign set (.prehash a context) sk message rnd).toOption :=
  (slhHashSign_eq set a _ _ _ _ rfl rfl).symm.trans
    (Bridge.SlhDsa.modelSignDigest_eq_sign set a _ _ _ _ h)

-- Verifying the digest of a message.
example (set : SLHDSA.FipsParameterSet) (a : SLHDSA.Concrete.Prehash.Algorithm)
    (pk message signature context : List UInt8) :
    slhHashVerify set a pk message signature context =
      _root_.SlhDsa.verify set (.prehash a context) pk message signature :=
  (slhHashVerify_eq set a _ _ _ _ rfl rfl).symm.trans
    (Bridge.SlhDsa.modelVerifyDigest_eq_verify set a _ _ _ _)

-- `fips205` 0.5.0 with our changes accepts what it signs, here in the release build of
-- SLH-DSA-SHAKE-128s: on every three seeds, message and context of at most 255 bytes, with or
-- without a randomizer.
example (skSeed skPrf pkSeed : Array U8 16#usize) (message context : Slice U8)
    (hc : context.val.length ≤ 255) {G : Type} (inst : fips205.rand_core_1.CryptoRngCore G)
    {rng rng' : G} {hedged : Bool} {rnd : Option (List UInt8)}
    (hrnd : Randomizer inst 16 rng hedged rnd rng') :
    ∃ keyP keyS pk key signature,
      fips205.unchecked.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
        skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
        keyP = ok pk ∧
      fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
        pk = ok (.Ok key) ∧
      fips205.unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
        inst keyS rng message context hedged = ok (.Ok signature, rng') ∧
      fips205.unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify
        key message signature context = ok true :=
  Bridge.Unchecked.unchecked_isAssayModel_shake_128s.verify_sign skSeed skPrf pkSeed message context
    trivial hc inst hrnd

end AssaySlhDsa

section LeanBoot

/-! ### Lean-sha256 and lean-boot

The SHA-256 that Odo and lean-boot link (Lean-sha256) and lean-boot's check of an
SLH-DSA-SHA2-128s signature are written apart from VCVio. These statements say that their
specifications are VCVio's functions, and that VCVio's bound on forging a signature holds for a
random-oracle scheme whose verification is lean-boot's specification. -/

-- Lean-sha256's specification of SHA-256 is VCVio's SHA-256.
example (message : List UInt8) :
    (VCVio.Algorithms.Sha2.sha256 ⟨message.toArray⟩).data.toList =
      (LeanSha256.Spec.digest message).bytes :=
  Bridge.Sha2.sha256_eq_digest message

-- lean-boot's specification of SLH-DSA-SHA2-128s verification, on a message that carries a pure
-- context of at most 255 bytes, is FIPS 205's `slh_verify` in VCVio's model.
example (key signature message context : List UInt8) (hc : context.length ≤ 255) :
    LeanBoot.Spec.SlhDsa.verify key signature ([0, UInt8.ofNat context.length] ++ context ++ message) =
      slhVerify .SLHDSA_SHA2_128s key message signature context :=
  slhVerify_eq ▸ Bridge.SlhDsa.LeanBoot.leanBoot_verify_message_eq key signature message context hc

-- The random-oracle scheme for SLH-DSA-SHA2-128s in FIPS 205's formats verifies, with every query
-- answered by VCVio's SHA-256 and SHA-512, exactly as lean-boot's specification does; and VCVio's
-- bound on the strong unforgeability advantage holds for it. That the bound carries over to SHA-256
-- itself is the random-oracle heuristic, which no theorem proves.
example (ctx : SLHDSA.Security.PureContext)
    (adv : SignatureAlg.StrongUnforgeableAdversary (Bridge.SlhDsa.LeanBoot.romScheme ctx)) {qh qs : ℕ}
    (hadv : adv.RomQueryBound qh qs) :
    (∀ key message signature,
      ((Bridge.SlhDsa.LeanBoot.romScheme ctx).map
          (simulateQ' (OracleComp.unifFwdAnswerImpl SLHDSA.Security.sha2Answer))).verify key message
          signature =
        pure (LeanBoot.Spec.SlhDsa.verify key signature (ctx.encode message))) ∧
    SignatureAlg.strongUnforgeableAdvantage SLHDSA.Security.sha2Runtime adv ≤
      SLHDSA.Security.securityBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.validatedParams.params
          (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.validatedParams.params.n) 2 1 qh qs +
        SLHDSA.Security.sha2BadBound SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.validatedParams qh qs +
        3 / (256 ^ SLHDSA.FipsParameterSet.SLHDSA_SHA2_128s.validatedParams.params.n : ℕ) :=
  Bridge.SlhDsa.LeanBoot.leanBoot_unforgeable ctx adv hadv

end LeanBoot
