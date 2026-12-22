import Bridge

/-!
# Headline statement freeze

Each `example` below restates a headline theorem and proves it by the theorem itself.
Propositions are written out in full, without this repository's own definitions, so that
weakening one of those also breaks this file. If a pull request changes what a headline theorem
claims, this file stops compiling, and the edit to it is where reviewers see the change of claim.
Run with `lake env lean scripts/HeadlineStatements.lean` (CI does).

In the status vocabulary of `docs/API_SURFACE.md`, the theorems about `libcrux-sha3` are **Proved**
and those about `fips205` are **Proved for modelled SHAKE256**. None has a hypothesis beyond its
arguments.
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
