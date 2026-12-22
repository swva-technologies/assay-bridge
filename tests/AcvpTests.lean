import Assay.Kat.Acvp
import Translated.Fips205.Funs
import VCVio.Algorithms.Sha2

/-!
# NIST's ACVP vectors on the translated SLH-DSA

Runs the Lean translation of the crate `fips205` on the SLH-DSA vector sets of NIST's
ACVP-Server, fetched by `scripts/fetch_vectors.sh`, for the twelve parameter sets:

* key generation from the three seeds, comparing the serialized keys;
* signing with a serialized private key, comparing every byte of the signature. A randomized
  test passes the vector's randomness as the random number generator's output. A deterministic
  test passes a generator that fails, so a draw would be noticed;
* verification, comparing the verdict. Rust's type system refuses a signature of the wrong
  length before the crate sees it, so for those the verdict here is "invalid" without a call.

The `external` groups go through the crate's public functions, for pure and pre-hashed messages;
VCVio's hash functions compute the message digests. The `internal` groups sign and verify a
message without a context, which the crate offers only behind a feature for testing: they go
through the function that all public ones call. A translated function that panics or diverges
fails its test.

By default the tests are a sample that finishes in minutes: every verification test, the first
key-generation test of each parameter set, the first signing test of each group with a fast
parameter set, and one signing test each with SHAKE-128s and SHA2-128s. `--full` runs every test,
which takes hours.
The groups are checked in parallel.

Usage: `lake exe acvp_tests [--full] [SET]...`, where a `SET` is `SHAKE-128s`, `SHA2-128f` and so
on; without one, all twelve.
-/

open Aeneas Aeneas.Std VCVio.Algorithms Assay.Kat Assay.Kat.Acvp

/-! ## Bytes -/

/-- The bytes of `b`, as a list of the translation's bytes. -/
def toBytes (b : ByteArray) : List U8 := b.data.toList.map fun x => ⟨x.toBitVec⟩

/-- `b` as a slice of the translation; an error if it is too long for one. -/
def toSlice (b : ByteArray) : IO (Slice U8) :=
  if h : (toBytes b).length ≤ Usize.max then pure (Slice.from _ h)
  else throw (IO.userError "a byte string is too long for a slice")

/-- `b` as an array of `n` bytes of the translation, if it has that length. -/
def toArray? (n : Usize) (b : ByteArray) : Option (Array U8 n) :=
  if h : (toBytes b).length = n.val then some (Array.from _ h) else none

/-- `b` as an array of `n` bytes of the translation; an error if it has another length. -/
def toArray (n : Usize) (b : ByteArray) : IO (Array U8 n) :=
  match toArray? n b with
  | some a => pure a
  | none => throw (IO.userError s!"expected {n.val} bytes, not {b.size}")

/-- The bytes of an array of the translation. -/
def ofArray {n : Usize} (a : Array U8 n) : ByteArray :=
  ⟨(a.val.map fun x => ⟨x.bv⟩).toArray⟩

/-- The value of a translated computation; an error if it panics or diverges. -/
def eval {α : Type} (r : Aeneas.Std.Result α) : IO α :=
  match r.match with
  | .ok a => pure a
  | .vis _ _ => throw (IO.userError "the translation panics")
  | .div => throw (IO.userError "the translation diverges")

/-- The value of a translated computation that returns a Rust `Result`. -/
def evalOk {α : Type} (r : Aeneas.Std.Result (core.result.Result α Str)) : IO α := do
  match ← eval r with
  | .Ok a => pure a
  | .Err _ => throw (IO.userError "the translation returns an error")

/-! ## Randomness -/

/-- A random number generator with one answer to give: a request for exactly those bytes gets
them, and any other request fails. -/
def oneAnswer : fips205.rand_core.CryptoRngCore ByteArray where
  CryptoRngInst := ⟨⟩
  RngCoreInst :=
    { next_u32 := fun _ => .fail .panic
      next_u64 := fun _ => .fail .panic
      fill_bytes := fun _ _ => .fail .panic
      try_fill_bytes := fun answer out =>
        if h : answer.size ≠ 0 ∧ (toBytes answer).length = out.val.length then
          .ok (.Ok (), .empty, Slice.from (toBytes answer) (h.2 ▸ out.property))
        else .ok (.Err (), answer, out) }

/-! ## Parameter sets -/

/-- The translated functions of one parameter set, on byte strings. -/
structure ParameterSet where
  /-- The name in NIST's files. -/
  nistName : String
  /-- The serialized public and private key from `SK.seed`, `SK.prf` and `PK.seed`. -/
  keyGen : (skSeed skPrf pkSeed : ByteArray) → IO (ByteArray × ByteArray)
  /-- `slh_sign`, from the private key, the randomness (empty for none), the message and the
  context. -/
  sign : (sk random msg ctx : ByteArray) → IO ByteArray
  /-- `hash_slh_sign`, with the digest and the identifier of its hash function. -/
  hashSign : (sk random digest oid ctx : ByteArray) → IO ByteArray
  /-- `slh_sign_internal`, with the randomizer `opt_rand`; `PK.seed` if that is empty. -/
  signInternal : (sk random msg : ByteArray) → IO ByteArray
  /-- `slh_verify`. -/
  verify : (pk msg sig ctx : ByteArray) → IO Bool
  /-- `hash_slh_verify`. -/
  hashVerify : (pk digest oid sig ctx : ByteArray) → IO Bool
  /-- `slh_verify_internal`. -/
  verifyInternal : (pk msg sig : ByteArray) → IO Bool

/-- `parameter_set% "shake" "128s" n sig a d h hp k len m`: the functions of
`fips205::slh_dsa_shake_128s`, found by their generated names, with `n`, the signature's length
and the other constants of that module. -/
macro "parameter_set%" family:str set:str n:num sig:num a:num d:num h:num hp:num k:num len:num m:num :
    term => do
  let module := s!"slh_dsa_{family.getString}_{set.getString}"
  let fn (parts : List String) : Lean.Ident :=
    Lean.mkIdent (parts.foldl Lean.Name.str (.str (.str .anonymous "fips205") module))
  let pkLen := 2 * n.getNat
  let skLen := 4 * n.getNat
  let array (len : Nat) := s!"ArrayU8{len}"
  let keys := s!"Fips205TraitsSerDes"
  let signer := ["PrivateKey", "Insts", s!"Fips205TraitsSigner{array sig.getNat}PublicKey"]
  let verifier := ["PublicKey", "Insts", s!"Fips205TraitsVerifier{array sig.getNat}"]
  let publicKey := ["PublicKey", "Insts", keys ++ array pkLen]
  let privateKey := ["PrivateKey", "Insts", keys ++ array skLen]
  let suite := fn ["HashSuite", "Insts",
    s!"Fips205HashersHashers{k.getNat}{len.getNat}{m.getNat}{n.getNat}"]
  let pkLit := Lean.Syntax.mkNatLit pkLen
  let skLit := Lean.Syntax.mkNatLit skLen
  let nistName :=
    Lean.Syntax.mkStrLit s!"SLH-DSA-{family.getString.toUpper}-{set.getString}"
  `({ nistName := $nistName
      keyGen := fun skSeed skPrf pkSeed => do
        let (pk, sk) ← eval ($(fn ["KG", "Insts", "Fips205TraitsKeyGenPublicKeyPrivateKey",
          "keygen_from_seed"]) (← toArray $n#usize skSeed) (← toArray $n#usize skPrf)
          (← toArray $n#usize pkSeed))
        let pk' ← eval ($(fn (signer ++ ["get_public_key"])) sk)
        let pkBytes := ofArray (← eval ($(fn (publicKey ++ ["into_bytes"])) pk))
        let pkBytes' := ofArray (← eval ($(fn (publicKey ++ ["into_bytes"])) pk'))
        check (pkBytes == pkBytes') "the private key holds another public key"
        return (pkBytes, ofArray (← eval ($(fn (privateKey ++ ["into_bytes"])) sk)))
      sign := fun sk random msg ctx => do
        let sk ← evalOk ($(fn (privateKey ++ ["try_from_bytes"])) (← toArray $skLit#usize sk))
        let (sig, _) ← eval ($(fn (signer ++ ["try_sign_with_rng"])) oneAnswer sk random
          (← toSlice msg) (← toSlice ctx) (random.size != 0))
        return ofArray (← evalOk (.ok sig))
      hashSign := fun sk random digest oid ctx => do
        let sk ← evalOk ($(fn (privateKey ++ ["try_from_bytes"])) (← toArray $skLit#usize sk))
        let (sig, _) ← eval ($(fn (signer ++ ["try_hash_sign_with_rng"])) oneAnswer sk random
          (← toSlice digest) (← toSlice ctx) (← toSlice oid) (random.size != 0))
        return ofArray (← evalOk (.ok sig))
      signInternal := fun sk random msg => do
        let sk ← evalOk ($(fn (privateKey ++ ["try_from_bytes"])) (← toArray $skLit#usize sk))
        let random ← if random.size = 0 then pure sk.pk_seed else toArray $n#usize random
        let sig ← evalOk (fips205.slh.slh_sign_internal $a#usize $d#usize $h#usize $hp#usize
          $suite $(fn ["HASHERS"]) (Array.to_slice (Array.make 1#usize [← toSlice msg])) sk
          random)
        return ofArray (← eval (fips205.helpers.SlhDsaSig.serialize $sig#usize sig))
      verify := fun pk msg sig ctx => do
        let some sig := toArray? $sig#usize sig | return false
        let pk ← evalOk ($(fn (publicKey ++ ["try_from_bytes"])) (← toArray $pkLit#usize pk))
        eval ($(fn (verifier ++ ["verify"])) pk (← toSlice msg) sig (← toSlice ctx))
      hashVerify := fun pk digest oid sig ctx => do
        let some sig := toArray? $sig#usize sig | return false
        let pk ← evalOk ($(fn (publicKey ++ ["try_from_bytes"])) (← toArray $pkLit#usize pk))
        eval ($(fn (verifier ++ ["hash_verify"])) pk (← toSlice digest) sig (← toSlice ctx)
          (← toSlice oid))
      verifyInternal := fun pk msg sig => do
        let some sig := toArray? $sig#usize sig | return false
        let pk ← evalOk ($(fn (publicKey ++ ["try_from_bytes"])) (← toArray $pkLit#usize pk))
        let sig ← eval (fips205.helpers.SlhDsaSig.deserialize $a#usize $d#usize $hp#usize
          $k#usize $len#usize $n#usize (Array.to_slice sig))
        eval (fips205.slh.slh_verify_internal $h#usize $suite $(fn ["HASHERS"])
          (Array.to_slice (Array.make 1#usize [← toSlice msg])) sig pk)
      : ParameterSet })

/-- The parameter sets of FIPS 205, Table 2. -/
def parameterSets : List ParameterSet := [
  parameter_set% "shake" "128s" 16 7856 12 7 63 9 14 35 30,
  parameter_set% "shake" "128f" 16 17088 6 22 66 3 33 35 34,
  parameter_set% "shake" "192s" 24 16224 14 7 63 9 17 51 39,
  parameter_set% "shake" "192f" 24 35664 8 22 66 3 33 51 42,
  parameter_set% "shake" "256s" 32 29792 14 8 64 8 22 67 47,
  parameter_set% "shake" "256f" 32 49856 9 17 68 4 35 67 49,
  parameter_set% "sha2" "128s" 16 7856 12 7 63 9 14 35 30,
  parameter_set% "sha2" "128f" 16 17088 6 22 66 3 33 35 34,
  parameter_set% "sha2" "192s" 24 16224 14 7 63 9 17 51 39,
  parameter_set% "sha2" "192f" 24 35664 8 22 66 3 33 51 42,
  parameter_set% "sha2" "256s" 32 29792 14 8 64 8 22 67 47,
  parameter_set% "sha2" "256f" 32 49856 9 17 68 4 35 67 49]

/-! ## The vector sets -/

/-- The parameter set of a test. -/
def parameterSet (t : Test) : IO ParameterSet := do
  let set ← t.str "parameterSet"
  match parameterSets.find? (·.nistName == set) with
  | some p => pure p
  | none => throw (IO.userError s!"{t.label}: {set} is not translated")

/-- The digest of the test's message by its hash function, and that function's object identifier
in DER: `2.16.840.1.101.3.4.2.x`, where NIST's registry gives `x`. -/
def digest (t : Test) : IO (ByteArray × ByteArray) := do
  let msg ← t.bytes "message"
  let hash ← t.str "hashAlg"
  let some (digest, last) := (match hash with
      | "SHA2-256" => some (Sha2.sha256 msg, 1)
      | "SHA2-384" => some (Sha2.sha384 msg, 2)
      | "SHA2-512" => some (Sha2.sha512 msg, 3)
      | "SHA2-224" => some (Sha2.sha224 msg, 4)
      | "SHA2-512/224" => some (Sha2.sha512Trunc224 msg, 5)
      | "SHA2-512/256" => some (Sha2.sha512Trunc256 msg, 6)
      | "SHA3-224" => some (Keccak.sha3Digest224 msg, 7)
      | "SHA3-256" => some (Keccak.sha3Digest256 msg, 8)
      | "SHA3-384" => some (Keccak.sha3Digest384 msg, 9)
      | "SHA3-512" => some (Keccak.sha3Digest512 msg, 10)
      | "SHAKE-128" => some (Keccak.shake128 msg 32, 11)
      | "SHAKE-256" => some (Keccak.shake256 msg 64, 12)
      | _ => none : Option (ByteArray × UInt8))
    | throw (IO.userError s!"{t.label}: unknown hash function {hash}")
  return (digest, ⟨#[0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, last]⟩)

/-- Fail unless a computed byte string is the expected field of the test. -/
def expect (t : Test) (field : String) (computed : ByteArray) : IO Unit := do
  check (computed == (← t.bytes field)) s!"{t.label}: wrong {field}"

/-- Run `action`, naming the test in any error. -/
def inTest {α : Type} (t : Test) (action : IO α) : IO α :=
  try action catch e => throw (IO.userError s!"{t.label}: {e}")

/-- Check a key-generation test. -/
def checkKeyGen (t : Test) : IO Unit := do
  let p ← parameterSet t
  let (pk, sk) ← inTest t <| do
    p.keyGen (← t.bytes "skSeed") (← t.bytes "skPrf") (← t.bytes "pkSeed")
  expect t "pk" pk
  expect t "sk" sk

/-- Check a signing test. -/
def checkSigGen (t : Test) : IO Unit := do
  let p ← parameterSet t
  let sk ← t.bytes "sk"
  let random ← if ← t.bool "deterministic" then pure .empty else t.bytes "additionalRandomness"
  let sig ← match ← t.str "signatureInterface", ← t.str "preHash" with
    | "external", "pure" => inTest t <| do
      p.sign sk random (← t.bytes "message") (← t.bytes "context")
    | "external", "preHash" => inTest t <| do
      let (digest, oid) ← digest t
      p.hashSign sk random digest oid (← t.bytes "context")
    | "internal", "none" => inTest t <| do
      p.signInternal sk random (← t.bytes "message")
    | i, h => throw (IO.userError s!"{t.label}: unknown kind of test {i} {h}")
  expect t "signature" sig

/-- Check a verification test. -/
def checkSigVer (t : Test) : IO Unit := do
  let p ← parameterSet t
  let pk ← t.bytes "pk"
  let sig ← t.bytes "signature"
  let verdict ← match ← t.str "signatureInterface", ← t.str "preHash" with
    | "external", "pure" => inTest t <| do
      p.verify pk (← t.bytes "message") sig (← t.bytes "context")
    | "external", "preHash" => inTest t <| do
      let (digest, oid) ← digest t
      p.hashVerify pk digest oid sig (← t.bytes "context")
    | "internal", "none" => inTest t <| do
      p.verifyInternal pk (← t.bytes "message") sig
    | i, h => throw (IO.userError s!"{t.label}: unknown kind of test {i} {h}")
  check (verdict == (← t.bool "testPassed")) s!"{t.label}: the verdict is {verdict}"

/-- A vector set of NIST's ACVP-Server, with the number of its tests. A group plays the part of
the parameter set, so that each group can be selected and counted by itself. -/
def vectorSet (mode : String) (expectedTests : Nat) (run : Test → IO Unit) : Check :=
  { file := s!"SLH-DSA-{mode}-FIPS205", algorithm := "SLH-DSA", mode, revision := "FIPS205"
    expectedTests, paramSet := fun t => pure (toString t.tgId), run }

/-- NIST's three vector sets, each with the number of tests per group in the default sample.
Signing takes a minute or more with the small parameter sets, whose names end in `s`, so of those
groups the sample has two: deterministic signing of a pure message with SHAKE-128s and with
SHA2-128s. -/
def vectorSets : List (Check × (Test → IO Nat)) := [
  (vectorSet "keyGen" 120 checkKeyGen, fun _ => pure 1),
  (vectorSet "sigVer" 504 checkSigVer, fun _ => pure 1000),
  (vectorSet "sigGen" 624 checkSigGen, fun t => do
    let set ← t.str "parameterSet"
    let first := (set == "SLH-DSA-SHAKE-128s" || set == "SLH-DSA-SHA2-128s") &&
      (← t.bool "deterministic") &&
      (← t.str "preHash") == "pure"
    return if set.endsWith "f" || first then 1 else 0)]

/-- Check the groups of the given parameter sets in parallel, in full or the default sample. -/
def main (args : List String) : IO Unit := do
  let full := args.contains "--full"
  let names := (args.filter (· != "--full")).map ("SLH-DSA-" ++ ·)
  let known := parameterSets.map (·.nistName)
  for set in names do
    check (known.contains set) s!"unknown parameter set {set}\n\
      usage: acvp_tests [--full] [SHAKE-128s|SHA2-128f|...]..."
  let selected := if names.isEmpty then known else names
  let start ← IO.monoMsNow
  let mut jobs := #[]
  for (c, sample) in vectorSets do
    let vectors ← VectorSet.load "kat/acvp" c.file
    let mut group := 0
    for t in vectors.tests do
      if t.tgId == group then continue
      group := t.tgId
      let set ← t.str "parameterSet"
      let count ← if full then pure 1000 else sample t
      if selected.contains set && count != 0 then
        let config : Config :=
          { dir := "kat/acvp", testsPerGroup := count, «only» := [toString group] }
        jobs := jobs.push (s!"{c.mode} group {group}, {set}",
          ← IO.asTask (checkVectorSet config c vectors))
  let mut total := 0
  for (what, job) in jobs do
    let counts ← IO.ofExcept (← IO.wait job)
    let n := counts.foldl (· + ·.2) 0
    check (n != 0) s!"{what}: no tests"
    total := total + n
    IO.println s!"{what}: {n} tests match (after {((← IO.monoMsNow) - start) / 1000} s)"
    (← IO.getStdout).flush
  IO.println s!"all {total} tests match"
