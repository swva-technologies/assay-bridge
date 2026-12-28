import Assay.Kat.Acvp
import Bridge.MlDsa.Model
import Translated.LibcruxMlDsa.Funs
import Translated.LibcruxMlDsa.Unchecked

/-!
# NIST's ACVP vectors on the translated ML-DSA and on the model

Runs three implementations of ML-DSA on the vector sets of NIST's ACVP-Server, fetched by
`scripts/fetch_vectors.sh`, for the three parameter sets:

* the Lean translation of the crate `libcrux-ml-dsa`, built with overflow checks and debug
  assertions;
* its translation built without them;
* the model that the translation is to be proved equal to, `Bridge.MlDsa`.

The tests are key generation from the seed, and signing and verification through the internal
interface (FIPS 204, Algorithms 7 and 8), the external one with a context (Algorithms 2 and 3), and
HashML-DSA with SHAKE128 (Algorithms 4 and 5). Signing is deterministic or with the vector's
randomness. Every byte of the keys and signatures is compared, and every verdict. The translated
code runs with its own translated hash functions. A translated function that panics or diverges
fails its test.

The crate does not take the message representative `μ` from outside, nor pre-hash with another
function than SHAKE128, so the tests of those are skipped, for every implementation, and counted.

The three implementations are then compared with each other on random inputs: keys from a random
seed, a signature of a random message with a random context, and its verification, also with a
byte of the signature changed.

The model's samplers read at most `samplerBytes` bytes of SHAKE output each, and a test for which
they are too few fails; that would be reported, not passed over.

Usage: `lake exe mldsa_tests [SET]...`, where a `SET` is `44`, `65` or `87`; without one, all.
-/

open Aeneas Aeneas.Std Assay.Kat Assay.Kat.Acvp

/-! ## Bytes -/

/-- The bytes of `b`, as a list of the translation's bytes. -/
def toBytes (b : ByteArray) : List U8 := b.data.toList.map fun x => ⟨x.toBitVec⟩

/-- `b` as an array of `n` bytes of the translation; an error if it has another length. -/
def toArray (n : Usize) (b : ByteArray) : IO (Array U8 n) :=
  if h : (toBytes b).length = n.val then pure (Array.from _ h)
  else throw (IO.userError s!"expected {n.val} bytes, not {b.size}")

/-- `b` as a slice of the translation; an error if it is too long for one. -/
def toSlice (b : ByteArray) : IO (Slice U8) :=
  if h : (toBytes b).length ≤ Usize.max then pure (Slice.from _ h)
  else throw (IO.userError "a byte string is too long for a slice")

/-- The bytes of an array of the translation. -/
def ofArray {n : Usize} (a : Array U8 n) : ByteArray :=
  ⟨(a.val.map fun x => ⟨x.bv⟩).toArray⟩

/-- The value of a translated computation; an error if it panics or diverges. -/
def eval {α : Type} (r : Aeneas.Std.Result α) : IO α :=
  match r.match with
  | .ok a => pure a
  | .vis _ _ => throw (IO.userError "the translation panics")
  | .div => throw (IO.userError "the translation diverges")

/-- `b` as `n` bytes of the model; an error if it has another length. -/
def toVector (n : Nat) (b : ByteArray) : IO (MLDSA.Bytes n) := do
  check (b.size == n) s!"expected {n} bytes, not {b.size}"
  return MLDSA.Concrete.byteArrayToVector b 0 n

/-! ## Implementations -/

/-- How a message is signed: FIPS 204's internal interface, the external one with a context, or
HashML-DSA with SHAKE128 and a context. -/
inductive Interface where
  | internal
  | pure (ctx : ByteArray)
  | preHash (ctx : ByteArray)

/-- One implementation of one parameter set, on byte strings. -/
structure Implementation where
  /-- Which one, for the output. -/
  kind : String
  /-- The parameter set's name in NIST's files. -/
  setName : String
  /-- The public and the secret key from the seed. -/
  keygen : (seed : ByteArray) → IO (ByteArray × ByteArray)
  /-- The signature of a message with the randomness `rnd`; `none` for an error. -/
  sign : (sk msg : ByteArray) → Interface → (rnd : ByteArray) → IO (Option ByteArray)
  /-- The verdict on a signature. -/
  verify : (pk msg : ByteArray) → Interface → (sig : ByteArray) → IO Bool

/-- `translated% 44 pk sk sig`: the functions of `libcrux_ml_dsa::ml_dsa_44::portable` in both
translations, with the lengths of the keys and of a signature. -/
macro "translated%" set:num pk:num sk:num sig:num : term => do
  let module := s!"ml_dsa_{set.getNat}"
  let setName := Lean.Syntax.mkStrLit s!"ML-DSA-{set.getNat}"
  let build (kind : String) (crate : Lean.Name) : Lean.MacroM Lean.Term := do
    let fn (f : String) := Lean.mkIdent (.str (.str (.str crate module) "portable") f)
    `({ kind := $(Lean.Syntax.mkStrLit kind)
        setName := $setName
        keygen := fun seed => do
          let keys ← eval ($(fn "generate_key_pair") (← toArray 32#usize seed))
          return (ofArray keys.verification_key.value, ofArray keys.signing_key.value)
        sign := fun sk msg iface rnd => do
          let sk := ⟨← toArray $sk#usize sk⟩
          let msg ← toSlice msg
          let rnd ← toArray 32#usize rnd
          let result ← match iface with
            | .internal => eval ($(fn "sign_internal") sk msg rnd)
            | .pure ctx => do eval ($(fn "sign") sk msg (← toSlice ctx) rnd)
            | .preHash ctx => do eval ($(fn "sign_pre_hashed_shake128") sk msg (← toSlice ctx) rnd)
          return match result with
            | .Ok sig => some (ofArray sig.value)
            | .Err _ => none
        verify := fun pk msg iface sig => do
          let pk := ⟨← toArray $pk#usize pk⟩
          let msg ← toSlice msg
          let sig := ⟨← toArray $sig#usize sig⟩
          let result ← match iface with
            | .internal => eval ($(fn "verify_internal") pk msg sig)
            | .pure ctx => do eval ($(fn "verify") pk msg (← toSlice ctx) sig)
            | .preHash ctx => do eval ($(fn "verify_pre_hashed_shake128") pk msg (← toSlice ctx) sig)
          return match result with
            | .Ok () => true
            | .Err _ => false : Implementation })
  let checked ← build "translation with overflow checks" `libcrux_ml_dsa
  let unchecked ← build "translation without them" `libcrux_ml_dsa.unchecked
  `([$checked, $unchecked])

/-- The number of bytes of SHAKE output that each sampler of the model reads at most: eight blocks
of SHAKE128 and nearly ten of SHAKE256, where a sampler needs about five on average. -/
def samplerBytes : Nat := 1344

/-- The model of a parameter set, with samplers that read at most `samplerBytes` bytes. Each run
first checks that they are enough, so that by `Bridge.MlDsa.keygen_within` and
`Bridge.MlDsa.verify_within` the run computes FIPS 204's unbounded algorithms. -/
def model (setName : String) (p : MLDSA.Params) : Implementation :=
  let s := Bridge.MlDsa.within samplerBytes
  let format (iface : Interface) (msg : ByteArray) : Option (List MLDSA.Byte) :=
    match iface with
    | .internal => some msg.data.toList
    | .pure ctx => Bridge.MlDsa.formatPure ctx msg
    | .preHash ctx => Bridge.MlDsa.formatPreHashShake128 ctx msg
  let enough (ok : Bool) : IO Unit := check ok s!"{samplerBytes} bytes are too few for a sampler"
  { kind := "model"
    setName
    keygen := fun seed => do
      let seed ← toVector 32 seed
      enough (Bridge.MlDsa.keygenWithin p samplerBytes seed)
      return Bridge.MlDsa.keygen s p seed
    sign := fun sk msg iface rnd => do
      let rnd ← toVector 32 rnd
      match format iface msg with
      | none => return none
      | some m =>
        enough (Bridge.MlDsa.signWithin p samplerBytes sk m rnd)
        return Bridge.MlDsa.signInternal s p sk m rnd
    verify := fun pk msg iface sig => do
      match format iface msg with
      | none => return false
      | some m =>
        enough (Bridge.MlDsa.verifyWithin p samplerBytes pk sig)
        return Bridge.MlDsa.verifyInternal s p pk m sig }

/-- The implementations of the three parameter sets. -/
def implementations : List Implementation :=
  translated% 44 1312 2560 2420 ++ [model "ML-DSA-44" MLDSA.mldsa44] ++
  translated% 65 1952 4032 3309 ++ [model "ML-DSA-65" MLDSA.mldsa65] ++
  translated% 87 2592 4896 4627 ++ [model "ML-DSA-87" MLDSA.mldsa87]

/-! ## NIST's vector sets -/

/-- Fail unless a computed byte string is the expected field of the test. -/
def expect (t : Test) (field : String) (computed : ByteArray) : IO Unit := do
  check (computed == (← t.bytes field)) s!"{t.label}: wrong {field}"

/-- Whether the crate offers what a test needs: not a message representative `μ` given from
outside, and no pre-hash function other than SHAKE128. -/
def supported (t : Test) : IO Bool := do
  if t.has "externalMu" then
    if ← t.bool "externalMu" then return false
  if t.has "preHash" then
    if (← t.str "preHash") == "preHash" then return (← t.str "hashAlg") == "SHAKE-128"
  return true

/-- How the test's message is signed. -/
def interface (t : Test) : IO Interface := do
  match ← t.str "signatureInterface" with
  | "internal" => return .internal
  | "external" =>
    let ctx ← t.bytes "context"
    match ← t.str "preHash" with
    | "pure" => return .pure ctx
    | "preHash" => return .preHash ctx
    | other => throw (IO.userError s!"{t.label}: unknown preHash {other}")
  | other => throw (IO.userError s!"{t.label}: unknown signatureInterface {other}")

/-- Check a key-generation test. -/
def checkKeyGen (p : Implementation) (t : Test) : IO Unit := do
  let (pk, sk) ← p.keygen (← t.bytes "seed")
  expect t "pk" pk
  expect t "sk" sk

/-- Check a signing test; deterministic signing has zero randomness (FIPS 204, Algorithm 2). -/
def checkSigGen (p : Implementation) (t : Test) : IO Unit := do
  let rnd ← if ← t.bool "deterministic" then pure (ByteArray.mk (Array.replicate 32 0))
    else t.bytes "rnd"
  let some sig ← p.sign (← t.bytes "sk") (← t.bytes "message") (← interface t) rnd
    | throw (IO.userError s!"{t.label}: no signature")
  expect t "signature" sig

/-- Check a verification test. -/
def checkSigVer (p : Implementation) (t : Test) : IO Unit := do
  let computed ← p.verify (← t.bytes "pk") (← t.bytes "message") (← interface t)
    (← t.bytes "signature")
  check (computed == (← t.bool "testPassed")) s!"{t.label}: the verdict is {computed}"

/-- NIST's three vector sets, for one implementation, with the number of tests in each file. -/
def vectorSets (p : Implementation) : List Check :=
  [("keyGen", 75, checkKeyGen p), ("sigGen", 360, checkSigGen p),
    ("sigVer", 180, checkSigVer p)].map fun (mode, expectedTests, run) =>
      { file := s!"ML-DSA-{mode}-FIPS204", algorithm := "ML-DSA", mode, revision := "FIPS204"
        expectedTests, paramSet := fun t => t.str "parameterSet"
        run := fun t => do
          try run t catch e => throw (IO.userError s!"{p.kind}, {t.label}: {e}") }

/-- The vector set without the tests that the crate does not support, the check adjusted to it,
and the number of tests skipped for the parameter set. -/
def withoutUnsupported (c : Check) (vs : VectorSet) (set : String) :
    IO (Check × VectorSet × Nat) := do
  check (vs.tests.size == c.expectedTests)
    s!"{c.file}: {vs.tests.size} tests, expected {c.expectedTests}"
  let mut kept := #[]
  let mut skipped := 0
  for t in vs.tests do
    if ← supported t then kept := kept.push t
    else if (← c.paramSet t) == set then skipped := skipped + 1
  return ({ c with expectedTests := kept.size }, { vs with tests := kept }, skipped)

/-! ## Random inputs -/

/-- Compare the implementations of one parameter set on `cases` random inputs, one for each way of
signing in turn. -/
def compareRandom (set : List Implementation) (cases : Nat) : IO Unit := do
  let same {α : Type} [BEq α] (what : String) (f : Implementation → IO α) : IO α := do
    let first :: rest := set | throw (IO.userError "no implementation")
    let value ← f first
    for p in rest do
      check ((← f p) == value) s!"{p.setName}: {p.kind} and {first.kind} differ in {what}"
    return value
  for i in [0:cases] do
    let seed ← IO.getRandomBytes 32
    let msg ← IO.getRandomBytes (← IO.rand 0 64).toUSize
    let ctx ← IO.getRandomBytes (← IO.rand 0 16).toUSize
    let rnd ← IO.getRandomBytes 32
    let (iface, how) := match i % 3 with
      | 0 => (Interface.internal, "internal")
      | 1 => (.pure ctx, s!"pure, context {Hex.toHex ctx}")
      | _ => (.preHash ctx, s!"SHAKE128 pre-hash, context {Hex.toHex ctx}")
    let inputs := s!"seed = {Hex.toHex seed}, message = {Hex.toHex msg}, rnd = {Hex.toHex rnd}, \
      {how}"
    let (pk, sk) ← same s!"the keys for {inputs}" (·.keygen seed)
    let some sig ← same s!"signing for {inputs}" (·.sign sk msg iface rnd)
      | throw (IO.userError s!"no signature for {inputs}")
    let valid ← same s!"verification for {inputs}" (·.verify pk msg iface sig)
    check valid s!"verification rejects the signature for {inputs}"
    let position ← IO.rand 0 (sig.size - 1)
    let change ← IO.rand 1 255
    let modified := sig.set! position (sig.get! position ^^^ change.toUInt8)
    let what := s!"byte {position} of the signature changed by {change} for {inputs}"
    let accepted ← same s!"verification, with {what}" (·.verify pk msg iface modified)
    check (!accepted) s!"verification accepts a signature, with {what}"

/-- The number of random inputs for each parameter set. -/
def randomCases : Nat := 3

/-- Check the implementations of the given parameter sets, in parallel. -/
def main (args : List String) : IO Unit := do
  let names := args.map ("ML-DSA-" ++ ·)
  let known := ["ML-DSA-44", "ML-DSA-65", "ML-DSA-87"]
  for set in names do
    check (known.contains set) s!"unknown parameter set {set}\nusage: mldsa_tests [44|65|87]..."
  let selected := if names.isEmpty then known else names
  let start ← IO.monoMsNow
  let mut jobs := #[]
  let mut skipped := 0
  for set in selected do
    let implementations := implementations.filter (·.setName == set)
    for p in implementations do
      for c in vectorSets p do
        let config : Config := { dir := "kat/acvp", «only» := [set] }
        let (c, vectors, skip) ← withoutUnsupported c (← VectorSet.load config.dir c.file) set
        if p.kind == "model" then skipped := skipped + skip
        jobs := jobs.push (s!"{c.mode}, {set}, {p.kind}, {skip} skipped", ← IO.asTask do
          return (← checkVectorSet config c vectors).foldl (· + ·.2) 0)
    jobs := jobs.push (s!"random inputs, {set}, all implementations", ← IO.asTask do
      compareRandom implementations randomCases
      return randomCases)
  let mut total := 0
  for (what, job) in jobs do
    let n ← IO.ofExcept (← IO.wait job)
    check (n != 0) s!"{what}: no tests"
    total := total + n
    IO.println s!"{what}: {n} tests match (after {((← IO.monoMsNow) - start) / 1000} s)"
    (← IO.getStdout).flush
  IO.println s!"all {total} tests match; {skipped} tests of what the crate does not offer are \
    skipped for each implementation"
