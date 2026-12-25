import Assay.Kat.Acvp
import Bridge.MlKem.Model
import Translated.LibcruxMlKem.Funs
import Translated.LibcruxMlKem.Unchecked

/-!
# NIST's ACVP vectors on the translated ML-KEM and on the model

Runs three implementations of ML-KEM on the vector sets of NIST's ACVP-Server, fetched by
`scripts/fetch_vectors.sh`, for the three parameter sets:

* the Lean translation of the crate `libcrux-ml-kem`, built with overflow checks and debug
  assertions;
* its translation built without them;
* the model that the translation is to be proved equal to, `Bridge.MlKem`.

The tests are key generation from the two seeds, encapsulation from the message, decapsulation of
valid and modified ciphertexts, and the checks of encapsulation and decapsulation keys. Every byte
of the keys, ciphertexts and shared secrets is compared. The translated code runs with its own
translated hash functions. A translated function that panics or diverges fails its test.

NIST's decapsulation tests are few, so the three implementations are then compared with each other
on random inputs: keys from random seeds, a ciphertext for them, and a random change of it.

The model samples a matrix entry with at most 280 iterations of `SampleNTT`, and fails a test for
which they are too few; that would be reported, not passed over.

Usage: `lake exe mlkem_tests [SET]...`, where a `SET` is `512`, `768` or `1024`; without one, all.
-/

open Aeneas Aeneas.Std Assay.Kat Assay.Kat.Acvp

/-! ## Bytes -/

/-- `b` as an array of `n` bytes of the translation; an error if it has another length. -/
def toArray (n : Usize) (b : ByteArray) : IO (Array U8 n) :=
  let bytes : List U8 := b.data.toList.map fun x => ⟨x.toBitVec⟩
  if h : bytes.length = n.val then pure (Array.from bytes h)
  else throw (IO.userError s!"expected {n.val} bytes, not {b.size}")

/-- The bytes of an array of the translation. -/
def ofArray {n : Usize} (a : Array U8 n) : ByteArray :=
  ⟨(a.val.map fun x => ⟨x.bv⟩).toArray⟩

/-- The value of a translated computation; an error if it panics or diverges. -/
def eval {α : Type} (r : Aeneas.Std.Result α) : IO α :=
  match r.match with
  | .ok a => pure a
  | .vis _ _ => throw (IO.userError "the translation panics")
  | .div => throw (IO.userError "the translation diverges")

/-- `b` as 32 bytes of the model; an error if it has another length. -/
def toSeed (b : ByteArray) : IO MLKEM.Seed32 := do
  check (b.size == 32) s!"expected 32 bytes, not {b.size}"
  return Bridge.MlKem.toVector b 0 32

/-! ## Implementations -/

/-- One implementation of one parameter set, on byte strings. -/
structure Implementation where
  /-- Which one, for the output. -/
  kind : String
  /-- The parameter set's name in NIST's files. -/
  setName : String
  /-- The encapsulation and the decapsulation key from the seeds `d` and `z`. -/
  keygen : (d z : ByteArray) → IO (ByteArray × ByteArray)
  /-- The shared secret and the ciphertext, from the encapsulation key and the message. -/
  encaps : (ek m : ByteArray) → IO (ByteArray × ByteArray)
  /-- The shared secret, from the decapsulation key and the ciphertext. -/
  decaps : (dk c : ByteArray) → IO ByteArray
  /-- The check of an encapsulation key. -/
  checkEk : (ek : ByteArray) → IO Bool
  /-- The check of a decapsulation key. -/
  checkDk : (dk : ByteArray) → IO Bool

/-- `translated% 768 ek dk c`: the functions of `libcrux_ml_kem::mlkem768::portable` in both
translations, with the lengths of the keys and of a ciphertext. The crate's check of a decapsulation
key takes a ciphertext too, whose type says all there is to check, so it gets zeros. -/
macro "translated%" set:num ek:num dk:num c:num : term => do
  let module := s!"mlkem{set.getNat}"
  let setName := Lean.Syntax.mkStrLit s!"ML-KEM-{set.getNat}"
  let build (kind : String) (crate : Lean.Name) : Lean.MacroM Lean.Term := do
    let fn (f : String) := Lean.mkIdent (.str (.str (.str crate module) "portable") f)
    `({ kind := $(Lean.Syntax.mkStrLit kind)
        setName := $setName
        keygen := fun d z => do
          let keys ← eval ($(fn "generate_key_pair") (← toArray 64#usize (d ++ z)))
          return (ofArray keys.pk.value, ofArray keys.sk.value)
        encaps := fun ek m => do
          let (c, key) ← eval ($(fn "encapsulate") ⟨← toArray $ek#usize ek⟩ (← toArray 32#usize m))
          return (ofArray key, ofArray c.value)
        decaps := fun dk c => do
          return ofArray (← eval ($(fn "decapsulate") ⟨← toArray $dk#usize dk⟩
            ⟨← toArray $c#usize c⟩))
        checkEk := fun ek => do
          eval ($(fn "validate_public_key") ⟨← toArray $ek#usize ek⟩)
        checkDk := fun dk => do
          eval ($(fn "validate_private_key") ⟨← toArray $dk#usize dk⟩
            ⟨Array.repeat $c#usize 0#u8⟩) : Implementation })
  let checked ← build "translation with overflow checks" `libcrux_ml_kem
  let unchecked ← build "translation without them" `libcrux_ml_kem.unchecked
  `([$checked, $unchecked])

/-- The model of a parameter set, with 280 iterations for a matrix entry. -/
def model (setName : String) (params : MLKEM.Params) : Implementation :=
  let prims := Bridge.MlKem.primitivesWithin 280 params
  let bytes := @Bridge.MlKem.ofVector 32
  let enough (rho : MLKEM.Seed32) : IO Unit :=
    check (Bridge.MlKem.matrixWithin params 280 rho) "280 iterations are too few for the matrix"
  { kind := "model"
    setName
    keygen := fun d z => do
      let d ← toSeed d
      enough (prims.gKeygen d).1
      return Bridge.MlKem.keygen prims d (← toSeed z)
    encaps := fun ek m => do
      enough (Bridge.MlKem.decodeEk params ek).rho
      let (key, c) := Bridge.MlKem.encaps prims ek (← toSeed m)
      return (bytes key, c)
    decaps := fun dk c => do
      enough (Bridge.MlKem.decodeDk params dk).ekPKE.rho
      return bytes (Bridge.MlKem.decaps prims dk c)
    checkEk := fun ek => return Bridge.MlKem.checkEk params ek
    checkDk := fun dk => return Bridge.MlKem.checkDk prims dk }

/-- The implementations of the three parameter sets. -/
def implementations : List Implementation :=
  translated% 512 800 1632 768 ++ [model "ML-KEM-512" MLKEM.mlkem512] ++
  translated% 768 1184 2400 1088 ++ [model "ML-KEM-768" MLKEM.mlkem768] ++
  translated% 1024 1568 3168 1568 ++ [model "ML-KEM-1024" MLKEM.mlkem1024]

/-! ## NIST's vector sets -/

/-- Fail unless a computed byte string is the expected field of the test. -/
def expect (t : Test) (field : String) (computed : ByteArray) : IO Unit := do
  check (computed == (← t.bytes field)) s!"{t.label}: wrong {field}"

/-- Check a key-generation test. -/
def checkKeyGen (p : Implementation) (t : Test) : IO Unit := do
  let (ek, dk) ← p.keygen (← t.bytes "d") (← t.bytes "z")
  expect t "ek" ek
  expect t "dk" dk

/-- Check a test of the other algorithms. -/
def checkEncapDecap (p : Implementation) (t : Test) : IO Unit := do
  match ← t.str "function" with
  | "encapsulation" =>
    let (key, c) ← p.encaps (← t.bytes "ek") (← t.bytes "m")
    expect t "k" key
    expect t "c" c
  | "decapsulation" => expect t "k" (← p.decaps (← t.bytes "dk") (← t.bytes "c"))
  | "encapsulationKeyCheck" => verdict (← p.checkEk (← t.bytes "ek"))
  | "decapsulationKeyCheck" => verdict (← p.checkDk (← t.bytes "dk"))
  | f => throw (IO.userError s!"{t.label}: unknown function {f}")
where
  verdict (computed : Bool) : IO Unit := do
    check (computed == (← t.bool "testPassed")) s!"{t.label}: the verdict is {computed}"

/-- NIST's two vector sets, for one implementation. -/
def vectorSets (p : Implementation) : List Check :=
  [("keyGen", 75, checkKeyGen p), ("encapDecap", 165, checkEncapDecap p)].map
    fun (mode, expectedTests, run) =>
      { file := s!"ML-KEM-{mode}-FIPS203", algorithm := "ML-KEM", mode, revision := "FIPS203"
        expectedTests, paramSet := fun t => t.str "parameterSet"
        run := fun t => do
          try run t catch e => throw (IO.userError s!"{p.kind}, {t.label}: {e}") }

/-! ## Random inputs -/

/-- Compare the implementations of one parameter set on `cases` random inputs. -/
def compareRandom (set : List Implementation) (cases : Nat) : IO Unit := do
  let same {α : Type} [BEq α] (what : String) (f : Implementation → IO α) : IO α := do
    let first :: rest := set | throw (IO.userError "no implementation")
    let value ← f first
    for p in rest do
      check ((← f p) == value) s!"{p.setName}: {p.kind} and {first.kind} differ in {what}"
    return value
  for _ in [0:cases] do
    let d ← IO.getRandomBytes 32
    let z ← IO.getRandomBytes 32
    let m ← IO.getRandomBytes 32
    let inputs := s!"d = {Hex.toHex d}, z = {Hex.toHex z}, m = {Hex.toHex m}"
    let (ek, dk) ← same s!"the keys for {inputs}" (·.keygen d z)
    let (key, c) ← same s!"encapsulation for {inputs}" (·.encaps ek m)
    let key' ← same s!"decapsulation for {inputs}" (·.decaps dk c)
    check (key == key') s!"decapsulation does not give the shared secret for {inputs}"
    let position ← IO.rand 0 (c.size - 1)
    let change ← IO.rand 1 255
    let modified := c.set! position (c.get! position ^^^ change.toUInt8)
    let what := s!"byte {position} of the ciphertext changed by {change} for {inputs}"
    let rejected ← same s!"decapsulation, with {what}" (·.decaps dk modified)
    check (key != rejected) s!"decapsulation accepts a ciphertext, with {what}"

/-- The number of random inputs for each parameter set. -/
def randomCases : Nat := 5

/-- Check the implementations of the given parameter sets, in parallel. -/
def main (args : List String) : IO Unit := do
  let names := args.map ("ML-KEM-" ++ ·)
  let known := ["ML-KEM-512", "ML-KEM-768", "ML-KEM-1024"]
  for set in names do
    check (known.contains set) s!"unknown parameter set {set}\nusage: mlkem_tests [512|768|1024]..."
  let selected := if names.isEmpty then known else names
  let start ← IO.monoMsNow
  let mut jobs := #[]
  for set in selected do
    let implementations := implementations.filter (·.setName == set)
    for p in implementations do
      for c in vectorSets p do
        let config : Config := { dir := "kat/acvp", «only» := [set] }
        let vectors ← VectorSet.load config.dir c.file
        jobs := jobs.push (s!"{c.mode}, {set}, {p.kind}", ← IO.asTask do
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
  IO.println s!"all {total} tests match"
