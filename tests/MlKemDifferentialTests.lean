import Assay.Kat.Differential
import MlKemSets

/-!
# The translated ML-KEM against the compiled crate

Runs both builds of the Lean translation of `libcrux-ml-kem` beside the compiled crate, as separate
processes on the same inputs, for the three parameter sets. The reference is
`tests/differential-mlkem`, a Rust program built by the stable compiler from the published crate;
`scripts/check_differential.sh` builds it and runs this program. Every answer is compared with two
versions of each compiled function:

* the portable one, which is the one translated. A disagreement means that Charon, Aeneas, our
  models of Rust's library (`FunsExternal.lean`), a patch or one of the two compilers is wrong:
  none of these is covered by a theorem (`docs/PLAN.md` § 7 and § 8);
* the one that the crate's users call, which runs AVX2 or Neon code on a processor that has it. That
  code is not translated, and no theorem is about it.

One case draws the seeds and the message, and compares all bytes of the keys, the ciphertext and the
shared secrets, and the verdicts of the key checks, on the honest inputs and on these changes:

* decapsulation of a ciphertext with a bit flipped, of random bytes, and of the last case's
  ciphertext;
* encapsulation to, and the check of, an encapsulation key with a bit flipped, with a coefficient
  set to a value on either side of `q = 3329` or at random, and of random bytes;
* decapsulation with, and the check of, a decapsulation key with a bit flipped in each of its four
  parts, with a coefficient of the secret vector set in the same way, and of random bytes.

FIPS 203 requires the key checks to pass before a key is used. The functions return bytes for any
key all the same, so those are compared too.

The first answers are also checked for what they should be: decapsulation returns the shared secret,
rejects a modified ciphertext, and the key checks give the verdicts that the changes call for. A
translated function that panics or diverges fails the run. If the answers differ, the model is run
as well, to show which side is wrong. The inputs follow from `DIFF_SEED`, so a run can be repeated.

Usage: `lake exe mlkem_differential_tests DRIVER`, where `DRIVER` is the compiled reference. The
environment selects the work: `DIFF_MLKEM_CASES` (cases per parameter set, by default 5) and
`DIFF_SEED`.
-/

open VCVio.Algorithms Assay.Kat Assay.Kat.Differential

/-! ## The reference -/

/-- A running reference process. -/
structure CompiledCrate where
  /-- The code it runs, for the output: `portable`, `avx2` or `neon`. -/
  code : String
  /-- Send a request, and return the answer. -/
  ask : String → IO String
  /-- Stop the process; fails if it does not exit cleanly. -/
  close : IO Unit

/-- Start `driver path set`, where `path` is `portable` or `default`. -/
def CompiledCrate.start (driver path set : String) : IO CompiledCrate := do
  let child ← IO.Process.spawn
    { cmd := driver, args := #[path, set], stdin := .piped, stdout := .piped, stderr := .inherit }
  let send (line : String) : IO Unit := do
    child.stdin.putStr (line ++ "\n")
    child.stdin.flush
  let ask (line : String) : IO String := do
    -- A write to a process that has exited fails with a broken pipe.
    let answer ← try send line; child.stdout.getLine catch _ => pure ""
    if answer.isEmpty then
      throw (IO.userError s!"the compiled crate ({path}) exited with status {← child.wait}")
    return answer.trimAsciiEnd.toString
  let close : IO Unit := do
    send "Q"
    let status ← child.wait
    check (status == 0) s!"the compiled crate ({path}) exited with status {status}"
  return { code := ← ask "I", ask, close }

/-! ## Requests -/

/-- A request to the reference, and the function that answers it in Lean. -/
structure Request where
  /-- The request's line. -/
  line : String
  /-- The answer of an implementation, as the reference writes it. -/
  answer : Implementation → IO String

/-- Generate the keys from the seeds `d` and `z`. -/
def Request.keygen (d z : ByteArray) : Request where
  line := s!"G {Hex.toHex (d ++ z)}"
  answer p := do
    let (ek, dk) ← p.keygen d z
    return s!"{Hex.toHex ek} {Hex.toHex dk}"

/-- Encapsulate the message `m` to `ek`. -/
def Request.encaps (ek m : ByteArray) : Request where
  line := s!"E {Hex.toHex ek} {Hex.toHex m}"
  answer p := do
    let (key, c) ← p.encaps ek m
    return s!"{Hex.toHex key} {Hex.toHex c}"

/-- Decapsulate `c` with `dk`. -/
def Request.decaps (dk c : ByteArray) : Request where
  line := s!"D {Hex.toHex dk} {Hex.toHex c}"
  answer p := return Hex.toHex (← p.decaps dk c)

/-- A verdict as the reference writes it. -/
def verdict (accepted : Bool) : String := if accepted then "ACCEPT" else "REJECT"

/-- Check the encapsulation key `ek`. -/
def Request.checkEk (ek : ByteArray) : Request where
  line := s!"P {Hex.toHex ek}"
  answer p := return verdict (← p.checkEk ek)

/-- Check the decapsulation key `dk`. The crate's function takes a ciphertext too, `c`. -/
def Request.checkDk (dk c : ByteArray) : Request where
  line := s!"S {Hex.toHex dk} {Hex.toHex c}"
  answer p := return verdict (← p.checkDk dk)

/-! ## One parameter set -/

/-- A parameter set, with the implementations of it and its running references. -/
structure Subject where
  /-- The parameter set's name, such as `ML-KEM-768`. -/
  setName : String
  /-- Its sizes. -/
  params : MLKEM.Params
  /-- The two builds of the translation. -/
  translations : List Implementation
  /-- The model, which runs only if the answers differ. -/
  model : Implementation
  /-- The compiled crate, portable and as its users call it. -/
  compiled : List CompiledCrate

/-- The bytes that the inputs of a run are drawn from: NIST's generator. -/
abbrev Draw := StateT NistDrbg.State IO

/-- Draw `n` bytes. -/
def bytes (n : Nat) : Draw ByteArray := fun g => return NistDrbg.randomBytes g n

/-- Draw a number below `n`. -/
def below (n : Nat) : Draw Nat := fun g => return drawBelow g n

/-- Flip one of the bits of `size` bytes of `b`, from `offset` on. -/
def flipBitIn (b : ByteArray) (offset size : Nat) : Draw ByteArray :=
  return SignatureScheme.flipBit b (8 * offset + (← below (8 * size)))

/-- `b` with the number `v < 4096` as the `i`-th coefficient of 12 bits (`ByteEncode₁₂`). -/
def setCoefficient (b : ByteArray) (i v : Nat) : ByteArray :=
  let j := 3 * (i / 2)
  let middle := (b.get! (j + 1)).toNat
  if i % 2 == 0 then
    (b.set! j v.toUInt8).set! (j + 1) (middle / 16 * 16 + v / 256).toUInt8
  else
    (b.set! (j + 1) (middle % 16 + 16 * (v % 16)).toUInt8).set! (j + 2) (v / 16).toUInt8

/-- `b` with one of its first `256 k` coefficients set to a value on either side of `q`, the largest
value or a random one; and that value. -/
def changeCoefficient (p : MLKEM.Params) (b : ByteArray) : Draw (ByteArray × Nat) := do
  let i ← below (256 * p.k)
  let v ← match ← below 4 with
    | 0 => pure 3328
    | 1 => pure 3329
    | 2 => pure 4095
    | _ => below 4096
  return (setCoefficient b i v, v)

/-- The answer to a request, which must be the same from both builds of the translation and from
both versions of the compiled crate. A request on which they differ is left in
`.lake/differential/`. -/
def Subject.same (s : Subject) (context : String) (r : Request) : IO String := do
  let lean (p : Implementation) : IO (String × String) := do
    let answer ← try r.answer p
      catch e => throw (IO.userError s!"{context}: {p.kind}: {e}")
    return (p.kind, answer)
  let translated ← s.translations.mapM lean
  let compiled ← s.compiled.mapM fun c => do
    let answer ← try c.ask r.line catch e => throw (IO.userError s!"{context}: {e}")
    return (s!"compiled crate ({c.code})", answer)
  let answers := translated ++ compiled
  let some (_, first) := answers.head? | throw (IO.userError "no implementation")
  unless answers.all (·.2 == first) do
    let dir : System.FilePath := ".lake" / "differential"
    IO.FS.createDirAll dir
    let file := dir / s!"{s.setName}.request"
    IO.FS.writeFile file (r.line ++ "\n")
    let model ← lean s.model
    let (right, wrong) := answers.partition (·.2 == model.2)
    let names (l : List (String × String)) : String :=
      if l.isEmpty then "none" else ", ".intercalate (l.map (·.1))
    throw (IO.userError s!"{context}: the answers differ. Equal to the model's: {names right}; \
      different from it: {names wrong}. The request is in {file}")
  return first

/-- Compare one case, whose decapsulations include that of `prev`, the last case's ciphertext.
Returns the ciphertext and the number of requests compared. -/
def Subject.checkCase (s : Subject) (context : String) (prev : Option ByteArray) :
    Draw (ByteArray × Nat) := do
  let count ← IO.mkRef 0
  let same (what : String) (r : Request) : IO String := do
    count.modify (· + 1)
    s.same s!"{context}, {what}" r
  let expect (what : String) (r : Request) (answer : String) : IO Unit := do
    let answer' ← same what r
    check (answer' == answer) s!"{context}, {what}: all answer {answer'}, not {answer}"
  let fields (what : String) (r : Request) : IO (ByteArray × ByteArray) := do
    let [a, b] := (← same what r).splitOn " "
      | throw (IO.userError s!"{context}, {what}: expected two byte strings")
    return (← IO.ofExcept (Hex.ofHex a), ← IO.ofExcept (Hex.ofHex b))
  let p := s.params
  let vectorBytes := 384 * p.k
  -- The honest inputs.
  let d ← bytes 32
  let z ← bytes 32
  let m ← bytes 32
  let (ek, dk) ← fields "key generation" (.keygen d z)
  let (key, c) ← fields "encapsulation" (.encaps ek m)
  let key := Hex.toHex key
  expect "decapsulation" (.decaps dk c) key
  expect "check of the encapsulation key" (.checkEk ek) (verdict true)
  expect "check of the decapsulation key" (.checkDk dk c) (verdict true)
  -- Other ciphertexts.
  let mut ciphertexts := [("a ciphertext with a bit flipped", ← flipBitIn c 0 c.size),
    ("a random ciphertext", ← bytes p.ciphertextBytes)]
  if let some prev := prev then
    ciphertexts := ciphertexts ++ [("the last case's ciphertext", prev)]
  for (what, c') in ciphertexts do
    let what := s!"decapsulation of {what}"
    check ((← same what (.decaps dk c')) != key) s!"{context}, {what}: all accept it"
  -- Other encapsulation keys.
  let (ekSet, v) ← changeCoefficient p ek
  let whatSet := s!"an encapsulation key with a coefficient set to {v}"
  for (what, ek') in [("an encapsulation key with a bit flipped", ← flipBitIn ek 0 ek.size),
      (whatSet, ekSet), ("a random encapsulation key", ← bytes p.publicKeyBytes)] do
    let _ ← same s!"encapsulation to {what}" (.encaps ek' m)
    let _ ← same s!"check of {what}" (.checkEk ek')
  expect s!"check of {whatSet}" (.checkEk ekSet) (verdict (v < 3329))
  -- Other decapsulation keys: the secret vector, the encapsulation key, its hash and `z`. The check
  -- compares the hash with the encapsulation key, and nothing else.
  let (dkSet, v) ← changeCoefficient p dk
  let ekBytes := p.publicKeyBytes
  for (what, dk', valid) in [
      ("the secret vector", ← flipBitIn dk 0 vectorBytes, true),
      ("the encapsulation key", ← flipBitIn dk vectorBytes ekBytes, false),
      ("the hash", ← flipBitIn dk (vectorBytes + ekBytes) 32, false),
      ("the seed for rejection", ← flipBitIn dk (vectorBytes + ekBytes + 32) 32, true)] do
    let what := s!"a decapsulation key with a bit of {what} flipped"
    let _ ← same s!"decapsulation with {what}" (.decaps dk' c)
    expect s!"check of {what}" (.checkDk dk' c) (verdict valid)
  let what := s!"a decapsulation key with a coefficient set to {v}"
  let _ ← same s!"decapsulation with {what}" (.decaps dkSet c)
  expect s!"check of {what}" (.checkDk dkSet c) (verdict true)
  let dkRandom ← bytes p.secretKeyBytes
  let _ ← same "decapsulation with a random decapsulation key" (.decaps dkRandom c)
  expect "check of a random decapsulation key" (.checkDk dkRandom c) (verdict false)
  return (c, ← count.get)

/-- Compare `cases` cases of the parameter set of `number` bits, `512`, `768` or `1024`; returns the
summary. -/
def checkSet (driver number : String) (params : MLKEM.Params) (seed cases : Nat) : IO String := do
  let t0 ← IO.monoMsNow
  let setName := s!"ML-KEM-{number}"
  let implementations := implementations.filter (·.setName == setName)
  let (models, translations) := implementations.partition (·.kind == "model")
  let [model] := models | throw (IO.userError s!"{setName}: expected one model")
  check (translations.length == 2) s!"{setName}: expected two builds of the translation"
  let compiled ← ["portable", "default"].mapM (CompiledCrate.start driver · number)
  let s : Subject := { setName, params, translations, model, compiled }
  let mut g := caseGenerator seed setName
  let mut prev := none
  let mut requests := 0
  for i in [0:cases] do
    let ((c, n), g') ← (s.checkCase s!"{setName}: DIFF_SEED={seed} case {i}" prev).run g
    g := g'
    prev := some c
    requests := requests + n
  compiled.forM (·.close)
  let codes := " and ".intercalate (compiled.map (·.code))
  return s!"{setName}: {requests} answers in {cases} cases match the compiled crate, code {codes} \
    (DIFF_SEED={seed}, {((← IO.monoMsNow) - t0) / 1000} s)"

def main (args : List String) : IO Unit := do
  let [driver] := args
    | throw (IO.userError "usage: mlkem_differential_tests DRIVER")
  let seed ← envNat "DIFF_SEED" 0
  let cases ← envNat "DIFF_MLKEM_CASES" 5
  if cases == 0 then
    IO.println "ML-KEM: no cases asked for"
    return
  let sets := [("512", MLKEM.mlkem512), ("768", MLKEM.mlkem768), ("1024", MLKEM.mlkem1024)]
  let jobs ← sets.mapM fun (number, params) =>
    IO.asTask (prio := .dedicated) (checkSet driver number params seed cases)
  for job in jobs do
    IO.println (← IO.ofExcept (← IO.wait job))
    (← IO.getStdout).flush
