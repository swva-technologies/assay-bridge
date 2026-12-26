import Assay.Kat.Differential
import Fips205Sets
import Translated.LibcruxSha2.Funs
import Translated.LibcruxSha3.Funs

/-!
# The translated code against the compiled Rust

Runs the Lean translation beside the compiled crates it was translated from, as two processes on
the same inputs. The reference is `tests/differential`, a Rust program built by the stable
compiler from the `fips205` fork at the pinned commit, with the hash crates the fork vendors;
`scripts/check_differential.sh` builds it and runs this program. A disagreement means that
Charon, Aeneas, our models of Rust's library (`FunsExternal.lean`), a patch or one of the two
compilers is wrong: none of these is covered by a theorem (`docs/PLAN.md` § 7 and § 8).

* **Hash functions.** The ten functions translated from `libcrux_sha3::portable` and
  `libcrux_sha2`, on messages of every length from 0 to three blocks around each block boundary
  and of random lengths, and for SHAKE outputs of lengths around the rate and random ones. On a
  processor with the SHA extensions the compiled SHA-256 runs its SHA-NI branch, which compiled
  Lean does not take, so the two branches are compared. VCVio's function runs too, so a
  disagreement shows which side is wrong.
* **SLH-DSA.** Assay's differential runner (`Assay.Kat.Differential`): for each case, key
  generation and hedged signing with NIST's AES-256 CTR DRBG seeded with a fresh seed, on a fresh
  message, must give the same keys and signature; verification must give the same verdict on the
  honest signature, on random modifications (a bit of the signature, the message or the public
  key flipped, a byte replaced, the signature truncated, extended, replaced by random bytes or by
  the last case's) and on fixed ones. The parameter set `SHAKE-128f` runs the crate's generic
  functions with VCVio's hash functions, as most ACVP tests do; `SHAKE-128f-translated-hashes`
  runs its public functions with its own translated hash code, including `try_keygen_with_rng`
  and `try_sign_with_rng`, 30 to 80 times slower.

A translated function that panics or diverges fails the run. The inputs follow from `DIFF_SEED`,
so a run can be repeated.

Usage: `lake exe differential_tests DRIVER`, where `DRIVER` is the compiled reference. The
environment selects the work: `DIFF_FILES` (comma-separated parameter sets, by default the twelve
with VCVio's hashes; `none` for none), `DIFF_CASES` (cases per parameter set, by default 10),
`DIFF_TAMPER` (random modifications per case, by default 8), `DIFF_MAX_MLEN` (the longest
message, by default 4096 bytes), `DIFF_SEED` and `DIFF_HASH_CASES` (random hash inputs per
function, by default 40).
-/

open Aeneas Aeneas.Std VCVio.Algorithms Assay.Kat Assay.Kat.Differential

/-- Make a panic end the process with an error, instead of returning a default value. -/
@[extern "lean_internal_set_exit_on_panic"]
opaque setExitOnPanic (exit : Bool) : BaseIO Unit

/-! ## Hash functions -/

/-- One translated hash function, which overwrites an output buffer, and VCVio's. -/
structure HashFunction where
  /-- The name the reference answers to. -/
  hashName : String
  /-- The block size, or the sponge's rate, in bytes. -/
  rate : Nat
  /-- The digest length in bytes; `none` for the extendable-output functions. -/
  digestLen : Option Nat
  /-- The translated function: output buffer, message, new output buffer. -/
  translated : Slice U8 → Slice U8 → Result (Slice U8)
  /-- VCVio's function: message, output length, output. -/
  model : ByteArray → Nat → ByteArray

/-- The six functions translated from `libcrux_sha3::portable`, and the four from
`libcrux_sha2::impl_hacl`. -/
def hashFunctions : List HashFunction := [
  ⟨"SHA3_224", 144, some 28, libcrux_sha3.portable.sha224, fun m _ => Keccak.sha3Digest224 m⟩,
  ⟨"SHA3_256", 136, some 32, libcrux_sha3.portable.sha256, fun m _ => Keccak.sha3Digest256 m⟩,
  ⟨"SHA3_384", 104, some 48, libcrux_sha3.portable.sha384, fun m _ => Keccak.sha3Digest384 m⟩,
  ⟨"SHA3_512", 72, some 64, libcrux_sha3.portable.sha512, fun m _ => Keccak.sha3Digest512 m⟩,
  ⟨"SHAKE128", 168, none, libcrux_sha3.portable.shake128, Keccak.shake128⟩,
  ⟨"SHAKE256", 136, none, libcrux_sha3.portable.shake256, Keccak.shake256⟩,
  ⟨"SHA224", 64, some 28, libcrux_sha2.impl_hacl.Sha224.Insts.Libcrux_traitsDigest28.hash,
    fun m _ => Sha2.sha224 m⟩,
  ⟨"SHA256", 64, some 32, libcrux_sha2.impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.hash,
    fun m _ => Sha2.sha256 m⟩,
  ⟨"SHA384", 128, some 48, libcrux_sha2.impl_hacl.Sha384.Insts.Libcrux_traitsDigest48.hash,
    fun m _ => Sha2.sha384 m⟩,
  ⟨"SHA512", 128, some 64, libcrux_sha2.impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.hash,
    fun m _ => Sha2.sha512 m⟩]

/-- The translated function on a message, into a zeroed buffer of `len` bytes. -/
def HashFunction.run (f : HashFunction) (msg : ByteArray) (len : Nat) : Except String ByteArray := do
  let out ← eval (f.translated (← toSlice ⟨Array.replicate len 0⟩) (← toSlice msg))
  return sliceBytes out

/-- The message and output lengths of one function's cases: every message length within one
byte of a block boundary up to three blocks, and `random` random ones up to 1,000 bytes; for
SHAKE also outputs within one byte of a multiple of the rate. -/
def hashLengths (f : HashFunction) (random : Nat) (g : NistDrbg.State) :
    List (Nat × Nat) × NistDrbg.State := Id.run do
  let near := (List.range 4).flatMap fun k => [k * f.rate - 1, k * f.rate, k * f.rate + 1]
  let mut lengths := near.map fun n => (n, f.digestLen.getD 32)
  if f.digestLen.isNone then
    lengths := lengths ++ near.map fun n => (17, n)
  let mut g := g
  for _ in [0:random] do
    let (m, g1) := drawBelow g 1001
    let (o, g2) := drawBelow g1 1001
    g := g2
    lengths := lengths ++ [(m, f.digestLen.getD o)]
  return (lengths.eraseDups, g)

/-- Compare every hash function with the reference `driver hash` on the cases of `seed`. -/
def checkHashes (driver : String) (seed random : Nat) : IO Unit := do
  let child ← IO.Process.spawn
    { cmd := driver, args := #["hash"], stdin := .piped, stdout := .piped, stderr := .inherit }
  let mut g := caseGenerator seed "hashes"
  for f in hashFunctions do
    let t0 ← IO.monoMsNow
    let (lengths, g') := hashLengths f random g
    g := g'
    for (msgLen, outLen) in lengths do
      let (msg, g') := NistDrbg.randomBytes g msgLen
      g := g'
      let at_ := s!"{f.hashName} of a {msgLen}-byte message, {outLen} bytes out (DIFF_SEED={seed})"
      child.stdin.putStr s!"H {f.hashName} {outLen} {wireHex msg}\n"
      child.stdin.flush
      let answer := (← child.stdout.getLine).trimAsciiEnd.toString
      if answer.isEmpty then
        throw (IO.userError s!"{at_}: the reference exited with status {← child.wait}")
      let reference ← match fieldOfWire answer with
        | .ok b => pure b
        | .error e => throw (IO.userError s!"{at_}: the reference's answer: {e}")
      let translated ← IO.ofExcept ((f.run msg outLen).mapError (s!"{at_}: " ++ ·))
      unless translated == reference do
        let model := f.model msg outLen
        throw (IO.userError s!"{at_}: the translation and the compiled crate differ; VCVio's \
          function agrees with {if model == translated then "the translation" else
            if model == reference then "the compiled crate" else "neither"}")
    IO.println s!"{f.hashName}: {lengths.length} inputs match the compiled crate \
      ({(← IO.monoMsNow) - t0} ms)"
    (← IO.getStdout).flush
  child.stdin.putStr "Q\n"
  child.stdin.flush
  let code ← child.wait
  unless code == 0 do throw (IO.userError s!"the hash reference exited with status {code}")

/-! ## SLH-DSA -/

/-- A parameter set as a scheme of Assay's differential runner, named `label`, signing hedged with
an empty context and drawing from NIST's generator. A translated function that fails makes key
generation or signing fail, which the runner reports with the case, and makes verification
panic. -/
def schemeOf (p : ParameterSet) (label : String) : SignatureScheme where
  «name» := label
  rspFile := ""
  publicKeyBytes := 2 * p.n
  secretKeyBytes := 4 * p.n
  signatureLength := .fixed p.signatureBytes
  randomness := Harness.nist
  keygen s := match p.keyGenRng s with
    | .ok r => some r
    | .error e => dbgTrace s!"{label}: key generation: {e}" fun _ => none
  sign sk msg s := match p.signRng sk msg .empty s with
    | .ok sig => some sig
    | .error e => dbgTrace s!"{label}: signing: {e}" fun _ => none
  verify pk msg sig := match p.verify pk msg sig .empty with
    | .ok b => b
    | .error e => panic! s!"{label}: verification: {e}"

/-- The short name of a parameter set, such as `SHAKE-128f`. -/
def shortName (p : ParameterSet) : String := (p.nistName.drop 8).toString

/-- The twelve parameter sets with VCVio's hash functions, then the twelve end to end, each with
the reference process for it. -/
def schemes (driver : String) : List (SignatureScheme × IO Reference) :=
  let withRef (p : ParameterSet) (label : String) :=
    (schemeOf p label, Reference.ofProcess label driver #["sign", shortName p])
  modelParameterSets.map (fun p => withRef p (shortName p)) ++
    parameterSets.map (fun p => withRef p s!"{shortName p}-translated-hashes")

def main (args : List String) : IO Unit := do
  setExitOnPanic true
  let [driver] := args
    | throw (IO.userError "usage: differential_tests DRIVER")
  let files := (← IO.getEnv "DIFF_FILES").getD ""
  let cfg ← Config.fromEnv
    { «only» := if files.isEmpty then modelParameterSets.map shortName else [] }
  checkHashes driver cfg.seed (← envNat "DIFF_HASH_CASES" 40)
  unless files == "none" do
    Differential.run cfg (schemes driver)
