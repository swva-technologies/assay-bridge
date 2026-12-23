import Assay.Kat.Rsp
import Translated.LibcruxSha2.Funs
import Translated.LibcruxSha3.Funs
import VCVio.Algorithms.Keccak
import VCVio.Algorithms.Sha2

/-!
# Tests of the translated SHA-2, SHA-3 and SHAKE functions

Runs the Lean translations of `libcrux-sha3` and `libcrux-sha2`, before anything is proved about
them:

* on NIST's published byte-oriented vectors (CAVP), fetched by `scripts/fetch_vectors.sh`: the
  short-message, long-message and, for SHAKE, variable-output tests;
* against VCVio's Keccak and SHA-2 on pseudorandom messages, with lengths on both sides of every
  block boundary up to three blocks, on both sides of the last length whose padding fits in one
  block, and at random, and output buffers that start with random bytes.

VCVio's functions run on every NIST vector too, so a disagreement shows which side is wrong. A
translated function that panics or diverges fails its test.

Compiled Lean does not know whether the processor has the SHA extensions and takes the portable
branch of `sha256_update`, so the SHA-NI compression, with the models of the x86 intrinsics, is
run on its own: on pseudorandom states and blocks, against VCVio's compression function.

The translations compute on lists and take milliseconds per block, so by default only every
tenth long-message and variable-output vector is run. `--full` runs all of them. NIST's Monte
Carlo tests, chains of 1,000 hashes per checkpoint, are not run.

Usage: `lake exe translation_tests [--full] [SEED]`.
-/

open Aeneas Aeneas.Std VCVio.Algorithms Assay.Kat

/-- The bytes of `b` as the translation's byte slice; `none` if it is too long for one. -/
def toSlice (b : ByteArray) : Option (Slice U8) :=
  let l := b.data.toList.map fun x => (⟨x.toBitVec⟩ : U8)
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

/-- The bytes of a translated byte slice. -/
def ofSlice (s : Slice U8) : ByteArray :=
  ⟨(s.val.map fun x => ⟨x.bv⟩).toArray⟩

/-- One hash function: the translation, which overwrites an output buffer, and the model. -/
structure HashFunction where
  /-- The name NIST's files use. -/
  nistName : String
  /-- The directory of its NIST vectors under `kat/cavp`. -/
  dir : String
  /-- The block size, or the sponge's rate, in bytes. -/
  rate : Nat
  /-- The fewest bytes the padding adds to the last block. -/
  padding : Nat
  /-- The digest length in bytes; `none` for the extendable-output functions. -/
  digestLen : Option Nat
  /-- The translated function: output buffer, message, new output buffer. -/
  translated : Slice U8 → Slice U8 → Result (Slice U8)
  /-- VCVio's function: message, output length, output. -/
  model : ByteArray → Nat → ByteArray

/-- The six functions translated from `libcrux_sha3::portable`, and the four from
`libcrux_sha2::impl_hacl`. -/
def hashFunctions : List HashFunction := [
  ⟨"SHA3_224", "sha3", 144, 1, some 28, libcrux_sha3.portable.sha224,
    fun m _ => Keccak.sha3Digest224 m⟩,
  ⟨"SHA3_256", "sha3", 136, 1, some 32, libcrux_sha3.portable.sha256,
    fun m _ => Keccak.sha3Digest256 m⟩,
  ⟨"SHA3_384", "sha3", 104, 1, some 48, libcrux_sha3.portable.sha384,
    fun m _ => Keccak.sha3Digest384 m⟩,
  ⟨"SHA3_512", "sha3", 72, 1, some 64, libcrux_sha3.portable.sha512,
    fun m _ => Keccak.sha3Digest512 m⟩,
  ⟨"SHAKE128", "shake", 168, 1, none, libcrux_sha3.portable.shake128, Keccak.shake128⟩,
  ⟨"SHAKE256", "shake", 136, 1, none, libcrux_sha3.portable.shake256, Keccak.shake256⟩,
  ⟨"SHA224", "sha2/shabytetestvectors", 64, 9, some 28,
    libcrux_sha2.impl_hacl.Sha224.Insts.Libcrux_traitsDigest28.hash, fun m _ => Sha2.sha224 m⟩,
  ⟨"SHA256", "sha2/shabytetestvectors", 64, 9, some 32,
    libcrux_sha2.impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.hash, fun m _ => Sha2.sha256 m⟩,
  ⟨"SHA384", "sha2/shabytetestvectors", 128, 17, some 48,
    libcrux_sha2.impl_hacl.Sha384.Insts.Libcrux_traitsDigest48.hash, fun m _ => Sha2.sha384 m⟩,
  ⟨"SHA512", "sha2/shabytetestvectors", 128, 17, some 64,
    libcrux_sha2.impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.hash, fun m _ => Sha2.sha512 m⟩]

/-- Run a translated function on `buffer` and `msg`; `none` if it panics or diverges. -/
def HashFunction.run (f : HashFunction) (buffer msg : ByteArray) : Option ByteArray := do
  match (f.translated (← toSlice buffer) (← toSlice msg)).match with
  | .ok out => some (ofSlice out)
  | _ => none

/-- One run of the translation: the initial output buffer, the message and the output due. -/
structure Case where
  /-- What the test is, for the error message. -/
  what : String
  /-- The output buffer before the call. -/
  buffer : ByteArray
  /-- The message. -/
  msg : ByteArray
  /-- The expected output. -/
  expected : ByteArray

/-- Run the cases of one function in parallel and fail on the first wrong one. -/
def runCases (f : HashFunction) (cases : Array Case) : IO Unit := do
  let results := cases.map fun c =>
    (c, Task.spawn fun _ => decide (f.run c.buffer c.msg = some c.expected))
  for (c, ok) in results do
    unless ok.get do throw (IO.userError s!"the translation is wrong on {c.what}")

/-- `n` pseudorandom bytes. -/
def randomBytes (n : Nat) : IO ByteArray := do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do b := b.push (← IO.rand 0 255).toUInt8
  return b

/-- Read the tests of a CAVP file: each is a message, its bits cut to the declared length, and
the expected output. A test ends at its `MD` or `Output` line. -/
def readVectors (path : System.FilePath) : IO (Array (ByteArray × ByteArray)) := do
  let mut tests := #[]
  let mut len : Option Nat := none
  let mut msg : Option ByteArray := none
  for line in ← IO.FS.lines path do
    let some (key, value) := Rsp.splitLine line | continue
    if key == "Len" then
      let some bits := value.toNat? | throw (IO.userError s!"{path}: bad length {value}")
      len := some (bits / 8)
    else if key == "Msg" then
      let bytes ← IO.ofExcept (Hex.ofHex value)
      msg := some (bytes.extract 0 (len.getD bytes.size))
    else if key == "MD" || key == "Output" then
      let some m := msg | throw (IO.userError s!"{path}: output without a message")
      tests := tests.push (m, ← IO.ofExcept (Hex.ofHex value))
      msg := none
  return tests

/-- The cases from NIST's vectors for one function, after running the model on every vector. -/
def nistCases (f : HashFunction) (full : Bool) : IO (Array Case) := do
  let dir : System.FilePath := "kat/cavp" / f.dir
  let kinds := if f.digestLen.isSome then [("ShortMsg", 1), ("LongMsg", 10)]
    else [("ShortMsg", 1), ("LongMsg", 10), ("VariableOut", 10)]
  let mut cases := #[]
  for (kind, stride) in kinds do
    let file := dir / s!"{f.nistName}{kind}.rsp"
    let tests ← readVectors file
    if tests.isEmpty then throw (IO.userError s!"{file}: no tests")
    for ((msg, expected), i) in tests.zipIdx do
      let what := s!"{file}, test {i}"
      unless f.model msg expected.size == expected do
        throw (IO.userError s!"the model is wrong on {what}")
      if full || i % stride == 0 then
        cases := cases.push ⟨what, ← randomBytes expected.size, msg, expected⟩
  return cases

/-- Cases on pseudorandom inputs, with the model's output as the expected one. -/
def randomCases (f : HashFunction) : IO (Array Case) := do
  let boundary := (List.range 4).flatMap fun k => [k * f.rate - 1, k * f.rate, k * f.rate + 1]
    ++ [f.rate - f.padding, f.rate - f.padding + 1]
  let mut lengths := boundary.map fun n => (n, f.digestLen.getD 32)
  if f.digestLen.isNone then
    lengths := lengths ++ boundary.map fun n => (17, n)
  for _ in [0:20] do
    lengths := (← IO.rand 0 1000, f.digestLen.getD (← IO.rand 0 1000)) :: lengths
  lengths.toArray.mapM fun (msgLen, outLen) => do
    let msg ← randomBytes msgLen
    return ⟨s!"{f.nistName} of {Hex.toHex msg}, output of {outLen} bytes",
      ← randomBytes outLen, msg, f.model msg outLen⟩

/-- The words of a translated word slice. -/
def ofWordSlice (s : Slice U32) : Array UInt32 := (s.val.map fun x => ⟨x.bv⟩).toArray

/-- Whether the SHA-NI compression of one pseudorandom block from a pseudorandom state is VCVio's
compression of it. -/
def shaNiCase : IO Bool := do
  let block ← randomBytes 64
  let mut st : Array UInt32 := #[]
  for _ in [0:8] do st := st.push (← IO.rand 0 (2 ^ 32 - 1)).toUInt32
  let some b := toSlice block | return false
  let words := st.toList.map fun x => (⟨x.toBitVec⟩ : U32)
  if h : words.length ≤ Usize.max then
    match (libcrux_sha2.shani.sha256_update b (Slice.from words h)).match with
    | .ok out => return ofWordSlice out == Sha2.compress st block 0
    | _ => return false
  else return false

def main (args : List String) : IO Unit := do
  let full := args.contains "--full"
  let seed ← match args.filter (· != "--full") with
    | [] => IO.rand 0 (2 ^ 31)
    | [s] => match s.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"the seed is not a number: {s}")
    | _ => throw (IO.userError "usage: translation_tests [--full] [SEED]")
  IO.setRandSeed seed
  IO.println s!"seed {seed}"
  for f in hashFunctions do
    let start ← IO.monoMsNow
    let nist ← nistCases f full
    let random ← randomCases f
    runCases f (nist ++ random)
    IO.println s!"{f.nistName}: {nist.size} NIST vectors and {random.size} random inputs \
      in {(← IO.monoMsNow) - start} ms"
    (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let blocks := 200
  for _ in [0:blocks] do
    unless ← shaNiCase do
      throw (IO.userError "the translated SHA-NI compression is wrong on a pseudorandom block")
  IO.println s!"SHA-256 with SHA-NI: {blocks} random blocks in {(← IO.monoMsNow) - start} ms"
