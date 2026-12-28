import Assay.Kat.Acvp
import Bridge.MlKem.Model
import Translated.LibcruxMlKem.Funs
import Translated.LibcruxMlKem.Unchecked

/-!
# The ML-KEM implementations on byte strings

Shared by the test programs that run the Lean translation of the crate `libcrux-ml-kem`
(`tests/MlKemTests.lean`, `tests/MlKemDifferentialTests.lean`). For each of the three parameter
sets, `implementations` has three implementations of key generation, encapsulation, decapsulation
and the key checks:

* the translation built with overflow checks and debug assertions;
* the translation built without them;
* the model that the translation is proved equal to, `Bridge.MlKem`.

The translated code runs with its own translated hash functions. A translated function that panics
or diverges throws an error. The model samples a matrix entry with at most 280 iterations of
`SampleNTT`, and throws an error if they are too few.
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
