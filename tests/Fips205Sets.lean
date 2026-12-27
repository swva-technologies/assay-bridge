import Translated.Fips205.Funs
import VCVio.Algorithms.Keccak
import VCVio.Algorithms.NistDrbg
import VCVio.Algorithms.Sha2

/-!
# The translated SLH-DSA functions on byte strings

Shared by the test programs that run the Lean translation of the crate `fips205`
(`tests/AcvpTests.lean`, `tests/DifferentialTests.lean`): the conversions between byte strings
and the translation's slices and arrays, random number generators for the crate, and the
functions of each of the twelve parameter sets, in two kinds:

* `parameterSets`: the crate's public functions, with its own translated hash code;
* `modelParameterSets`: the crate's generic internal functions with VCVio's hash functions in
  its `Hashers` trait, which run 30 to 80 times faster. The bridge proves the translated hash code
  equal to them.

A translated function that panics or diverges returns an error.
-/

open Aeneas Aeneas.Std VCVio.Algorithms

/-! ## Bytes -/

/-- The bytes of `b`, as a list of the translation's bytes. -/
def toBytes (b : ByteArray) : List U8 := b.data.toList.map fun x => ⟨x.toBitVec⟩

/-- `b` as a slice of the translation; an error if it is too long for one. -/
def toSlice (b : ByteArray) : Except String (Slice U8) :=
  if h : (toBytes b).length ≤ Usize.max then pure (Slice.from _ h)
  else throw "a byte string is too long for a slice"

/-- `b` as an array of `n` bytes of the translation, if it has that length. -/
def toArray? (n : Usize) (b : ByteArray) : Option (Array U8 n) :=
  if h : (toBytes b).length = n.val then some (Array.from _ h) else none

/-- `b` as an array of `n` bytes of the translation; an error if it has another length. -/
def toArray (n : Usize) (b : ByteArray) : Except String (Array U8 n) :=
  match toArray? n b with
  | some a => pure a
  | none => throw s!"expected {n.val} bytes, not {b.size}"

/-- The bytes of an array of the translation. -/
def ofArray {n : Usize} (a : Array U8 n) : ByteArray :=
  ⟨(a.val.map fun x => ⟨x.bv⟩).toArray⟩

/-- The value of a translated computation; an error if it panics or diverges. -/
def eval {α : Type} (r : Aeneas.Std.Result α) : Except String α :=
  match r.match with
  | .ok a => pure a
  | .vis _ _ => throw "the translation panics"
  | .div => throw "the translation diverges"

/-- The value of a translated computation that returns a Rust `Result`. -/
def evalOk {α : Type} (r : Aeneas.Std.Result (core.result.Result α Str)) : Except String α := do
  match ← eval r with
  | .Ok a => pure a
  | .Err _ => throw "the translation returns an error"

/-- Fail with `msg` unless `ok`. -/
def ensure (ok : Bool) (msg : String) : Except String Unit :=
  unless ok do throw msg

/-! ## Randomness -/

/-- A random number generator with one answer to give: a request for exactly those bytes gets
them, and any other request fails. -/
def oneAnswer : fips205.rand_core_1.CryptoRngCore ByteArray where
  CryptoRngInst := ⟨⟩
  RngCoreInst :=
    { next_u32 := fun _ => .fail .panic
      next_u64 := fun _ => .fail .panic
      fill_bytes := fun _ _ => .fail .panic
      try_fill_bytes := fun answer out =>
        if h : answer.size ≠ 0 ∧ (toBytes answer).length = out.val.length then
          .ok (.Ok (), .empty, Slice.from (toBytes answer) (h.2 ▸ out.property))
        else .ok (.Err (), answer, out) }

/-- NIST's AES-256 CTR DRBG as the crate's random number generator: each request for bytes is
one call of `randombytes`, as in the generator of the differential tests' reference. -/
def drbg : fips205.rand_core_1.CryptoRngCore NistDrbg.State where
  CryptoRngInst := ⟨⟩
  RngCoreInst :=
    { next_u32 := fun _ => .fail .panic
      next_u64 := fun _ => .fail .panic
      fill_bytes := fun _ _ => .fail .panic
      try_fill_bytes := fun s out =>
        let (b, s') := NistDrbg.randomBytes s out.val.length
        if h : (toBytes b).length = out.val.length then
          .ok (.Ok (), s', Slice.from (toBytes b) (h ▸ out.property))
        else .fail .panic }

/-- Key generation with seeds from NIST's generator, drawn as `slh_keygen_with_rng` draws them:
`SK.seed`, `SK.prf` and `PK.seed`, one request of `n` bytes each. -/
def keyGenFromDrbg (n : Nat) (keyGen : (skSeed skPrf pkSeed : ByteArray) →
    Except String (ByteArray × ByteArray)) (s : NistDrbg.State) :
    Except String ((ByteArray × ByteArray) × NistDrbg.State) := do
  let (skSeed, s) := NistDrbg.randomBytes s n
  let (skPrf, s) := NistDrbg.randomBytes s n
  let (pkSeed, s) := NistDrbg.randomBytes s n
  return (← keyGen skSeed skPrf pkSeed, s)

/-- Hedged signing with `opt_rand` from NIST's generator, one request of `n` bytes, as
`slh_sign_with_rng` draws it. -/
def signFromDrbg (n : Nat) (sign : (sk random msg ctx : ByteArray) → Except String ByteArray)
    (sk msg ctx : ByteArray) (s : NistDrbg.State) : Except String ByteArray :=
  sign sk (NistDrbg.randomBytes s n).1 msg ctx

/-! ## VCVio's hash functions in place of the translated ones

Executing the translated `libcrux` hash code is 30 to 80 times slower than VCVio's hash functions,
and the bridge proves that it computes them (`Bridge.SlhDsa.shakeRefines`, `sha2Cat1Refines`,
`sha2Cat35Refines`). The translated SLH-DSA functions take their hash functions as an instance of
`hashers::Hashers`, so most tests run them with the instances below, which compute FIPS 205's
hash functions with VCVio's SHAKE256, SHA-256, SHA-512, HMAC and MGF1, as the crate's
`hashers.rs` arranges them. A smaller set of tests runs the crate's public functions with its own
translated hash code, end to end. Every line of output names the hash functions it used. -/

/-- The bytes of a slice of the translation. -/
def sliceBytes (s : Slice U8) : ByteArray := ⟨(s.val.map fun x => ⟨x.bv⟩).toArray⟩

/-- The bytes of a list of slices, joined. -/
def partsBytes (m : Slice (Slice U8)) : ByteArray :=
  m.val.foldl (fun acc s => acc ++ sliceBytes s) .empty

/-- The bytes of an array of byte arrays, joined. -/
def nodesBytes {N L : Usize} (a : Array (Array U8 N) L) : ByteArray :=
  a.val.foldl (fun acc x => acc ++ ofArray x) .empty

/-- The 32 bytes of an address. -/
def adrsBytes (a : fips205.types.Adrs) : ByteArray :=
  [a.f0, a.f1, a.f2, a.f3, a.f4, a.f5, a.f6, a.f7].foldl (fun acc x => acc ++ ofArray x) .empty

/-- The compressed address `ADRSc` of FIPS 205 § 11.2: bytes 3, 8 to 15, 19 and 20 to 31. -/
def adrsCompressed (a : fips205.types.Adrs) : ByteArray :=
  let b := adrsBytes a
  b.extract 3 4 ++ b.extract 8 16 ++ b.extract 19 20 ++ b.extract 20 32

/-- The first `n` bytes of `b`, as an array of the translation. -/
def firstBytes (n : Usize) (b : ByteArray) : Aeneas.Std.Result (Array U8 n) :=
  match toArray? n (b.extract 0 n.val) with
  | some a => .ok a
  | none => .fail .panic

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- FIPS 205's hash functions of the SHAKE parameter sets (§ 11.1), with VCVio's SHAKE256. -/
def shakeModel (K LEN M N : Usize) : fips205.hashers.Hashers Unit K LEN M N where
  h_msg _ r s root m :=
    firstBytes M (Keccak.shake256 (sliceBytes r ++ sliceBytes s ++ sliceBytes root ++
      partsBytes m) M.val)
  prf _ s sk a := firstBytes N (Keccak.shake256 (sliceBytes s ++ adrsBytes a ++ sliceBytes sk) N.val)
  prf_msg _ k r m :=
    firstBytes N (Keccak.shake256 (sliceBytes k ++ sliceBytes r ++ partsBytes m) N.val)
  f _ s a m := firstBytes N (Keccak.shake256 (sliceBytes s ++ adrsBytes a ++ sliceBytes m) N.val)
  h _ s a m1 m2 :=
    firstBytes N (Keccak.shake256 (sliceBytes s ++ adrsBytes a ++ sliceBytes m1 ++
      sliceBytes m2) N.val)
  t_l _ s a ml := firstBytes N (Keccak.shake256 (sliceBytes s ++ adrsBytes a ++ nodesBytes ml) N.val)
  t_len _ s a ml :=
    firstBytes N (Keccak.shake256 (sliceBytes s ++ adrsBytes a ++ nodesBytes ml) N.val)

/-- FIPS 205's hash functions of the SHA-2 parameter sets of category 1 (§ 11.2.1), with VCVio's
SHA-256, HMAC-SHA-256 and MGF1-SHA-256. -/
def sha2Cat1Model (K LEN M N : Usize) : fips205.hashers.Hashers Unit K LEN M N :=
  let thash (s : Slice U8) (a : fips205.types.Adrs) (m : ByteArray) :=
    firstBytes N (Sha2.sha256 (sliceBytes s ++ zeros (64 - N.val) ++ adrsCompressed a ++ m))
  { h_msg := fun _ r s root m =>
      let d := Sha2.sha256 (sliceBytes r ++ sliceBytes s ++ sliceBytes root ++ partsBytes m)
      firstBytes M (Sha2.mgf1 (sliceBytes r ++ sliceBytes s ++ d) M.val)
    prf := fun _ s sk a => thash s a (sliceBytes sk)
    prf_msg := fun _ k r m => firstBytes N (Sha2.hmacSha256 (sliceBytes k) (sliceBytes r ++
      partsBytes m))
    f := fun _ s a m => thash s a (sliceBytes m)
    h := fun _ s a m1 m2 => thash s a (sliceBytes m1 ++ sliceBytes m2)
    t_l := fun _ s a ml => thash s a (nodesBytes ml)
    t_len := fun _ s a ml => thash s a (nodesBytes ml) }

/-- FIPS 205's hash functions of the SHA-2 parameter sets of categories 3 and 5 (§ 11.2.2), with
VCVio's SHA-256, SHA-512, HMAC-SHA-512 and MGF1-SHA-512. -/
def sha2Cat35Model (K LEN M N : Usize) : fips205.hashers.Hashers Unit K LEN M N :=
  let thash256 (s : Slice U8) (a : fips205.types.Adrs) (m : ByteArray) :=
    firstBytes N (Sha2.sha256 (sliceBytes s ++ zeros (64 - N.val) ++ adrsCompressed a ++ m))
  let thash512 (s : Slice U8) (a : fips205.types.Adrs) (m : ByteArray) :=
    firstBytes N (Sha2.sha512 (sliceBytes s ++ zeros (128 - N.val) ++ adrsCompressed a ++ m))
  { h_msg := fun _ r s root m =>
      let d := Sha2.sha512 (sliceBytes r ++ sliceBytes s ++ sliceBytes root ++ partsBytes m)
      firstBytes M (Sha2.mgf1Sha512 (sliceBytes r ++ sliceBytes s ++ d) M.val)
    prf := fun _ s sk a => thash256 s a (sliceBytes sk)
    prf_msg := fun _ k r m => firstBytes N (Sha2.hmacSha512 (sliceBytes k) (sliceBytes r ++
      partsBytes m))
    f := fun _ s a m => thash256 s a (sliceBytes m)
    h := fun _ s a m1 m2 => thash512 s a (sliceBytes m1 ++ sliceBytes m2)
    t_l := fun _ s a ml => thash512 s a (nodesBytes ml)
    t_len := fun _ s a ml => thash512 s a (nodesBytes ml) }

/-- A private key from its `4 n` bytes, without the crate's check of its public root. -/
def privateKeyOf (n : Usize) (b : ByteArray) : Except String (fips205.types.SlhPrivateKey n) := do
  let part (i : Nat) := toArray n (b.extract (i * n.val) ((i + 1) * n.val))
  ensure (b.size == 4 * n.val) s!"expected a private key of {4 * n.val} bytes, not {b.size}"
  return ⟨← part 0, ← part 1, ← part 2, ← part 3⟩

/-- A public key from its `2 n` bytes. -/
def publicKeyOf (n : Usize) (b : ByteArray) : Except String (fips205.types.SlhPublicKey n) := do
  ensure (b.size == 2 * n.val) s!"expected a public key of {2 * n.val} bytes, not {b.size}"
  return ⟨← toArray n (b.extract 0 n.val), ← toArray n (b.extract n.val (2 * n.val))⟩

/-- The message parts that `sign` and `verify` hand to the internal functions: `0`, the length of
the context, the context and the message. -/
def pureParts (msg ctx : ByteArray) : Except String (Slice (Slice U8)) := do
  ensure (ctx.size ≤ 255) "the context is longer than 255 bytes"
  return Array.to_slice (Array.make 4#usize [← toSlice ⟨#[0]⟩, ← toSlice ⟨#[ctx.size.toUInt8]⟩,
    ← toSlice ctx, ← toSlice msg])

/-- The message parts of `hash_sign` and `hash_verify`, if the crate's check accepts the digest
and the identifier. -/
def hashParts (digest oid ctx : ByteArray) : Except String (Option (Slice (Slice U8))) := do
  ensure (ctx.size ≤ 255) "the context is longer than 255 bytes"
  match ← eval (fips205.check_pre_hash (← toSlice digest) (← toSlice oid)) with
  | .Err _ => return none
  | .Ok () =>
    return some (Array.to_slice (Array.make 5#usize [← toSlice ⟨#[1]⟩,
      ← toSlice ⟨#[ctx.size.toUInt8]⟩, ← toSlice ctx, ← toSlice oid, ← toSlice digest]))

/-! ## Parameter sets -/

/-- The translated functions of one parameter set, on byte strings. -/
structure ParameterSet where
  /-- The name in NIST's files. -/
  nistName : String
  /-- The hash functions the translated code runs with, for the output. -/
  hashes : String
  /-- The security parameter `n`, in bytes. -/
  n : Nat
  /-- The length of a signature in bytes. -/
  signatureBytes : Nat
  /-- The serialized public and private key from `SK.seed`, `SK.prf` and `PK.seed`. -/
  keyGen : (skSeed skPrf pkSeed : ByteArray) → Except String (ByteArray × ByteArray)
  /-- `slh_sign`, from the private key, the randomness (empty for none), the message and the
  context. -/
  sign : (sk random msg ctx : ByteArray) → Except String ByteArray
  /-- `hash_slh_sign`, with the digest and the identifier of its hash function. -/
  hashSign : (sk random digest oid ctx : ByteArray) → Except String ByteArray
  /-- `slh_sign_internal`, with the randomizer `opt_rand`; `PK.seed` if that is empty. -/
  signInternal : (sk random msg : ByteArray) → Except String ByteArray
  /-- `slh_verify`. -/
  verify : (pk msg sig ctx : ByteArray) → Except String Bool
  /-- `hash_slh_verify`. -/
  hashVerify : (pk digest oid sig ctx : ByteArray) → Except String Bool
  /-- `slh_verify_internal`. -/
  verifyInternal : (pk msg sig : ByteArray) → Except String Bool
  /-- Key generation drawing its seeds from NIST's generator: the serialized public and private
  key, and the generator after the draws. -/
  keyGenRng : NistDrbg.State → Except String ((ByteArray × ByteArray) × NistDrbg.State)
  /-- Hedged `slh_sign` drawing `opt_rand` from NIST's generator, from the serialized private key,
  the message and the context. -/
  signRng : (sk msg ctx : ByteArray) → NistDrbg.State → Except String ByteArray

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
      hashes := "translated libcrux hashes"
      n := $n
      signatureBytes := $sig
      keyGen := fun skSeed skPrf pkSeed => do
        let (pk, sk) ← eval ($(fn ["KG", "Insts", "Fips205TraitsKeyGenPublicKeyPrivateKey",
          "keygen_from_seed"]) (← toArray $n#usize skSeed) (← toArray $n#usize skPrf)
          (← toArray $n#usize pkSeed))
        let pk' ← eval ($(fn (signer ++ ["get_public_key"])) sk)
        let pkBytes := ofArray (← eval ($(fn (publicKey ++ ["into_bytes"])) pk))
        let pkBytes' := ofArray (← eval ($(fn (publicKey ++ ["into_bytes"])) pk'))
        ensure (pkBytes == pkBytes') "the private key holds another public key"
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
      keyGenRng := fun s => do
        let (keys, s) ← eval ($(fn ["KG", "Insts", "Fips205TraitsKeyGenPublicKeyPrivateKey",
          "try_keygen_with_rng"]) drbg s)
        let (pk, sk) ← evalOk (.ok keys)
        return ((ofArray (← eval ($(fn (publicKey ++ ["into_bytes"])) pk)),
          ofArray (← eval ($(fn (privateKey ++ ["into_bytes"])) sk))), s)
      signRng := fun sk msg ctx s => do
        let sk ← evalOk ($(fn (privateKey ++ ["try_from_bytes"])) (← toArray $skLit#usize sk))
        let (sig, _) ← eval ($(fn (signer ++ ["try_sign_with_rng"])) drbg sk s
          (← toSlice msg) (← toSlice ctx) true)
        return ofArray (← evalOk (.ok sig))
      : ParameterSet })

/-- The parameter sets of FIPS 205, Table 2, through the crate's public functions and its
translated hash code. -/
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

/-- `model_set% "sha2" "128s" n sig a d h hp k len m`: the generic internal functions of the crate
with that parameter set's constants and VCVio's hash functions (`shakeModel`, `sha2Cat1Model` for
SHA-2 with `n = 16`, `sha2Cat35Model` otherwise). The public functions add only the message
parts, the checks of the context and of a digest, and the key formats, which are done here as
they do them. -/
macro "model_set%" family:str set:str n:num sig:num a:num d:num h:num hp:num k:num len:num m:num :
    term => do
  let model := Lean.mkIdent <| if family.getString == "shake" then `shakeModel
    else if n.getNat == 16 then `sha2Cat1Model else `sha2Cat35Model
  let nistName :=
    Lean.Syntax.mkStrLit s!"SLH-DSA-{family.getString.toUpper}-{set.getString}"
  `(let inst := $model $k#usize $len#usize $m#usize $n#usize
    let signParts (sk random : ByteArray) (parts : Slice (Slice U8)) : Except String ByteArray := do
      let sk ← privateKeyOf $n#usize sk
      let random ← if random.size = 0 then pure sk.pk_seed else toArray $n#usize random
      let sig ← evalOk (fips205.slh.slh_sign_internal $a#usize $d#usize $h#usize $hp#usize
        inst () parts sk random)
      return ofArray (← eval (fips205.helpers.SlhDsaSig.serialize $sig#usize sig))
    let verifyParts (pk sig : ByteArray) (parts : Slice (Slice U8)) : Except String Bool := do
      let some sig := toArray? $sig#usize sig | return false
      let sig ← eval (fips205.helpers.SlhDsaSig.deserialize $a#usize $d#usize $hp#usize
        $k#usize $len#usize $n#usize (Array.to_slice sig))
      eval (fips205.slh.slh_verify_internal $h#usize inst () parts sig
        (← publicKeyOf $n#usize pk))
    let keyGen (skSeed skPrf pkSeed : ByteArray) : Except String (ByteArray × ByteArray) := do
      let (sk, pk) ← eval (fips205.slh.slh_keygen_internal $d#usize $h#usize $hp#usize inst ()
        (← toArray $n#usize skSeed) (← toArray $n#usize skPrf) (← toArray $n#usize pkSeed))
      return (ofArray pk.pk_seed ++ ofArray pk.pk_root,
        ofArray sk.sk_seed ++ ofArray sk.sk_prf ++ ofArray sk.pk_seed ++ ofArray sk.pk_root)
    let sign (sk random msg ctx : ByteArray) : Except String ByteArray := do
      signParts sk random (← pureParts msg ctx)
    { nistName := $nistName
      hashes := "VCVio's hashes"
      n := $n
      signatureBytes := $sig
      keyGen
      sign
      keyGenRng := keyGenFromDrbg $n keyGen
      signRng := signFromDrbg $n sign
      hashSign := fun sk random digest oid ctx => do
        let some parts ← hashParts digest oid ctx
          | throw "the crate rejects the digest"
        signParts sk random parts
      signInternal := fun sk random msg => do
        signParts sk random (Array.to_slice (Array.make 1#usize [← toSlice msg]))
      verify := fun pk msg sig ctx => do
        if ctx.size > 255 then return false
        verifyParts pk sig (← pureParts msg ctx)
      hashVerify := fun pk digest oid sig ctx => do
        if ctx.size > 255 then return false
        let some parts ← hashParts digest oid ctx | return false
        verifyParts pk sig parts
      verifyInternal := fun pk msg sig => do
        verifyParts pk sig (Array.to_slice (Array.make 1#usize [← toSlice msg]))
      : ParameterSet })

/-- The parameter sets of FIPS 205, Table 2, with VCVio's hash functions. -/
def modelParameterSets : List ParameterSet := [
  model_set% "shake" "128s" 16 7856 12 7 63 9 14 35 30,
  model_set% "shake" "128f" 16 17088 6 22 66 3 33 35 34,
  model_set% "shake" "192s" 24 16224 14 7 63 9 17 51 39,
  model_set% "shake" "192f" 24 35664 8 22 66 3 33 51 42,
  model_set% "shake" "256s" 32 29792 14 8 64 8 22 67 47,
  model_set% "shake" "256f" 32 49856 9 17 68 4 35 67 49,
  model_set% "sha2" "128s" 16 7856 12 7 63 9 14 35 30,
  model_set% "sha2" "128f" 16 17088 6 22 66 3 33 35 34,
  model_set% "sha2" "192s" 24 16224 14 7 63 9 17 51 39,
  model_set% "sha2" "192f" 24 35664 8 22 66 3 33 51 42,
  model_set% "sha2" "256s" 32 29792 14 8 64 8 22 67 47,
  model_set% "sha2" "256f" 32 49856 9 17 68 4 35 67 49]

