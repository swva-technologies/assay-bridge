import Assay.Kat.Acvp
import Translated.Fips205.Funs
import VCVio.Algorithms.Keccak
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

**Two kinds of run.** Executed, the translated `libcrux` hash code is 30 to 80 times slower than
VCVio's hash functions, so most tests run the crate's generic internal functions with VCVio's
hash functions in its `Hashers` trait (`shakeModel`, `sha2Cat1Model`, `sha2Cat35Model`); the bridge
proves the translated hash code equal to them. A smaller set runs the crate's public functions
with its own translated hash code, end to end. Each line of output names the hash functions used.

By default the tests with VCVio's hash functions are a sample that finishes in minutes: every
verification test, the first key-generation test of each parameter set, the first signing test of
each group with a fast parameter set, and one signing test each with SHAKE-128s and SHA2-128s. End
to end, the first key-generation and the first verification test of each group with a fast
parameter set. `--full` runs every test with VCVio's hash functions, and the end-to-end tests with
every parameter set; it takes hours.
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
def privateKeyOf (n : Usize) (b : ByteArray) : IO (fips205.types.SlhPrivateKey n) := do
  let part (i : Nat) := toArray n (b.extract (i * n.val) ((i + 1) * n.val))
  check (b.size == 4 * n.val) s!"expected a private key of {4 * n.val} bytes, not {b.size}"
  return ⟨← part 0, ← part 1, ← part 2, ← part 3⟩

/-- A public key from its `2 n` bytes. -/
def publicKeyOf (n : Usize) (b : ByteArray) : IO (fips205.types.SlhPublicKey n) := do
  check (b.size == 2 * n.val) s!"expected a public key of {2 * n.val} bytes, not {b.size}"
  return ⟨← toArray n (b.extract 0 n.val), ← toArray n (b.extract n.val (2 * n.val))⟩

/-- The message parts that `sign` and `verify` hand to the internal functions: `0`, the length of
the context, the context and the message. -/
def pureParts (msg ctx : ByteArray) : IO (Slice (Slice U8)) := do
  check (ctx.size ≤ 255) "the context is longer than 255 bytes"
  return Array.to_slice (Array.make 4#usize [← toSlice ⟨#[0]⟩, ← toSlice ⟨#[ctx.size.toUInt8]⟩,
    ← toSlice ctx, ← toSlice msg])

/-- The message parts of `hash_sign` and `hash_verify`, if the crate's check accepts the digest
and the identifier. -/
def hashParts (digest oid ctx : ByteArray) : IO (Option (Slice (Slice U8))) := do
  check (ctx.size ≤ 255) "the context is longer than 255 bytes"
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
      hashes := "translated libcrux hashes"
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
    let signParts (sk random : ByteArray) (parts : Slice (Slice U8)) : IO ByteArray := do
      let sk ← privateKeyOf $n#usize sk
      let random ← if random.size = 0 then pure sk.pk_seed else toArray $n#usize random
      let sig ← evalOk (fips205.slh.slh_sign_internal $a#usize $d#usize $h#usize $hp#usize
        inst () parts sk random)
      return ofArray (← eval (fips205.helpers.SlhDsaSig.serialize $sig#usize sig))
    let verifyParts (pk sig : ByteArray) (parts : Slice (Slice U8)) : IO Bool := do
      let some sig := toArray? $sig#usize sig | return false
      let sig ← eval (fips205.helpers.SlhDsaSig.deserialize $a#usize $d#usize $hp#usize
        $k#usize $len#usize $n#usize (Array.to_slice sig))
      eval (fips205.slh.slh_verify_internal $h#usize inst () parts sig
        (← publicKeyOf $n#usize pk))
    { nistName := $nistName
      hashes := "VCVio's hashes"
      keyGen := fun skSeed skPrf pkSeed => do
        let (sk, pk) ← eval (fips205.slh.slh_keygen_internal $d#usize $h#usize $hp#usize inst ()
          (← toArray $n#usize skSeed) (← toArray $n#usize skPrf) (← toArray $n#usize pkSeed))
        return (ofArray pk.pk_seed ++ ofArray pk.pk_root,
          ofArray sk.sk_seed ++ ofArray sk.sk_prf ++ ofArray sk.pk_seed ++ ofArray sk.pk_root)
      sign := fun sk random msg ctx => do signParts sk random (← pureParts msg ctx)
      hashSign := fun sk random digest oid ctx => do
        let some parts ← hashParts digest oid ctx
          | throw (IO.userError "the crate rejects the digest")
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

/-! ## The vector sets -/

/-- The parameter set of a test. -/
def parameterSet (sets : List ParameterSet) (t : Test) : IO ParameterSet := do
  let set ← t.str "parameterSet"
  match sets.find? (·.nistName == set) with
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
def checkKeyGen (sets : List ParameterSet) (t : Test) : IO Unit := do
  let p ← parameterSet sets t
  let (pk, sk) ← inTest t <| do
    p.keyGen (← t.bytes "skSeed") (← t.bytes "skPrf") (← t.bytes "pkSeed")
  expect t "pk" pk
  expect t "sk" sk

/-- Check a signing test. -/
def checkSigGen (sets : List ParameterSet) (t : Test) : IO Unit := do
  let p ← parameterSet sets t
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
def checkSigVer (sets : List ParameterSet) (t : Test) : IO Unit := do
  let p ← parameterSet sets t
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

/-- NIST's three vector sets on the given parameter sets, each with the number of tests per group
in the default sample. Signing takes a minute or more with the small parameter sets, whose names
end in `s`, so of those groups the sample has two: deterministic signing of a pure message with
SHAKE-128s and with SHA2-128s. -/
def vectorSets (sets : List ParameterSet) : List (Check × (Test → IO Nat)) := [
  (vectorSet "keyGen" 120 (checkKeyGen sets), fun _ => pure 1),
  (vectorSet "sigVer" 504 (checkSigVer sets), fun _ => pure 1000),
  (vectorSet "sigGen" 624 (checkSigGen sets), fun t => do
    let set ← t.str "parameterSet"
    let first := (set == "SLH-DSA-SHAKE-128s" || set == "SLH-DSA-SHA2-128s") &&
      (← t.bool "deterministic") &&
      (← t.str "preHash") == "pure"
    return if set.endsWith "f" || first then 1 else 0)]

/-- The tests per group that run end to end, through the crate's translated hash code: the first
key-generation test and the first verification test of each group, and no signing test. Without
`--full`, only the fast parameter sets. -/
def endToEndCount (full : Bool) (mode set : String) : Nat :=
  if (full || set.endsWith "f") && (mode == "keyGen" || mode == "sigVer") then 1 else 0

/-- Check the groups of the given parameter sets in parallel: in full or the default sample with
VCVio's hash functions, and a few tests per group end to end with the translated ones. -/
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
  for (sets, endToEnd) in [(modelParameterSets, false), (parameterSets, true)] do
    for (c, sample) in vectorSets sets do
      let vectors ← VectorSet.load "kat/acvp" c.file
      let mut group := 0
      for t in vectors.tests do
        if t.tgId == group then continue
        group := t.tgId
        let set ← t.str "parameterSet"
        let count ← if endToEnd then pure (endToEndCount full c.mode set)
          else if full then pure 1000 else sample t
        if selected.contains set && count != 0 then
          let config : Config :=
            { dir := "kat/acvp", testsPerGroup := count, «only» := [toString group] }
          let hashes := (sets.find? (·.nistName == set)).elim "" (·.hashes)
          jobs := jobs.push (s!"{c.mode} group {group}, {set}, {hashes}",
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
