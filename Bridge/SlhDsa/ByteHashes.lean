module

public import HashSig.SLHDSA.Concrete.Codec

/-!
# Hash families on byte strings

FIPS 205 instantiates SLH-DSA with two families of hash functions, SHAKE and SHA-2. In VCVio's
model both are bundles of `Primitives` whose seeds and nodes are byte vectors of `n` bytes, with
the identity as wire codec (`shakePrimitives`, `sha2Primitives`, `shakeWireCodec`,
`sha2WireCodec`). They differ only in the hash functions and in the address key.

`ByteHashes p` is that common shape: the address key and the five functions. Its bundle of
primitives `ByteHashes.prims` and its codec `ByteHashes.codec` are, by definition, those of the
model for `shakeHashes` and `sha2Hashes`. The bridge proves the parts that do not depend on the
hash family once, for every `ByteHashes`.
-/

@[expose] public section

open SLHDSA SLHDSA.Concrete

namespace Bridge.SlhDsa

/-- A family of SLH-DSA hash functions on byte vectors of `n` bytes: the address key and the
functions `Thash`, `PRF`, `PRF_msg` and `H_msg` of VCVio's `Primitives`. -/
structure ByteHashes (p : Params) where
  /-- The fixed-width address key. -/
  AdrsKey : Type
  /-- The address key of an address. -/
  adrsToKey : Adrs → AdrsKey
  /-- The tweakable hash, with `F`, `H` and `T_l` as its views. -/
  Thash : Bytes p.n → AdrsKey → List (Bytes p.n) → Bytes p.n
  /-- `PRF`. -/
  PRF : Bytes p.n → Bytes p.n → Adrs → Bytes p.n
  /-- `PRF_msg`. -/
  PRFmsg : Bytes p.n → Bytes p.n → List Byte → Bytes p.n
  /-- `H_msg`. -/
  Hmsg : Bytes p.n → Bytes p.n → Bytes p.n → List Byte → Bytes p.m

namespace ByteHashes

variable {p : Params}

/-- The bundle of primitives of a family: seeds and nodes are byte vectors. -/
def prims (B : ByteHashes p) : Primitives p where
  PkSeed := Bytes p.n
  SkSeed := Bytes p.n
  SkPrf := Bytes p.n
  Y := Bytes p.n
  AdrsKey := B.AdrsKey
  adrsToKey := B.adrsToKey
  Thash := B.Thash
  PRF := B.PRF
  PRFmsg := B.PRFmsg
  Hmsg := B.Hmsg
  yToBytes := id

/-- The wire codec of a family: every field is written as its bytes. -/
def codec (B : ByteHashes p) : CoreWireCodec p B.prims.core where
  pkSeed := WireCodec.bytes p.n
  skSeed := WireCodec.bytes p.n
  skPrf := WireCodec.bytes p.n
  y := WireCodec.bytes p.n
  y_toBytes := fun _ => rfl

/-- The randomizer of deterministic signing, FIPS 205's Algorithm 19 line 2: `PK.seed`. -/
def randomizer (B : ByteHashes p) : B.prims.PkSeed → B.prims.Y := id

/-- Nodes of a family can be compared. -/
instance (B : ByteHashes p) : DecidableEq B.prims.Y := inferInstanceAs (DecidableEq (Bytes p.n))

end ByteHashes

/-- The SHAKE family of FIPS 205. -/
def shakeHashes (p : Params) : ByteHashes p :=
  ⟨Bytes 32, Adrs.toVector, shakeThash p, shakePRF, shakePRFmsg, shakeHmsg p⟩

/-- The SHA-2 family of FIPS 205. -/
def sha2Hashes (p : Params) : ByteHashes p where
  AdrsKey := Bytes 22
  adrsToKey := sha2AdrsKey
  Thash := sha2Thash p
  PRF := fun pkSeed skSeed address => checkedNodeOrZero (sha2PRFChecked pkSeed skSeed address)
  PRFmsg := sha2PRFmsg
  Hmsg := sha2Hmsg p

/-- The SHAKE family's bundle is the model's. -/
theorem shakeHashes_prims (p : Params) : (shakeHashes p).prims = shakePrimitives p := rfl

/-- The SHA-2 family's bundle is the model's. -/
theorem sha2Hashes_prims (p : Params) : (sha2Hashes p).prims = sha2Primitives p := rfl

/-- The SHAKE family's codec is the model's. -/
theorem shakeHashes_codec (p : Params) : (shakeHashes p).codec = shakeWireCodec p := rfl

/-- The SHA-2 family's codec is the model's. -/
theorem sha2Hashes_codec (p : Params) : (sha2Hashes p).codec = sha2WireCodec p := rfl

/-- The SHAKE family's randomizer is the model's. -/
theorem shakeHashes_randomizer (p : Params) :
    (shakeHashes p).randomizer = shakeRandomizerOfPkSeed p := rfl

/-- The SHA-2 family's randomizer is the model's. -/
theorem sha2Hashes_randomizer (p : Params) :
    (sha2Hashes p).randomizer = sha2RandomizerOfPkSeed p := rfl

end Bridge.SlhDsa
