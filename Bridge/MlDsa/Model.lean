module

public import LatticeCrypto.MLDSA.Concrete.Encoding
public import LatticeCrypto.MLDSA.Concrete.NTT
public import LatticeCrypto.MLDSA.Concrete.Rounding
public import LatticeCrypto.MLDSA.Signature
public import VCVio.Algorithms.Keccak
import VCVio.Algorithms.KeccakPrefix

/-!
# The ML-DSA model

VCVio's model of FIPS 204 leaves the hash functions and the samplers to a structure `Primitives`.
Its own executable instance calls C code for the hashes and reads the samplers' SHAKE output from
buffers of fixed length. This file gives an instance in pure Lean that samples as the standard
says, and the model on byte strings, which is what the translated code is compared with.

**Sampling.** Three algorithms of FIPS 204 read SHAKE output until they have what they need:
`RejNTTPoly` (Algorithm 30) and `RejBoundedPoly` (Algorithm 31) keep the numbers in range until
there are 256, and `SampleInBall` (Algorithm 29) skips bytes above its position. Nothing bounds
how much they read. Each is written here as a state machine that reads one byte at a time
(`consume`), and has two versions:

* without a bound (`rejNTTPoly`, `rejBoundedPoly`, `sampleInBall`): the value the machine
  returns if it returns, and zero otherwise. It is the definition theorems are about, and Lean
  cannot run it;
* reading at most `n` bytes (`rejNTTPolyWithin` and the others), which says if they were too few.

`rejNTTPoly_eq`, `rejBoundedPoly_eq` and `sampleInBall_eq` say that the two agree whenever the
second finds its value. `primitives` takes the first and `primitivesWithin n` the second.

**Byte strings.** `keygen`, `signInternal` and `verifyInternal` are FIPS 204's Algorithms 6, 7 and
8 on encoded keys and signatures, through VCVio's `keyGenFromSeed`, `fipsSignLoop` and `fipsVerify`.
Signing makes at most 814 attempts, as the crate does (FIPS 204, Appendix C, allows this bound).
`formatPure` and `formatPreHashShake128` build the message `M'` of Algorithms 2 and 4, the latter
for HashML-DSA with SHAKE128, the one pre-hash the crate offers.
-/

@[expose] public section

open MLDSA MLDSA.Concrete VCVio.Algorithms

namespace Bridge.MlDsa

/-! ## Samplers that read a stream -/

/-- Feed bytes to a state machine one at a time, until it returns a value; `none` if the bytes run
out first. -/
def consume {σ α : Type} (step : σ → UInt8 → σ ⊕ α) : σ → List UInt8 → Option α
  | _, [] => none
  | s, b :: l =>
    match step s b with
    | .inl s' => consume step s' l
    | .inr a => some a

/-- A machine that returns on some bytes returns the same on any longer bytes. -/
theorem consume_append {σ α : Type} (step : σ → UInt8 → σ ⊕ α) :
    ∀ (s : σ) (l r : List UInt8) {a : α}, consume step s l = some a →
      consume step s (l ++ r) = some a
  | _, [], _, _, h => by simp [consume] at h
  | s, b :: l, r, a, h => by
    simp only [List.cons_append, consume] at h ⊢
    cases hs : step s b with
    | inl s' => simp only [hs] at h ⊢; exact consume_append step s' l r h
    | inr a' => simp only [hs] at h ⊢; exact h

/-- The machine run on the first `n` bytes of the stream `xof`; `none` if they are too few. -/
def runWithin {σ α : Type} (step : σ → UInt8 → σ ⊕ α) (init : σ) (xof : ℕ → ByteArray)
    (n : ℕ) : Option α :=
  consume step init (xof n).data.toList

/-- A stream whose shorter outputs are prefixes of its longer ones, as SHAKE's are. -/
def IsStream (xof : ℕ → ByteArray) : Prop :=
  ∀ {n m : ℕ}, n ≤ m → (xof m).data.toList.take n = (xof n).data.toList

/-- On a stream, a value found within `n` bytes is found within any larger number. -/
theorem runWithin_mono {σ α : Type} {step : σ → UInt8 → σ ⊕ α} {init : σ}
    {xof : ℕ → ByteArray} (hxof : IsStream xof) {n m : ℕ} {a : α} (hnm : n ≤ m)
    (h : runWithin step init xof n = some a) : runWithin step init xof m = some a := by
  unfold runWithin at h ⊢
  rw [← List.take_append_drop n (xof m).data.toList, hxof hnm]
  exact consume_append step init _ _ h

open Classical in
/-- The value the machine returns on the stream, if it returns; `default` if it reads forever. -/
noncomputable def run {σ α : Type} (step : σ → UInt8 → σ ⊕ α) (init : σ) (xof : ℕ → ByteArray)
    (default : α) : α :=
  if h : ∃ n, (runWithin step init xof n).isSome then
    (runWithin step init xof h.choose).get h.choose_spec
  else default

/-- A value found within some number of bytes is the value of the machine. -/
theorem run_eq {σ α : Type} {step : σ → UInt8 → σ ⊕ α} {init : σ} {xof : ℕ → ByteArray}
    (hxof : IsStream xof) {n : ℕ} {a : α} (default : α) (h : runWithin step init xof n = some a) :
    run step init xof default = a := by
  have hex : ∃ n, (runWithin step init xof n).isSome := ⟨n, by simp [h]⟩
  simp only [run, hex, ↓reduceDIte]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hex.choose_spec
  rw [Option.get_of_eq_some _ hb]
  rcases le_total n hex.choose with hle | hle
  · exact Option.some_injective _ (hb.symm.trans (runWithin_mono hxof hle h))
  · exact Option.some_injective _ ((runWithin_mono hxof hle hb).symm.trans h)

/-- SHAKE128 is a stream. -/
theorem isStream_shake128 (input : ByteArray) : IsStream (Keccak.shake128 input) :=
  fun hnm => Keccak.take_toList_shake128 input hnm

/-- SHAKE256 is a stream. -/
theorem isStream_shake256 (input : ByteArray) : IsStream (Keccak.shake256 input) :=
  fun hnm => Keccak.take_toList_shake256 input hnm

/-- The polynomial with the given coefficients, zero past the end. -/
def polyOf (coeffs : Array Coeff) : Rq :=
  LatticeCrypto.Poly.ofPi fun i => coeffs.getD i.val 0

/-! ## `RejNTTPoly` (Algorithm 30) -/

/-- One byte of `RejNTTPoly`: the coefficients so far and the bytes of the current group of
three. The third byte completes a candidate `b₀ + 2⁸ b₁ + 2¹⁶ (b₂ mod 128)`
(`CoeffFromThreeBytes`, Algorithm 14), kept if it is below `q`; the 256th coefficient ends it. -/
def rejNTTStep : Array Coeff × List UInt8 → UInt8 → (Array Coeff × List UInt8) ⊕ Tq
  | (coeffs, [b0, b1]), b2 =>
    let z := b0.toNat + 256 * b1.toNat + 65536 * (b2.toNat % 128)
    let coeffs := if z < modulus then coeffs.push (z : Coeff) else coeffs
    if coeffs.size = ringDegree then .inr ⟨polyOf coeffs⟩ else .inl (coeffs, [])
  | (coeffs, pending), b => .inl (coeffs, pending ++ [b])

/-- `RejNTTPoly` on at most `n` bytes of `SHAKE128(input)`. -/
def rejNTTPolyWithin (n : ℕ) (input : ByteArray) : Option Tq :=
  runWithin rejNTTStep (#[], []) (Keccak.shake128 input) n

/-- `RejNTTPoly` (FIPS 204, Algorithm 30): what its loop returns, and zero if it runs forever. -/
noncomputable def rejNTTPoly (input : ByteArray) : Tq :=
  run rejNTTStep (#[], []) (Keccak.shake128 input) 0

/-- A value found within some number of bytes is that of `RejNTTPoly`. -/
theorem rejNTTPoly_eq {input : ByteArray} {n : ℕ} {a : Tq} (h : rejNTTPolyWithin n input = some a) :
    rejNTTPoly input = a :=
  run_eq (isStream_shake128 input) 0 h

/-! ## `RejBoundedPoly` (Algorithm 31) -/

/-- `CoeffFromHalfByte` (FIPS 204, Algorithm 15): a coefficient in `[-η, η]` from a number below
16, or nothing. -/
def coeffFromHalfByte (eta z : ℕ) : Option Coeff :=
  if eta = 2 ∧ z < 15 then some ((2 : ℤ) - ((z % 5 : ℕ) : ℤ))
  else if eta = 4 ∧ z < 9 then some ((4 : ℤ) - (z : ℤ))
  else none

/-- Add the coefficient of a half-byte, if it has one. -/
def pushHalfByte (eta : ℕ) (coeffs : Array Coeff) (z : ℕ) : Array Coeff :=
  match coeffFromHalfByte eta z with
  | some c => coeffs.push c
  | none => coeffs

/-- One byte of `RejBoundedPoly`: its low half-byte, then its high one; the 256th coefficient ends
it, so the high half-byte is not used if the low one gave it. -/
def rejBoundedStep (eta : ℕ) (coeffs : Array Coeff) (b : UInt8) : Array Coeff ⊕ Rq :=
  let coeffs := pushHalfByte eta coeffs (b.toNat % 16)
  if coeffs.size = ringDegree then .inr (polyOf coeffs) else
  let coeffs := pushHalfByte eta coeffs (b.toNat / 16)
  if coeffs.size = ringDegree then .inr (polyOf coeffs) else .inl coeffs

/-- `RejBoundedPoly` on at most `n` bytes of `SHAKE256(input)`. -/
def rejBoundedPolyWithin (eta n : ℕ) (input : ByteArray) : Option Rq :=
  runWithin (rejBoundedStep eta) #[] (Keccak.shake256 input) n

/-- `RejBoundedPoly` (FIPS 204, Algorithm 31): what its loop returns, and zero if it runs
forever. -/
noncomputable def rejBoundedPoly (eta : ℕ) (input : ByteArray) : Rq :=
  run (rejBoundedStep eta) #[] (Keccak.shake256 input) 0

/-- A value found within some number of bytes is that of `RejBoundedPoly`. -/
theorem rejBoundedPoly_eq {eta : ℕ} {input : ByteArray} {n : ℕ} {a : Rq}
    (h : rejBoundedPolyWithin eta n input = some a) : rejBoundedPoly eta input = a :=
  run_eq (isStream_shake256 input) 0 h

/-! ## `SampleInBall` (Algorithm 29) -/

/-- The state of `SampleInBall`: reading the eight bytes of signs, or placing coefficient `i`. -/
inductive BallState where
  /-- `count` of the eight bytes of signs read, giving the little-endian number `signs`. -/
  | signs (count signs : ℕ)
  /-- The signs, the position `i` to fill, and the coefficients so far. -/
  | place (signs i : ℕ) (coeffs : Array Coeff)

/-- One byte of `SampleInBall` with `τ` nonzero coefficients. The first eight bytes are the signs
`h`. Then for `i` from `256 - τ` to `255`: a byte `j ≤ i` sets `c_i := c_j` and
`c_j := (-1)^h[i + τ - 256]`, and a larger byte is skipped. -/
def ballStep (tau : ℕ) : BallState → UInt8 → BallState ⊕ Rq
  | .signs count signs, b =>
    let signs := signs + b.toNat * 256 ^ count
    if count + 1 < 8 then .inl (.signs (count + 1) signs)
    else if ringDegree - tau < ringDegree then
      .inl (.place signs (ringDegree - tau) (Array.replicate ringDegree 0))
    else .inr 0
  | .place signs i coeffs, b =>
    let j := b.toNat
    if j ≤ i then
      let coeffs := coeffs.set! i (coeffs.getD j 0)
      let sign : Coeff := if signs / 2 ^ (i + tau - ringDegree) % 2 = 0 then 1 else -1
      let coeffs := coeffs.set! j sign
      if i + 1 < ringDegree then .inl (.place signs (i + 1) coeffs) else .inr (polyOf coeffs)
    else .inl (.place signs i coeffs)

/-- `SampleInBall` on at most `n` bytes of `SHAKE256(seed)`. -/
def sampleInBallWithin (tau n : ℕ) (seed : ByteArray) : Option Rq :=
  runWithin (ballStep tau) (.signs 0 0) (Keccak.shake256 seed) n

/-- `SampleInBall` (FIPS 204, Algorithm 29): what its loop returns, and zero if it runs
forever. -/
noncomputable def sampleInBall (tau : ℕ) (seed : ByteArray) : Rq :=
  run (ballStep tau) (.signs 0 0) (Keccak.shake256 seed) 0

/-- A value found within some number of bytes is that of `SampleInBall`. -/
theorem sampleInBall_eq {tau : ℕ} {seed : ByteArray} {n : ℕ} {a : Rq}
    (h : sampleInBallWithin tau n seed = some a) : sampleInBall tau seed = a :=
  run_eq (isStream_shake256 seed) 0 h

/-! ## The hash functions and the samplers -/

/-- `IntegerToBytes(n, 2)`: the two bytes of `n`, little-endian. -/
def twoBytes (n : ℕ) : ByteArray :=
  ⟨#[n.toUInt8, (n / 256).toUInt8]⟩

/-- `H(input, n)` (FIPS 204, § 3.7): `n` bytes of SHAKE256. -/
def hashBytes (input : ByteArray) (n : ℕ) : Bytes n :=
  byteArrayToVector (Keccak.shake256 input n) 0 n

/-- The seed of `ExpandA` for the entry in row `r` and column `s`: `ρ ‖ s ‖ r`. -/
def entrySeed (rho : Bytes 32) (r s : ℕ) : ByteArray :=
  (vectorToByteArray rho).push s.toUInt8 |>.push r.toUInt8

/-- The hash functions and samplers of FIPS 204, with `sampleNTT` for `RejNTTPoly`, `sampleEta` for
`RejBoundedPoly` and `sampleBall` for `SampleInBall`. The rounding, the hint and the encoding of
`w₁` are VCVio's. -/
def primitivesWith (sampleNTT : ByteArray → Tq) (sampleEta : ℕ → ByteArray → Rq)
    (sampleBall : ℕ → ByteArray → Rq) (p : Params) : Primitives p where
  High := High
  Power2High := Power2High
  Hint := Hint
  expandSeed seed :=
    let out := Keccak.shake256 ((vectorToByteArray seed).push p.k.toUInt8 |>.push p.l.toUInt8) 128
    (byteArrayToVector out 0 32, byteArrayToVector out 32 64, byteArrayToVector out 96 32)
  expandA rho := Vector.ofFn fun r => Vector.ofFn fun s => sampleNTT (entrySeed rho r s)
  expandS rhoPrime :=
    (Vector.ofFn fun r => sampleEta p.eta (vectorToByteArray rhoPrime ++ twoBytes r),
      Vector.ofFn fun r => sampleEta p.eta (vectorToByteArray rhoPrime ++ twoBytes (p.l + r)))
  expandMask rhoPrime kappa := Vector.ofFn fun r =>
    polyZUnpack p
      (Keccak.shake256 (vectorToByteArray rhoPrime ++ twoBytes (kappa + r)) (polyZPackedBytes p))
  sampleInBall cTilde := sampleBall p.tau (vectorToByteArray cTilde)
  hashMessage tr msg := hashBytes (vectorToByteArray tr ++ ⟨msg.toArray⟩) 64
  hashPrivateSeed key rnd mu :=
    hashBytes (vectorToByteArray key ++ vectorToByteArray rnd ++ vectorToByteArray mu) 64
  hashCommitment mu w1 := hashBytes (vectorToByteArray mu ++ ⟨w1.toArray⟩) (p.lambda / 4)
  hashPublicKey rho t1 := hashBytes (pkEncode p rho t1) 64
  highBits := highBits p
  highBitsShift := highBitsShift p
  lowBits := lowBits p
  makeHint := makeHint p
  useHint := useHint p
  power2Round := power2Round
  power2RoundShift := power2RoundShift
  w1Encode := w1Encode p
  hintWeight h := h.toList.foldl (fun acc hi => acc + hintWeight hi) 0

/-- The three samplers of a model. -/
structure Samplers where
  /-- `RejNTTPoly`, on the seed of a matrix entry. -/
  ntt : ByteArray → Tq
  /-- `RejBoundedPoly` with the given `η`, on the seed of a secret polynomial. -/
  eta : ℕ → ByteArray → Rq
  /-- `SampleInBall` with the given `τ`, on the commitment hash. -/
  ball : ℕ → ByteArray → Rq

/-- The hash functions and samplers of FIPS 204 with these samplers. -/
abbrev Samplers.prims (s : Samplers) (p : Params) : Primitives p :=
  primitivesWith s.ntt s.eta s.ball p

/-- The samplers of FIPS 204. -/
noncomputable def exact : Samplers := ⟨rejNTTPoly, rejBoundedPoly, sampleInBall⟩

/-- The samplers reading at most `n` bytes of SHAKE output each, which give zero if they are too
few. Lean can run these. -/
def within (n : ℕ) : Samplers :=
  ⟨fun input => (rejNTTPolyWithin n input).getD 0,
    fun eta input => (rejBoundedPolyWithin eta n input).getD 0,
    fun tau seed => (sampleInBallWithin tau n seed).getD 0⟩

/-! ## The algorithms of FIPS 204, § 6, on byte strings -/

/-- The number of signing attempts before giving up, as in the crate. FIPS 204, Appendix C, allows
an implementation to stop after at least 814. -/
def signingAttempts : ℕ := 814

/-- The secret key in its encoding (FIPS 204, Algorithm 25). -/
def decodeSk (p : Params) (sk : ByteArray) : SecretKey p :=
  let (rho, key, tr, s1, s2, t0) := skDecode p sk
  ⟨rho, key, tr, s1, s2, t0⟩

/-- `ML-DSA.KeyGen_internal` (FIPS 204, Algorithm 6): the encoded public and secret key. -/
def keygen (s : Samplers) (p : Params) (seed : Bytes 32) : ByteArray × ByteArray :=
  let (pk, sk) := keyGenFromSeed p (s.prims p) concreteNTTRingOps seed
  (pkEncode p pk.rho pk.t1, skEncode p sk.rho sk.key sk.tr sk.s1 sk.s2 sk.t0)

/-- `ML-DSA.Sign_internal` (FIPS 204, Algorithm 7) on the message `M'` with the randomness `rnd`:
the encoded signature, or `none` if every attempt is rejected. -/
def signInternal (s : Samplers) (p : Params) (sk : ByteArray) (msg : List Byte) (rnd : Bytes 32) :
    Option ByteArray :=
  let prims := s.prims p
  let sk := decodeSk p sk
  let mu := prims.hashMessage sk.tr msg
  let rhoPrime := prims.hashPrivateSeed sk.key rnd mu
  (fipsSignLoop p prims concreteNTTRingOps sk (prims.expandA sk.rho) mu rhoPrime
    signingAttempts).map fun sig => sigEncode p sig.cTilde sig.z sig.h

/-- `ML-DSA.Verify_internal` (FIPS 204, Algorithm 8) on the message `M'`: false if the signature
does not decode. -/
def verifyInternal (s : Samplers) (p : Params) (pk : ByteArray) (msg : List Byte)
    (sig : ByteArray) : Bool :=
  let (rho, t1) := pkDecode p pk
  match sigDecode p sig with
  | some (cTilde, z, h) =>
    fipsVerify p (s.prims p) concreteNTTRingOps ⟨rho, t1⟩ msg ⟨cTilde, z, h⟩
  | none => false

/-- `M'` of `ML-DSA.Sign` and `ML-DSA.Verify` (FIPS 204, Algorithms 2 and 3):
`0 ‖ |ctx| ‖ ctx ‖ M`, or `none` if the context is longer than 255 bytes. -/
def formatPure (ctx msg : ByteArray) : Option (List Byte) :=
  if ctx.size ≤ 255 then some ([0, ctx.size.toUInt8] ++ ctx.data.toList ++ msg.data.toList)
  else none

/-- The DER encoding of the OID of SHAKE128, 2.16.840.1.101.3.4.2.11. -/
def shake128Oid : List Byte := [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x0b]

/-- `M'` of `HashML-DSA.Sign` and `HashML-DSA.Verify` (FIPS 204, Algorithms 4 and 5) with SHAKE128:
`1 ‖ |ctx| ‖ ctx ‖ OID ‖ SHAKE128(M, 256)`, or `none` if the context is longer than 255 bytes. -/
def formatPreHashShake128 (ctx msg : ByteArray) : Option (List Byte) :=
  if ctx.size ≤ 255 then
    some ([1, ctx.size.toUInt8] ++ ctx.data.toList ++ shake128Oid ++
      (Keccak.shake128 msg 32).data.toList)
  else none

/-! ## When the bounded samplers suffice -/

section Within

variable (p : Params) (n : ℕ)

/-- Whether `n` bytes suffice for every entry of the matrix of `ρ`. -/
def matrixWithin (rho : Bytes 32) : Bool :=
  (List.range p.k).all fun r => (List.range p.l).all fun s =>
    (rejNTTPolyWithin n (entrySeed rho r s)).isSome

/-- Whether `n` bytes suffice for every polynomial of the secret vectors of `ρ'`. -/
def secretsWithin (rhoPrime : Bytes 64) : Bool :=
  (List.range (p.l + p.k)).all fun r =>
    (rejBoundedPolyWithin p.eta n (vectorToByteArray rhoPrime ++ twoBytes r)).isSome

/-- Whether `n` bytes suffice for every sampler of key generation from `seed`. -/
def keygenWithin (seed : Bytes 32) : Bool :=
  let (rho, rhoPrime, _) := ((within n).prims p).expandSeed seed
  matrixWithin p n rho && secretsWithin p n rhoPrime

/-- The commitment hash `c̃` of signing attempt `κ` (FIPS 204, Algorithm 7, lines 11 to 15). -/
def attemptHash (prims : Primitives p) (aHat : TqMatrix p.k p.l) (mu rhoPrime : Bytes 64)
    (kappa : ℕ) : CommitHashBytes p :=
  let w := concreteNTTRingOps.coeffMatVecMul aHat (prims.expandMask rhoPrime kappa)
  prims.hashCommitment mu (prims.w1Encode (prims.highBitsVec w))

/-- Whether `n` bytes suffice for `SampleInBall` in the attempts from number `i` on, up to the
first that is accepted. -/
def attemptsWithin (sk : SecretKey p) (aHat : TqMatrix p.k p.l) (mu rhoPrime : Bytes 64)
    (i : ℕ) : Bool :=
  if i < signingAttempts then
    let prims := (within n).prims p
    (sampleInBallWithin p.tau n
        (vectorToByteArray (attemptHash p prims aHat mu rhoPrime (i * p.l)))).isSome &&
      ((fipsSignAttempt p prims concreteNTTRingOps sk aHat mu rhoPrime (i * p.l)).isSome ||
        attemptsWithin sk aHat mu rhoPrime (i + 1))
  else true
termination_by signingAttempts - i

/-- Whether `n` bytes suffice for every sampler of `signInternal`: the matrix, and `SampleInBall`
in each attempt made. -/
def signWithin (sk : ByteArray) (msg : List Byte) (rnd : Bytes 32) : Bool :=
  let prims := (within n).prims p
  let sk := decodeSk p sk
  let mu := prims.hashMessage sk.tr msg
  matrixWithin p n sk.rho &&
    attemptsWithin p n sk (prims.expandA sk.rho) mu (prims.hashPrivateSeed sk.key rnd mu) 0

/-- Whether `n` bytes suffice for every sampler of `verifyInternal`. -/
def verifyWithin (pk sig : ByteArray) : Bool :=
  matrixWithin p n (pkDecode p pk).1 &&
    match sigDecode p sig with
    | some (cTilde, _, _) => (sampleInBallWithin p.tau n (vectorToByteArray cTilde)).isSome
    | none => true

end Within

/-! ## The bounded samplers agree with the unbounded ones

When `keygenWithin` or `verifyWithin` holds, the runnable samplers give the same bytes as the
unbounded ones, so a test run of `within n` checks `exact`. The same statement for signing,
`sign_within`, is in `Bridge.MlDsa.SignWithin`. -/

/-- If `n` bytes suffice for every entry of the matrix, `ExpandA` with bounded sampling is
`ExpandA`. -/
theorem expandA_within {p : Params} {n : ℕ} {rho : Bytes 32} (h : matrixWithin p n rho) :
    (exact.prims p).expandA rho = ((within n).prims p).expandA rho := by
  -- Each entry is a sampler run that `rejNTTPoly_eq` identifies with its bounded run.
  simp only [matrixWithin, List.all_eq_true, List.mem_range] at h
  simp only [Samplers.prims, primitivesWith, exact, within]
  congr 1; funext r; congr 1; funext s
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h r r.isLt s s.isLt)
  rw [rejNTTPoly_eq ha, ha, Option.getD_some]

/-- If `keygenWithin` holds, key generation with bounded sampling is key generation. -/
theorem keygen_within {p : Params} {n : ℕ} {seed : Bytes 32} (h : keygenWithin p n seed) :
    keygen exact p seed = keygen (within n) p seed := by
  -- The matrix and the secret vectors agree entry by entry; the rest is the same term.
  rcases hE : ((within n).prims p).expandSeed seed with ⟨rho, rhoPrime, key⟩
  have hE' : (exact.prims p).expandSeed seed = (rho, rhoPrime, key) := hE
  simp only [keygenWithin, hE, Bool.and_eq_true, matrixWithin, secretsWithin, List.all_eq_true,
    List.mem_range] at h
  have hA : (exact.prims p).expandA rho = ((within n).prims p).expandA rho := by
    simp only [Samplers.prims, primitivesWith, exact, within]
    congr 1; funext r; congr 1; funext s
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h.1 r r.isLt s s.isLt)
    rw [rejNTTPoly_eq ha, ha, Option.getD_some]
  have hS : (exact.prims p).expandS rhoPrime = ((within n).prims p).expandS rhoPrime := by
    simp only [Samplers.prims, primitivesWith, exact, within]
    congr 1 <;> (congr 1; funext r)
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h.2 r (by omega))
      rw [rejBoundedPoly_eq ha, ha, Option.getD_some]
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h.2 (p.l + r) (by omega))
      rw [rejBoundedPoly_eq ha, ha, Option.getD_some]
  unfold keygen keyGenFromSeed
  rw [hE, hE']
  simp only [hA, hS]
  rfl

/-- If `verifyWithin` holds, verification with bounded sampling is verification. -/
theorem verify_within {p : Params} {n : ℕ} {pk sig : ByteArray} (msg : List Byte)
    (h : verifyWithin p n pk sig) :
    verifyInternal exact p pk msg sig = verifyInternal (within n) p pk msg sig := by
  -- The matrix agrees by `expandA_within`, and the challenge by `sampleInBall_eq`.
  simp only [verifyWithin, Bool.and_eq_true] at h
  obtain ⟨hA, hB⟩ := h
  unfold verifyInternal
  rcases hD : sigDecode p sig with _ | ⟨cTilde, z, hint⟩
  · rfl
  · simp only [hD] at hB
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hB
    have hBall :
        (exact.prims p).sampleInBall cTilde = ((within n).prims p).sampleInBall cTilde := by
      simp only [Samplers.prims, primitivesWith, exact, within]
      rw [sampleInBall_eq hc, hc, Option.getD_some]
    simp only [fipsVerify, expandA_within hA, hBall]
    rfl

end Bridge.MlDsa
