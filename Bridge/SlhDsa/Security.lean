module

public import Bridge.SlhDsa.Interface
public import Bridge.SlhDsa.RandomOracle
public import HashSig.SLHDSA.Security.Wire

/-!
# The security bound, at the crate's public functions

VCVio bounds the strong unforgeability (SUF-CMA) of SLH-DSA over one SHAKE256 random oracle
(`SLHDSA.Security.shakeRomScheme`). This file is the second of the two steps from that bound to
the crate (`docs/PLAN.md` § 1.2). It puts the public functions of a parameter set of the crate
together as a signature scheme, `Api.scheme`, and proves it equal to a random-oracle scheme,
`romWireScheme`, with every query answered by SHAKE256 (`Api.scheme_eq`), given the theorems about
each function that `Bridge/SlhDsa/Fips205Sign.lean` proves. VCVio's bound holds for `romWireScheme`
(`romWireScheme_bound`); `Bridge/SlhDsa/Fips205Security.lean` instantiates both for the six SHAKE
parameter sets.

The two schemes have the crate's key and signature formats: byte strings for public keys and
signatures, the crate's own type for private keys. Messages are slices, which is what the crate can
take. The context is fixed for the whole game, and signing is hedged: each signature uses `n` fresh
uniformly random bytes. How the bound transfers to the crate, and what it does not say, is in
`docs/PLAN.md` § 1.2.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete SLHDSA.Security OracleComp OracleSpec
open SignatureAlg fips205
open scoped ENNReal

namespace Bridge

/-! ## Changing the type of the secret key -/

section WithSecretKey

variable {m : Type → Type} [Monad m] {M PK SK SK' S : Type}

/-- The scheme `alg` with its secret keys held as their images under `e`. -/
def withSecretKey (alg : SignatureAlg m M PK SK S) (e : SK ≃ SK') :
    SignatureAlg m M PK SK' S where
  keygen := (fun keys => (keys.1, e keys.2)) <$> alg.keygen
  sign pk sk msg := alg.sign pk (e.symm sk) msg
  verify := alg.verify

/-- A monad morphism commutes with `withSecretKey`. -/
theorem map_withSecretKey [LawfulMonad m] {n : Type → Type} [Monad n] [LawfulMonad n]
    (F : m →ᵐ n) (alg : SignatureAlg m M PK SK S) (e : SK ≃ SK') :
    (withSecretKey alg e).map F = withSecretKey (alg.map F) e := by
  apply SignatureAlg.ext
  · simp only [withSecretKey, map_keygen, MonadHom.mmap_map]
  · rfl
  · rfl

variable {ι : Type} {spec : OracleSpec ι}

/-- An adversary against `withSecretKey alg e` is one against `alg`: it sees the same public key,
oracles and signatures. -/
def withSecretKey.adversary {alg : SignatureAlg (OracleComp spec) M PK SK S} {e : SK ≃ SK'}
    (adv : StrongUnforgeableAdversary (withSecretKey alg e)) : StrongUnforgeableAdversary alg :=
  ⟨adv.main⟩

/-- **Holding the secret key in another form does not change the SUF-CMA advantage.** -/
theorem strongUnforgeableAdvantage_withSecretKey (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (e : SK ≃ SK') (runtime : ProbCompRuntime (OracleComp spec))
    (adv : StrongUnforgeableAdversary (withSecretKey alg e)) :
    strongUnforgeableAdvantage runtime adv =
      strongUnforgeableAdvantage runtime (withSecretKey.adversary adv) := by
  unfold strongUnforgeableAdvantage strongUnforgeableExperiment
  congr 2
  simp only [withSecretKey, bind_map_left]
  refine bind_congr fun keys => ?_
  simp only [runWithSigningOracle, signingOracle, Equiv.symm_apply_apply]
  rfl

end WithSecretKey

end Bridge

namespace Bridge.SlhDsa

/-! ## The random-oracle scheme in the crate's formats -/

section Rom

variable (vp : ValidatedParams) {N : Std.Usize} (hn : N.val = vp.params.n)

/-- The secret keys of the model as those of the crate. -/
def secretKeyEquiv : SecretKeyCore (shakePrimitives vp.params).core ≃ types.SlhPrivateKey N where
  toFun sk := ⟨encodeBytes hn sk.skSeed, encodeBytes hn sk.skPrf, encodeBytes hn sk.pkSeed,
    encodeBytes hn sk.pkRoot⟩
  invFun k := ⟨(encodeBytes hn).symm k.sk_seed, (encodeBytes hn).symm k.sk_prf,
    (encodeBytes hn).symm k.pk_seed, (encodeBytes hn).symm k.pk_root⟩
  left_inv sk := by
    obtain ⟨a, b, c, d⟩ := sk
    have h := fun x : Bytes vp.params.n => (encodeBytes hn).symm_apply_apply x
    exact congr (congr (congr (congrArg SecretKeyCore.mk (h a)) (h b)) (h c)) (h d)
  right_inv k := by simp

/-- The message that pure signing hands to the internal algorithms (FIPS 205, Algorithm 22). -/
def pureMessage (ctx : PureContext) (msg : Slice Std.U8) : List UInt8 :=
  ctx.encode (toBytes msg.val)

/-- `pureMessage` is injective. -/
theorem pureMessage_injective (ctx : PureContext) : Function.Injective (pureMessage ctx) := by
  intro a b h
  have h' := congrArg ofBytes (ctx.encode_injective h)
  rw [ofBytes_toBytes, ofBytes_toBytes] at h'
  exact Slice.ext _ _ h'

/-- **The random-oracle scheme**: VCVio's SLH-DSA over one SHAKE256 oracle with hedged signing, in
the crate's formats. Public keys and signatures are byte strings in FIPS 205's format, which
verification parses strictly; secret keys have the crate's type; a message is a slice, signed in
the context `ctx`. -/
noncomputable def romWireScheme (ctx : PureContext) :=
  Bridge.withSecretKey
    (Wire.scheme (shakeRomScheme vp (fun _ => $ᵗ (shakeCore vp).Y) ($ᵗ (shakeCore vp).PkSeed))
      (pureMessage ctx) (publicKeyCodec (shakeWireCodec vp.params)).canonicalEncoding
      (signatureCodec vp (shakeWireCodec vp.params)).canonicalEncoding)
    (secretKeyEquiv vp hn)

/-- **VCVio's SUF-CMA bound holds for `romWireScheme`**, for every adversary that makes at most
`qh` queries to the random oracle and `qs` signing queries. -/
theorem romWireScheme_bound (set : FipsParameterSet) (hn : N.val = set.params.n)
    (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (romWireScheme set.validatedParams hn ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    strongUnforgeableAdvantage (shakeRuntime set.validatedParams) adv ≤
      byteBoundHedged set.validatedParams qh qs + honestAdrsCount set.validatedParams / 2 ^ 256 *
        weakSeedFactor set.validatedParams (everySeedBoundHedged set.validatedParams qh qs) := by
  refine (Bridge.strongUnforgeableAdvantage_withSecretKey _ _ _ adv).le.trans ?_
  refine (Wire.strongUnforgeableAdvantage_le _ _ (pureMessage_injective ctx) _ _ _).trans ?_
  rw [← shakeStrongAdvantage_def]
  exact shakeStrongAdvantage_le_securityBound_hedged_validatedParams set _
    (Wire.romQueryBound_reduce _ _ _ _ (Bridge.withSecretKey.adversary adv) hadv)

/-- Answering the oracle of `romWireScheme` with SHAKE256 gives FIPS 205's internal algorithms in
the same formats. -/
theorem romWireScheme_map_shakeAnswer (hnm : vp.params.n ≤ vp.params.m) (ctx : PureContext) :
    (romWireScheme vp hn ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer vp))) =
      Bridge.withSecretKey
        (Wire.scheme (internalAlg vp (shakePrimitives vp.params) (fun _ => $ᵗ (shakeCore vp).Y)
            ($ᵗ (shakeCore vp).PkSeed))
          (pureMessage ctx) (publicKeyCodec (shakeWireCodec vp.params)).canonicalEncoding
          (signatureCodec vp (shakeWireCodec vp.params)).canonicalEncoding)
        (secretKeyEquiv vp hn) := by
  rw [romWireScheme, Bridge.map_withSecretKey, Wire.map_scheme,
    shakeRomScheme_map_shakeAnswer_of_le hnm]

end Rom

/-! ## The crate's public functions as a scheme -/

/-- The value of a call that returns, and `d` otherwise. -/
noncomputable def resultValue {α : Type} (r : Result α) (d : α) : α :=
  open Classical in if h : ∃ x, r = ok x then h.choose else d

/-- `resultValue` of a call that returns `x`. -/
theorem resultValue_ok {α : Type} (x d : α) : resultValue (ok x) d = x := by
  have h : ∃ y, (ok x : Result α) = ok y := ⟨x, rfl⟩
  rw [resultValue, dite_eq_left h]
  exact (Result.ok_injective h.choose_spec).symm

/-- The public functions of one parameter set of the crate. -/
structure Api (N PL SL : Std.Usize) (PK : Type) where
  /-- `KG::keygen_from_seed`, from `SK.seed`, `SK.prf` and `PK.seed`. -/
  keygen : Array Std.U8 N → Array Std.U8 N → Array Std.U8 N →
    Result (PK × types.SlhPrivateKey N)
  /-- `PublicKey::into_bytes`. -/
  publicKeyBytes : PK → Result (Array Std.U8 PL)
  /-- `PublicKey::try_from_bytes`. -/
  readPublicKey : Array Std.U8 PL → Result (core.result.Result PK Str)
  /-- `PrivateKey::try_sign_with_rng`, with the generator `streamRng`. -/
  sign : types.SlhPrivateKey N → (ℕ → UInt8) → Slice Std.U8 → Slice Std.U8 → Bool →
    Result (core.result.Result (Array Std.U8 SL) Str × (ℕ → UInt8))
  /-- `PublicKey::verify`. -/
  verify : PK → Slice Std.U8 → Array Std.U8 SL → Slice Std.U8 → Result Bool

/-- A context as a slice. -/
def contextSlice (ctx : PureContext) : Slice Std.U8 :=
  Slice.from (ofBytes ctx.bytes) (by have := ctx.length_le; rw [length_ofBytes]; scalar_tac)

/-- The generator state that returns the bytes of `rnd`, then zeros. -/
def randomizerStream (rnd : List UInt8) : ℕ → UInt8 := fun i => rnd.getD i 0

/-- A list of bytes of the right length as an array. -/
def toArray? (n : Std.Usize) (l : List UInt8) : Option (Array Std.U8 n) :=
  if h : l.length = n.val then some (Array.from (ofBytes l) (by simp [h])) else none

/-- The private key of zeros, which `Api.keys` returns if key generation fails. -/
def zeroKey (N : Std.Usize) : types.SlhPrivateKey N :=
  ⟨Array.repeat N 0#u8, Array.repeat N 0#u8, Array.repeat N 0#u8, Array.repeat N 0#u8⟩

namespace Api

variable {N PL SL : Std.Usize} {PK : Type} (api : Api N PL SL PK)

/-- The keys that key generation returns, as public-key bytes and the crate's private key. -/
noncomputable def keys (r : Result (PK × types.SlhPrivateKey N)) :
    List UInt8 × types.SlhPrivateKey N :=
  resultValue
    (do let (keyP, keyS) ← r; let pk ← api.publicKeyBytes keyP; ok (toBytes pk.val, keyS))
    ([], zeroKey N)

/-- The bytes of a signature that signing returns, or none. -/
noncomputable def signature
    (r : Result (core.result.Result (Array Std.U8 SL) Str × (ℕ → UInt8))) :
    List UInt8 :=
  match (resultValue r (.Err (toStr ""), fun _ => 0)).1 with
  | .Ok sig => toBytes sig.val
  | .Err _ => []

/-- The verdict on a public key and a signature given as byte strings: `false` if one has the wrong
length, which the crate's types rule out. -/
noncomputable def verdict (pk : List UInt8) (msg : Slice Std.U8) (sig : List UInt8)
    (ctx : Slice Std.U8) : Bool :=
  match toArray? PL pk, toArray? SL sig with
  | some pk, some sig =>
    resultValue (api.readPublicKey pk >>= fun r =>
        match r with
        | .Ok key => api.verify key msg sig ctx
        | .Err _ => ok false) false
  | _, _ => false

/-- **The crate's public functions of a parameter set, as a signature scheme**, with the context
`ctx` and hedged signing. Key generation draws the three seeds uniformly and calls
`keygen_from_seed`; signing draws `n` uniformly random bytes and calls `try_sign_with_rng` with a
generator that returns them; verification calls `try_from_bytes` and `verify`. -/
noncomputable def scheme (vp : ValidatedParams) (hn : N.val = vp.params.n) (ctx : PureContext) :
    SignatureAlg ProbComp (Slice Std.U8) (List UInt8) (types.SlhPrivateKey N) (List UInt8) where
  keygen := do
    let pkSeed ← $ᵗ (shakeCore vp).PkSeed
    let skSeed ← $ᵗ (shakeCore vp).SkSeed
    let skPrf ← $ᵗ (shakeCore vp).SkPrf
    pure (api.keys (api.keygen (encodeBytes hn skSeed) (encodeBytes hn skPrf)
      (encodeBytes hn pkSeed)))
  sign _ key msg := do
    let rnd ← $ᵗ (shakeCore vp).Y
    pure (signature (api.sign key (randomizerStream (rnd : Bytes vp.params.n).toList) msg
      (contextSlice ctx) true))
  verify pk msg sig := pure (api.verdict pk msg sig (contextSlice ctx))

/-- `randomizerStream` returns the bytes of `rnd` through `streamRng`. -/
theorem randomizer_stream (n : ℕ) (rnd : Bytes n) :
    Randomizer streamRng n (randomizerStream rnd.toList) true (some rnd.toList)
      (fun i => randomizerStream rnd.toList (n + i)) := by
  refine ⟨rfl, by simp, ?_⟩
  have h : (List.range n).map (randomizerStream rnd.toList) = rnd.toList := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [randomizerStream, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  have := streamRng_fills (randomizerStream rnd.toList) n
  rwa [h] at this

/-- The bytes of a context slice. -/
theorem toBytes_contextSlice (ctx : PureContext) : toBytes (contextSlice ctx).val = ctx.bytes := by
  simp [contextSlice]

variable {SKL : Std.Usize} (vp : ValidatedParams) (hn : N.val = vp.params.n)
  (toY : (shakePrimitives vp.params).PkSeed → (shakePrimitives vp.params).Y)
  (skBytes : types.SlhPrivateKey N → Result (Array Std.U8 SKL))

/-- **The crate's scheme is the random-oracle scheme with SHAKE256 as its oracle**, given the
theorems about the crate's functions that `Bridge/SlhDsa/Fips205Sign.lean` proves for each parameter
set: key generation, the bytes of a private key, signing and verification. -/
theorem scheme_eq (ctx : PureContext) (hnm : vp.params.n ≤ vp.params.m)
    (hPL : PL.val = vp.params.publicKeyBytes) (hSL : SL.val = vp.params.signatureBytes)
    (hkeygen : ∀ skSeed skPrf pkSeed, ∃ keyP keyS pk sk,
      api.keygen skSeed skPrf pkSeed = ok (keyP, keyS) ∧ api.publicKeyBytes keyP = ok pk ∧
      skBytes keyS = ok sk ∧
      keygenBytes vp (shakePrimitives vp.params) (shakeWireCodec vp.params) (toBytes skSeed.val)
        (toBytes skPrf.val) (toBytes pkSeed.val) = some (toBytes pk.val, toBytes sk.val))
    (hsk : ∀ key, ∃ sk out, skBytes key = ok out ∧
      toBytes out.val = encodeSecretKey (shakeWireCodec vp.params) sk ∧
        key = secretKeyEquiv vp hn sk)
    (hsign : ∀ key m c {rng rng' : ℕ → UInt8} {hedged : Bool} {rnd : Option (List UInt8)},
      Randomizer streamRng vp.params.n rng hedged rnd rng' → ∃ sk r, skBytes key = ok sk ∧
        api.sign key rng m c hedged = ok (r, if c.val.length ≤ 255 then rng' else rng) ∧
        resultBytes r = signBytes vp (shakePrimitives vp.params) (shakeWireCodec vp.params) toY
          (toBytes sk.val) (toBytes m.val) (toBytes c.val) rnd)
    (hverify : ∀ pk m sig c, ∃ key, api.readPublicKey pk = ok (.Ok key) ∧
      api.verify key m sig c = ok (verifyBytes vp (shakePrimitives vp.params)
        (shakeWireCodec vp.params) (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
        (toBytes c.val))) :
    api.scheme vp hn ctx =
      (romWireScheme vp hn ctx).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer vp))) := by
  rw [romWireScheme_map_shakeAnswer vp hn hnm ctx]
  apply SignatureAlg.ext
  · simp only [scheme, Bridge.withSecretKey, Wire.scheme, internalAlg, map_bind, map_pure]
    refine bind_congr fun pkSeed => bind_congr fun skSeed => bind_congr fun skPrf => ?_
    obtain ⟨keyP, keyS, pk, sk, h₁, h₂, h₃, h₄⟩ :=
      hkeygen (encodeBytes hn skSeed) (encodeBytes hn skPrf) (encodeBytes hn pkSeed)
    have hd : ∀ v : Bytes vp.params.n,
        (WireCodec.bytes vp.params.n).decode (toBytes (encodeBytes hn v).val) = .ok v := by
      intro v
      rw [encodeBytes_val, toBytes_ofBytes]
      exact WireCodec.decode_encode _ _
    rw [keygenBytes_eq _ _ _ _ _ _ _ _ _ (hd skSeed) (hd skPrf) (hd pkSeed)] at h₄
    obtain ⟨hpk, hsk'⟩ := Prod.mk.inj (Option.some.inj h₄)
    obtain ⟨sk₀, out, hout, hb, rfl⟩ := hsk keyS
    obtain rfl := Result.ok_injective (hout.symm.trans h₃)
    have he : sk₀ = (GeneralScheme.keygenInternal vp (shakePrimitives vp.params) skSeed skPrf
        pkSeed).2 := by
      have := congrArg (decodeSecretKey (shakeWireCodec vp.params)) (hb.symm.trans hsk'.symm)
      simpa using this
    rw [keys, h₁, bind_ok]
    change pure (resultValue (api.publicKeyBytes keyP >>= fun pk => ok (toBytes pk.val, _)) _) = _
    rw [h₂, bind_tc_ok, resultValue_ok, he, ← hpk]
    rfl
  · funext pk key msg
    simp only [scheme, Bridge.withSecretKey, Wire.scheme, internalAlg, map_bind, map_pure]
    refine bind_congr fun rnd => ?_
    obtain ⟨sk₀, out, hout, hb, rfl⟩ := hsk key
    obtain ⟨skb, r, h₁, h₂, h₃⟩ :=
      hsign (secretKeyEquiv vp hn sk₀) msg (contextSlice ctx)
      (randomizer_stream vp.params.n rnd)
    obtain rfl := Result.ok_injective (hout.symm.trans h₁)
    have hc : (toBytes (contextSlice ctx).val).length ≤ 255 := by
      rw [toBytes_contextSlice]
      exact ctx.length_le
    rw [hb] at h₃
    replace h₃ := h₃.trans (signBytes_eq_some vp (shakePrimitives vp.params)
      (shakeWireCodec vp.params) toY _ (toBytes msg.val) _ _ sk₀ rnd (decodeSecretKey_encode _ _)
      (Or.inr ⟨_, rfl, WireCodec.decode_encode _ _⟩) hc)
    rw [h₂, signature, resultValue_ok]
    rcases r with sig | e
    · obtain h := Option.some.inj h₃
      simp only [Equiv.symm_apply_apply]
      rw [h, pureMessage, PureContext.encode, toBytes_contextSlice]
      rfl
    · exact absurd h₃ (by simp [resultBytes])
  · funext pk msg sig
    simp only [scheme, verdict, Bridge.withSecretKey, Wire.scheme, internalAlg,
      WireCodec.canonicalEncoding]
    by_cases hp : pk.length = PL.val
    · by_cases hs : sig.length = SL.val
      · simp only [toArray?, hp, hs, ↓reduceDIte]
        obtain ⟨key, h₁, h₂⟩ := hverify (Array.from (ofBytes pk) (by simp [hp])) msg
          (Array.from (ofBytes sig) (by simp [hs])) (contextSlice ctx)
        rw [h₁, bind_tc_ok]
        simp only [h₂, resultValue_ok]
        rw [verifyBytes_eq _ _ _ _ _ _ _ _ _ rfl rfl]
        simp only [Std.Array.from_val, toBytes_ofBytes, toBytes_contextSlice, decodePublicKey,
          SLHDSA.decodeSignature]
        generalize (publicKeyCodec (shakeWireCodec vp.params)).decode pk = a
        generalize (signatureCodec vp (shakeWireCodec vp.params)).decode sig = b
        rcases a with _ | a <;> rcases b with _ | b <;> try rfl
        simp only [Except.toOption, External.verifyPure, ctx.encode_eq_external]
        rfl
      · rw [WireCodec.decode_eq_error_of_length_ne (signatureCodec vp (shakeWireCodec vp.params))
          _ (by rw [← hSL]; exact hs)]
        simp only [toArray?, hp, hs, ↓reduceDIte, Except.toOption]
        cases ((publicKeyCodec (shakeWireCodec vp.params)).decode pk) <;> rfl
    · rw [WireCodec.decode_eq_error_of_length_ne _ _ (by rw [← hPL]; exact hp)]
      simp only [toArray?, hp, ↓reduceDIte, Except.toOption]

end Api

end Bridge.SlhDsa
