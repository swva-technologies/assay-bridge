module

public import Bridge.SlhDsa.Security
public import Bridge.SlhDsa.Sha2Rom
public import HashSig.SLHDSA.Security.Sha2Bound

/-!
# The security bound of the SHA-2 sets, at the crate's public functions

The counterpart of `Bridge/SlhDsa/Security.lean` for the six SHA-2 parameter sets. VCVio bounds
the strong unforgeability (SUF-CMA) of SLH-DSA-SHA2 with SHA-256 and SHA-512 as random oracles at
the layouts of FIPS 205 §11.2 (`SLHDSA.Security.sha2RomScheme`,
`SLHDSA.Security.sha2StrongAdvantage_le_sha2Bound_validatedParams`). This file puts that scheme in
the crate's formats (`sha2RomWireScheme`), carries VCVio's bound over to it
(`sha2RomWireScheme_bound`), and proves that the crate's public functions, as a signature scheme,
are `sha2RomWireScheme` with every query answered by SHA-256 and SHA-512 (`Api.sha2Scheme_eq`).

The crate's SHA-2 code is proved on messages of fewer than `2 ^ 59 - 257` bytes, so the messages of
both schemes are slices of that length (`ShortSlice`). The bound is for a fixed context and hedged
signing, as for SHAKE.

The steps that do not depend on the hash family are proved once, for every `ByteHashes` and any
type of messages: the crate's public functions as a scheme (`Api.byteScheme`) are the model's
internal algorithms in the crate's formats (`Api.byteScheme_eq`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete SLHDSA.Security OracleComp OracleSpec
open SignatureAlg fips205
open scoped ENNReal

namespace Bridge.SlhDsa

/-! ## Any family of hash functions on byte strings -/

section Bytes

variable {p : Params}

instance (B : ByteHashes p) : SampleableType B.prims.SkSeed :=
  inferInstanceAs (SampleableType (Bytes p.n))

instance (B : ByteHashes p) : SampleableType B.prims.SkPrf :=
  inferInstanceAs (SampleableType (Bytes p.n))

instance (B : ByteHashes p) : SampleableType B.prims.PkSeed :=
  inferInstanceAs (SampleableType (Bytes p.n))

instance (B : ByteHashes p) : SampleableType B.prims.Y :=
  inferInstanceAs (SampleableType (Bytes p.n))

variable (vp : ValidatedParams) (B : ByteHashes vp.params) {N : Std.Usize}
  (hn : N.val = vp.params.n)

/-- The secret keys of the model as those of the crate, for a family on byte strings. -/
def byteSecretKeyEquiv : SecretKeyCore B.prims.core ≃ types.SlhPrivateKey N where
  toFun sk := ⟨encodeBytes hn sk.skSeed, encodeBytes hn sk.skPrf, encodeBytes hn sk.pkSeed,
    encodeBytes hn sk.pkRoot⟩
  invFun k := ⟨(encodeBytes hn).symm k.sk_seed, (encodeBytes hn).symm k.sk_prf,
    (encodeBytes hn).symm k.pk_seed, (encodeBytes hn).symm k.pk_root⟩
  left_inv sk := by
    obtain ⟨a, b, c, d⟩ := sk
    have h := fun x : Bytes vp.params.n => (encodeBytes hn).symm_apply_apply x
    exact congr (congr (congr (congrArg SecretKeyCore.mk (h a)) (h b)) (h c)) (h d)
  right_inv k := by simp

/-- A scheme of the model in the crate's formats, for a family on byte strings: public keys and
signatures are byte strings in FIPS 205's format, which verification parses strictly; secret keys
have the crate's type; a message is read as a slice by `msg` and signed in the context `ctx`. -/
noncomputable def byteWireScheme {ι : Type} {spec : OracleSpec ι} {Msg : Type}
    (alg : SignatureAlg (OracleComp spec) (List SLHDSA.Byte) (PublicKeyCore B.prims.core)
      (SecretKeyCore B.prims.core) (GeneralScheme.SignatureCore vp B.prims.core))
    (msg : Msg → Slice Std.U8) (ctx : PureContext) :=
  Bridge.withSecretKey
    (Wire.scheme alg (pureMessage ctx ∘ msg) (publicKeyCodec B.codec).canonicalEncoding
      (signatureCodec vp B.codec).canonicalEncoding)
    (byteSecretKeyEquiv vp B hn)

namespace Api

variable {PL SL : Std.Usize} {PK : Type} (api : Api N PL SL PK)

/-- **The crate's public functions of a parameter set, as a signature scheme**, for a family on
byte strings, messages read as slices by `msg`, the context `ctx` and hedged signing. Key
generation draws the three seeds uniformly and calls `keygen_from_seed`; signing draws `n`
uniformly random bytes and calls `try_sign_with_rng` with a generator that returns them;
verification calls `try_from_bytes` and `verify`. -/
noncomputable def byteScheme {Msg : Type} (msg : Msg → Slice Std.U8) (ctx : PureContext) :
    SignatureAlg ProbComp Msg (List UInt8) (types.SlhPrivateKey N) (List UInt8) where
  keygen := do
    let pkSeed ← $ᵗ B.prims.PkSeed
    let skSeed ← $ᵗ B.prims.SkSeed
    let skPrf ← $ᵗ B.prims.SkPrf
    pure (api.keys (api.keygen (encodeBytes hn skSeed) (encodeBytes hn skPrf)
      (encodeBytes hn pkSeed)))
  sign _ key m := do
    let rnd ← $ᵗ B.prims.Y
    pure (signature (api.sign key (randomizerStream (rnd : Bytes vp.params.n).toList) (msg m)
      (contextSlice ctx) true))
  verify pk m sig := pure (api.verdict pk (msg m) sig (contextSlice ctx))

variable {SKL : Std.Usize} (toY : B.prims.PkSeed → B.prims.Y)
  (skBytes : types.SlhPrivateKey N → Result (Array Std.U8 SKL))

/-- **The crate's scheme is the model's internal algorithms in the crate's formats**, for a family
on byte strings, given the theorems about the crate's functions for a parameter set: key
generation, the bytes of a private key, and signing and verification on the messages that `msg`
returns. -/
theorem byteScheme_eq {Msg : Type} (msg : Msg → Slice Std.U8) (ctx : PureContext)
    (hPL : PL.val = vp.params.publicKeyBytes) (hSL : SL.val = vp.params.signatureBytes)
    (hkeygen : ∀ skSeed skPrf pkSeed, ∃ keyP keyS pk sk,
      api.keygen skSeed skPrf pkSeed = ok (keyP, keyS) ∧ api.publicKeyBytes keyP = ok pk ∧
      skBytes keyS = ok sk ∧
      keygenBytes vp B.prims B.codec (toBytes skSeed.val) (toBytes skPrf.val) (toBytes pkSeed.val) =
        some (toBytes pk.val, toBytes sk.val))
    (hsk : ∀ key, ∃ sk out, skBytes key = ok out ∧
      toBytes out.val = encodeSecretKey B.codec sk ∧ key = byteSecretKeyEquiv vp B hn sk)
    (hsign : ∀ key (m : Msg) c {rng rng' : ℕ → UInt8} {hedged : Bool} {rnd : Option (List UInt8)},
      Randomizer streamRng vp.params.n rng hedged rnd rng' → ∃ sk r, skBytes key = ok sk ∧
        api.sign key rng (msg m) c hedged = ok (r, if c.val.length ≤ 255 then rng' else rng) ∧
        resultBytes r = signBytes vp B.prims B.codec toY (toBytes sk.val) (toBytes (msg m).val)
          (toBytes c.val) rnd)
    (hverify : ∀ pk (m : Msg) sig c, ∃ key, api.readPublicKey pk = ok (.Ok key) ∧
      api.verify key (msg m) sig c = ok (verifyBytes vp B.prims B.codec (toBytes pk.val)
        (toBytes (msg m).val) (toBytes sig.val) (toBytes c.val))) :
    api.byteScheme vp B hn msg ctx =
      byteWireScheme vp B hn (internalAlg vp B.prims (fun _ => $ᵗ B.prims.Y) ($ᵗ B.prims.PkSeed))
        msg ctx := by
  apply SignatureAlg.ext
  · simp only [byteScheme, byteWireScheme, Bridge.withSecretKey, Wire.scheme, internalAlg,
      map_bind, map_pure]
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
    have he : sk₀ = (GeneralScheme.keygenInternal vp B.prims skSeed skPrf pkSeed).2 := by
      have := congrArg (decodeSecretKey B.codec) (hb.symm.trans hsk'.symm)
      simpa using this
    rw [keys, h₁, bind_ok]
    change pure (resultValue (api.publicKeyBytes keyP >>= fun pk => ok (toBytes pk.val, _)) _) = _
    rw [h₂, bind_tc_ok, resultValue_ok, he, ← hpk]
    rfl
  · funext pk key m
    simp only [byteScheme, byteWireScheme, Bridge.withSecretKey, Wire.scheme, internalAlg,
      map_bind, map_pure]
    refine bind_congr fun rnd => ?_
    obtain ⟨sk₀, out, hout, hb, rfl⟩ := hsk key
    obtain ⟨skb, r, h₁, h₂, h₃⟩ :=
      hsign (byteSecretKeyEquiv vp B hn sk₀) m (contextSlice ctx)
      (randomizer_stream vp.params.n rnd)
    obtain rfl := Result.ok_injective (hout.symm.trans h₁)
    have hc : (toBytes (contextSlice ctx).val).length ≤ 255 := by
      rw [toBytes_contextSlice]
      exact ctx.length_le
    rw [hb] at h₃
    replace h₃ := h₃.trans (signBytes_eq_some vp B.prims B.codec toY _ (toBytes (msg m).val) _ _
      sk₀ rnd (decodeSecretKey_encode _ _) (Or.inr ⟨_, rfl, WireCodec.decode_encode _ _⟩) hc)
    rw [h₂, signature, resultValue_ok]
    rcases r with sig | e
    · obtain h := Option.some.inj h₃
      simp only [Equiv.symm_apply_apply, Function.comp_apply]
      rw [h, pureMessage, PureContext.encode, toBytes_contextSlice]
      rfl
    · exact absurd h₃ (by simp [resultBytes])
  · funext pk m sig
    simp only [byteScheme, verdict, byteWireScheme, Bridge.withSecretKey, Wire.scheme,
      internalAlg, WireCodec.canonicalEncoding, Function.comp_apply]
    by_cases hp : pk.length = PL.val
    · by_cases hs : sig.length = SL.val
      · simp only [toArray?, hp, hs, ↓reduceDIte]
        obtain ⟨key, h₁, h₂⟩ := hverify (Array.from (ofBytes pk) (by simp [hp])) m
          (Array.from (ofBytes sig) (by simp [hs])) (contextSlice ctx)
        rw [h₁, bind_tc_ok]
        simp only [h₂, resultValue_ok]
        rw [verifyBytes_eq _ _ _ _ _ _ _ _ _ rfl rfl]
        simp only [Std.Array.from_val, toBytes_ofBytes, toBytes_contextSlice, decodePublicKey,
          SLHDSA.decodeSignature]
        generalize (publicKeyCodec B.codec).decode pk = a
        generalize (signatureCodec vp B.codec).decode sig = b
        rcases a with _ | a <;> rcases b with _ | b <;> try rfl
        simp only [Except.toOption, External.verifyPure, ctx.encode_eq_external, pureMessage]
      · rw [WireCodec.decode_eq_error_of_length_ne (signatureCodec vp B.codec)
          _ (by rw [← hSL]; exact hs)]
        simp only [toArray?, hp, hs, ↓reduceDIte, Except.toOption]
        cases ((publicKeyCodec B.codec).decode pk) <;> rfl
    · rw [WireCodec.decode_eq_error_of_length_ne _ _ (by rw [← hPL]; exact hp)]
      simp only [toArray?, hp, ↓reduceDIte, Except.toOption]

end Api

end Bytes

/-! ## The SHA-2 sets -/

/-- A slice of fewer than `2 ^ 59 - 257` bytes: the messages on which the crate's SHA-2 code is
proved. -/
abbrev ShortSlice : Type := {m : Slice Std.U8 // m.val.length < 2 ^ 59 - 257}

section Sha2

variable (vp : ValidatedParams) {N : Std.Usize} (hn : N.val = vp.params.n)

/-- **The SHA-2 random-oracle scheme**: VCVio's SLH-DSA-SHA2 over SHA-256 and SHA-512 random
oracles with hedged signing, in the crate's formats. Public keys and signatures are byte strings in
FIPS 205's format, which verification parses strictly; secret keys have the crate's type; a message
is a slice of fewer than `2 ^ 59 - 257` bytes, signed in the context `ctx`. -/
noncomputable def sha2RomWireScheme (ctx : PureContext) :=
  byteWireScheme vp (sha2RomHashes vp.params) hn
    (sha2RomScheme vp (fun _ => $ᵗ (sha2Core vp).Y) ($ᵗ (sha2Core vp).PkSeed))
    (Subtype.val : ShortSlice → Slice Std.U8) ctx

/-- **VCVio's SUF-CMA bound for SLH-DSA-SHA2 holds for `sha2RomWireScheme`**, for every adversary
that makes at most `qh` queries to the SHA-2 oracle and `qs` signing queries. -/
theorem sha2RomWireScheme_bound (set : FipsParameterSet) (hn : N.val = set.params.n)
    (ctx : PureContext)
    (adv : StrongUnforgeableAdversary (sha2RomWireScheme set.validatedParams hn ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    strongUnforgeableAdvantage sha2Runtime adv ≤ sha2Bound set.validatedParams qh qs +
      3 / (256 ^ set.validatedParams.params.n : ℕ) := by
  refine (Bridge.strongUnforgeableAdvantage_withSecretKey _ _ _ adv).le.trans ?_
  refine (Wire.strongUnforgeableAdvantage_le _ _
    ((pureMessage_injective ctx).comp Subtype.val_injective) _ _ _).trans ?_
  exact (sha2StrongAdvantage_def (vp := set.validatedParams) _).symm.trans_le
    (sha2StrongAdvantage_le_sha2Bound_validatedParams set _
      (Wire.romQueryBound_reduce _ _ _ _ (Bridge.withSecretKey.adversary adv) hadv))

/-- Answering the oracle of `sha2RomWireScheme` with SHA-256 and SHA-512 gives FIPS 205's
internal algorithms over `sha2RomHashes`, in the same formats. -/
theorem sha2RomWireScheme_map_sha2Answer (hn32 : vp.params.n ≤ 32) (ctx : PureContext) :
    (sha2RomWireScheme vp hn ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) =
      byteWireScheme vp (sha2RomHashes vp.params) hn
        (internalAlg vp (sha2RomHashes vp.params).prims
          (fun _ => $ᵗ (sha2RomHashes vp.params).prims.Y)
          ($ᵗ (sha2RomHashes vp.params).prims.PkSeed))
        (Subtype.val : ShortSlice → Slice Std.U8) ctx := by
  simp only [sha2RomWireScheme, byteWireScheme]
  rw [Bridge.map_withSecretKey]
  refine congrArg (fun a => Bridge.withSecretKey a _) ((Wire.map_scheme _ _ _ _ _).trans ?_)
  exact congrArg (fun a => Wire.scheme a _ _ _) (sha2RomScheme_map_sha2Answer (vp := vp) hn32 _ _)

namespace Api

variable {T : Type} {A D H HP K LEN M PL SL SKL : Std.Usize} {PK : Type} (api : Api N PL SL PK)
  {inst : hashers.Hashers T K LEN M N} {hs : T}

/-- **The crate's SHA-2 scheme is the SHA-2 random-oracle scheme with every query answered by
SHA-256 and SHA-512**, on messages of fewer than `2 ^ 59 - 257` bytes, given the theorems about the
crate's functions that `Bridge/SlhDsa/Fips205Sha2Sign.lean` and `Bridge/SlhDsa/Fips205Sha2.lean`
prove for each parameter set, which are about the SHA-2 family `sha2Hashes`. The crate's hash
functions `R` and `Q`, and its signing step `f`, carry them over to `sha2RomHashes`
(`keygenBytes_sha2Rom`, `signBytes_sha2Rom`, `verifyBytes_sha2Rom`). -/
theorem sha2Scheme_eq (R : Refines inst hs (sha2Hashes vp.params).prims) (Q : RefinesSecret R)
    (S : Sizes vp.params A D H HP K LEN M N)
    (skBytes : types.SlhPrivateKey N → Result (Array Std.U8 SKL)) (ctx : PureContext)
    (hn32 : vp.params.n ≤ 32)
    (hnode : R.node = encodeBytes S.n_val) (hseed : R.seed = encodeBytes S.n_val)
    (hskSeed : Q.skSeed = encodeBytes S.n_val) (hskPrf : Q.skPrf = encodeBytes S.n_val)
    (hnode' : R.toSha2Rom.node = encodeBytes S.n_val)
    (hseed' : R.toSha2Rom.seed = encodeBytes S.n_val)
    (hskSeed' : Q.toSha2Rom.skSeed = encodeBytes S.n_val)
    (hskPrf' : Q.toSha2Rom.skPrf = encodeBytes S.n_val)
    (hmsg : ∀ m : ShortSlice, R.msgOk (m.val.val.length + 257))
    (hPL : PL.val = vp.params.publicKeyBytes) (hSL : SL.val = vp.params.signatureBytes)
    (hSL' : vp.params.signatureBytes < 2 ^ 32)
    {F : Type} (f : core.ops.function.FnOnce F (types.SlhDsaSig A D HP K LEN N) (Array Std.U8 SL))
    (c : F) (hf : ∀ x, f.call_once c x = helpers.SlhDsaSig.serialize SL x)
    (hkeygen : ∀ skSeed skPrf pkSeed, ∃ keyP keyS pk sk,
      api.keygen skSeed skPrf pkSeed = ok (keyP, keyS) ∧ api.publicKeyBytes keyP = ok pk ∧
      skBytes keyS = ok sk ∧
      keygenBytes vp (sha2Hashes vp.params).prims (sha2Hashes vp.params).codec
        (toBytes skSeed.val) (toBytes skPrf.val) (toBytes pkSeed.val) =
        some (toBytes pk.val, toBytes sk.val))
    (hsk : ∀ key, ∃ sk out, skBytes key = ok out ∧
      toBytes out.val = encodeSecretKey (sha2Hashes vp.params).codec sk ∧ key = encodeSk Q sk)
    (hsign : ∀ key (m : Slice Std.U8) c {rng rng' : ℕ → UInt8} {hedged : Bool}
      {rnd : Option (List UInt8)}, Randomizer streamRng vp.params.n rng hedged rnd rng' →
      m.val.length < 2 ^ 59 - 257 → ∃ sk r, skBytes key = ok sk ∧
        api.sign key rng m c hedged = ok (r, if c.val.length ≤ 255 then rng' else rng) ∧
        resultBytes r = signBytes vp (sha2Hashes vp.params).prims (sha2Hashes vp.params).codec
          (sha2Hashes vp.params).randomizer (toBytes sk.val) (toBytes m.val) (toBytes c.val) rnd)
    (hverify : ∀ pk (m : Slice Std.U8) sig c, m.val.length < 2 ^ 59 - 257 →
      ∃ key, api.readPublicKey pk = ok (.Ok key) ∧
        api.verify key m sig c = ok (verifyBytes vp (sha2Hashes vp.params).prims
          (sha2Hashes vp.params).codec (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes c.val))) :
    api.byteScheme vp (sha2RomHashes vp.params) S.n_val (Subtype.val : ShortSlice → Slice Std.U8)
        ctx =
      (sha2RomWireScheme vp S.n_val ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer)) := by
  refine (api.byteScheme_eq vp (sha2RomHashes vp.params) S.n_val
    (sha2RomHashes vp.params).randomizer skBytes Subtype.val ctx hPL hSL ?_ ?_ ?_ ?_).trans
    (sha2RomWireScheme_map_sha2Answer vp S.n_val hn32 ctx).symm
  · intro a b c'
    obtain ⟨keyP, keyS, pk, sk, h₁, h₂, h₃, h₄⟩ := hkeygen a b c'
    exact ⟨keyP, keyS, pk, sk, h₁, h₂, h₃,
      (keygenBytes_sha2Rom R Q S hnode hseed hskSeed hskPrf a b c').symm.trans h₄⟩
  · intro key
    obtain ⟨⟨a, b, c', d⟩, out, h₁, h₂, h₃⟩ := hsk key
    refine ⟨⟨@id (Bytes vp.params.n) a, @id (Bytes vp.params.n) b, @id (Bytes vp.params.n) c',
      @id (Bytes vp.params.n) d⟩, out, h₁, ?_, ?_⟩
    · rw [h₂]
      simp only [encodeSecretKey_eq, ByteHashes.codec_pkSeed, ByteHashes.codec_skSeed,
        ByteHashes.codec_skPrf, ByteHashes.codec_y]
      rfl
    · rw [h₃]
      unfold encodeSk byteSecretKeyEquiv
      simp only [hskSeed, hskPrf, hseed, hnode]
      rfl
  · intro key m c' rng rng' hedged rnd hrnd
    obtain ⟨sk, out, hout, hb, -⟩ := hsk key
    obtain ⟨skb, r, h₁, h₂, h₃⟩ := hsign key m.val c' hrnd m.2
    obtain rfl := Result.ok_injective (hout.symm.trans h₁)
    have hdec : decodeSecretKey (sha2Hashes vp.params).codec (toBytes out.val) = .ok sk :=
      (decodeSecretKey_eq_ok_iff _ _ _).mpr hb
    exact ⟨out, r, hout, h₂, h₃.trans (signBytes_sha2Rom R Q S hnode hseed hskSeed hskPrf hnode'
      hseed' hskSeed' hskPrf' hSL hSL' f c hf (toBytes out.val) sk hdec m.val c' hrnd (hmsg m))⟩
  · intro pk m sig c'
    obtain ⟨key, h₁, h₂⟩ := hverify pk m.val sig c' m.2
    exact ⟨key, h₁, h₂.trans (congrArg ok (verifyBytes_sha2Rom R S hnode hseed hSL hSL'
      (toBytes pk.val) m.val c' sig (hmsg m)))⟩

end Api

end Sha2

end Bridge.SlhDsa
