module

public import Bridge.SlhDsa.Fips205Sha2Security
public import Bridge.Unchecked.Security

/-!
# The unforgeability of `fips205`'s SHA-2 sets without overflow checks

`Bridge.SlhDsa.Fips205Sha2Security` turns the crate's public functions of the SHA-2 sets into a
signature scheme on messages of fewer than `2 ^ 59 - 257` bytes and bounds its unforgeability.
Here are the same functions as built without overflow checks: `uncheckedScheme_sha2_*_eq` says
that they form the same scheme, so every statement about the scheme holds for this build too. The
crate's SHA-2 code is proved only on those messages, so unlike for SHAKE the statement is about the
scheme rather than the functions on every input (`byteScheme_eq_of_agrees`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Security Bridge.Refine Bridge.SlhDsa fips205
open FipsParameterSet

namespace Bridge.Unchecked

/-- Two versions of the public functions of a parameter set that agree give the same scheme if the
first ones return on every input that the scheme uses: every seed and public key, and the messages
that `msg` returns. -/
theorem byteScheme_eq_of_agrees {N PL SL : Usize} {PK : Type} {api api' : Api N PL SL PK}
    (vp : ValidatedParams) (B : ByteHashes vp.params) (hn : N.val = vp.params.n) {Msg : Type}
    (msg : Msg → Slice Std.U8) (ctx : PureContext)
    (hkeygen : ∀ a b c, Agrees (api.keygen a b c) (api'.keygen a b c))
    (hbytes : ∀ key, Agrees (api.publicKeyBytes key) (api'.publicKeyBytes key))
    (hread : ∀ pk, Agrees (api.readPublicKey pk) (api'.readPublicKey pk))
    (hsign : ∀ key rng m c hedged,
      Agrees (api.sign key rng m c hedged) (api'.sign key rng m c hedged))
    (hverify : ∀ key m sig c, Agrees (api.verify key m sig c) (api'.verify key m sig c))
    (rkeygen : ∀ a b c, ∃ v, api.keygen a b c = ok v)
    (rbytes : ∀ key, ∃ pk, api.publicKeyBytes key = ok pk)
    (rread : ∀ pk, ∃ key, api.readPublicKey pk = ok (.Ok key))
    (rverify : ∀ pk (m : Msg) sig c, ∃ key v, api.readPublicKey pk = ok (.Ok key) ∧
      api.verify key (msg m) sig c = ok v)
    (rsign : ∀ key (m : Msg) c {rng rng' : ℕ → UInt8} {rnd : Option (List UInt8)},
      Randomizer streamRng vp.params.n rng true rnd rng' →
        ∃ v, api.sign key rng (msg m) c true = ok v) :
    api'.byteScheme vp B hn msg ctx = api.byteScheme vp B hn msg ctx := by
  have eq_of {α : Type} {x y : Result α} (h : Agrees x y) (r : ∃ v, x = ok v) : y = x := by
    obtain ⟨v, e⟩ := r
    rw [h v e, e]
  have hk : api'.keygen = api.keygen := funext fun a => funext fun b => funext fun c =>
    eq_of (hkeygen a b c) (rkeygen a b c)
  have hb : api'.publicKeyBytes = api.publicKeyBytes := funext fun key =>
    eq_of (hbytes key) (rbytes key)
  have hr : api'.readPublicKey = api.readPublicKey := funext fun pk =>
    eq_of (hread pk) (let ⟨key, h⟩ := rread pk; ⟨_, h⟩)
  apply SignatureAlg.ext
  · simp only [Api.byteScheme, Api.keys, hk, hb]
  · funext pk key m
    simp only [Api.byteScheme]
    refine bind_congr fun rnd => ?_
    rw [eq_of (hsign _ _ _ _ _) (rsign key m _ (Api.randomizer_stream vp.params.n rnd))]
  · funext pk m sig
    simp only [Api.byteScheme, Api.verdict, hr]
    split
    · next pk' sig' _ _ =>
      obtain ⟨key, v, h₁, h₂⟩ := rverify pk' m sig' (contextSlice ctx)
      rw [h₁, bind_tc_ok, bind_tc_ok]
      simp only
      rw [eq_of (hverify _ _ _ _) ⟨v, h₂⟩]
    · rfl

/-! ## SLH-DSA-SHA2-128s -/

section Sha2128s

open slh_dsa_sha2_128s

/-- The public functions of the crate's SLH-DSA-SHA2-128s, built without overflow checks. -/
def uncheckedApi_sha2_128s : Api 16#usize 32#usize 7856#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_sha2_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_sha2_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify

/-- **The public functions of the crate's SLH-DSA-SHA2-128s form the same scheme with and without
overflow checks**, for every context. -/
theorem uncheckedScheme_sha2_128s_eq (ctx : PureContext) :
    uncheckedApi_sha2_128s.byteScheme SLHDSA_SHA2_128s.validatedParams (sha2RomHashes _)
        sizes_sha2_128s.n_val (Subtype.val : ShortSlice → Slice Std.U8) ctx =
      crateScheme_sha2_128s ctx := by
  refine byteScheme_eq_of_agrees _ _ _ _ ctx (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) (fun key => ?_)
    (fun pk => ?_) (fun pk m sig c => ?_) fun key m c _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_sha2_128s a b c
    exact ⟨_, h⟩
  · obtain ⟨pk, h, -⟩ := public_key_sha2_128s key
    exact ⟨pk, h⟩
  · obtain ⟨key, h, -⟩ := verify_sha2_128s pk (Slice.from [] (by simp)) (Array.repeat 7856#usize 0#u8)
      (Slice.from [] (by simp)) (by simp)
    exact ⟨key, h⟩
  · obtain ⟨key, h, h'⟩ := verify_sha2_128s pk m.val sig c m.2
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_sha2_128s key m.val c streamRng h m.2
    exact ⟨_, h⟩

end Sha2128s

/-! ## SLH-DSA-SHA2-128f -/

section Sha2128f

open slh_dsa_sha2_128f

/-- The public functions of the crate's SLH-DSA-SHA2-128f, built without overflow checks. -/
def uncheckedApi_sha2_128f : Api 16#usize 32#usize 17088#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_sha2_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_sha2_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify

/-- **The public functions of the crate's SLH-DSA-SHA2-128f form the same scheme with and without
overflow checks**, for every context. -/
theorem uncheckedScheme_sha2_128f_eq (ctx : PureContext) :
    uncheckedApi_sha2_128f.byteScheme SLHDSA_SHA2_128f.validatedParams (sha2RomHashes _)
        sizes_sha2_128f.n_val (Subtype.val : ShortSlice → Slice Std.U8) ctx =
      crateScheme_sha2_128f ctx := by
  refine byteScheme_eq_of_agrees _ _ _ _ ctx (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) (fun key => ?_)
    (fun pk => ?_) (fun pk m sig c => ?_) fun key m c _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_sha2_128f a b c
    exact ⟨_, h⟩
  · obtain ⟨pk, h, -⟩ := public_key_sha2_128f key
    exact ⟨pk, h⟩
  · obtain ⟨key, h, -⟩ := verify_sha2_128f pk (Slice.from [] (by simp)) (Array.repeat 17088#usize 0#u8)
      (Slice.from [] (by simp)) (by simp)
    exact ⟨key, h⟩
  · obtain ⟨key, h, h'⟩ := verify_sha2_128f pk m.val sig c m.2
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_sha2_128f key m.val c streamRng h m.2
    exact ⟨_, h⟩

end Sha2128f

/-! ## SLH-DSA-SHA2-192s -/

section Sha2192s

open slh_dsa_sha2_192s

/-- The public functions of the crate's SLH-DSA-SHA2-192s, built without overflow checks. -/
def uncheckedApi_sha2_192s : Api 24#usize 48#usize 16224#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_sha2_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_sha2_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify

/-- **The public functions of the crate's SLH-DSA-SHA2-192s form the same scheme with and without
overflow checks**, for every context. -/
theorem uncheckedScheme_sha2_192s_eq (ctx : PureContext) :
    uncheckedApi_sha2_192s.byteScheme SLHDSA_SHA2_192s.validatedParams (sha2RomHashes _)
        sizes_sha2_192s.n_val (Subtype.val : ShortSlice → Slice Std.U8) ctx =
      crateScheme_sha2_192s ctx := by
  refine byteScheme_eq_of_agrees _ _ _ _ ctx (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) (fun key => ?_)
    (fun pk => ?_) (fun pk m sig c => ?_) fun key m c _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_sha2_192s a b c
    exact ⟨_, h⟩
  · obtain ⟨pk, h, -⟩ := public_key_sha2_192s key
    exact ⟨pk, h⟩
  · obtain ⟨key, h, -⟩ := verify_sha2_192s pk (Slice.from [] (by simp)) (Array.repeat 16224#usize 0#u8)
      (Slice.from [] (by simp)) (by simp)
    exact ⟨key, h⟩
  · obtain ⟨key, h, h'⟩ := verify_sha2_192s pk m.val sig c m.2
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_sha2_192s key m.val c streamRng h m.2
    exact ⟨_, h⟩

end Sha2192s

/-! ## SLH-DSA-SHA2-192f -/

section Sha2192f

open slh_dsa_sha2_192f

/-- The public functions of the crate's SLH-DSA-SHA2-192f, built without overflow checks. -/
def uncheckedApi_sha2_192f : Api 24#usize 48#usize 35664#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_sha2_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_sha2_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify

/-- **The public functions of the crate's SLH-DSA-SHA2-192f form the same scheme with and without
overflow checks**, for every context. -/
theorem uncheckedScheme_sha2_192f_eq (ctx : PureContext) :
    uncheckedApi_sha2_192f.byteScheme SLHDSA_SHA2_192f.validatedParams (sha2RomHashes _)
        sizes_sha2_192f.n_val (Subtype.val : ShortSlice → Slice Std.U8) ctx =
      crateScheme_sha2_192f ctx := by
  refine byteScheme_eq_of_agrees _ _ _ _ ctx (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) (fun key => ?_)
    (fun pk => ?_) (fun pk m sig c => ?_) fun key m c _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_sha2_192f a b c
    exact ⟨_, h⟩
  · obtain ⟨pk, h, -⟩ := public_key_sha2_192f key
    exact ⟨pk, h⟩
  · obtain ⟨key, h, -⟩ := verify_sha2_192f pk (Slice.from [] (by simp)) (Array.repeat 35664#usize 0#u8)
      (Slice.from [] (by simp)) (by simp)
    exact ⟨key, h⟩
  · obtain ⟨key, h, h'⟩ := verify_sha2_192f pk m.val sig c m.2
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_sha2_192f key m.val c streamRng h m.2
    exact ⟨_, h⟩

end Sha2192f

/-! ## SLH-DSA-SHA2-256s -/

section Sha2256s

open slh_dsa_sha2_256s

/-- The public functions of the crate's SLH-DSA-SHA2-256s, built without overflow checks. -/
def uncheckedApi_sha2_256s : Api 32#usize 64#usize 29792#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_sha2_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_sha2_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify

/-- **The public functions of the crate's SLH-DSA-SHA2-256s form the same scheme with and without
overflow checks**, for every context. -/
theorem uncheckedScheme_sha2_256s_eq (ctx : PureContext) :
    uncheckedApi_sha2_256s.byteScheme SLHDSA_SHA2_256s.validatedParams (sha2RomHashes _)
        sizes_sha2_256s.n_val (Subtype.val : ShortSlice → Slice Std.U8) ctx =
      crateScheme_sha2_256s ctx := by
  refine byteScheme_eq_of_agrees _ _ _ _ ctx (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) (fun key => ?_)
    (fun pk => ?_) (fun pk m sig c => ?_) fun key m c _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_sha2_256s a b c
    exact ⟨_, h⟩
  · obtain ⟨pk, h, -⟩ := public_key_sha2_256s key
    exact ⟨pk, h⟩
  · obtain ⟨key, h, -⟩ := verify_sha2_256s pk (Slice.from [] (by simp)) (Array.repeat 29792#usize 0#u8)
      (Slice.from [] (by simp)) (by simp)
    exact ⟨key, h⟩
  · obtain ⟨key, h, h'⟩ := verify_sha2_256s pk m.val sig c m.2
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_sha2_256s key m.val c streamRng h m.2
    exact ⟨_, h⟩

end Sha2256s

/-! ## SLH-DSA-SHA2-256f -/

section Sha2256f

open slh_dsa_sha2_256f

/-- The public functions of the crate's SLH-DSA-SHA2-256f, built without overflow checks. -/
def uncheckedApi_sha2_256f : Api 32#usize 64#usize 49856#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_sha2_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_sha2_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify

/-- **The public functions of the crate's SLH-DSA-SHA2-256f form the same scheme with and without
overflow checks**, for every context. -/
theorem uncheckedScheme_sha2_256f_eq (ctx : PureContext) :
    uncheckedApi_sha2_256f.byteScheme SLHDSA_SHA2_256f.validatedParams (sha2RomHashes _)
        sizes_sha2_256f.n_val (Subtype.val : ShortSlice → Slice Std.U8) ctx =
      crateScheme_sha2_256f ctx := by
  refine byteScheme_eq_of_agrees _ _ _ _ ctx (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) (fun key => ?_)
    (fun pk => ?_) (fun pk m sig c => ?_) fun key m c _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_sha2_256f a b c
    exact ⟨_, h⟩
  · obtain ⟨pk, h, -⟩ := public_key_sha2_256f key
    exact ⟨pk, h⟩
  · obtain ⟨key, h, -⟩ := verify_sha2_256f pk (Slice.from [] (by simp)) (Array.repeat 49856#usize 0#u8)
      (Slice.from [] (by simp)) (by simp)
    exact ⟨key, h⟩
  · obtain ⟨key, h, h'⟩ := verify_sha2_256f pk m.val sig c m.2
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_sha2_256f key m.val c streamRng h m.2
    exact ⟨_, h⟩

end Sha2256f

end Bridge.Unchecked
