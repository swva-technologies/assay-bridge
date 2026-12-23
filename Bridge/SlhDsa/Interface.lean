module

public import Bridge.SlhDsa.Model

/-!
# The public functions on byte strings

The bodies of the crate's key generation, signing and verification functions, for any parameters
and any family of hash functions on byte strings (`ByteHashes`), are the functions of
`Bridge.SlhDsa.Model`. The functions of each parameter set are instances of these bodies.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

/-- The message that `hash_verify` and `hash_sign` hand to the internal algorithms. -/
theorem messageBytes_hash (b : Std.U8) (ctx oid hash : Slice Std.U8) :
    messageBytes (Array.make 5#usize [(Array.make 1#usize [1#u8]).to_slice,
        (Array.make 1#usize [b]).to_slice, ctx, oid, hash]).to_slice =
      [1, toUInt8 b] ++ toBytes ctx.val ++ (toBytes oid.val ++ toBytes hash.val) := by
  simp [messageBytes, Array.to_slice, toBytes]
  rfl

/-- An accepted object identifier has at most 129 bytes and an accepted digest at most 1024. -/
theorem preHashAccepts_length {oid hash : List UInt8} (h : preHashAccepts oid hash = true) :
    oid.length ≤ 129 ∧ hash.length ≤ 1024 := by
  simp only [preHashAccepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, h1⟩, h2⟩, h3⟩, -⟩ := h
  have : (oid.getD 1 0).toNat < 128 := by
    rw [UInt8.lt_iff_toNat_lt] at h1
    simpa using h1
  omega

/-- A downward-closed bound on message lengths that holds at 2048 holds for the encoded message of
`hash_verify` and `hash_sign`, on an accepted digest and a context of at most 255 bytes. -/
theorem msgOk_hash {P : ℕ → Prop} (hmono : ∀ a b, a ≤ b → P b → P a) (hP : P 2048)
    (b : Std.U8) (ctx oid hash : Slice Std.U8) (hc : ctx.val.length ≤ 255)
    (hp : preHashAccepts (toBytes oid.val) (toBytes hash.val) = true) :
    P (messageBytes (Array.make 5#usize [(Array.make 1#usize [1#u8]).to_slice,
        (Array.make 1#usize [b]).to_slice, ctx, oid, hash]).to_slice).length := by
  refine hmono _ _ ?_ hP
  have := preHashAccepts_length hp
  rw [messageBytes_hash]
  simp only [List.length_append, length_toBytes, List.length_cons, List.length_nil] at this ⊢
  omega

section Interface

variable {T G : Type} {A D H HP K LEN M N SL : Std.Usize} {vp : ValidatedParams}
  {inst : hashers.Hashers T K LEN M N} {hs : T} {rngInst : rand_core_1.CryptoRngCore G}
  {B : ByteHashes vp.params}

/-! ## Key generation -/

/-- `keygen_internal` on the bytes of the seeds. -/
theorem keygen_bytes_eq (R : Refines inst hs B.prims) (Q : RefinesSecret R)
    (S : Sizes vp.params A D H HP K LEN M N)
    (hnode : R.node = encodeBytes S.n_val) (hseed : R.seed = encodeBytes S.n_val)
    (hskSeed : Q.skSeed = encodeBytes S.n_val) (hskPrf : Q.skPrf = encodeBytes S.n_val)
    (skSeed skPrf pkSeed : Array Std.U8 N) :
    ∃ (pk : PublicKeyCore B.prims.core)
      (sk : SecretKeyCore B.prims.core),
      slh.slh_keygen_internal D H HP inst hs skSeed skPrf pkSeed =
        ok (⟨encodeBytes S.n_val sk.skSeed, encodeBytes S.n_val sk.skPrf,
          encodeBytes S.n_val sk.pkSeed, encodeBytes S.n_val sk.pkRoot⟩,
          ⟨encodeBytes S.n_val pk.pkSeed, encodeBytes S.n_val pk.pkRoot⟩) ∧
      keygenBytes vp B.prims B.codec (toBytes skSeed.val)
        (toBytes skPrf.val) (toBytes pkSeed.val) =
        some (encodePublicKey B.codec pk,
          encodeSecretKey B.codec sk) := by
  obtain ⟨a, rfl⟩ := (encodeBytes S.n_val).surjective skSeed
  obtain ⟨b, rfl⟩ := (encodeBytes S.n_val).surjective skPrf
  obtain ⟨c, rfl⟩ := (encodeBytes S.n_val).surjective pkSeed
  have hkey := slh_keygen_internal_eq Q S a b c
  rw [hskSeed, hskPrf, hseed] at hkey
  refine ⟨(GeneralScheme.keygenInternal vp B.prims a b c).1,
    (GeneralScheme.keygenInternal vp B.prims a b c).2, hkey.trans ?_, ?_⟩
  · simp only [encodeSk, encodePk, hnode, hseed, hskSeed, hskPrf]
    rfl
  · have hd : ∀ v : Bytes vp.params.n, (WireCodec.bytes vp.params.n).decode
        (toBytes (encodeBytes S.n_val v).val) = .ok v := by
      intro v
      rw [encodeBytes_val, toBytes_ofBytes]
      exact WireCodec.decode_encode _ _
    exact keygenBytes_eq _ _ _ _ _ _ _ _ _ (hd a) (hd b) (hd c)

/-! ## Signing -/

/-- The randomizer that signing uses: none if the caller asks for the deterministic variant, and
otherwise `rnd`, drawn from the generator, which is then in the state `rng'`. -/
def Randomizer (rngInst : rand_core_1.CryptoRngCore G) (n : ℕ) (rng : G) (hedged : Bool)
    (rnd : Option (List UInt8)) (rng' : G) : Prop :=
  match rnd with
  | none => hedged = false ∧ rng' = rng
  | some r => hedged = true ∧ r.length = n ∧ Fills rngInst rng r rng'

/-- The bytes that a call returns, `none` if it is an error. -/
def resultBytes (r : core.result.Result (Array Std.U8 SL) Str) : Option (List UInt8) :=
  match r with
  | .Ok a => some (toBytes a.val)
  | .Err _ => none

/-- Signing and writing the signature, for any encoded message. -/
theorem sign_serialize_eq (R : Refines inst hs B.prims) (Q : RefinesSecret R)
    (S : Sizes vp.params A D H HP K LEN M N) (hnode : R.node = encodeBytes S.n_val)
    (hSL : SL.val = vp.params.signatureBytes) (hSL' : vp.params.signatureBytes < 2 ^ 32)
    (mp : Slice (Slice Std.U8)) (sk : SecretKeyCore B.prims.core)
    (y : B.prims.Y) (hmsg : R.msgOk (messageBytes mp).length) :
    ∃ (sig : types.SlhDsaSig A D HP K LEN N) (out : Array Std.U8 SL),
      slh.slh_sign_internal A D H HP inst hs mp (encodeSk Q sk) (R.node y) = ok (.Ok sig) ∧
      helpers.SlhDsaSig.serialize SL sig = ok out ∧
      toBytes out.val = encodeSignature vp B.codec
        (GeneralScheme.signInternal vp B.prims (messageBytes mp) sk y) := by
  have hk := S.k_le
  have hd := S.d_le
  set sig := GeneralScheme.signInternal vp B.prims (messageBytes mp) sk y
  have hwire := flatMap_signatureNodes B.codec R.node
    (fun y => by rw [hnode]; exact encodeBytes_val S.n_val y) sig
  have hlen : (signatureNodes (prims := B.prims) R.node sig).length *
      vp.params.n = SL.val := by
    rw [← length_flatMap (fun x : Array Std.U8 N => x.val) vp.params.n
      (fun x => by simp [S.n_val]), hwire, length_ofBytes, encodeSignature_length, hSL]
  obtain ⟨out, hout, hval⟩ := serialize_eq S.n_val S.a_val S.d_val S.hp_val S.k_val S.len_val
    R.node sig hlen (by omega) (by omega) (by omega)
  exact ⟨_, out, slh_sign_internal_eq Q S mp sk y hmsg, hout,
    by rw [hval, hwire, toBytes_ofBytes]⟩

/-- Signing with a generator and writing the signature, for any encoded message. -/
theorem sign_with_rng_serialize_eq (R : Refines inst hs B.prims)
    (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
    (hnode : R.node = encodeBytes S.n_val) (hseed : R.seed = encodeBytes S.n_val)
    (hSL : SL.val = vp.params.signatureBytes) (hSL' : vp.params.signatureBytes < 2 ^ 32)
    (mp : Slice (Slice Std.U8)) (sk : SecretKeyCore B.prims.core)
    {rng rng' : G} {hedged : Bool} {rnd : Option (List UInt8)}
    (hrnd : Randomizer rngInst vp.params.n rng hedged rnd rng')
    (hmsg : R.msgOk (messageBytes mp).length) :
    ∃ (y : B.prims.Y) (sig : types.SlhDsaSig A D HP K LEN N)
      (out : Array Std.U8 SL),
      slh.slh_sign_with_rng A D H HP rngInst inst rng hs mp (encodeSk Q sk) hedged =
        ok (.Ok sig, rng') ∧
      helpers.SlhDsaSig.serialize SL sig = ok out ∧
      toBytes out.val = encodeSignature vp B.codec
        (GeneralScheme.signInternal vp B.prims (messageBytes mp) sk y) ∧
      ((rnd = none ∧ y = B.randomizer sk.pkSeed) ∨
        ∃ r, rnd = some r ∧ B.codec.y.decode r = .ok y) := by
  cases rnd with
  | none =>
    obtain ⟨rfl, rfl⟩ := hrnd
    obtain ⟨sig, out, h₁, h₂, h₃⟩ := sign_serialize_eq (SL := SL) R Q S hnode hSL hSL' mp sk
      (B.randomizer sk.pkSeed) hmsg
    refine ⟨_, sig, out, ?_, h₂, h₃, .inl ⟨rfl, rfl⟩⟩
    have he : (encodeSk Q sk).pk_seed = R.node (B.randomizer sk.pkSeed) := by
      rw [encodeSk, hnode, hseed]; rfl
    rw [slh_sign_with_rng_false, he, h₁, bind_ok]
  | some r =>
    obtain ⟨rfl, hr, hfill⟩ := hrnd
    obtain ⟨y, hy⟩ : ∃ y : Bytes vp.params.n, y.toList = r := ⟨⟨r.toArray, by simpa using hr⟩, rfl⟩
    obtain ⟨sig, out, h₁, h₂, h₃⟩ :=
      sign_serialize_eq (SL := SL) R Q S hnode hSL hSL' mp sk y hmsg
    refine ⟨y, sig, out, ?_, h₂, h₃, .inr ⟨r, rfl, ?_⟩⟩
    · rw [slh_sign_with_rng_true (rng' := rng') mp (encodeSk Q sk) (R.node y)
        (by rw [hnode]; exact (congrArg (fun l => Fills rngInst rng l rng')
          (((congrArg toBytes (encodeBytes_val S.n_val y)).trans (toBytes_ofBytes _)).trans
            hy)).mpr hfill), h₁, bind_ok]
    · exact (WireCodec.decode_eq_ok_iff _ _ _).mpr hy.symm

/-- **`try_sign_with_rng` is `signBytes`**, for every key, message and context and every generator.
With a context that is too long it returns an error and does not call the generator. -/
theorem try_sign_eq (R : Refines inst hs B.prims)
    (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
    (hnode : R.node = encodeBytes S.n_val) (hseed : R.seed = encodeBytes S.n_val)
    (hSL : SL.val = vp.params.signatureBytes) (hSL' : vp.params.signatureBytes < 2 ^ 32)
    {F : Type} (f : core.ops.function.FnOnce F (types.SlhDsaSig A D HP K LEN N) (Array Std.U8 SL))
    (c : F) (hf : ∀ x, f.call_once c x = helpers.SlhDsaSig.serialize SL x)
    (skb : List UInt8) (sk : SecretKeyCore B.prims.core)
    (hsk : decodeSecretKey B.codec skb = .ok sk) (m ctx : Slice Std.U8)
    {rng rng' : G} {hedged : Bool} {rnd : Option (List UInt8)}
    (hrnd : Randomizer rngInst vp.params.n rng hedged rnd rng')
    (hm : R.msgOk (m.val.length + 257)) :
    ∃ r : core.result.Result (Array Std.U8 SL) Str,
      (if Slice.len ctx < 256#usize then do
        let s ← lift (Array.to_slice (Array.make 1#usize [0#u8]))
        let a ← lift (core.num.Usize.to_le_bytes (Slice.len ctx))
        let i2 ← Array.index_usize a 0#usize
        let s1 ← lift (Array.to_slice (Array.make 1#usize [i2]))
        let mp ← lift (Array.to_slice (Array.make 4#usize [s, s1, ctx, m]))
        let (sig, rng1) ← slh.slh_sign_with_rng A D H HP rngInst inst rng hs mp (encodeSk Q sk)
          hedged
        let r ← core.result.Result.map f sig c
        ok (r, rng1)
      else ok (core.result.Result.Err (toStr "SLH-DSA.Sign: ctx too long"), rng)) =
        ok (r, if ctx.val.length ≤ 255 then rng' else rng) ∧
      resultBytes r = signBytes vp B.prims B.codec
        (B.randomizer) skb (toBytes m.val) (toBytes ctx.val) rnd := by
  have hc : (Slice.len ctx < 256#usize) ↔ ctx.val.length ≤ 255 := by
    rw [UScalar.lt_equiv]
    change ctx.val.length < 256 ↔ _
    omega
  by_cases h : ctx.val.length ≤ 255
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
    simp only [lift, bind_ok, context_length_eq ctx h]
    set mp := (Array.make 4#usize [(Array.make 1#usize [0#u8]).to_slice,
      (Array.make 1#usize [ofUInt8 (UInt8.ofNat ctx.val.length)]).to_slice, ctx, m]).to_slice
      with hmp
    obtain ⟨y, sig, out, h₁, h₂, h₃, h₄⟩ := sign_with_rng_serialize_eq (SL := SL) R Q S hnode
      hseed hSL hSL' mp sk hrnd (msgOk_pure R.msgOk_mono _ ctx m h hm)
    refine ⟨.Ok out, ?_, ?_⟩
    · rw [h₁]
      simp only [bind_ok, uncurry_apply_pair, map_ok f c sig out ((hf sig).trans h₂)]
    · have hmb : messageBytes mp = [0, UInt8.ofNat (toBytes ctx.val).length] ++ toBytes ctx.val ++
          toBytes m.val := by
        rw [hmp, messageBytes_pure, toUInt8_ofUInt8, length_toBytes]
      rw [resultBytes, h₃, hmb]
      exact (signBytes_eq_some _ _ _ _ _ _ _ _ sk y hsk h₄ (by simpa using h)).symm
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right h]
    refine ⟨_, rfl, (signBytes_eq_none _ _ _ _ _ _ _ _ (by simpa using h)).symm⟩

/-- **`try_hash_sign_with_rng` is `hashSignBytes`** on a digest that `preHashAccepts` accepts, and
an error otherwise. -/
theorem try_hash_sign_eq (R : Refines inst hs B.prims)
    (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
    (hnode : R.node = encodeBytes S.n_val) (hseed : R.seed = encodeBytes S.n_val)
    (hSL : SL.val = vp.params.signatureBytes) (hSL' : vp.params.signatureBytes < 2 ^ 32)
    {F : Type} (f : core.ops.function.FnOnce F (types.SlhDsaSig A D HP K LEN N) (Array Std.U8 SL))
    (c : F) (hf : ∀ x, f.call_once c x = helpers.SlhDsaSig.serialize SL x)
    (skb : List UInt8) (sk : SecretKeyCore B.prims.core)
    (hsk : decodeSecretKey B.codec skb = .ok sk) (hash ctx oid : Slice Std.U8)
    {rng rng' : G} {hedged : Bool} {rnd : Option (List UInt8)}
    (hrnd : Randomizer rngInst vp.params.n rng hedged rnd rng') :
    ∃ r : core.result.Result (Array Std.U8 SL) Str,
      (if Slice.len ctx < 256#usize then do
        let r ← check_pre_hash hash oid
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s ← lift (Array.to_slice (Array.make 1#usize [1#u8]))
          let a ← lift (core.num.Usize.to_le_bytes (Slice.len ctx))
          let i2 ← Array.index_usize a 0#usize
          let s1 ← lift (Array.to_slice (Array.make 1#usize [i2]))
          let mp ← lift (Array.to_slice (Array.make 5#usize [s, s1, ctx, oid, hash]))
          let (sig, rng1) ← slh.slh_sign_with_rng A D H HP rngInst inst rng hs mp (encodeSk Q sk)
            hedged
          let r1 ← core.result.Result.map f sig c
          ok (r1, rng1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Array Std.U8 SL) (core.convert.FromSame Str) residual
          ok (r1, rng)
      else ok (core.result.Result.Err (toStr "HashSLH-DSA.Sign: ctx too long"), rng)) =
        ok (r, if ctx.val.length ≤ 255 ∧ preHashAccepts (toBytes oid.val) (toBytes hash.val) = true
          then rng' else rng) ∧
      resultBytes r = (if preHashAccepts (toBytes oid.val) (toBytes hash.val) then
        hashSignBytes vp B.prims B.codec
          (B.randomizer) (callerDigest (toBytes oid.val) (toBytes hash.val))
          skb [] (toBytes ctx.val) rnd
        else none) := by
  have hc : (Slice.len ctx < 256#usize) ↔ ctx.val.length ≤ 255 := by
    rw [UScalar.lt_equiv]
    change ctx.val.length < 256 ↔ _
    omega
  by_cases h : ctx.val.length ≤ 255
  swap
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right (fun e => h e.1)]
    refine ⟨_, rfl, ?_⟩
    rw [hashSignBytes_eq_none _ _ _ _ _ _ _ _ _ (by simpa using h), ite_self]
    rfl
  rw [ite_eq_left (hc.mpr h)]
  obtain ⟨r, hr, ⟨rfl, hp⟩ | ⟨⟨msg, rfl⟩, hp⟩⟩ := check_pre_hash_eq hash oid
  · rw [ite_eq_left ⟨h, hp⟩, ite_eq_left hp]
    simp only [hr, bind_ok, branch_ok, lift, context_length_eq ctx h]
    set mp := (Array.make 5#usize [(Array.make 1#usize [1#u8]).to_slice,
      (Array.make 1#usize [ofUInt8 (UInt8.ofNat ctx.val.length)]).to_slice, ctx, oid,
      hash]).to_slice with hmp
    obtain ⟨y, sig, out, h₁, h₂, h₃, h₄⟩ := sign_with_rng_serialize_eq (SL := SL) R Q S hnode
      hseed hSL hSL' mp sk hrnd (msgOk_hash R.msgOk_mono R.msgOk_small _ ctx oid hash h hp)
    refine ⟨.Ok out, ?_, ?_⟩
    · rw [h₁]
      simp only [bind_ok, uncurry_apply_pair, map_ok f c sig out ((hf sig).trans h₂)]
    · have hmb : messageBytes mp = [1, UInt8.ofNat (toBytes ctx.val).length] ++ toBytes ctx.val ++
          (toBytes oid.val ++ toBytes hash.val) := by
        rw [hmp, messageBytes_hash, toUInt8_ofUInt8, length_toBytes]
      rw [resultBytes, h₃, hmb]
      exact (hashSignBytes_eq_some _ _ _ _ _ _ _ _ _ _ sk y hsk h₄ (by simpa using h)).symm
  · rw [ite_eq_right (fun e => by simp [hp] at e), hp]
    simp only [hr, bind_ok, branch_err, from_residual_err]
    exact ⟨_, rfl, rfl⟩

/-! ## Verification -/

/-- **`hash_verify` is `hashVerifyBytes`** on a digest that `preHashAccepts` accepts, and rejects
every other. -/
theorem hash_verify_eq (R : Refines inst hs B.prims)
    (S : Sizes vp.params A D H HP K LEN M N) (hnode : R.node = encodeBytes S.n_val)
    (hseed : R.seed = encodeBytes S.n_val) (hSL : SL.val = vp.params.signatureBytes)
    (hSL' : vp.params.signatureBytes < 2 ^ 32) (pkb : List UInt8)
    (pk : PublicKeyCore B.prims.core)
    (hpk : decodePublicKey B.codec pkb = .ok pk)
    (hash ctx oid : Slice Std.U8) (sig_bytes : Array Std.U8 SL) :
    (if Slice.len ctx > 255#usize then ok false else do
      let r ← check_pre_hash hash oid
      let b ← core.result.Result.is_err r
      if b then ok false else do
        let s ← lift (Array.to_slice sig_bytes)
        let sig ← helpers.SlhDsaSig.deserialize A D HP K LEN N s
        let s1 ← lift (Array.to_slice (Array.make 1#usize [1#u8]))
        let a ← lift (core.num.Usize.to_le_bytes (Slice.len ctx))
        let i2 ← Array.index_usize a 0#usize
        let s2 ← lift (Array.to_slice (Array.make 1#usize [i2]))
        let mp ← lift (Array.to_slice (Array.make 5#usize [s1, s2, ctx, oid, hash]))
        slh.slh_verify H inst hs mp sig
          ⟨encodeBytes S.n_val pk.pkSeed, encodeBytes S.n_val pk.pkRoot⟩) =
      ok (preHashAccepts (toBytes oid.val) (toBytes hash.val) &&
        hashVerifyBytes vp B.prims B.codec
          (callerDigest (toBytes oid.val) (toBytes hash.val)) pkb [] (toBytes sig_bytes.val)
          (toBytes ctx.val)) := by
  obtain ⟨sig, esig, hsig, hdes, hver⟩ :=
    deserialize_verify_eq R S hnode hseed hSL hSL' pk sig_bytes
  have hmodel := hashVerifyBytes_eq vp B.prims B.codec
    (callerDigest (toBytes oid.val) (toBytes hash.val)) pkb [] (toBytes sig_bytes.val)
    (toBytes ctx.val) pk sig hpk hsig
  have hc : (Slice.len ctx > 255#usize) ↔ 255 < ctx.val.length := by
    simp [Slice.len, UScalar.lt_equiv]
  rw [hmodel]
  by_cases h : 255 < ctx.val.length
  · rw [ite_eq_left (hc.mpr h),
      External.verifyPrehashWithDescriptor_eq_false_of_contextTooLong _ _ _ _ _ _ _
        (by simpa using h), Bool.and_false]
  rw [ite_eq_right (mt hc.mp h)]
  obtain ⟨r, hr, ⟨rfl, hp⟩ | ⟨⟨msg, rfl⟩, hp⟩⟩ := check_pre_hash_eq hash oid
  · rw [hp, Bool.true_and, External.verifyPrehashWithDescriptor,
      External.encodePrehashMessageWithDescriptor_eq_ok _ _ _ (by simpa using h) rfl]
    simp only [hr, bind_ok, core.result.Result.is_err, lift, hdes,
      context_length_eq ctx (by omega),
      hver _ (msgOk_hash R.msgOk_mono R.msgOk_small _ ctx oid hash (by omega) hp),
      messageBytes_hash]
    simp [callerDigest, Vector.toList]
  · rw [hp, Bool.false_and]
    simp only [hr, bind_ok, core.result.Result.is_err, ↓reduceIte]

end Interface

end Bridge.SlhDsa
