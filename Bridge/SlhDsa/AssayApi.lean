module

public import Bridge.SlhDsa.AssayModel
public import Bridge.Refine.Agree
public import Bridge.SlhDsa.Interface

/-!
# What it means for the crate to be assay-slhdsa

`IsAssayModel set msgOk F` says that the public functions `F` of a parameter set return on every
input, and that they compute assay-slhdsa's `SlhDsa.keygen`, `SlhDsa.sign` and `SlhDsa.verify` for
the parameter set `set`, on messages whose length `msgOk` allows. `Bridge.SlhDsa.Fips205Assay`
proves it for the twelve parameter sets of `fips205`, and `Bridge.Unchecked.Fips205Assay` for the
release build.

What assay-slhdsa proves about its functions then holds for the crate's.
`IsAssayModel.verify_sign` is its correctness theorem, for the crate: it accepts what it signs.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

/-- The public functions of one parameter set of the crate, for any random generator. -/
structure PublicFunctions (N PL SKL SL : Std.Usize) (PK SK : Type) where
  /-- `KG::keygen_from_seed`, from `SK.seed`, `SK.prf` and `PK.seed`. -/
  keygen : Array Std.U8 N → Array Std.U8 N → Array Std.U8 N → Result (PK × SK)
  /-- `KG::try_keygen_with_rng`. -/
  keygenWithRng {G : Type} : rand_core_1.CryptoRngCore G → G →
    Result (core.result.Result (PK × SK) Str × G)
  /-- `PublicKey::into_bytes`. -/
  publicKeyBytes : PK → Result (Array Std.U8 PL)
  /-- `PrivateKey::into_bytes`. -/
  privateKeyBytes : SK → Result (Array Std.U8 SKL)
  /-- `PublicKey::try_from_bytes`. -/
  readPublicKey : Array Std.U8 PL → Result (core.result.Result PK Str)
  /-- `PrivateKey::try_sign_with_rng`: the generator, the key, its state, the message, the context,
  and whether signing is hedged. -/
  sign {G : Type} : rand_core_1.CryptoRngCore G → SK → G → Slice Std.U8 → Slice Std.U8 → Bool →
    Result (core.result.Result (Array Std.U8 SL) Str × G)
  /-- `PrivateKey::try_hash_sign_with_rng`: as `sign`, with a digest instead of the message, and
  the identifier of its hash function after the context. -/
  hashSign {G : Type} : rand_core_1.CryptoRngCore G → SK → G → Slice Std.U8 → Slice Std.U8 →
    Slice Std.U8 → Bool → Result (core.result.Result (Array Std.U8 SL) Str × G)
  /-- `PublicKey::verify`: the message, the signature and the context. -/
  verify : PK → Slice Std.U8 → Array Std.U8 SL → Slice Std.U8 → Result Bool
  /-- `PublicKey::hash_verify`: the digest, the signature, the context and the identifier. -/
  hashVerify : PK → Slice Std.U8 → Array Std.U8 SL → Slice Std.U8 → Slice Std.U8 → Result Bool

variable {N PL SKL SL : Std.Usize} {PK SK : Type}

/-- The functions `F` return on every input, and what they return is what assay-slhdsa's functions
compute at the parameter set `set`. `msgOk` is the condition on the length of a message. -/
structure IsAssayModel (set : FipsParameterSet) (msgOk : ℕ → Prop)
    (F : PublicFunctions N PL SKL SL PK SK) : Prop where
  /-- Key generation is `SlhDsa.keygen`, from three seeds and from a generator that returns them. -/
  keygen (skSeed skPrf pkSeed : Array Std.U8 N) :
    ∃ keyP keyS pk sk, F.keygen skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      F.publicKeyBytes keyP = ok pk ∧ F.privateKeyBytes keyS = ok sk ∧
      (toBytes pk.val, toBytes sk.val) = _root_.SlhDsa.keygen set (toBytes skSeed.val)
        (toBytes skPrf.val) (toBytes pkSeed.val) ∧
      ∀ {G : Type} (rngInst : rand_core_1.CryptoRngCore G) {rng rng₁ rng₂ rng₃ : G},
        Fills rngInst rng (toBytes skSeed.val) rng₁ → Fills rngInst rng₁ (toBytes skPrf.val) rng₂ →
        Fills rngInst rng₂ (toBytes pkSeed.val) rng₃ →
        F.keygenWithRng rngInst rng = ok (.Ok (keyP, keyS), rng₃)
  /-- Signing is `SlhDsa.sign` with pure framing, deterministic or with the randomizer that the
  generator returns. An error of the one is an error of the other. -/
  sign (key : SK) (m ctx : Slice Std.U8) {G : Type} (rngInst : rand_core_1.CryptoRngCore G)
    {rng rng' : G} {hedged : Bool} {rnd : Option (List UInt8)}
    (hrnd : Randomizer rngInst set.params.n rng hedged rnd rng') (hm : msgOk m.val.length) :
    ∃ sk r, F.privateKeyBytes key = ok sk ∧
      F.sign rngInst key rng m ctx hedged = ok (r, if ctx.val.length ≤ 255 then rng' else rng) ∧
      resultBytes r = (_root_.SlhDsa.sign set (.pure (toBytes ctx.val)) (toBytes sk.val)
        (toBytes m.val) rnd).toOption
  /-- `hash_sign` is `SlhDsa.sign` with pre-hash framing, if the caller gives the digest of the
  message under one of the model's twelve hash functions, and that function's identifier. -/
  hashSign (key : SK) (hash ctx oid : Slice Std.U8) (a : Prehash.Algorithm) (m : List UInt8)
    (hhash : toBytes hash.val = digestBytes a m) (hoid : toBytes oid.val = a.oidDer)
    {G : Type} (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst set.params.n rng hedged rnd rng') :
    ∃ sk r, F.privateKeyBytes key = ok sk ∧
      F.hashSign rngInst key rng hash ctx oid hedged =
        ok (r, if ctx.val.length ≤ 255 then rng' else rng) ∧
      resultBytes r = (_root_.SlhDsa.sign set (.prehash a (toBytes ctx.val)) (toBytes sk.val) m
        rnd).toOption
  /-- Every public key of the right length is read, and verification with it is `SlhDsa.verify`
  with pure framing. -/
  verify (pk : Array Std.U8 PL) (m : Slice Std.U8) (sig : Array Std.U8 SL) (ctx : Slice Std.U8)
    (hm : msgOk m.val.length) :
    ∃ key, F.readPublicKey pk = ok (.Ok key) ∧
      F.verify key m sig ctx = ok (_root_.SlhDsa.verify set (.pure (toBytes ctx.val))
        (toBytes pk.val) (toBytes m.val) (toBytes sig.val))
  /-- `hash_verify` is `SlhDsa.verify` with pre-hash framing, if the caller gives the digest of the
  message under one of the model's twelve hash functions, and that function's identifier. -/
  hashVerify (pk : Array Std.U8 PL) (hash : Slice Std.U8) (sig : Array Std.U8 SL)
    (ctx oid : Slice Std.U8) (a : Prehash.Algorithm) (m : List UInt8)
    (hhash : toBytes hash.val = digestBytes a m) (hoid : toBytes oid.val = a.oidDer) :
    ∃ key, F.readPublicKey pk = ok (.Ok key) ∧
      F.hashVerify key hash sig ctx oid = ok (_root_.SlhDsa.verify set
        (.prehash a (toBytes ctx.val)) (toBytes pk.val) m (toBytes sig.val))

/-- A randomizer has the length that it was drawn with. -/
theorem Randomizer.length_eq {G : Type} {rngInst : rand_core_1.CryptoRngCore G} {n : ℕ}
    {rng rng' : G} {hedged : Bool} {rnd : Option (List UInt8)}
    (h : Randomizer rngInst n rng hedged rnd rng') : ∀ r ∈ rnd, r.length = n := by
  rintro r ⟨⟩
  exact h.2.1

/-- `IsAssayModel` from the equalities with `Bridge.SlhDsa.Model`, as proved for each parameter
set. -/
theorem IsAssayModel.of_model {set : FipsParameterSet} {msgOk : ℕ → Prop}
    {F : PublicFunctions N PL SKL SL PK SK} (hN : N.val = set.params.n)
    (hkeygen : ∀ skSeed skPrf pkSeed : Array Std.U8 N, ∃ keyP keyS pk sk,
      F.keygen skSeed skPrf pkSeed = ok (keyP, keyS) ∧ F.publicKeyBytes keyP = ok pk ∧
      F.privateKeyBytes keyS = ok sk ∧
      modelKeygen set (toBytes skSeed.val) (toBytes skPrf.val) (toBytes pkSeed.val) =
        some (toBytes pk.val, toBytes sk.val) ∧
      ∀ {G : Type} (rngInst : rand_core_1.CryptoRngCore G) {rng rng₁ rng₂ rng₃ : G},
        Fills rngInst rng (toBytes skSeed.val) rng₁ → Fills rngInst rng₁ (toBytes skPrf.val) rng₂ →
        Fills rngInst rng₂ (toBytes pkSeed.val) rng₃ →
        F.keygenWithRng rngInst rng = ok (.Ok (keyP, keyS), rng₃))
    (hsign : ∀ (key : SK) (m ctx : Slice Std.U8) {G : Type}
      (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
      {rnd : Option (List UInt8)}, Randomizer rngInst set.params.n rng hedged rnd rng' →
      msgOk m.val.length → ∃ sk r, F.privateKeyBytes key = ok sk ∧
        F.sign rngInst key rng m ctx hedged =
          ok (r, if ctx.val.length ≤ 255 then rng' else rng) ∧
        resultBytes r =
          modelSign set (toBytes sk.val) (toBytes m.val) (toBytes ctx.val) rnd)
    (hhashSign : ∀ (key : SK) (hash ctx oid : Slice Std.U8) {G : Type}
      (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
      {rnd : Option (List UInt8)}, Randomizer rngInst set.params.n rng hedged rnd rng' →
      ∃ sk r, F.privateKeyBytes key = ok sk ∧
        F.hashSign rngInst key rng hash ctx oid hedged = ok (r,
          if ctx.val.length ≤ 255 ∧ preHashAccepts (toBytes oid.val) (toBytes hash.val) = true
          then rng' else rng) ∧
        resultBytes r = modelSignDigest set (toBytes sk.val) (toBytes hash.val) (toBytes ctx.val)
          (toBytes oid.val) rnd)
    (hverify : ∀ (pk : Array Std.U8 PL) (m : Slice Std.U8) (sig : Array Std.U8 SL)
      (ctx : Slice Std.U8), msgOk m.val.length → ∃ key, F.readPublicKey pk = ok (.Ok key) ∧
        F.verify key m sig ctx = ok (modelVerify set (toBytes pk.val) (toBytes m.val)
          (toBytes sig.val) (toBytes ctx.val)))
    (hhashVerify : ∀ (pk : Array Std.U8 PL) (hash : Slice Std.U8) (sig : Array Std.U8 SL)
      (ctx oid : Slice Std.U8), ∃ key, F.readPublicKey pk = ok (.Ok key) ∧
        F.hashVerify key hash sig ctx oid = ok (modelVerifyDigest set (toBytes pk.val)
          (toBytes hash.val) (toBytes sig.val) (toBytes ctx.val) (toBytes oid.val))) :
    IsAssayModel set msgOk F where
  keygen a b c := by
    obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, h₅⟩ := hkeygen a b c
    have hl (x : Array Std.U8 N) : (toBytes x.val).length = set.params.n := by
      rw [length_toBytes, x.property, hN]
    rw [modelKeygen_eq set _ _ _ (hl a) (hl b) (hl c)] at h₄
    exact ⟨kp, ks, pk, sk, h₁, h₂, h₃, (Option.some.inj h₄).symm, h₅⟩
  sign key m ctx _ rngInst _ _ _ _ hrnd hm := by
    obtain ⟨sk, r, h₁, h₂, h₃⟩ := hsign key m ctx rngInst hrnd hm
    exact ⟨sk, r, h₁, h₂, h₃.trans (modelSign_eq set _ _ _ _ hrnd.length_eq)⟩
  hashSign key hash ctx oid a m hhash hoid _ rngInst _ _ _ _ hrnd := by
    obtain ⟨sk, r, h₁, h₂, h₃⟩ := hhashSign key hash ctx oid rngInst hrnd
    rw [hhash, hoid, preHashAccepts_oidDer a _ (length_digestBytes a m)] at h₂
    simp only [and_true] at h₂
    rw [hhash, hoid] at h₃
    exact ⟨sk, r, h₁, h₂, h₃.trans (modelSignDigest_eq_sign set a _ _ _ _ hrnd.length_eq)⟩
  verify pk m sig ctx hm := by
    obtain ⟨key, h₁, h₂⟩ := hverify pk m sig ctx hm
    exact ⟨key, h₁, h₂.trans (congrArg ok (modelVerify_eq set _ _ _ _))⟩
  hashVerify pk hash sig ctx oid a m hhash hoid := by
    obtain ⟨key, h₁, h₂⟩ := hhashVerify pk hash sig ctx oid
    rw [hhash, hoid] at h₂
    exact ⟨key, h₁, h₂.trans (congrArg ok (modelVerifyDigest_eq_verify set a _ _ _ _))⟩

namespace IsAssayModel

variable {set : FipsParameterSet} {msgOk : ℕ → Prop} {F : PublicFunctions N PL SKL SL PK SK}

/-- **The crate accepts what it signs**: for all seeds, messages and contexts of at most 255 bytes,
deterministic or with the randomizer of any generator, signing with the generated private key
succeeds, and verification with the bytes of the generated public key accepts the signature. This is
assay-slhdsa's `SlhDsa.verify_sign`. -/
theorem verify_sign (h : IsAssayModel set msgOk F) (skSeed skPrf pkSeed : Array Std.U8 N)
    (m ctx : Slice Std.U8) (hm : msgOk m.val.length) (hctx : ctx.val.length ≤ 255) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst set.params.n rng hedged rnd rng') :
    ∃ keyP keyS pk key sig, F.keygen skSeed skPrf pkSeed = ok (keyP, keyS) ∧
      F.publicKeyBytes keyP = ok pk ∧ F.readPublicKey pk = ok (.Ok key) ∧
      F.sign rngInst keyS rng m ctx hedged = ok (.Ok sig, rng') ∧
      F.verify key m sig ctx = ok true := by
  obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, -⟩ := h.keygen skSeed skPrf pkSeed
  obtain ⟨sk', r, h₅, h₆, h₇⟩ := h.sign ks m ctx rngInst hrnd hm
  obtain rfl : sk = sk' := Result.ok_injective (h₃.symm.trans h₅)
  have henc : (_root_.SlhDsa.Framing.pure (toBytes ctx.val)).encode (toBytes m.val) =
      .ok ([0, UInt8.ofNat (toBytes ctx.val).length] ++ toBytes ctx.val ++ toBytes m.val) := by
    rw [_root_.SlhDsa.Framing.encode,
      External.encodePureMessage_eq_ok _ _ (by rw [length_toBytes]; exact hctx)]
    rfl
  obtain ⟨sig, h₈, h₉⟩ := _root_.SlhDsa.verify_sign set _ (toBytes skSeed.val) (toBytes skPrf.val)
    (toBytes pkSeed.val) (toBytes m.val) rnd _ henc
  rw [← h₄] at h₈ h₉
  rw [h₈] at h₇
  cases r with
  | Err e => cases h₇
  | Ok s =>
    obtain rfl : toBytes s.val = sig := Option.some.inj h₇
    obtain ⟨key, h₁₀, h₁₁⟩ := h.verify pk m s ctx hm
    exact ⟨kp, ks, pk, key, s, h₁, h₂, h₁₀, by rw [h₆, ite_eq_left hctx],
      h₁₁.trans (congrArg ok h₉)⟩

/-- Functions that agree with ones that are assay-slhdsa's are assay-slhdsa's too. The two versions
may differ where the first does not return, and `h` says that it always returns. -/
theorem of_agrees (h : IsAssayModel set msgOk F) {F' : PublicFunctions N PL SKL SL PK SK}
    (hkeygen : ∀ a b c, Agrees (F.keygen a b c) (F'.keygen a b c))
    (hkeygenWithRng : ∀ {G : Type} (I : rand_core_1.CryptoRngCore G) rng,
      Agrees (F.keygenWithRng I rng) (F'.keygenWithRng I rng))
    (hpublic : ∀ key, Agrees (F.publicKeyBytes key) (F'.publicKeyBytes key))
    (hprivate : ∀ key, Agrees (F.privateKeyBytes key) (F'.privateKeyBytes key))
    (hread : ∀ pk, Agrees (F.readPublicKey pk) (F'.readPublicKey pk))
    (hsign : ∀ {G : Type} (I : rand_core_1.CryptoRngCore G) key rng m c b,
      Agrees (F.sign I key rng m c b) (F'.sign I key rng m c b))
    (hhashSign : ∀ {G : Type} (I : rand_core_1.CryptoRngCore G) key rng d c o b,
      Agrees (F.hashSign I key rng d c o b) (F'.hashSign I key rng d c o b))
    (hverify : ∀ key m s c, Agrees (F.verify key m s c) (F'.verify key m s c))
    (hhashVerify : ∀ key d s c o, Agrees (F.hashVerify key d s c o) (F'.hashVerify key d s c o)) :
    IsAssayModel set msgOk F' where
  keygen a b c := by
    obtain ⟨kp, ks, pk, sk, h₁, h₂, h₃, h₄, h₅⟩ := h.keygen a b c
    exact ⟨kp, ks, pk, sk, hkeygen _ _ _ _ h₁, hpublic _ _ h₂, hprivate _ _ h₃, h₄,
      fun I _ _ _ _ f₁ f₂ f₃ => hkeygenWithRng I _ _ (h₅ I f₁ f₂ f₃)⟩
  sign key m ctx _ I _ _ _ _ hrnd hm := by
    obtain ⟨sk, r, h₁, h₂, h₃⟩ := h.sign key m ctx I hrnd hm
    exact ⟨sk, r, hprivate _ _ h₁, hsign _ _ _ _ _ _ _ h₂, h₃⟩
  hashSign key hash ctx oid a m hhash hoid _ I _ _ _ _ hrnd := by
    obtain ⟨sk, r, h₁, h₂, h₃⟩ := h.hashSign key hash ctx oid a m hhash hoid I hrnd
    exact ⟨sk, r, hprivate _ _ h₁, hhashSign _ _ _ _ _ _ _ _ h₂, h₃⟩
  verify pk m sig ctx hm := by
    obtain ⟨key, h₁, h₂⟩ := h.verify pk m sig ctx hm
    exact ⟨key, hread _ _ h₁, hverify _ _ _ _ _ h₂⟩
  hashVerify pk hash sig ctx oid a m hhash hoid := by
    obtain ⟨key, h₁, h₂⟩ := h.hashVerify pk hash sig ctx oid a m hhash hoid
    exact ⟨key, hread _ _ h₁, hhashVerify _ _ _ _ _ _ h₂⟩

end IsAssayModel

end Bridge.SlhDsa
