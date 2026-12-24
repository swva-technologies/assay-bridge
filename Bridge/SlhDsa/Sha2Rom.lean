module

public import Bridge.SlhDsa.Interface
public import Bridge.SlhDsa.Sha2
public import HashSig.SLHDSA.Security.Sha2Conformance

/-!
# The SHA-2 family with `PRF` as a tweakable hash

VCVio's random-oracle model of the SHA-2 parameter sets (`SLHDSA.Security.sha2RomScheme`) reads
`PRF(PK.seed, SK.seed, ADRS)` as the tweakable hash of the single block `SK.seed`, the layout of
FIPS 205 §11.2.1, at every address (`SLHDSA.Concrete.sha2RomPrimitives`). The model's checked
SHA-2 bundle `sha2Primitives`, which the bridge's theorems about the crate use, returns the zero
node instead at an address outside the checked domain. The two agree on the domain
(`SLHDSA.Concrete.sha2RomPrimitives_PRF_eq_of_ofAdrs_eq_ok`).

`sha2RomHashes` is the family with the first reading, and its bundle is `sha2RomPrimitives`
(`sha2RomHashes_prims`). The crate's hash functions compute it too (`Refines.toSha2Rom`,
`RefinesSecret.toSha2Rom`), since the bridge needs `PRF` only on the domain. So key generation,
signing and verification on byte strings give the same bytes with either family
(`keygenBytes_sha2Rom`, `signBytes_sha2Rom`, `verifyBytes_sha2Rom`): each is what the crate
computes.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

/-- The SHA-2 family of FIPS 205 with `PRF` the tweakable hash of the single block `SK.seed`. -/
def sha2RomHashes (p : Params) : ByteHashes p where
  AdrsKey := Bytes 22
  adrsToKey := sha2AdrsKey
  Thash := sha2Thash p
  PRF := fun pkSeed skSeed address => sha2Thash p pkSeed (sha2AdrsKey address) [skSeed]
  PRFmsg := sha2PRFmsg
  Hmsg := sha2Hmsg p

/-- The bundle of `sha2RomHashes` is the one of VCVio's SHA-2 random-oracle model. -/
theorem sha2RomHashes_prims (p : Params) : (sha2RomHashes p).prims = sha2RomPrimitives p := rfl

/-- On the addresses of the domain, the two SHA-2 families have the same `PRF`. -/
theorem sha2RomHashes_PRF {p : Params} (s sk : Bytes p.n) {a : SLHDSA.Adrs} (ha : InDomain a) :
    (sha2RomHashes p).prims.PRF s sk a = (sha2Hashes p).prims.PRF s sk a := by
  have hl : SLHDSA.Adrs.Fits 1 a.layer = true := SLHDSA.Adrs.fits_iff.mpr (by simpa using ha.layer)
  have ht : SLHDSA.Adrs.Fits 8 a.tree = true := SLHDSA.Adrs.fits_iff.mpr ha.tree
  have hof : Sha2Address.ofAdrs a = .ok ⟨a, ha.canonical, hl, ht⟩ := by
    simp [Sha2Address.ofAdrs, ha.canonical, hl, ht]
  exact sha2RomPrimitives_PRF_eq_of_ofAdrs_eq_ok hof s sk

section Refines

variable {T : Type} {K LEN M N : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {p : Params}

/-- Hash functions that compute the SHA-2 family compute `sha2RomHashes`: the two differ only in
`PRF`, which `Refines` does not mention. -/
def Refines.toSha2Rom (R : Refines inst hs (sha2Hashes p).prims) :
    Refines inst hs (sha2RomHashes p).prims where
  node := R.node
  seed := R.seed
  node_val := R.node_val
  f_eq := R.f_eq
  h_eq := R.h_eq
  t_l_eq := R.t_l_eq
  t_len_eq := R.t_len_eq
  msgOk := R.msgOk
  msgOk_mono := R.msgOk_mono
  msgOk_small := R.msgOk_small
  h_msg_eq := R.h_msg_eq

/-- `PRF` and `PRF_msg` that compute those of the SHA-2 family compute those of `sha2RomHashes`,
since `RefinesSecret` asks for `PRF` only on the domain. -/
def RefinesSecret.toSha2Rom {R : Refines inst hs (sha2Hashes p).prims} (Q : RefinesSecret R) :
    RefinesSecret R.toSha2Rom where
  skSeed := Q.skSeed
  skPrf := Q.skPrf
  prf_eq s sk a ha := (Q.prf_eq s sk a ha).trans (by rw [sha2RomHashes_PRF s sk ha]; rfl)
  prf_msg_eq := Q.prf_msg_eq

end Refines

/-! ## The same bytes with either family -/

namespace ByteHashes

variable {p : Params} (B : ByteHashes p)

/-- The codec of a family writes `PK.seed` as its bytes. -/
@[simp] theorem codec_pkSeed : B.codec.pkSeed = WireCodec.bytes p.n := rfl

/-- The codec of a family writes `SK.seed` as its bytes. -/
@[simp] theorem codec_skSeed : B.codec.skSeed = WireCodec.bytes p.n := rfl

/-- The codec of a family writes `SK.prf` as its bytes. -/
@[simp] theorem codec_skPrf : B.codec.skPrf = WireCodec.bytes p.n := rfl

/-- The codec of a family writes a node as its bytes. -/
@[simp] theorem codec_y : B.codec.y = WireCodec.bytes p.n := rfl

end ByteHashes

section Bytes

variable {T G : Type} {A D H HP K LEN M N SL : Std.Usize} {vp : ValidatedParams}
  {inst : hashers.Hashers T K LEN M N} {hs : T} {rngInst : rand_core_1.CryptoRngCore G}

/-- **Key generation on byte strings gives the same keys with either SHA-2 family**, on seeds of
`n` bytes: both are what the crate's `slh_keygen_internal` returns. -/
theorem keygenBytes_sha2Rom (R : Refines inst hs (sha2Hashes vp.params).prims)
    (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
    (hnode : R.node = encodeBytes S.n_val) (hseed : R.seed = encodeBytes S.n_val)
    (hskSeed : Q.skSeed = encodeBytes S.n_val) (hskPrf : Q.skPrf = encodeBytes S.n_val)
    (skSeed skPrf pkSeed : Array Std.U8 N) :
    keygenBytes vp (sha2Hashes vp.params).prims (sha2Hashes vp.params).codec (toBytes skSeed.val)
        (toBytes skPrf.val) (toBytes pkSeed.val) =
      keygenBytes vp (sha2RomHashes vp.params).prims (sha2RomHashes vp.params).codec
        (toBytes skSeed.val) (toBytes skPrf.val) (toBytes pkSeed.val) := by
  obtain ⟨pk₁, sk₁, h₁, e₁⟩ := keygen_bytes_eq (B := sha2Hashes vp.params) R Q S hnode hseed
    hskSeed hskPrf skSeed skPrf pkSeed
  obtain ⟨pk₂, sk₂, h₂, e₂⟩ := keygen_bytes_eq (B := sha2RomHashes vp.params) R.toSha2Rom
    Q.toSha2Rom S hnode hseed hskSeed hskPrf skSeed skPrf pkSeed
  obtain ⟨a₁, b₁, c₁, d₁⟩ := sk₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := sk₂
  obtain ⟨e₁', f₁⟩ := pk₁
  obtain ⟨e₂', f₂⟩ := pk₂
  have h := h₁.symm.trans h₂
  simp only [ok.injEq, Prod.mk.injEq, types.SlhPrivateKey.mk.injEq,
    types.SlhPublicKey.mk.injEq] at h
  obtain ⟨⟨ha, hb, hc, hd⟩, he, hf⟩ := h
  obtain rfl := (encodeBytes S.n_val).injective ha
  obtain rfl := (encodeBytes S.n_val).injective hb
  obtain rfl := (encodeBytes S.n_val).injective hc
  obtain rfl := (encodeBytes S.n_val).injective hd
  obtain rfl := (encodeBytes S.n_val).injective he
  obtain rfl := (encodeBytes S.n_val).injective hf
  rw [e₁, e₂]
  simp only [encodePublicKey_eq, encodeSecretKey_eq, ByteHashes.codec_pkSeed,
    ByteHashes.codec_skSeed, ByteHashes.codec_skPrf, ByteHashes.codec_y]
  rfl

/-- **Signing on byte strings gives the same signature with either SHA-2 family**, for a private
key that decodes and a message that the crate's hashes cover: both are what the crate's
`try_sign_with_rng` returns, with the randomizer that the generator returns. -/
theorem signBytes_sha2Rom (R : Refines inst hs (sha2Hashes vp.params).prims)
    (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
    (hnode : R.node = encodeBytes S.n_val) (hseed : R.seed = encodeBytes S.n_val)
    (hskSeed : Q.skSeed = encodeBytes S.n_val) (hskPrf : Q.skPrf = encodeBytes S.n_val)
    (hnode' : R.toSha2Rom.node = encodeBytes S.n_val)
    (hseed' : R.toSha2Rom.seed = encodeBytes S.n_val)
    (hskSeed' : Q.toSha2Rom.skSeed = encodeBytes S.n_val)
    (hskPrf' : Q.toSha2Rom.skPrf = encodeBytes S.n_val)
    (hSL : SL.val = vp.params.signatureBytes) (hSL' : vp.params.signatureBytes < 2 ^ 32)
    {F : Type} (f : core.ops.function.FnOnce F (types.SlhDsaSig A D HP K LEN N) (Array Std.U8 SL))
    (c : F) (hf : ∀ x, f.call_once c x = helpers.SlhDsaSig.serialize SL x)
    (skb : List UInt8) (sk : SecretKeyCore (sha2Hashes vp.params).prims.core)
    (hsk : decodeSecretKey (sha2Hashes vp.params).codec skb = .ok sk) (m ctx : Slice Std.U8)
    {rng rng' : G} {hedged : Bool} {rnd : Option (List UInt8)}
    (hrnd : Randomizer rngInst vp.params.n rng hedged rnd rng')
    (hm : R.msgOk (m.val.length + 257)) :
    signBytes vp (sha2Hashes vp.params).prims (sha2Hashes vp.params).codec
        (sha2Hashes vp.params).randomizer skb (toBytes m.val) (toBytes ctx.val) rnd =
      signBytes vp (sha2RomHashes vp.params).prims (sha2RomHashes vp.params).codec
        (sha2RomHashes vp.params).randomizer skb (toBytes m.val) (toBytes ctx.val) rnd := by
  obtain ⟨a, b, c', d⟩ := sk
  have hsk' : decodeSecretKey (sha2RomHashes vp.params).codec skb = .ok ⟨a, b, c', d⟩ := by
    rw [decodeSecretKey_eq_ok_iff] at hsk ⊢
    simp only [hsk, encodeSecretKey_eq, ByteHashes.codec_pkSeed, ByteHashes.codec_skSeed,
      ByteHashes.codec_skPrf, ByteHashes.codec_y]
    rfl
  have hm' : R.toSha2Rom.msgOk (m.val.length + 257) := by
    unfold Refines.toSha2Rom
    exact hm
  have t1 := try_sign_eq (B := sha2RomHashes vp.params) (SL := SL) (rngInst := rngInst)
    R.toSha2Rom Q.toSha2Rom S
  have t2 := t1 hnode' hseed'
  have t3 := t2 hSL hSL' f c hf
  have t4 := t3 skb _ hsk'
  have t5 := t4 m ctx hrnd
  have t6 := t5 hm'
  obtain ⟨r₂, h₂, e₂⟩ := t6
  obtain ⟨r₁, h₁, e₁⟩ := try_sign_eq (B := sha2Hashes vp.params) R Q S hnode hseed hSL hSL' f c
    hf skb _ hsk m ctx hrnd hm
  have k₁ : encodeSk Q ⟨a, b, c', d⟩ = ⟨encodeBytes S.n_val a, encodeBytes S.n_val b,
      encodeBytes S.n_val c', encodeBytes S.n_val d⟩ := by
    unfold encodeSk
    simp only [hskSeed, hskPrf, hseed, hnode]
    rfl
  have k₂ : encodeSk Q.toSha2Rom ⟨a, b, c', d⟩ = ⟨encodeBytes S.n_val a, encodeBytes S.n_val b,
      encodeBytes S.n_val c', encodeBytes S.n_val d⟩ := by
    unfold encodeSk
    simp only [hskSeed', hskPrf', hseed', hnode']
    rfl
  rw [k₁] at h₁
  rw [k₂] at h₂
  have h := h₁.symm.trans h₂
  simp only [ok.injEq, Prod.mk.injEq] at h
  rw [← e₁, ← e₂, h.1]

/-- **Verification on byte strings gives the same verdict with either SHA-2 family**: both are
what the crate's `slh_verify` returns. -/
theorem verifyBytes_sha2Rom (R : Refines inst hs (sha2Hashes vp.params).prims)
    (S : Sizes vp.params A D H HP K LEN M N) (hnode : R.node = encodeBytes S.n_val)
    (hseed : R.seed = encodeBytes S.n_val) (hSL : SL.val = vp.params.signatureBytes)
    (hSL' : vp.params.signatureBytes < 2 ^ 32) (pkb : List UInt8) (m ctx : Slice Std.U8)
    (sig : Array Std.U8 SL) (hm : R.msgOk (m.val.length + 257)) :
    verifyBytes vp (sha2Hashes vp.params).prims (sha2Hashes vp.params).codec pkb (toBytes m.val)
        (toBytes sig.val) (toBytes ctx.val) =
      verifyBytes vp (sha2RomHashes vp.params).prims (sha2RomHashes vp.params).codec pkb
        (toBytes m.val) (toBytes sig.val) (toBytes ctx.val) := by
  cases h : decodePublicKey (sha2Hashes vp.params).codec pkb with
  | error e =>
    cases h' : decodePublicKey (sha2RomHashes vp.params).codec pkb with
    | error e' => rw [verifyBytes, verifyBytes, h, h']
    | ok k =>
      have : decodePublicKey (sha2Hashes vp.params).codec pkb = .ok ⟨k.pkSeed, k.pkRoot⟩ := by
        rw [decodePublicKey_eq_ok_iff] at h' ⊢
        simp only [h', encodePublicKey_eq, ByteHashes.codec_pkSeed, ByteHashes.codec_y]
        rfl
      rw [h] at this
      cases this
  | ok k =>
    have h' : decodePublicKey (sha2RomHashes vp.params).codec pkb = .ok ⟨k.pkSeed, k.pkRoot⟩ := by
      rw [decodePublicKey_eq_ok_iff] at h ⊢
      simp only [h, encodePublicKey_eq, ByteHashes.codec_pkSeed, ByteHashes.codec_y]
      rfl
    have e₁ := verify_eq (B := sha2Hashes vp.params) R S hnode hseed hSL hSL' pkb k h m ctx sig hm
    have e₂ := verify_eq (B := sha2RomHashes vp.params) R.toSha2Rom S hnode hseed hSL hSL' pkb _
      h' m ctx sig hm
    simpa only [ok.injEq] using e₁.symm.trans e₂

end Bytes

end Bridge.SlhDsa
