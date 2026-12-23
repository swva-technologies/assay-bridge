module

public import Bridge.SlhDsa.Fips205Sha2
public import Bridge.SlhDsa.Interface

/-!
# `fips205` generates keys and signs like the model: the SHA-2 sets

The counterpart of `Bridge.SlhDsa.Fips205Sign` for the six SHA-2 parameter sets of FIPS 205: the
crate's key generation, signing and `hash_verify` return on every input, and the bytes are those of
VCVio's SLH-DSA model. Keys are related to byte strings by the crate's own `into_bytes`.
Randomness enters in two ways: as explicit seeds, and as the bytes that a generator returns
(`Fills`, `Randomizer`), for any generator.

As for verification, the crate's SHA-256 and SHA-512 are `libcrux-sha2`'s, translated and proved,
and signing takes a message of fewer than `2 ^ 59 - 257` bytes. Key generation, the keys and the
pre-hash functions hash short inputs and need no bound.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

/-! ## SLH-DSA-SHA2-128s -/

section Sha2128s

open fips205.slh_dsa_sha2_128s

/-- The public hash functions of the crate's SLH-DSA-SHA2-128s. -/
def refines_sha2_128s : Refines HashSuite.Insts.Fips205HashersHashers14353016 HASHERS
    ((sha2Hashes (FipsParameterSet.validatedParams .SLHDSA_SHA2_128s).params).prims) :=
  sha2Cat1Refines _ _ sizes_sha2_128s.n_val sizes_sha2_128s.m_val (by decide)
    (by decide) (by decide) (by decide) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- The secret functions of the crate's SLH-DSA-SHA2-128s. -/
def refinesSecret_sha2_128s : RefinesSecret refines_sha2_128s :=
  sha2Cat1RefinesSecret (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- `into_bytes` of the crate's SLH-DSA-SHA2-128s public keys is the model's wire format. -/
theorem public_key_into_bytes_sha2_128s (key : PublicKey) :
    ∃ (pk : PublicKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_128s).params).prims).core)
      (out : Array Std.U8 32#usize),
      PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes key = ok out ∧
      toBytes out.val = encodePublicKey ((sha2Hashes _).codec) pk ∧
      key = ⟨encodeBytes sizes_sha2_128s.n_val pk.pkSeed,
        encodeBytes sizes_sha2_128s.n_val pk.pkRoot⟩ := by
  obtain ⟨a, b⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_128s.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_128s.n_val).surjective b
  obtain ⟨out, hout, h⟩ := public_key_into_bytes_eq (PL := 32#usize) sizes_sha2_128s.n_val
    (by decide) (by decide) PK_LEN (by rw [PK_LEN]; decide) ⟨a, b⟩
  refine ⟨⟨a, b⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes]

/-- The length of a private key. -/
theorem sk_len_sha2_128s : SK_LEN = ok 64#usize := by
  rw [SK_LEN, PK_LEN]
  exact usize_mul_eq rfl

/-- `into_bytes` of the crate's SLH-DSA-SHA2-128s private keys is the model's wire format. -/
theorem private_key_into_bytes_sha2_128s (key : PrivateKey) :
    ∃ (sk : SecretKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_128s).params).prims).core)
      (out : Array Std.U8 64#usize),
      PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok out ∧
      toBytes out.val = encodeSecretKey ((sha2Hashes _).codec) sk ∧
      key = encodeSk refinesSecret_sha2_128s sk := by
  obtain ⟨a, b, c, d⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_128s.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_128s.n_val).surjective b
  obtain ⟨c, rfl⟩ := (encodeBytes sizes_sha2_128s.n_val).surjective c
  obtain ⟨d, rfl⟩ := (encodeBytes sizes_sha2_128s.n_val).surjective d
  obtain ⟨out, hout, h⟩ := secret_key_into_bytes_eq (SL := 64#usize) sizes_sha2_128s.n_val
    (by decide) (by decide) 64#usize (by decide) ⟨a, b, c, d⟩
  refine ⟨⟨a, b, c, d⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes, sk_len_sha2_128s]
  exact bind_ok _ _

/-- **The bytes of a public key of the crate's SLH-DSA-SHA2-128s are read back as that key.** -/
theorem public_key_sha2_128s (key : PublicKey) :
    ∃ pk, PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes key = ok pk ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk = ok (.Ok key) := by
  obtain ⟨k, out, h, hout, rfl⟩ := public_key_into_bytes_sha2_128s key
  obtain ⟨k', hk', h'⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_128s) (PL := 32#usize)
    sizes_sha2_128s.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) out
  rw [hout, decodePublicKey_encode] at hk'
  obtain rfl := Except.ok.inj hk'
  refine ⟨out, h, (Eq.trans ?_ h')⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes]

/-- `get_public_key` of the crate's SLH-DSA-SHA2-128s returns the public key whose bytes are the
last 32 of the private key. -/
theorem get_public_key_sha2_128s (key : PrivateKey) :
    ∃ keyP pk sk, PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.get_public_key key =
        ok keyP ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok sk ∧
      toBytes pk.val <:+ toBytes sk.val := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_128s key
  obtain ⟨k', pk, h', hpk, e⟩ := public_key_into_bytes_sha2_128s
    ⟨encodeBytes sizes_sha2_128s.n_val k.pkSeed, encodeBytes sizes_sha2_128s.n_val k.pkRoot⟩
  obtain rfl := public_key_injective _ (pk := ⟨k.pkSeed, k.pkRoot⟩) e
  refine ⟨_, pk, sk, rfl, h', h, ?_⟩
  rw [hpk, hsk, encodeSecretKey_eq, encodePublicKey_eq, List.append_assoc]
  exact List.suffix_append _ _

/-- **The crate's SLH-DSA-SHA2-128s reads a private key exactly if its public root is that of its
seeds in the model**, and the key that it reads has the same bytes. -/
theorem private_key_sha2_128s (sk : Array Std.U8 64#usize) :
    ∃ r, PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes sk = ok r ∧
      if modelSecretKeyConsistent .SLHDSA_SHA2_128s (toBytes sk.val) then
        ∃ key, r = .Ok key ∧
          PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok sk
      else ∃ msg, r = .Err msg := by
  obtain ⟨k, hk, h⟩ := secret_key_try_from_bytes_eq (SL := 64#usize) refines_sha2_128s
    refinesSecret_sha2_128s sizes_sha2_128s rfl rfl rfl rfl (by decide) 64#usize (by decide) sk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes, sk_len_sha2_128s]
    simp only [bind_ok]
  · by_cases hc : modelSecretKeyConsistent .SLHDSA_SHA2_128s (toBytes sk.val) = true
    · rw [ite_eq_left hc]
      refine ⟨_, ite_eq_left hc, ?_⟩
      obtain ⟨k', out, h', hout, hk'⟩ := private_key_into_bytes_sha2_128s
        (encodeSk refinesSecret_sha2_128s k)
      rw [h', bytes_ext (hout.trans ?_)]
      rw [← encodeSk_injective _ hk']
      exact ((decodeSecretKey_eq_ok_iff _ _ _).mp hk).symm
    · rw [ite_eq_right hc]
      exact ⟨_, ite_eq_right hc⟩

/-- `try_keygen_with_rng` on the three seeds that a generator returns. -/
theorem try_keygen_sha2_128s {G : Type} (rngInst : rand_core_1.CryptoRngCore G)
    {rng rng₁ rng₂ rng₃ : G} (skSeed skPrf pkSeed : Array Std.U8 16#usize)
    (h₁ : Fills rngInst rng (toBytes skSeed.val) rng₁)
    (h₂ : Fills rngInst rng₁ (toBytes skPrf.val) rng₂)
    (h₃ : Fills rngInst rng₂ (toBytes pkSeed.val) rng₃) {keyS : types.SlhPrivateKey 16#usize}
    {keyP : types.SlhPublicKey 16#usize}
    (h : slh.slh_keygen_internal 7#usize 63#usize 9#usize
      HashSuite.Insts.Fips205HashersHashers14353016 HASHERS skSeed skPrf pkSeed =
        ok (keyS, keyP)) :
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
      ok (.Ok (keyP, keyS), rng₃) := by
  rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng,
    slh_keygen_with_rng_eq skSeed skPrf pkSeed h₁ h₂ h₃, h]
  simp only [bind_ok, uncurry_apply_pair]
  rw [map_ok _ _ _ (keyP, keyS) rfl]
  exact bind_ok _ _

/-- **The crate's SLH-DSA-SHA2-128s key generation is the model's**, on every three seeds, and the
same for the three seeds that any generator returns. -/
theorem keygen_sha2_128s (skSeed skPrf pkSeed : Array Std.U8 16#usize) :
    ∃ keyP keyS pk sk,
      KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed skSeed skPrf pkSeed =
        ok (keyP, keyS) ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyS = ok sk ∧
      modelKeygen .SLHDSA_SHA2_128s (toBytes skSeed.val) (toBytes skPrf.val) (toBytes pkSeed.val) =
        some (toBytes pk.val, toBytes sk.val) ∧
      ∀ {G : Type} (rngInst : rand_core_1.CryptoRngCore G) {rng rng₁ rng₂ rng₃ : G},
        Fills rngInst rng (toBytes skSeed.val) rng₁ → Fills rngInst rng₁ (toBytes skPrf.val) rng₂ →
        Fills rngInst rng₂ (toBytes pkSeed.val) rng₃ →
        KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
          ok (.Ok (keyP, keyS), rng₃) := by
  obtain ⟨kp, ks, hkey, hmodel⟩ := keygen_bytes_eq refines_sha2_128s refinesSecret_sha2_128s
    sizes_sha2_128s rfl rfl rfl rfl skSeed skPrf pkSeed
  obtain ⟨kp', pk, h₁, hpk, e₁⟩ := public_key_into_bytes_sha2_128s
    ⟨encodeBytes sizes_sha2_128s.n_val kp.pkSeed, encodeBytes sizes_sha2_128s.n_val kp.pkRoot⟩
  obtain ⟨ks', sk, h₂, hsk, e₂⟩ := private_key_into_bytes_sha2_128s
    (encodeSk refinesSecret_sha2_128s ks)
  obtain rfl := encodeSk_injective _ e₂
  obtain rfl := public_key_injective _ e₁
  refine ⟨_, _, pk, sk, ?_, h₁, h₂, ?_, fun rngInst _ _ _ _ f₁ f₂ f₃ =>
    try_keygen_sha2_128s rngInst skSeed skPrf pkSeed f₁ f₂ f₃ hkey⟩
  · have f := fun k hk => dummyRng_fills (Array.make 3#usize [skSeed, skPrf, pkSeed]) k hk
    have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
    rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed,
      massert_eq (by rw [N]), h0]
    simp only [bind_ok]
    rw [try_keygen_sha2_128s _ skSeed skPrf pkSeed (f 0 (by decide)) (f 1 (by decide))
      (f 2 (by decide)) hkey]
    simp only [bind_ok, uncurry_apply_pair, core.result.Result.expect]
    rfl
  · exact hmodel.trans (by rw [hpk, hsk])

/-- **The crate's SLH-DSA-SHA2-128s signing is the model's**, for every private key, message and
context: deterministic, or with the randomizer that any generator returns. The only error is that of
a context longer than 255 bytes, and then the generator is not used. -/
theorem sign_sha2_128s (key : PrivateKey) (m ctx : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 16 rng hedged rnd rng')
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng rngInst key rng m
        ctx hedged = ok (r, if ctx.val.length ≤ 255 then rng' else rng) ∧
      resultBytes r =
        modelSign .SLHDSA_SHA2_128s (toBytes sk.val) (toBytes m.val) (toBytes ctx.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_128s key
  obtain ⟨r, hr, hm⟩ := try_sign_eq (SL := 7856#usize) refines_sha2_128s refinesSecret_sha2_128s
    sizes_sha2_128s rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU87856PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig1279143516ArrayU87856
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) m ctx hrnd (by show _ < _; omega)
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng]

/-- **The crate's SLH-DSA-SHA2-128s `hash_sign` is the model's**, for every private key, digest,
context and hash identifier. It is an error if the context is longer than 255 bytes or
`preHashAccepts` rejects the digest and the identifier, and then the generator is not used. -/
theorem hash_sign_sha2_128s (key : PrivateKey) (hash ctx oid : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 16 rng hedged rnd rng') :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng rngInst key
        rng hash ctx oid hedged =
        ok (r, if ctx.val.length ≤ 255 ∧ preHashAccepts (toBytes oid.val) (toBytes hash.val) = true
          then rng' else rng) ∧
      resultBytes r = modelSignDigest .SLHDSA_SHA2_128s (toBytes sk.val) (toBytes hash.val)
        (toBytes ctx.val) (toBytes oid.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_128s key
  obtain ⟨r, hr, hm⟩ := try_hash_sign_eq (SL := 7856#usize) refines_sha2_128s
    refinesSecret_sha2_128s sizes_sha2_128s rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU87856PublicKey.try_hash_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig1279143516ArrayU87856
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) hash ctx oid hrnd
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_hash_sign_with_rng]
  rfl

/-- **The crate's SLH-DSA-SHA2-128s `hash_verify` is the model's**, on every public key, digest,
signature, context and hash identifier. -/
theorem hash_verify_sha2_128s (pk : Array Std.U8 32#usize) (hash : Slice Std.U8)
    (sig : Array Std.U8 7856#usize) (ctx oid : Slice Std.U8) :
    ∃ key, PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk = ok (.Ok key) ∧
      PublicKey.Insts.Fips205TraitsVerifierArrayU87856.hash_verify key hash sig ctx oid =
        ok (modelVerifyDigest .SLHDSA_SHA2_128s (toBytes pk.val) (toBytes hash.val)
          (toBytes sig.val) (toBytes ctx.val) (toBytes oid.val)) := by
  obtain ⟨k, hk, h⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_128s) (PL := 32#usize)
    sizes_sha2_128s.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) pk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes]
  · exact hash_verify_eq refines_sha2_128s sizes_sha2_128s rfl rfl (by decide) (by decide) _ k hk
      hash ctx oid sig

end Sha2128s

/-! ## SLH-DSA-SHA2-128f -/

section Sha2128f

open fips205.slh_dsa_sha2_128f

/-- The public hash functions of the crate's SLH-DSA-SHA2-128f. -/
def refines_sha2_128f : Refines HashSuite.Insts.Fips205HashersHashers33353416 HASHERS
    ((sha2Hashes (FipsParameterSet.validatedParams .SLHDSA_SHA2_128f).params).prims) :=
  sha2Cat1Refines _ _ sizes_sha2_128f.n_val sizes_sha2_128f.m_val (by decide)
    (by decide) (by decide) (by decide) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- The secret functions of the crate's SLH-DSA-SHA2-128f. -/
def refinesSecret_sha2_128f : RefinesSecret refines_sha2_128f :=
  sha2Cat1RefinesSecret (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- `into_bytes` of the crate's SLH-DSA-SHA2-128f public keys is the model's wire format. -/
theorem public_key_into_bytes_sha2_128f (key : PublicKey) :
    ∃ (pk : PublicKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_128f).params).prims).core)
      (out : Array Std.U8 32#usize),
      PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes key = ok out ∧
      toBytes out.val = encodePublicKey ((sha2Hashes _).codec) pk ∧
      key = ⟨encodeBytes sizes_sha2_128f.n_val pk.pkSeed,
        encodeBytes sizes_sha2_128f.n_val pk.pkRoot⟩ := by
  obtain ⟨a, b⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_128f.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_128f.n_val).surjective b
  obtain ⟨out, hout, h⟩ := public_key_into_bytes_eq (PL := 32#usize) sizes_sha2_128f.n_val
    (by decide) (by decide) PK_LEN (by rw [PK_LEN]; decide) ⟨a, b⟩
  refine ⟨⟨a, b⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes]

/-- The length of a private key. -/
theorem sk_len_sha2_128f : SK_LEN = ok 64#usize := by
  rw [SK_LEN, PK_LEN]
  exact usize_mul_eq rfl

/-- `into_bytes` of the crate's SLH-DSA-SHA2-128f private keys is the model's wire format. -/
theorem private_key_into_bytes_sha2_128f (key : PrivateKey) :
    ∃ (sk : SecretKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_128f).params).prims).core)
      (out : Array Std.U8 64#usize),
      PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok out ∧
      toBytes out.val = encodeSecretKey ((sha2Hashes _).codec) sk ∧
      key = encodeSk refinesSecret_sha2_128f sk := by
  obtain ⟨a, b, c, d⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_128f.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_128f.n_val).surjective b
  obtain ⟨c, rfl⟩ := (encodeBytes sizes_sha2_128f.n_val).surjective c
  obtain ⟨d, rfl⟩ := (encodeBytes sizes_sha2_128f.n_val).surjective d
  obtain ⟨out, hout, h⟩ := secret_key_into_bytes_eq (SL := 64#usize) sizes_sha2_128f.n_val
    (by decide) (by decide) 64#usize (by decide) ⟨a, b, c, d⟩
  refine ⟨⟨a, b, c, d⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes, sk_len_sha2_128f]
  exact bind_ok _ _

/-- **The bytes of a public key of the crate's SLH-DSA-SHA2-128f are read back as that key.** -/
theorem public_key_sha2_128f (key : PublicKey) :
    ∃ pk, PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes key = ok pk ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk = ok (.Ok key) := by
  obtain ⟨k, out, h, hout, rfl⟩ := public_key_into_bytes_sha2_128f key
  obtain ⟨k', hk', h'⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_128f) (PL := 32#usize)
    sizes_sha2_128f.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) out
  rw [hout, decodePublicKey_encode] at hk'
  obtain rfl := Except.ok.inj hk'
  refine ⟨out, h, (Eq.trans ?_ h')⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes]

/-- `get_public_key` of the crate's SLH-DSA-SHA2-128f returns the public key whose bytes are the
last 32 of the private key. -/
theorem get_public_key_sha2_128f (key : PrivateKey) :
    ∃ keyP pk sk, PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.get_public_key key =
        ok keyP ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok sk ∧
      toBytes pk.val <:+ toBytes sk.val := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_128f key
  obtain ⟨k', pk, h', hpk, e⟩ := public_key_into_bytes_sha2_128f
    ⟨encodeBytes sizes_sha2_128f.n_val k.pkSeed, encodeBytes sizes_sha2_128f.n_val k.pkRoot⟩
  obtain rfl := public_key_injective _ (pk := ⟨k.pkSeed, k.pkRoot⟩) e
  refine ⟨_, pk, sk, rfl, h', h, ?_⟩
  rw [hpk, hsk, encodeSecretKey_eq, encodePublicKey_eq, List.append_assoc]
  exact List.suffix_append _ _

/-- **The crate's SLH-DSA-SHA2-128f reads a private key exactly if its public root is that of its
seeds in the model**, and the key that it reads has the same bytes. -/
theorem private_key_sha2_128f (sk : Array Std.U8 64#usize) :
    ∃ r, PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes sk = ok r ∧
      if modelSecretKeyConsistent .SLHDSA_SHA2_128f (toBytes sk.val) then
        ∃ key, r = .Ok key ∧
          PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok sk
      else ∃ msg, r = .Err msg := by
  obtain ⟨k, hk, h⟩ := secret_key_try_from_bytes_eq (SL := 64#usize) refines_sha2_128f
    refinesSecret_sha2_128f sizes_sha2_128f rfl rfl rfl rfl (by decide) 64#usize (by decide) sk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes, sk_len_sha2_128f]
    simp only [bind_ok]
  · by_cases hc : modelSecretKeyConsistent .SLHDSA_SHA2_128f (toBytes sk.val) = true
    · rw [ite_eq_left hc]
      refine ⟨_, ite_eq_left hc, ?_⟩
      obtain ⟨k', out, h', hout, hk'⟩ := private_key_into_bytes_sha2_128f
        (encodeSk refinesSecret_sha2_128f k)
      rw [h', bytes_ext (hout.trans ?_)]
      rw [← encodeSk_injective _ hk']
      exact ((decodeSecretKey_eq_ok_iff _ _ _).mp hk).symm
    · rw [ite_eq_right hc]
      exact ⟨_, ite_eq_right hc⟩

/-- `try_keygen_with_rng` on the three seeds that a generator returns. -/
theorem try_keygen_sha2_128f {G : Type} (rngInst : rand_core_1.CryptoRngCore G)
    {rng rng₁ rng₂ rng₃ : G} (skSeed skPrf pkSeed : Array Std.U8 16#usize)
    (h₁ : Fills rngInst rng (toBytes skSeed.val) rng₁)
    (h₂ : Fills rngInst rng₁ (toBytes skPrf.val) rng₂)
    (h₃ : Fills rngInst rng₂ (toBytes pkSeed.val) rng₃) {keyS : types.SlhPrivateKey 16#usize}
    {keyP : types.SlhPublicKey 16#usize}
    (h : slh.slh_keygen_internal 22#usize 66#usize 3#usize
      HashSuite.Insts.Fips205HashersHashers33353416 HASHERS skSeed skPrf pkSeed =
        ok (keyS, keyP)) :
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
      ok (.Ok (keyP, keyS), rng₃) := by
  rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng,
    slh_keygen_with_rng_eq skSeed skPrf pkSeed h₁ h₂ h₃, h]
  simp only [bind_ok, uncurry_apply_pair]
  rw [map_ok _ _ _ (keyP, keyS) rfl]
  exact bind_ok _ _

/-- **The crate's SLH-DSA-SHA2-128f key generation is the model's**, on every three seeds, and the
same for the three seeds that any generator returns. -/
theorem keygen_sha2_128f (skSeed skPrf pkSeed : Array Std.U8 16#usize) :
    ∃ keyP keyS pk sk,
      KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed skSeed skPrf pkSeed =
        ok (keyP, keyS) ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyS = ok sk ∧
      modelKeygen .SLHDSA_SHA2_128f (toBytes skSeed.val) (toBytes skPrf.val) (toBytes pkSeed.val) =
        some (toBytes pk.val, toBytes sk.val) ∧
      ∀ {G : Type} (rngInst : rand_core_1.CryptoRngCore G) {rng rng₁ rng₂ rng₃ : G},
        Fills rngInst rng (toBytes skSeed.val) rng₁ → Fills rngInst rng₁ (toBytes skPrf.val) rng₂ →
        Fills rngInst rng₂ (toBytes pkSeed.val) rng₃ →
        KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
          ok (.Ok (keyP, keyS), rng₃) := by
  obtain ⟨kp, ks, hkey, hmodel⟩ := keygen_bytes_eq refines_sha2_128f refinesSecret_sha2_128f
    sizes_sha2_128f rfl rfl rfl rfl skSeed skPrf pkSeed
  obtain ⟨kp', pk, h₁, hpk, e₁⟩ := public_key_into_bytes_sha2_128f
    ⟨encodeBytes sizes_sha2_128f.n_val kp.pkSeed, encodeBytes sizes_sha2_128f.n_val kp.pkRoot⟩
  obtain ⟨ks', sk, h₂, hsk, e₂⟩ := private_key_into_bytes_sha2_128f
    (encodeSk refinesSecret_sha2_128f ks)
  obtain rfl := encodeSk_injective _ e₂
  obtain rfl := public_key_injective _ e₁
  refine ⟨_, _, pk, sk, ?_, h₁, h₂, ?_, fun rngInst _ _ _ _ f₁ f₂ f₃ =>
    try_keygen_sha2_128f rngInst skSeed skPrf pkSeed f₁ f₂ f₃ hkey⟩
  · have f := fun k hk => dummyRng_fills (Array.make 3#usize [skSeed, skPrf, pkSeed]) k hk
    have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
    rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed,
      massert_eq (by rw [N]), h0]
    simp only [bind_ok]
    rw [try_keygen_sha2_128f _ skSeed skPrf pkSeed (f 0 (by decide)) (f 1 (by decide))
      (f 2 (by decide)) hkey]
    simp only [bind_ok, uncurry_apply_pair, core.result.Result.expect]
    rfl
  · exact hmodel.trans (by rw [hpk, hsk])

/-- **The crate's SLH-DSA-SHA2-128f signing is the model's**, for every private key, message and
context: deterministic, or with the randomizer that any generator returns. The only error is that of
a context longer than 255 bytes, and then the generator is not used. -/
theorem sign_sha2_128f (key : PrivateKey) (m ctx : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 16 rng hedged rnd rng')
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng rngInst key rng m
        ctx hedged = ok (r, if ctx.val.length ≤ 255 then rng' else rng) ∧
      resultBytes r =
        modelSign .SLHDSA_SHA2_128f (toBytes sk.val) (toBytes m.val) (toBytes ctx.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_128f key
  obtain ⟨r, hr, hm⟩ := try_sign_eq (SL := 17088#usize) refines_sha2_128f refinesSecret_sha2_128f
    sizes_sha2_128f rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU817088PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig6223333516ArrayU817088
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) m ctx hrnd (by show _ < _; omega)
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng]

/-- **The crate's SLH-DSA-SHA2-128f `hash_sign` is the model's**, for every private key, digest,
context and hash identifier. It is an error if the context is longer than 255 bytes or
`preHashAccepts` rejects the digest and the identifier, and then the generator is not used. -/
theorem hash_sign_sha2_128f (key : PrivateKey) (hash ctx oid : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 16 rng hedged rnd rng') :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng rngInst key
        rng hash ctx oid hedged =
        ok (r, if ctx.val.length ≤ 255 ∧ preHashAccepts (toBytes oid.val) (toBytes hash.val) = true
          then rng' else rng) ∧
      resultBytes r = modelSignDigest .SLHDSA_SHA2_128f (toBytes sk.val) (toBytes hash.val)
        (toBytes ctx.val) (toBytes oid.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_128f key
  obtain ⟨r, hr, hm⟩ := try_hash_sign_eq (SL := 17088#usize) refines_sha2_128f
    refinesSecret_sha2_128f sizes_sha2_128f rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU817088PublicKey.try_hash_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig6223333516ArrayU817088
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) hash ctx oid hrnd
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_hash_sign_with_rng]
  rfl

/-- **The crate's SLH-DSA-SHA2-128f `hash_verify` is the model's**, on every public key, digest,
signature, context and hash identifier. -/
theorem hash_verify_sha2_128f (pk : Array Std.U8 32#usize) (hash : Slice Std.U8)
    (sig : Array Std.U8 17088#usize) (ctx oid : Slice Std.U8) :
    ∃ key, PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk = ok (.Ok key) ∧
      PublicKey.Insts.Fips205TraitsVerifierArrayU817088.hash_verify key hash sig ctx oid =
        ok (modelVerifyDigest .SLHDSA_SHA2_128f (toBytes pk.val) (toBytes hash.val)
          (toBytes sig.val) (toBytes ctx.val) (toBytes oid.val)) := by
  obtain ⟨k, hk, h⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_128f) (PL := 32#usize)
    sizes_sha2_128f.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) pk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes]
  · exact hash_verify_eq refines_sha2_128f sizes_sha2_128f rfl rfl (by decide) (by decide) _ k hk
      hash ctx oid sig

end Sha2128f

/-! ## SLH-DSA-SHA2-192s -/

section Sha2192s

open fips205.slh_dsa_sha2_192s

/-- The public hash functions of the crate's SLH-DSA-SHA2-192s. -/
def refines_sha2_192s : Refines HashSuite.Insts.Fips205HashersHashers17513924 HASHERS
    ((sha2Hashes (FipsParameterSet.validatedParams .SLHDSA_SHA2_192s).params).prims) :=
  sha2Cat35Refines _ _ sizes_sha2_192s.n_val sizes_sha2_192s.m_val (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- The secret functions of the crate's SLH-DSA-SHA2-192s. -/
def refinesSecret_sha2_192s : RefinesSecret refines_sha2_192s :=
  sha2Cat35RefinesSecret (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- `into_bytes` of the crate's SLH-DSA-SHA2-192s public keys is the model's wire format. -/
theorem public_key_into_bytes_sha2_192s (key : PublicKey) :
    ∃ (pk : PublicKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_192s).params).prims).core)
      (out : Array Std.U8 48#usize),
      PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes key = ok out ∧
      toBytes out.val = encodePublicKey ((sha2Hashes _).codec) pk ∧
      key = ⟨encodeBytes sizes_sha2_192s.n_val pk.pkSeed,
        encodeBytes sizes_sha2_192s.n_val pk.pkRoot⟩ := by
  obtain ⟨a, b⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_192s.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_192s.n_val).surjective b
  obtain ⟨out, hout, h⟩ := public_key_into_bytes_eq (PL := 48#usize) sizes_sha2_192s.n_val
    (by decide) (by decide) PK_LEN (by rw [PK_LEN]; decide) ⟨a, b⟩
  refine ⟨⟨a, b⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes]

/-- The length of a private key. -/
theorem sk_len_sha2_192s : SK_LEN = ok 96#usize := by
  rw [SK_LEN, PK_LEN]
  exact usize_mul_eq rfl

/-- `into_bytes` of the crate's SLH-DSA-SHA2-192s private keys is the model's wire format. -/
theorem private_key_into_bytes_sha2_192s (key : PrivateKey) :
    ∃ (sk : SecretKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_192s).params).prims).core)
      (out : Array Std.U8 96#usize),
      PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key = ok out ∧
      toBytes out.val = encodeSecretKey ((sha2Hashes _).codec) sk ∧
      key = encodeSk refinesSecret_sha2_192s sk := by
  obtain ⟨a, b, c, d⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_192s.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_192s.n_val).surjective b
  obtain ⟨c, rfl⟩ := (encodeBytes sizes_sha2_192s.n_val).surjective c
  obtain ⟨d, rfl⟩ := (encodeBytes sizes_sha2_192s.n_val).surjective d
  obtain ⟨out, hout, h⟩ := secret_key_into_bytes_eq (SL := 96#usize) sizes_sha2_192s.n_val
    (by decide) (by decide) 96#usize (by decide) ⟨a, b, c, d⟩
  refine ⟨⟨a, b, c, d⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes, sk_len_sha2_192s]
  exact bind_ok _ _

/-- **The bytes of a public key of the crate's SLH-DSA-SHA2-192s are read back as that key.** -/
theorem public_key_sha2_192s (key : PublicKey) :
    ∃ pk, PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes key = ok pk ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk = ok (.Ok key) := by
  obtain ⟨k, out, h, hout, rfl⟩ := public_key_into_bytes_sha2_192s key
  obtain ⟨k', hk', h'⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_192s) (PL := 48#usize)
    sizes_sha2_192s.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) out
  rw [hout, decodePublicKey_encode] at hk'
  obtain rfl := Except.ok.inj hk'
  refine ⟨out, h, (Eq.trans ?_ h')⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes]

/-- `get_public_key` of the crate's SLH-DSA-SHA2-192s returns the public key whose bytes are the
last 48 of the private key. -/
theorem get_public_key_sha2_192s (key : PrivateKey) :
    ∃ keyP pk sk, PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.get_public_key key =
        ok keyP ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key = ok sk ∧
      toBytes pk.val <:+ toBytes sk.val := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_192s key
  obtain ⟨k', pk, h', hpk, e⟩ := public_key_into_bytes_sha2_192s
    ⟨encodeBytes sizes_sha2_192s.n_val k.pkSeed, encodeBytes sizes_sha2_192s.n_val k.pkRoot⟩
  obtain rfl := public_key_injective _ (pk := ⟨k.pkSeed, k.pkRoot⟩) e
  refine ⟨_, pk, sk, rfl, h', h, ?_⟩
  rw [hpk, hsk, encodeSecretKey_eq, encodePublicKey_eq, List.append_assoc]
  exact List.suffix_append _ _

/-- **The crate's SLH-DSA-SHA2-192s reads a private key exactly if its public root is that of its
seeds in the model**, and the key that it reads has the same bytes. -/
theorem private_key_sha2_192s (sk : Array Std.U8 96#usize) :
    ∃ r, PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes sk = ok r ∧
      if modelSecretKeyConsistent .SLHDSA_SHA2_192s (toBytes sk.val) then
        ∃ key, r = .Ok key ∧
          PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key = ok sk
      else ∃ msg, r = .Err msg := by
  obtain ⟨k, hk, h⟩ := secret_key_try_from_bytes_eq (SL := 96#usize) refines_sha2_192s
    refinesSecret_sha2_192s sizes_sha2_192s rfl rfl rfl rfl (by decide) 96#usize (by decide) sk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes, sk_len_sha2_192s]
    simp only [bind_ok]
  · by_cases hc : modelSecretKeyConsistent .SLHDSA_SHA2_192s (toBytes sk.val) = true
    · rw [ite_eq_left hc]
      refine ⟨_, ite_eq_left hc, ?_⟩
      obtain ⟨k', out, h', hout, hk'⟩ := private_key_into_bytes_sha2_192s
        (encodeSk refinesSecret_sha2_192s k)
      rw [h', bytes_ext (hout.trans ?_)]
      rw [← encodeSk_injective _ hk']
      exact ((decodeSecretKey_eq_ok_iff _ _ _).mp hk).symm
    · rw [ite_eq_right hc]
      exact ⟨_, ite_eq_right hc⟩

/-- `try_keygen_with_rng` on the three seeds that a generator returns. -/
theorem try_keygen_sha2_192s {G : Type} (rngInst : rand_core_1.CryptoRngCore G)
    {rng rng₁ rng₂ rng₃ : G} (skSeed skPrf pkSeed : Array Std.U8 24#usize)
    (h₁ : Fills rngInst rng (toBytes skSeed.val) rng₁)
    (h₂ : Fills rngInst rng₁ (toBytes skPrf.val) rng₂)
    (h₃ : Fills rngInst rng₂ (toBytes pkSeed.val) rng₃) {keyS : types.SlhPrivateKey 24#usize}
    {keyP : types.SlhPublicKey 24#usize}
    (h : slh.slh_keygen_internal 7#usize 63#usize 9#usize
      HashSuite.Insts.Fips205HashersHashers17513924 HASHERS skSeed skPrf pkSeed =
        ok (keyS, keyP)) :
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
      ok (.Ok (keyP, keyS), rng₃) := by
  rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng,
    slh_keygen_with_rng_eq skSeed skPrf pkSeed h₁ h₂ h₃, h]
  simp only [bind_ok, uncurry_apply_pair]
  rw [map_ok _ _ _ (keyP, keyS) rfl]
  exact bind_ok _ _

/-- **The crate's SLH-DSA-SHA2-192s key generation is the model's**, on every three seeds, and the
same for the three seeds that any generator returns. -/
theorem keygen_sha2_192s (skSeed skPrf pkSeed : Array Std.U8 24#usize) :
    ∃ keyP keyS pk sk,
      KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed skSeed skPrf pkSeed =
        ok (keyP, keyS) ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes keyS = ok sk ∧
      modelKeygen .SLHDSA_SHA2_192s (toBytes skSeed.val) (toBytes skPrf.val) (toBytes pkSeed.val) =
        some (toBytes pk.val, toBytes sk.val) ∧
      ∀ {G : Type} (rngInst : rand_core_1.CryptoRngCore G) {rng rng₁ rng₂ rng₃ : G},
        Fills rngInst rng (toBytes skSeed.val) rng₁ → Fills rngInst rng₁ (toBytes skPrf.val) rng₂ →
        Fills rngInst rng₂ (toBytes pkSeed.val) rng₃ →
        KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
          ok (.Ok (keyP, keyS), rng₃) := by
  obtain ⟨kp, ks, hkey, hmodel⟩ := keygen_bytes_eq refines_sha2_192s refinesSecret_sha2_192s
    sizes_sha2_192s rfl rfl rfl rfl skSeed skPrf pkSeed
  obtain ⟨kp', pk, h₁, hpk, e₁⟩ := public_key_into_bytes_sha2_192s
    ⟨encodeBytes sizes_sha2_192s.n_val kp.pkSeed, encodeBytes sizes_sha2_192s.n_val kp.pkRoot⟩
  obtain ⟨ks', sk, h₂, hsk, e₂⟩ := private_key_into_bytes_sha2_192s
    (encodeSk refinesSecret_sha2_192s ks)
  obtain rfl := encodeSk_injective _ e₂
  obtain rfl := public_key_injective _ e₁
  refine ⟨_, _, pk, sk, ?_, h₁, h₂, ?_, fun rngInst _ _ _ _ f₁ f₂ f₃ =>
    try_keygen_sha2_192s rngInst skSeed skPrf pkSeed f₁ f₂ f₃ hkey⟩
  · have f := fun k hk => dummyRng_fills (Array.make 3#usize [skSeed, skPrf, pkSeed]) k hk
    have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
    rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed,
      massert_eq (by rw [N]), h0]
    simp only [bind_ok]
    rw [try_keygen_sha2_192s _ skSeed skPrf pkSeed (f 0 (by decide)) (f 1 (by decide))
      (f 2 (by decide)) hkey]
    simp only [bind_ok, uncurry_apply_pair, core.result.Result.expect]
    rfl
  · exact hmodel.trans (by rw [hpk, hsk])

/-- **The crate's SLH-DSA-SHA2-192s signing is the model's**, for every private key, message and
context: deterministic, or with the randomizer that any generator returns. The only error is that of
a context longer than 255 bytes, and then the generator is not used. -/
theorem sign_sha2_192s (key : PrivateKey) (m ctx : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 24 rng hedged rnd rng')
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng rngInst key rng m
        ctx hedged = ok (r, if ctx.val.length ≤ 255 then rng' else rng) ∧
      resultBytes r =
        modelSign .SLHDSA_SHA2_192s (toBytes sk.val) (toBytes m.val) (toBytes ctx.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_192s key
  obtain ⟨r, hr, hm⟩ := try_sign_eq (SL := 16224#usize) refines_sha2_192s refinesSecret_sha2_192s
    sizes_sha2_192s rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU816224PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig1479175124ArrayU816224
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) m ctx hrnd (by show _ < _; omega)
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng]

/-- **The crate's SLH-DSA-SHA2-192s `hash_sign` is the model's**, for every private key, digest,
context and hash identifier. It is an error if the context is longer than 255 bytes or
`preHashAccepts` rejects the digest and the identifier, and then the generator is not used. -/
theorem hash_sign_sha2_192s (key : PrivateKey) (hash ctx oid : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 24 rng hedged rnd rng') :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng rngInst key
        rng hash ctx oid hedged =
        ok (r, if ctx.val.length ≤ 255 ∧ preHashAccepts (toBytes oid.val) (toBytes hash.val) = true
          then rng' else rng) ∧
      resultBytes r = modelSignDigest .SLHDSA_SHA2_192s (toBytes sk.val) (toBytes hash.val)
        (toBytes ctx.val) (toBytes oid.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_192s key
  obtain ⟨r, hr, hm⟩ := try_hash_sign_eq (SL := 16224#usize) refines_sha2_192s
    refinesSecret_sha2_192s sizes_sha2_192s rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU816224PublicKey.try_hash_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig1479175124ArrayU816224
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) hash ctx oid hrnd
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_hash_sign_with_rng]
  rfl

/-- **The crate's SLH-DSA-SHA2-192s `hash_verify` is the model's**, on every public key, digest,
signature, context and hash identifier. -/
theorem hash_verify_sha2_192s (pk : Array Std.U8 48#usize) (hash : Slice Std.U8)
    (sig : Array Std.U8 16224#usize) (ctx oid : Slice Std.U8) :
    ∃ key, PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk = ok (.Ok key) ∧
      PublicKey.Insts.Fips205TraitsVerifierArrayU816224.hash_verify key hash sig ctx oid =
        ok (modelVerifyDigest .SLHDSA_SHA2_192s (toBytes pk.val) (toBytes hash.val)
          (toBytes sig.val) (toBytes ctx.val) (toBytes oid.val)) := by
  obtain ⟨k, hk, h⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_192s) (PL := 48#usize)
    sizes_sha2_192s.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) pk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes]
  · exact hash_verify_eq refines_sha2_192s sizes_sha2_192s rfl rfl (by decide) (by decide) _ k hk
      hash ctx oid sig

end Sha2192s

/-! ## SLH-DSA-SHA2-192f -/

section Sha2192f

open fips205.slh_dsa_sha2_192f

/-- The public hash functions of the crate's SLH-DSA-SHA2-192f. -/
def refines_sha2_192f : Refines HashSuite.Insts.Fips205HashersHashers33514224 HASHERS
    ((sha2Hashes (FipsParameterSet.validatedParams .SLHDSA_SHA2_192f).params).prims) :=
  sha2Cat35Refines _ _ sizes_sha2_192f.n_val sizes_sha2_192f.m_val (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- The secret functions of the crate's SLH-DSA-SHA2-192f. -/
def refinesSecret_sha2_192f : RefinesSecret refines_sha2_192f :=
  sha2Cat35RefinesSecret (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- `into_bytes` of the crate's SLH-DSA-SHA2-192f public keys is the model's wire format. -/
theorem public_key_into_bytes_sha2_192f (key : PublicKey) :
    ∃ (pk : PublicKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_192f).params).prims).core)
      (out : Array Std.U8 48#usize),
      PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes key = ok out ∧
      toBytes out.val = encodePublicKey ((sha2Hashes _).codec) pk ∧
      key = ⟨encodeBytes sizes_sha2_192f.n_val pk.pkSeed,
        encodeBytes sizes_sha2_192f.n_val pk.pkRoot⟩ := by
  obtain ⟨a, b⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_192f.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_192f.n_val).surjective b
  obtain ⟨out, hout, h⟩ := public_key_into_bytes_eq (PL := 48#usize) sizes_sha2_192f.n_val
    (by decide) (by decide) PK_LEN (by rw [PK_LEN]; decide) ⟨a, b⟩
  refine ⟨⟨a, b⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes]

/-- The length of a private key. -/
theorem sk_len_sha2_192f : SK_LEN = ok 96#usize := by
  rw [SK_LEN, PK_LEN]
  exact usize_mul_eq rfl

/-- `into_bytes` of the crate's SLH-DSA-SHA2-192f private keys is the model's wire format. -/
theorem private_key_into_bytes_sha2_192f (key : PrivateKey) :
    ∃ (sk : SecretKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_192f).params).prims).core)
      (out : Array Std.U8 96#usize),
      PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key = ok out ∧
      toBytes out.val = encodeSecretKey ((sha2Hashes _).codec) sk ∧
      key = encodeSk refinesSecret_sha2_192f sk := by
  obtain ⟨a, b, c, d⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_192f.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_192f.n_val).surjective b
  obtain ⟨c, rfl⟩ := (encodeBytes sizes_sha2_192f.n_val).surjective c
  obtain ⟨d, rfl⟩ := (encodeBytes sizes_sha2_192f.n_val).surjective d
  obtain ⟨out, hout, h⟩ := secret_key_into_bytes_eq (SL := 96#usize) sizes_sha2_192f.n_val
    (by decide) (by decide) 96#usize (by decide) ⟨a, b, c, d⟩
  refine ⟨⟨a, b, c, d⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes, sk_len_sha2_192f]
  exact bind_ok _ _

/-- **The bytes of a public key of the crate's SLH-DSA-SHA2-192f are read back as that key.** -/
theorem public_key_sha2_192f (key : PublicKey) :
    ∃ pk, PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes key = ok pk ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk = ok (.Ok key) := by
  obtain ⟨k, out, h, hout, rfl⟩ := public_key_into_bytes_sha2_192f key
  obtain ⟨k', hk', h'⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_192f) (PL := 48#usize)
    sizes_sha2_192f.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) out
  rw [hout, decodePublicKey_encode] at hk'
  obtain rfl := Except.ok.inj hk'
  refine ⟨out, h, (Eq.trans ?_ h')⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes]

/-- `get_public_key` of the crate's SLH-DSA-SHA2-192f returns the public key whose bytes are the
last 48 of the private key. -/
theorem get_public_key_sha2_192f (key : PrivateKey) :
    ∃ keyP pk sk, PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.get_public_key key =
        ok keyP ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key = ok sk ∧
      toBytes pk.val <:+ toBytes sk.val := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_192f key
  obtain ⟨k', pk, h', hpk, e⟩ := public_key_into_bytes_sha2_192f
    ⟨encodeBytes sizes_sha2_192f.n_val k.pkSeed, encodeBytes sizes_sha2_192f.n_val k.pkRoot⟩
  obtain rfl := public_key_injective _ (pk := ⟨k.pkSeed, k.pkRoot⟩) e
  refine ⟨_, pk, sk, rfl, h', h, ?_⟩
  rw [hpk, hsk, encodeSecretKey_eq, encodePublicKey_eq, List.append_assoc]
  exact List.suffix_append _ _

/-- **The crate's SLH-DSA-SHA2-192f reads a private key exactly if its public root is that of its
seeds in the model**, and the key that it reads has the same bytes. -/
theorem private_key_sha2_192f (sk : Array Std.U8 96#usize) :
    ∃ r, PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes sk = ok r ∧
      if modelSecretKeyConsistent .SLHDSA_SHA2_192f (toBytes sk.val) then
        ∃ key, r = .Ok key ∧
          PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key = ok sk
      else ∃ msg, r = .Err msg := by
  obtain ⟨k, hk, h⟩ := secret_key_try_from_bytes_eq (SL := 96#usize) refines_sha2_192f
    refinesSecret_sha2_192f sizes_sha2_192f rfl rfl rfl rfl (by decide) 96#usize (by decide) sk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU896.try_from_bytes, sk_len_sha2_192f]
    simp only [bind_ok]
  · by_cases hc : modelSecretKeyConsistent .SLHDSA_SHA2_192f (toBytes sk.val) = true
    · rw [ite_eq_left hc]
      refine ⟨_, ite_eq_left hc, ?_⟩
      obtain ⟨k', out, h', hout, hk'⟩ := private_key_into_bytes_sha2_192f
        (encodeSk refinesSecret_sha2_192f k)
      rw [h', bytes_ext (hout.trans ?_)]
      rw [← encodeSk_injective _ hk']
      exact ((decodeSecretKey_eq_ok_iff _ _ _).mp hk).symm
    · rw [ite_eq_right hc]
      exact ⟨_, ite_eq_right hc⟩

/-- `try_keygen_with_rng` on the three seeds that a generator returns. -/
theorem try_keygen_sha2_192f {G : Type} (rngInst : rand_core_1.CryptoRngCore G)
    {rng rng₁ rng₂ rng₃ : G} (skSeed skPrf pkSeed : Array Std.U8 24#usize)
    (h₁ : Fills rngInst rng (toBytes skSeed.val) rng₁)
    (h₂ : Fills rngInst rng₁ (toBytes skPrf.val) rng₂)
    (h₃ : Fills rngInst rng₂ (toBytes pkSeed.val) rng₃) {keyS : types.SlhPrivateKey 24#usize}
    {keyP : types.SlhPublicKey 24#usize}
    (h : slh.slh_keygen_internal 22#usize 66#usize 3#usize
      HashSuite.Insts.Fips205HashersHashers33514224 HASHERS skSeed skPrf pkSeed =
        ok (keyS, keyP)) :
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
      ok (.Ok (keyP, keyS), rng₃) := by
  rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng,
    slh_keygen_with_rng_eq skSeed skPrf pkSeed h₁ h₂ h₃, h]
  simp only [bind_ok, uncurry_apply_pair]
  rw [map_ok _ _ _ (keyP, keyS) rfl]
  exact bind_ok _ _

/-- **The crate's SLH-DSA-SHA2-192f key generation is the model's**, on every three seeds, and the
same for the three seeds that any generator returns. -/
theorem keygen_sha2_192f (skSeed skPrf pkSeed : Array Std.U8 24#usize) :
    ∃ keyP keyS pk sk,
      KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed skSeed skPrf pkSeed =
        ok (keyP, keyS) ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes keyS = ok sk ∧
      modelKeygen .SLHDSA_SHA2_192f (toBytes skSeed.val) (toBytes skPrf.val) (toBytes pkSeed.val) =
        some (toBytes pk.val, toBytes sk.val) ∧
      ∀ {G : Type} (rngInst : rand_core_1.CryptoRngCore G) {rng rng₁ rng₂ rng₃ : G},
        Fills rngInst rng (toBytes skSeed.val) rng₁ → Fills rngInst rng₁ (toBytes skPrf.val) rng₂ →
        Fills rngInst rng₂ (toBytes pkSeed.val) rng₃ →
        KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
          ok (.Ok (keyP, keyS), rng₃) := by
  obtain ⟨kp, ks, hkey, hmodel⟩ := keygen_bytes_eq refines_sha2_192f refinesSecret_sha2_192f
    sizes_sha2_192f rfl rfl rfl rfl skSeed skPrf pkSeed
  obtain ⟨kp', pk, h₁, hpk, e₁⟩ := public_key_into_bytes_sha2_192f
    ⟨encodeBytes sizes_sha2_192f.n_val kp.pkSeed, encodeBytes sizes_sha2_192f.n_val kp.pkRoot⟩
  obtain ⟨ks', sk, h₂, hsk, e₂⟩ := private_key_into_bytes_sha2_192f
    (encodeSk refinesSecret_sha2_192f ks)
  obtain rfl := encodeSk_injective _ e₂
  obtain rfl := public_key_injective _ e₁
  refine ⟨_, _, pk, sk, ?_, h₁, h₂, ?_, fun rngInst _ _ _ _ f₁ f₂ f₃ =>
    try_keygen_sha2_192f rngInst skSeed skPrf pkSeed f₁ f₂ f₃ hkey⟩
  · have f := fun k hk => dummyRng_fills (Array.make 3#usize [skSeed, skPrf, pkSeed]) k hk
    have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
    rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed,
      massert_eq (by rw [N]), h0]
    simp only [bind_ok]
    rw [try_keygen_sha2_192f _ skSeed skPrf pkSeed (f 0 (by decide)) (f 1 (by decide))
      (f 2 (by decide)) hkey]
    simp only [bind_ok, uncurry_apply_pair, core.result.Result.expect]
    rfl
  · exact hmodel.trans (by rw [hpk, hsk])

/-- **The crate's SLH-DSA-SHA2-192f signing is the model's**, for every private key, message and
context: deterministic, or with the randomizer that any generator returns. The only error is that of
a context longer than 255 bytes, and then the generator is not used. -/
theorem sign_sha2_192f (key : PrivateKey) (m ctx : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 24 rng hedged rnd rng')
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng rngInst key rng m
        ctx hedged = ok (r, if ctx.val.length ≤ 255 then rng' else rng) ∧
      resultBytes r =
        modelSign .SLHDSA_SHA2_192f (toBytes sk.val) (toBytes m.val) (toBytes ctx.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_192f key
  obtain ⟨r, hr, hm⟩ := try_sign_eq (SL := 35664#usize) refines_sha2_192f refinesSecret_sha2_192f
    sizes_sha2_192f rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU835664PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig8223335124ArrayU835664
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) m ctx hrnd (by show _ < _; omega)
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng]

/-- **The crate's SLH-DSA-SHA2-192f `hash_sign` is the model's**, for every private key, digest,
context and hash identifier. It is an error if the context is longer than 255 bytes or
`preHashAccepts` rejects the digest and the identifier, and then the generator is not used. -/
theorem hash_sign_sha2_192f (key : PrivateKey) (hash ctx oid : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 24 rng hedged rnd rng') :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU896.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng rngInst key
        rng hash ctx oid hedged =
        ok (r, if ctx.val.length ≤ 255 ∧ preHashAccepts (toBytes oid.val) (toBytes hash.val) = true
          then rng' else rng) ∧
      resultBytes r = modelSignDigest .SLHDSA_SHA2_192f (toBytes sk.val) (toBytes hash.val)
        (toBytes ctx.val) (toBytes oid.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_192f key
  obtain ⟨r, hr, hm⟩ := try_hash_sign_eq (SL := 35664#usize) refines_sha2_192f
    refinesSecret_sha2_192f sizes_sha2_192f rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU835664PublicKey.try_hash_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig8223335124ArrayU835664
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) hash ctx oid hrnd
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_hash_sign_with_rng]
  rfl

/-- **The crate's SLH-DSA-SHA2-192f `hash_verify` is the model's**, on every public key, digest,
signature, context and hash identifier. -/
theorem hash_verify_sha2_192f (pk : Array Std.U8 48#usize) (hash : Slice Std.U8)
    (sig : Array Std.U8 35664#usize) (ctx oid : Slice Std.U8) :
    ∃ key, PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk = ok (.Ok key) ∧
      PublicKey.Insts.Fips205TraitsVerifierArrayU835664.hash_verify key hash sig ctx oid =
        ok (modelVerifyDigest .SLHDSA_SHA2_192f (toBytes pk.val) (toBytes hash.val)
          (toBytes sig.val) (toBytes ctx.val) (toBytes oid.val)) := by
  obtain ⟨k, hk, h⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_192f) (PL := 48#usize)
    sizes_sha2_192f.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) pk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes]
  · exact hash_verify_eq refines_sha2_192f sizes_sha2_192f rfl rfl (by decide) (by decide) _ k hk
      hash ctx oid sig

end Sha2192f

/-! ## SLH-DSA-SHA2-256s -/

section Sha2256s

open fips205.slh_dsa_sha2_256s

/-- The public hash functions of the crate's SLH-DSA-SHA2-256s. -/
def refines_sha2_256s : Refines HashSuite.Insts.Fips205HashersHashers22674732 HASHERS
    ((sha2Hashes (FipsParameterSet.validatedParams .SLHDSA_SHA2_256s).params).prims) :=
  sha2Cat35Refines _ _ sizes_sha2_256s.n_val sizes_sha2_256s.m_val (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- The secret functions of the crate's SLH-DSA-SHA2-256s. -/
def refinesSecret_sha2_256s : RefinesSecret refines_sha2_256s :=
  sha2Cat35RefinesSecret (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- `into_bytes` of the crate's SLH-DSA-SHA2-256s public keys is the model's wire format. -/
theorem public_key_into_bytes_sha2_256s (key : PublicKey) :
    ∃ (pk : PublicKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_256s).params).prims).core)
      (out : Array Std.U8 64#usize),
      PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok out ∧
      toBytes out.val = encodePublicKey ((sha2Hashes _).codec) pk ∧
      key = ⟨encodeBytes sizes_sha2_256s.n_val pk.pkSeed,
        encodeBytes sizes_sha2_256s.n_val pk.pkRoot⟩ := by
  obtain ⟨a, b⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_256s.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_256s.n_val).surjective b
  obtain ⟨out, hout, h⟩ := public_key_into_bytes_eq (PL := 64#usize) sizes_sha2_256s.n_val
    (by decide) (by decide) PK_LEN (by rw [PK_LEN]; decide) ⟨a, b⟩
  refine ⟨⟨a, b⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes]

/-- The length of a private key. -/
theorem sk_len_sha2_256s : SK_LEN = ok 128#usize := by
  rw [SK_LEN, PK_LEN]
  exact usize_mul_eq rfl

/-- `into_bytes` of the crate's SLH-DSA-SHA2-256s private keys is the model's wire format. -/
theorem private_key_into_bytes_sha2_256s (key : PrivateKey) :
    ∃ (sk : SecretKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_256s).params).prims).core)
      (out : Array Std.U8 128#usize),
      PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key = ok out ∧
      toBytes out.val = encodeSecretKey ((sha2Hashes _).codec) sk ∧
      key = encodeSk refinesSecret_sha2_256s sk := by
  obtain ⟨a, b, c, d⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_256s.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_256s.n_val).surjective b
  obtain ⟨c, rfl⟩ := (encodeBytes sizes_sha2_256s.n_val).surjective c
  obtain ⟨d, rfl⟩ := (encodeBytes sizes_sha2_256s.n_val).surjective d
  obtain ⟨out, hout, h⟩ := secret_key_into_bytes_eq (SL := 128#usize) sizes_sha2_256s.n_val
    (by decide) (by decide) 128#usize (by decide) ⟨a, b, c, d⟩
  refine ⟨⟨a, b, c, d⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes, sk_len_sha2_256s]
  exact bind_ok _ _

/-- **The bytes of a public key of the crate's SLH-DSA-SHA2-256s are read back as that key.** -/
theorem public_key_sha2_256s (key : PublicKey) :
    ∃ pk, PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok pk ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk = ok (.Ok key) := by
  obtain ⟨k, out, h, hout, rfl⟩ := public_key_into_bytes_sha2_256s key
  obtain ⟨k', hk', h'⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_256s) (PL := 64#usize)
    sizes_sha2_256s.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) out
  rw [hout, decodePublicKey_encode] at hk'
  obtain rfl := Except.ok.inj hk'
  refine ⟨out, h, (Eq.trans ?_ h')⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes]

/-- `get_public_key` of the crate's SLH-DSA-SHA2-256s returns the public key whose bytes are the
last 64 of the private key. -/
theorem get_public_key_sha2_256s (key : PrivateKey) :
    ∃ keyP pk sk, PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.get_public_key key =
        ok keyP ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key = ok sk ∧
      toBytes pk.val <:+ toBytes sk.val := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_256s key
  obtain ⟨k', pk, h', hpk, e⟩ := public_key_into_bytes_sha2_256s
    ⟨encodeBytes sizes_sha2_256s.n_val k.pkSeed, encodeBytes sizes_sha2_256s.n_val k.pkRoot⟩
  obtain rfl := public_key_injective _ (pk := ⟨k.pkSeed, k.pkRoot⟩) e
  refine ⟨_, pk, sk, rfl, h', h, ?_⟩
  rw [hpk, hsk, encodeSecretKey_eq, encodePublicKey_eq, List.append_assoc]
  exact List.suffix_append _ _

/-- **The crate's SLH-DSA-SHA2-256s reads a private key exactly if its public root is that of its
seeds in the model**, and the key that it reads has the same bytes. -/
theorem private_key_sha2_256s (sk : Array Std.U8 128#usize) :
    ∃ r, PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes sk = ok r ∧
      if modelSecretKeyConsistent .SLHDSA_SHA2_256s (toBytes sk.val) then
        ∃ key, r = .Ok key ∧
          PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key = ok sk
      else ∃ msg, r = .Err msg := by
  obtain ⟨k, hk, h⟩ := secret_key_try_from_bytes_eq (SL := 128#usize) refines_sha2_256s
    refinesSecret_sha2_256s sizes_sha2_256s rfl rfl rfl rfl (by decide) 128#usize (by decide) sk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes, sk_len_sha2_256s]
    simp only [bind_ok]
  · by_cases hc : modelSecretKeyConsistent .SLHDSA_SHA2_256s (toBytes sk.val) = true
    · rw [ite_eq_left hc]
      refine ⟨_, ite_eq_left hc, ?_⟩
      obtain ⟨k', out, h', hout, hk'⟩ := private_key_into_bytes_sha2_256s
        (encodeSk refinesSecret_sha2_256s k)
      rw [h', bytes_ext (hout.trans ?_)]
      rw [← encodeSk_injective _ hk']
      exact ((decodeSecretKey_eq_ok_iff _ _ _).mp hk).symm
    · rw [ite_eq_right hc]
      exact ⟨_, ite_eq_right hc⟩

/-- `try_keygen_with_rng` on the three seeds that a generator returns. -/
theorem try_keygen_sha2_256s {G : Type} (rngInst : rand_core_1.CryptoRngCore G)
    {rng rng₁ rng₂ rng₃ : G} (skSeed skPrf pkSeed : Array Std.U8 32#usize)
    (h₁ : Fills rngInst rng (toBytes skSeed.val) rng₁)
    (h₂ : Fills rngInst rng₁ (toBytes skPrf.val) rng₂)
    (h₃ : Fills rngInst rng₂ (toBytes pkSeed.val) rng₃) {keyS : types.SlhPrivateKey 32#usize}
    {keyP : types.SlhPublicKey 32#usize}
    (h : slh.slh_keygen_internal 8#usize 64#usize 8#usize
      HashSuite.Insts.Fips205HashersHashers22674732 HASHERS skSeed skPrf pkSeed =
        ok (keyS, keyP)) :
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
      ok (.Ok (keyP, keyS), rng₃) := by
  rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng,
    slh_keygen_with_rng_eq skSeed skPrf pkSeed h₁ h₂ h₃, h]
  simp only [bind_ok, uncurry_apply_pair]
  rw [map_ok _ _ _ (keyP, keyS) rfl]
  exact bind_ok _ _

/-- **The crate's SLH-DSA-SHA2-256s key generation is the model's**, on every three seeds, and the
same for the three seeds that any generator returns. -/
theorem keygen_sha2_256s (skSeed skPrf pkSeed : Array Std.U8 32#usize) :
    ∃ keyP keyS pk sk,
      KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed skSeed skPrf pkSeed =
        ok (keyP, keyS) ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes keyS = ok sk ∧
      modelKeygen .SLHDSA_SHA2_256s (toBytes skSeed.val) (toBytes skPrf.val) (toBytes pkSeed.val) =
        some (toBytes pk.val, toBytes sk.val) ∧
      ∀ {G : Type} (rngInst : rand_core_1.CryptoRngCore G) {rng rng₁ rng₂ rng₃ : G},
        Fills rngInst rng (toBytes skSeed.val) rng₁ → Fills rngInst rng₁ (toBytes skPrf.val) rng₂ →
        Fills rngInst rng₂ (toBytes pkSeed.val) rng₃ →
        KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
          ok (.Ok (keyP, keyS), rng₃) := by
  obtain ⟨kp, ks, hkey, hmodel⟩ := keygen_bytes_eq refines_sha2_256s refinesSecret_sha2_256s
    sizes_sha2_256s rfl rfl rfl rfl skSeed skPrf pkSeed
  obtain ⟨kp', pk, h₁, hpk, e₁⟩ := public_key_into_bytes_sha2_256s
    ⟨encodeBytes sizes_sha2_256s.n_val kp.pkSeed, encodeBytes sizes_sha2_256s.n_val kp.pkRoot⟩
  obtain ⟨ks', sk, h₂, hsk, e₂⟩ := private_key_into_bytes_sha2_256s
    (encodeSk refinesSecret_sha2_256s ks)
  obtain rfl := encodeSk_injective _ e₂
  obtain rfl := public_key_injective _ e₁
  refine ⟨_, _, pk, sk, ?_, h₁, h₂, ?_, fun rngInst _ _ _ _ f₁ f₂ f₃ =>
    try_keygen_sha2_256s rngInst skSeed skPrf pkSeed f₁ f₂ f₃ hkey⟩
  · have f := fun k hk => dummyRng_fills (Array.make 3#usize [skSeed, skPrf, pkSeed]) k hk
    have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
    rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed,
      massert_eq (by rw [N]), h0]
    simp only [bind_ok]
    rw [try_keygen_sha2_256s _ skSeed skPrf pkSeed (f 0 (by decide)) (f 1 (by decide))
      (f 2 (by decide)) hkey]
    simp only [bind_ok, uncurry_apply_pair, core.result.Result.expect]
    rfl
  · exact hmodel.trans (by rw [hpk, hsk])

/-- **The crate's SLH-DSA-SHA2-256s signing is the model's**, for every private key, message and
context: deterministic, or with the randomizer that any generator returns. The only error is that of
a context longer than 255 bytes, and then the generator is not used. -/
theorem sign_sha2_256s (key : PrivateKey) (m ctx : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 32 rng hedged rnd rng')
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng rngInst key rng m
        ctx hedged = ok (r, if ctx.val.length ≤ 255 then rng' else rng) ∧
      resultBytes r =
        modelSign .SLHDSA_SHA2_256s (toBytes sk.val) (toBytes m.val) (toBytes ctx.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_256s key
  obtain ⟨r, hr, hm⟩ := try_sign_eq (SL := 29792#usize) refines_sha2_256s refinesSecret_sha2_256s
    sizes_sha2_256s rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU829792PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig1488226732ArrayU829792
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) m ctx hrnd (by show _ < _; omega)
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng]

/-- **The crate's SLH-DSA-SHA2-256s `hash_sign` is the model's**, for every private key, digest,
context and hash identifier. It is an error if the context is longer than 255 bytes or
`preHashAccepts` rejects the digest and the identifier, and then the generator is not used. -/
theorem hash_sign_sha2_256s (key : PrivateKey) (hash ctx oid : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 32 rng hedged rnd rng') :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng rngInst key
        rng hash ctx oid hedged =
        ok (r, if ctx.val.length ≤ 255 ∧ preHashAccepts (toBytes oid.val) (toBytes hash.val) = true
          then rng' else rng) ∧
      resultBytes r = modelSignDigest .SLHDSA_SHA2_256s (toBytes sk.val) (toBytes hash.val)
        (toBytes ctx.val) (toBytes oid.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_256s key
  obtain ⟨r, hr, hm⟩ := try_hash_sign_eq (SL := 29792#usize) refines_sha2_256s
    refinesSecret_sha2_256s sizes_sha2_256s rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU829792PublicKey.try_hash_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig1488226732ArrayU829792
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) hash ctx oid hrnd
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_hash_sign_with_rng]
  rfl

/-- **The crate's SLH-DSA-SHA2-256s `hash_verify` is the model's**, on every public key, digest,
signature, context and hash identifier. -/
theorem hash_verify_sha2_256s (pk : Array Std.U8 64#usize) (hash : Slice Std.U8)
    (sig : Array Std.U8 29792#usize) (ctx oid : Slice Std.U8) :
    ∃ key, PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk = ok (.Ok key) ∧
      PublicKey.Insts.Fips205TraitsVerifierArrayU829792.hash_verify key hash sig ctx oid =
        ok (modelVerifyDigest .SLHDSA_SHA2_256s (toBytes pk.val) (toBytes hash.val)
          (toBytes sig.val) (toBytes ctx.val) (toBytes oid.val)) := by
  obtain ⟨k, hk, h⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_256s) (PL := 64#usize)
    sizes_sha2_256s.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) pk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes]
  · exact hash_verify_eq refines_sha2_256s sizes_sha2_256s rfl rfl (by decide) (by decide) _ k hk
      hash ctx oid sig

end Sha2256s

/-! ## SLH-DSA-SHA2-256f -/

section Sha2256f

open fips205.slh_dsa_sha2_256f

/-- The public hash functions of the crate's SLH-DSA-SHA2-256f. -/
def refines_sha2_256f : Refines HashSuite.Insts.Fips205HashersHashers35674932 HASHERS
    ((sha2Hashes (FipsParameterSet.validatedParams .SLHDSA_SHA2_256f).params).prims) :=
  sha2Cat35Refines _ _ sizes_sha2_256f.n_val sizes_sha2_256f.m_val (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- The secret functions of the crate's SLH-DSA-SHA2-256f. -/
def refinesSecret_sha2_256f : RefinesSecret refines_sha2_256f :=
  sha2Cat35RefinesSecret (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- `into_bytes` of the crate's SLH-DSA-SHA2-256f public keys is the model's wire format. -/
theorem public_key_into_bytes_sha2_256f (key : PublicKey) :
    ∃ (pk : PublicKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_256f).params).prims).core)
      (out : Array Std.U8 64#usize),
      PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok out ∧
      toBytes out.val = encodePublicKey ((sha2Hashes _).codec) pk ∧
      key = ⟨encodeBytes sizes_sha2_256f.n_val pk.pkSeed,
        encodeBytes sizes_sha2_256f.n_val pk.pkRoot⟩ := by
  obtain ⟨a, b⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_256f.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_256f.n_val).surjective b
  obtain ⟨out, hout, h⟩ := public_key_into_bytes_eq (PL := 64#usize) sizes_sha2_256f.n_val
    (by decide) (by decide) PK_LEN (by rw [PK_LEN]; decide) ⟨a, b⟩
  refine ⟨⟨a, b⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes]

/-- The length of a private key. -/
theorem sk_len_sha2_256f : SK_LEN = ok 128#usize := by
  rw [SK_LEN, PK_LEN]
  exact usize_mul_eq rfl

/-- `into_bytes` of the crate's SLH-DSA-SHA2-256f private keys is the model's wire format. -/
theorem private_key_into_bytes_sha2_256f (key : PrivateKey) :
    ∃ (sk : SecretKeyCore ((sha2Hashes
        (FipsParameterSet.validatedParams .SLHDSA_SHA2_256f).params).prims).core)
      (out : Array Std.U8 128#usize),
      PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key = ok out ∧
      toBytes out.val = encodeSecretKey ((sha2Hashes _).codec) sk ∧
      key = encodeSk refinesSecret_sha2_256f sk := by
  obtain ⟨a, b, c, d⟩ := key
  obtain ⟨a, rfl⟩ := (encodeBytes sizes_sha2_256f.n_val).surjective a
  obtain ⟨b, rfl⟩ := (encodeBytes sizes_sha2_256f.n_val).surjective b
  obtain ⟨c, rfl⟩ := (encodeBytes sizes_sha2_256f.n_val).surjective c
  obtain ⟨d, rfl⟩ := (encodeBytes sizes_sha2_256f.n_val).surjective d
  obtain ⟨out, hout, h⟩ := secret_key_into_bytes_eq (SL := 128#usize) sizes_sha2_256f.n_val
    (by decide) (by decide) 128#usize (by decide) ⟨a, b, c, d⟩
  refine ⟨⟨a, b, c, d⟩, out, (Eq.trans ?_ h), hout, rfl⟩
  rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes, sk_len_sha2_256f]
  exact bind_ok _ _

/-- **The bytes of a public key of the crate's SLH-DSA-SHA2-256f are read back as that key.** -/
theorem public_key_sha2_256f (key : PublicKey) :
    ∃ pk, PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes key = ok pk ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk = ok (.Ok key) := by
  obtain ⟨k, out, h, hout, rfl⟩ := public_key_into_bytes_sha2_256f key
  obtain ⟨k', hk', h'⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_256f) (PL := 64#usize)
    sizes_sha2_256f.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) out
  rw [hout, decodePublicKey_encode] at hk'
  obtain rfl := Except.ok.inj hk'
  refine ⟨out, h, (Eq.trans ?_ h')⟩
  rw [PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes]

/-- `get_public_key` of the crate's SLH-DSA-SHA2-256f returns the public key whose bytes are the
last 64 of the private key. -/
theorem get_public_key_sha2_256f (key : PrivateKey) :
    ∃ keyP pk sk, PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.get_public_key key =
        ok keyP ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key = ok sk ∧
      toBytes pk.val <:+ toBytes sk.val := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_256f key
  obtain ⟨k', pk, h', hpk, e⟩ := public_key_into_bytes_sha2_256f
    ⟨encodeBytes sizes_sha2_256f.n_val k.pkSeed, encodeBytes sizes_sha2_256f.n_val k.pkRoot⟩
  obtain rfl := public_key_injective _ (pk := ⟨k.pkSeed, k.pkRoot⟩) e
  refine ⟨_, pk, sk, rfl, h', h, ?_⟩
  rw [hpk, hsk, encodeSecretKey_eq, encodePublicKey_eq, List.append_assoc]
  exact List.suffix_append _ _

/-- **The crate's SLH-DSA-SHA2-256f reads a private key exactly if its public root is that of its
seeds in the model**, and the key that it reads has the same bytes. -/
theorem private_key_sha2_256f (sk : Array Std.U8 128#usize) :
    ∃ r, PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes sk = ok r ∧
      if modelSecretKeyConsistent .SLHDSA_SHA2_256f (toBytes sk.val) then
        ∃ key, r = .Ok key ∧
          PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key = ok sk
      else ∃ msg, r = .Err msg := by
  obtain ⟨k, hk, h⟩ := secret_key_try_from_bytes_eq (SL := 128#usize) refines_sha2_256f
    refinesSecret_sha2_256f sizes_sha2_256f rfl rfl rfl rfl (by decide) 128#usize (by decide) sk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.try_from_bytes, sk_len_sha2_256f]
    simp only [bind_ok]
  · by_cases hc : modelSecretKeyConsistent .SLHDSA_SHA2_256f (toBytes sk.val) = true
    · rw [ite_eq_left hc]
      refine ⟨_, ite_eq_left hc, ?_⟩
      obtain ⟨k', out, h', hout, hk'⟩ := private_key_into_bytes_sha2_256f
        (encodeSk refinesSecret_sha2_256f k)
      rw [h', bytes_ext (hout.trans ?_)]
      rw [← encodeSk_injective _ hk']
      exact ((decodeSecretKey_eq_ok_iff _ _ _).mp hk).symm
    · rw [ite_eq_right hc]
      exact ⟨_, ite_eq_right hc⟩

/-- `try_keygen_with_rng` on the three seeds that a generator returns. -/
theorem try_keygen_sha2_256f {G : Type} (rngInst : rand_core_1.CryptoRngCore G)
    {rng rng₁ rng₂ rng₃ : G} (skSeed skPrf pkSeed : Array Std.U8 32#usize)
    (h₁ : Fills rngInst rng (toBytes skSeed.val) rng₁)
    (h₂ : Fills rngInst rng₁ (toBytes skPrf.val) rng₂)
    (h₃ : Fills rngInst rng₂ (toBytes pkSeed.val) rng₃) {keyS : types.SlhPrivateKey 32#usize}
    {keyP : types.SlhPublicKey 32#usize}
    (h : slh.slh_keygen_internal 17#usize 68#usize 4#usize
      HashSuite.Insts.Fips205HashersHashers35674932 HASHERS skSeed skPrf pkSeed =
        ok (keyS, keyP)) :
    KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
      ok (.Ok (keyP, keyS), rng₃) := by
  rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng,
    slh_keygen_with_rng_eq skSeed skPrf pkSeed h₁ h₂ h₃, h]
  simp only [bind_ok, uncurry_apply_pair]
  rw [map_ok _ _ _ (keyP, keyS) rfl]
  exact bind_ok _ _

/-- **The crate's SLH-DSA-SHA2-256f key generation is the model's**, on every three seeds, and the
same for the three seeds that any generator returns. -/
theorem keygen_sha2_256f (skSeed skPrf pkSeed : Array Std.U8 32#usize) :
    ∃ keyP keyS pk sk,
      KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed skSeed skPrf pkSeed =
        ok (keyP, keyS) ∧
      PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes keyP = ok pk ∧
      PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes keyS = ok sk ∧
      modelKeygen .SLHDSA_SHA2_256f (toBytes skSeed.val) (toBytes skPrf.val) (toBytes pkSeed.val) =
        some (toBytes pk.val, toBytes sk.val) ∧
      ∀ {G : Type} (rngInst : rand_core_1.CryptoRngCore G) {rng rng₁ rng₂ rng₃ : G},
        Fills rngInst rng (toBytes skSeed.val) rng₁ → Fills rngInst rng₁ (toBytes skPrf.val) rng₂ →
        Fills rngInst rng₂ (toBytes pkSeed.val) rng₃ →
        KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.try_keygen_with_rng rngInst rng =
          ok (.Ok (keyP, keyS), rng₃) := by
  obtain ⟨kp, ks, hkey, hmodel⟩ := keygen_bytes_eq refines_sha2_256f refinesSecret_sha2_256f
    sizes_sha2_256f rfl rfl rfl rfl skSeed skPrf pkSeed
  obtain ⟨kp', pk, h₁, hpk, e₁⟩ := public_key_into_bytes_sha2_256f
    ⟨encodeBytes sizes_sha2_256f.n_val kp.pkSeed, encodeBytes sizes_sha2_256f.n_val kp.pkRoot⟩
  obtain ⟨ks', sk, h₂, hsk, e₂⟩ := private_key_into_bytes_sha2_256f
    (encodeSk refinesSecret_sha2_256f ks)
  obtain rfl := encodeSk_injective _ e₂
  obtain rfl := public_key_injective _ e₁
  refine ⟨_, _, pk, sk, ?_, h₁, h₂, ?_, fun rngInst _ _ _ _ f₁ f₂ f₃ =>
    try_keygen_sha2_256f rngInst skSeed skPrf pkSeed f₁ f₂ f₃ hkey⟩
  · have f := fun k hk => dummyRng_fills (Array.make 3#usize [skSeed, skPrf, pkSeed]) k hk
    have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
    rw [KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed,
      massert_eq (by rw [N]), h0]
    simp only [bind_ok]
    rw [try_keygen_sha2_256f _ skSeed skPrf pkSeed (f 0 (by decide)) (f 1 (by decide))
      (f 2 (by decide)) hkey]
    simp only [bind_ok, uncurry_apply_pair, core.result.Result.expect]
    rfl
  · exact hmodel.trans (by rw [hpk, hsk])

/-- **The crate's SLH-DSA-SHA2-256f signing is the model's**, for every private key, message and
context: deterministic, or with the randomizer that any generator returns. The only error is that of
a context longer than 255 bytes, and then the generator is not used. -/
theorem sign_sha2_256f (key : PrivateKey) (m ctx : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 32 rng hedged rnd rng')
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng rngInst key rng m
        ctx hedged = ok (r, if ctx.val.length ≤ 255 then rng' else rng) ∧
      resultBytes r =
        modelSign .SLHDSA_SHA2_256f (toBytes sk.val) (toBytes m.val) (toBytes ctx.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_256f key
  obtain ⟨r, hr, hm⟩ := try_sign_eq (SL := 49856#usize) refines_sha2_256f refinesSecret_sha2_256f
    sizes_sha2_256f rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU849856PublicKey.try_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig9174356732ArrayU849856
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) m ctx hrnd (by show _ < _; omega)
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng]

/-- **The crate's SLH-DSA-SHA2-256f `hash_sign` is the model's**, for every private key, digest,
context and hash identifier. It is an error if the context is longer than 255 bytes or
`preHashAccepts` rejects the digest and the identifier, and then the generator is not used. -/
theorem hash_sign_sha2_256f (key : PrivateKey) (hash ctx oid : Slice Std.U8) {G : Type}
    (rngInst : rand_core_1.CryptoRngCore G) {rng rng' : G} {hedged : Bool}
    {rnd : Option (List UInt8)} (hrnd : Randomizer rngInst 32 rng hedged rnd rng') :
    ∃ sk r, PrivateKey.Insts.Fips205TraitsSerDesArrayU8128.into_bytes key = ok sk ∧
      PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng rngInst key
        rng hash ctx oid hedged =
        ok (r, if ctx.val.length ≤ 255 ∧ preHashAccepts (toBytes oid.val) (toBytes hash.val) = true
          then rng' else rng) ∧
      resultBytes r = modelSignDigest .SLHDSA_SHA2_256f (toBytes sk.val) (toBytes hash.val)
        (toBytes ctx.val) (toBytes oid.val) rnd := by
  obtain ⟨k, sk, h, hsk, rfl⟩ := private_key_into_bytes_sha2_256f key
  obtain ⟨r, hr, hm⟩ := try_hash_sign_eq (SL := 49856#usize) refines_sha2_256f
    refinesSecret_sha2_256f sizes_sha2_256f rfl rfl (by decide) (by decide)
    (SignerPrivateKeyArrayU849856PublicKey.try_hash_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleSlhDsaSig9174356732ArrayU849856
      rngInst) () (fun _ => rfl) (toBytes sk.val) k
    ((decodeSecretKey_eq_ok_iff _ _ _).mpr hsk) hash ctx oid hrnd
  refine ⟨sk, r, h, Eq.trans ?_ hr, hm⟩
  rw [PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_hash_sign_with_rng]
  rfl

/-- **The crate's SLH-DSA-SHA2-256f `hash_verify` is the model's**, on every public key, digest,
signature, context and hash identifier. -/
theorem hash_verify_sha2_256f (pk : Array Std.U8 64#usize) (hash : Slice Std.U8)
    (sig : Array Std.U8 49856#usize) (ctx oid : Slice Std.U8) :
    ∃ key, PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk = ok (.Ok key) ∧
      PublicKey.Insts.Fips205TraitsVerifierArrayU849856.hash_verify key hash sig ctx oid =
        ok (modelVerifyDigest .SLHDSA_SHA2_256f (toBytes pk.val) (toBytes hash.val)
          (toBytes sig.val) (toBytes ctx.val) (toBytes oid.val)) := by
  obtain ⟨k, hk, h⟩ := public_key_try_from_bytes_eq
    (vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_256f) (PL := 64#usize)
    sizes_sha2_256f.n_val (by decide) PK_LEN (by rw [PK_LEN]; decide) (by decide) pk
  refine ⟨_, Eq.trans ?_ h, ?_⟩
  · rw [PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes]
  · exact hash_verify_eq refines_sha2_256f sizes_sha2_256f rfl rfl (by decide) (by decide) _ k hk
      hash ctx oid sig

end Sha2256f

end Bridge.SlhDsa
