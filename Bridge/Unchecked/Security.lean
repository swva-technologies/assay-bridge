module

public import Bridge.SlhDsa.Fips205Security
public import Bridge.Unchecked.Fips205

/-!
# The unforgeability of `fips205` without overflow checks

`Bridge.SlhDsa.Fips205Security` turns the crate's public functions into a signature scheme and
bounds its unforgeability. Here are the same functions as built without overflow checks:
`uncheckedApi_shake_*_eq` says that they are the same functions, so every statement about the
scheme holds for this build too.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA Bridge.Refine Bridge.SlhDsa fips205 FipsParameterSet

namespace Bridge.Unchecked

/-- Two versions of the public functions of a parameter set that agree are the same if the first
ones return on every input. -/
theorem api_eq {N PL SL : Usize} {PK : Type} {api api' : Api N PL SL PK} {n : ℕ}
    (hkeygen : ∀ a b c, Agrees (api.keygen a b c) (api'.keygen a b c))
    (hbytes : ∀ key, Agrees (api.publicKeyBytes key) (api'.publicKeyBytes key))
    (hread : ∀ pk, Agrees (api.readPublicKey pk) (api'.readPublicKey pk))
    (hsign : ∀ key rng m c hedged,
      Agrees (api.sign key rng m c hedged) (api'.sign key rng m c hedged))
    (hverify : ∀ key m sig c, Agrees (api.verify key m sig c) (api'.verify key m sig c))
    (rkeygen : ∀ a b c, ∃ v, api.keygen a b c = ok v)
    (rbytes : ∀ key, ∃ pk, api.publicKeyBytes key = ok pk ∧ api.readPublicKey pk = ok (.Ok key))
    (rverify : ∀ pk m sig c, ∃ key v, api.readPublicKey pk = ok (.Ok key) ∧
      api.verify key m sig c = ok v)
    (rsign : ∀ key m c {rng rng' : ℕ → UInt8} {hedged : Bool} {rnd : Option (List UInt8)},
      Randomizer streamRng n rng hedged rnd rng' → ∃ v, api.sign key rng m c hedged = ok v) :
    api' = api := by
  have eq_of {α : Type} {x y : Result α} (h : Agrees x y) (r : ∃ v, x = ok v) : y = x := by
    obtain ⟨v, e⟩ := r
    rw [h v e, e]
  obtain ⟨k, b, r, s, v⟩ := api
  obtain ⟨k', b', r', s', v'⟩ := api'
  congr
  · funext a b c
    exact eq_of (hkeygen a b c) (rkeygen a b c)
  · funext key
    obtain ⟨pk, h, -⟩ := rbytes key
    exact eq_of (hbytes key) ⟨pk, h⟩
  · funext pk
    obtain ⟨key, -, h, -⟩ := rverify pk (Slice.from [] (by simp)) (Array.repeat SL 0#u8)
      (Slice.from [] (by simp))
    exact eq_of (hread pk) ⟨_, h⟩
  · funext key rng m c hedged
    refine eq_of (hsign key rng m c hedged) ?_
    cases hedged with
    | false => exact rsign key m c (rnd := none) ⟨rfl, rfl⟩
    | true =>
      exact rsign key m c (rnd := some ((List.range n).map rng))
        ⟨rfl, by simp, streamRng_fills rng n⟩
  · funext key m sig c
    obtain ⟨pk, -, h⟩ := rbytes key
    obtain ⟨key', w, h', hw⟩ := rverify pk m sig c
    obtain rfl : key = key' := by simpa using h.symm.trans h'
    exact eq_of (hverify key m sig c) ⟨w, hw⟩

/-! ## SLH-DSA-SHAKE-128s -/

section Shake128s

open slh_dsa_shake_128s

/-- The public functions of the crate's SLH-DSA-SHAKE-128s, built without overflow checks. -/
def uncheckedApi_shake_128s : Api 16#usize 32#usize 7856#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_shake_128s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_shake_128s.PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify

/-- **The public functions of the crate's SLH-DSA-SHAKE-128s are the same with and without overflow
checks.** -/
theorem uncheckedApi_shake_128s_eq : uncheckedApi_shake_128s = api_shake_128s := by
  refine api_eq (n := 16) (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) public_key_shake_128s
    (fun pk m sig c => ?_) fun key m c _ _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU87856PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_shake_128s a b c
    exact ⟨_, h⟩
  · obtain ⟨key, h, h'⟩ := verify_shake_128s pk m sig c
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_shake_128s key m c streamRng h
    exact ⟨_, h⟩

end Shake128s

/-! ## SLH-DSA-SHAKE-128f -/

section Shake128f

open slh_dsa_shake_128f

/-- The public functions of the crate's SLH-DSA-SHAKE-128f, built without overflow checks. -/
def uncheckedApi_shake_128f : Api 16#usize 32#usize 17088#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_shake_128f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_shake_128f.PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify

/-- **The public functions of the crate's SLH-DSA-SHAKE-128f are the same with and without overflow
checks.** -/
theorem uncheckedApi_shake_128f_eq : uncheckedApi_shake_128f = api_shake_128f := by
  refine api_eq (n := 16) (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) public_key_shake_128f
    (fun pk m sig c => ?_) fun key m c _ _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU832.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU817088PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_shake_128f a b c
    exact ⟨_, h⟩
  · obtain ⟨key, h, h'⟩ := verify_shake_128f pk m sig c
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_shake_128f key m c streamRng h
    exact ⟨_, h⟩

end Shake128f

/-! ## SLH-DSA-SHAKE-192s -/

section Shake192s

open slh_dsa_shake_192s

/-- The public functions of the crate's SLH-DSA-SHAKE-192s, built without overflow checks. -/
def uncheckedApi_shake_192s : Api 24#usize 48#usize 16224#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_shake_192s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_shake_192s.PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify

/-- **The public functions of the crate's SLH-DSA-SHAKE-192s are the same with and without overflow
checks.** -/
theorem uncheckedApi_shake_192s_eq : uncheckedApi_shake_192s = api_shake_192s := by
  refine api_eq (n := 24) (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) public_key_shake_192s
    (fun pk m sig c => ?_) fun key m c _ _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU816224PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_shake_192s a b c
    exact ⟨_, h⟩
  · obtain ⟨key, h, h'⟩ := verify_shake_192s pk m sig c
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_shake_192s key m c streamRng h
    exact ⟨_, h⟩

end Shake192s

/-! ## SLH-DSA-SHAKE-192f -/

section Shake192f

open slh_dsa_shake_192f

/-- The public functions of the crate's SLH-DSA-SHAKE-192f, built without overflow checks. -/
def uncheckedApi_shake_192f : Api 24#usize 48#usize 35664#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_shake_192f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_shake_192f.PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify

/-- **The public functions of the crate's SLH-DSA-SHAKE-192f are the same with and without overflow
checks.** -/
theorem uncheckedApi_shake_192f_eq : uncheckedApi_shake_192f = api_shake_192f := by
  refine api_eq (n := 24) (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) public_key_shake_192f
    (fun pk m sig c => ?_) fun key m c _ _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU848.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU835664PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_shake_192f a b c
    exact ⟨_, h⟩
  · obtain ⟨key, h, h'⟩ := verify_shake_192f pk m sig c
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_shake_192f key m c streamRng h
    exact ⟨_, h⟩

end Shake192f

/-! ## SLH-DSA-SHAKE-256s -/

section Shake256s

open slh_dsa_shake_256s

/-- The public functions of the crate's SLH-DSA-SHAKE-256s, built without overflow checks. -/
def uncheckedApi_shake_256s : Api 32#usize 64#usize 29792#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_shake_256s.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_shake_256s.PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify

/-- **The public functions of the crate's SLH-DSA-SHAKE-256s are the same with and without overflow
checks.** -/
theorem uncheckedApi_shake_256s_eq : uncheckedApi_shake_256s = api_shake_256s := by
  refine api_eq (n := 32) (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) public_key_shake_256s
    (fun pk m sig c => ?_) fun key m c _ _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU829792PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_shake_256s a b c
    exact ⟨_, h⟩
  · obtain ⟨key, h, h'⟩ := verify_shake_256s pk m sig c
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_shake_256s key m c streamRng h
    exact ⟨_, h⟩

end Shake256s

/-! ## SLH-DSA-SHAKE-256f -/

section Shake256f

open slh_dsa_shake_256f

/-- The public functions of the crate's SLH-DSA-SHAKE-256f, built without overflow checks. -/
def uncheckedApi_shake_256f : Api 32#usize 64#usize 49856#usize PublicKey where
  keygen :=
    unchecked.slh_dsa_shake_256f.KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed
  publicKeyBytes :=
    unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes
  readPublicKey :=
    unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes
  sign key rng m ctx hedged :=
    unchecked.slh_dsa_shake_256f.PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng
      streamRng key rng m ctx hedged
  verify :=
    unchecked.slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify

/-- **The public functions of the crate's SLH-DSA-SHAKE-256f are the same with and without overflow
checks.** -/
theorem uncheckedApi_shake_256f_eq : uncheckedApi_shake_256f = api_shake_256f := by
  refine api_eq (n := 32) (fun a b c => ?_) (fun key => ?_) (fun pk => ?_)
    (fun key rng m c hedged => ?_) (fun key m sig c => ?_) (fun a b c => ?_) public_key_shake_256f
    (fun pk m sig c => ?_) fun key m c _ _ _ _ h => ?_
  · exact KG.Insts.Fips205TraitsKeyGenPublicKeyPrivateKey.keygen_from_seed.agrees a b c
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU864.into_bytes.agrees key
  · exact PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes.agrees pk
  · exact PrivateKey.Insts.Fips205TraitsSignerArrayU849856PublicKey.try_sign_with_rng.agrees
      streamRng (CryptoRngCoreAgrees.refl _) key rng m c hedged
  · exact PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify.agrees key m sig c
  · obtain ⟨kp, ks, _, _, h, -⟩ := keygen_shake_256f a b c
    exact ⟨_, h⟩
  · obtain ⟨key, h, h'⟩ := verify_shake_256f pk m sig c
    exact ⟨key, _, h, h'⟩
  · obtain ⟨_, _, -, h, -⟩ := sign_shake_256f key m c streamRng h
    exact ⟨_, h⟩

end Shake256f

end Bridge.Unchecked
