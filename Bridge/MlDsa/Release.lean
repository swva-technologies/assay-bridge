module

public import Bridge.MlDsa.Fips204Keygen
public import Bridge.MlDsa.Fips204Verify44
public import Bridge.MlDsa.Fips204Verify65
public import Bridge.MlDsa.Fips204Verify87
public import Bridge.Unchecked.MlDsa

/-!
# The release build of `libcrux-ml-dsa` computes like FIPS 204

`Bridge.MlDsa.Fips204Keygen` and `Bridge.MlDsa.Fips204Sign44` to `Bridge.MlDsa.Fips204Verify87` are
about the build with overflow checks and debug assertions; here are the same theorems for the release
build, the namespace `libcrux_ml_dsa.unchecked`. Each follows from the checked theorem and `agrees` of
`Bridge.Unchecked.MlDsa`: whenever the checked build returns, the release build returns the same.
-/

@[expose] public section

open Aeneas Aeneas.Std Result MLDSA MLDSA.Concrete Bridge.Refine libcrux_ml_dsa

namespace Bridge.MlDsa

set_option maxRecDepth 8000

/-- A result that the checked build returns under a specification is returned by the release build
too. -/
theorem release_of_spec {β : Type} {x y : Result β} {post : β → Prop} (h : WP.spec x post)
    (ha : Agrees x y) : ∃ r, y = ok r ∧ post r := by
  obtain ⟨r, hr, hp⟩ := exists_ok_of_spec h
  exact ⟨r, ha r hr, hp⟩

/-! ## ML-DSA-44 -/

/-- **ML-DSA-44 key generation in the release build is FIPS 204's** `ML-DSA.KeyGen`, under the
hypothesis of `generate_key_pair_44_eq`. -/
theorem release_generate_key_pair_44 (randomness : Std.Array Std.U8 32#usize) (L : ℕ)
    (hL : keygenLanes mldsa44 L (seedOf randomness)) :
    ∃ kp, unchecked.ml_dsa_44.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa44 (seedOf randomness) :=
  release_of_spec (generate_key_pair_44_eq randomness L hL)
    (ml_dsa_44.portable.generate_key_pair.agrees randomness)

/-- **ML-DSA-44 signing in the release build is FIPS 204's** `ML-DSA.Sign`, under the hypotheses of
`sign44_eq`. -/
theorem release_sign_44 (sk : types.MLDSASigningKey 2560#usize) (msg ctx : Slice Std.U8)
    (randomness : Std.Array Std.U8 32#usize) (hrange : skInRange mldsa44 (toByteArray sk.value.val)) (L : ℕ)
    (hlanes : ∀ idx < 16, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa44 (toByteArray sk.value.val)).rho (idx / 4) (idx % 4))).isSome)
    (hatt : signWithin mldsa44 (3 * L) (toByteArray sk.value.val) (msgRep (some ⟨ctx, none⟩) msg.val)
      (seedOf randomness)) :
    ∃ r, unchecked.ml_dsa_44.portable.sign sk msg ctx randomness = ok r ∧
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .ContextTooLongError
      | some M => match signInternal exact mldsa44 (toByteArray sk.value.val) M (seedOf randomness) with
        | none => r = .Err .RejectionSamplingError
        | some b => ∃ s, r = .Ok s ∧ toByteArray s.value.val = b :=
  release_of_spec (sign44_eq sk msg ctx randomness hrange L hlanes hatt)
    (ml_dsa_44.portable.sign.agrees sk msg ctx randomness)

/-- **ML-DSA-44 verification in the release build is FIPS 204's** `ML-DSA.Verify`, under the
hypotheses of `verify44_eq`. -/
theorem release_verify_44 (vk : types.MLDSAVerificationKey 1312#usize) (msg ctx : Slice Std.U8)
    (sig : types.MLDSASignature 2420#usize) (L : ℕ)
    (hlanes : ∀ idx < 16, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa44 (toByteArray vk.value.val)).1 (idx / 4) (idx % 4))).isSome)
    (hball : (sampleInBallWithin mldsa44.tau (3 * L) (toByteArray (window sig.value.val 0 32))).isSome) :
    ∃ r, unchecked.ml_dsa_44.portable.verify vk msg ctx sig = ok r ∧
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .VerificationContextTooLongError
      | some M => (r = .Ok () ↔
          verifyInternal exact mldsa44 (toByteArray vk.value.val) M (toByteArray sig.value.val) = true) :=
  release_of_spec (verify44_eq vk msg ctx sig L hlanes hball)
    (ml_dsa_44.portable.verify.agrees vk msg ctx sig)

/-! ## ML-DSA-65 -/

/-- **ML-DSA-65 key generation in the release build is FIPS 204's** `ML-DSA.KeyGen`, under the
hypothesis of `generate_key_pair_65_eq`. -/
theorem release_generate_key_pair_65 (randomness : Std.Array Std.U8 32#usize) (L : ℕ)
    (hL : keygenLanes mldsa65 L (seedOf randomness)) :
    ∃ kp, unchecked.ml_dsa_65.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa65 (seedOf randomness) :=
  release_of_spec (generate_key_pair_65_eq randomness L hL)
    (ml_dsa_65.portable.generate_key_pair.agrees randomness)

/-- **ML-DSA-65 signing in the release build is FIPS 204's** `ML-DSA.Sign`, under the hypotheses of
`sign65_eq`. -/
theorem release_sign_65 (sk : types.MLDSASigningKey 4032#usize) (msg ctx : Slice Std.U8)
    (randomness : Std.Array Std.U8 32#usize) (hrange : skInRange mldsa65 (toByteArray sk.value.val)) (L : ℕ)
    (hlanes : ∀ idx < 32, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa65 (toByteArray sk.value.val)).rho (idx / 5) (idx % 5))).isSome)
    (hatt : signWithin mldsa65 (3 * L) (toByteArray sk.value.val) (msgRep (some ⟨ctx, none⟩) msg.val)
      (seedOf randomness)) :
    ∃ r, unchecked.ml_dsa_65.portable.sign sk msg ctx randomness = ok r ∧
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .ContextTooLongError
      | some M => match signInternal exact mldsa65 (toByteArray sk.value.val) M (seedOf randomness) with
        | none => r = .Err .RejectionSamplingError
        | some b => ∃ s, r = .Ok s ∧ toByteArray s.value.val = b :=
  release_of_spec (sign65_eq sk msg ctx randomness hrange L hlanes hatt)
    (ml_dsa_65.portable.sign.agrees sk msg ctx randomness)

/-- **ML-DSA-65 verification in the release build is FIPS 204's** `ML-DSA.Verify`, under the
hypotheses of `verify65_eq`. -/
theorem release_verify_65 (vk : types.MLDSAVerificationKey 1952#usize) (msg ctx : Slice Std.U8)
    (sig : types.MLDSASignature 3309#usize) (L : ℕ)
    (hlanes : ∀ idx < 32, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa65 (toByteArray vk.value.val)).1 (idx / 5) (idx % 5))).isSome)
    (hball : (sampleInBallWithin mldsa65.tau (3 * L) (toByteArray (window sig.value.val 0 48))).isSome) :
    ∃ r, unchecked.ml_dsa_65.portable.verify vk msg ctx sig = ok r ∧
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .VerificationContextTooLongError
      | some M => (r = .Ok () ↔
          verifyInternal exact mldsa65 (toByteArray vk.value.val) M (toByteArray sig.value.val) = true) :=
  release_of_spec (verify65_eq vk msg ctx sig L hlanes hball)
    (ml_dsa_65.portable.verify.agrees vk msg ctx sig)

/-! ## ML-DSA-87 -/

/-- **ML-DSA-87 key generation in the release build is FIPS 204's** `ML-DSA.KeyGen`, under the
hypothesis of `generate_key_pair_87_eq`. -/
theorem release_generate_key_pair_87 (randomness : Std.Array Std.U8 32#usize) (L : ℕ)
    (hL : keygenLanes mldsa87 L (seedOf randomness)) :
    ∃ kp, unchecked.ml_dsa_87.portable.generate_key_pair randomness = ok kp ∧
      (toByteArray kp.verification_key.value.val, toByteArray kp.signing_key.value.val) =
        keygen exact mldsa87 (seedOf randomness) :=
  release_of_spec (generate_key_pair_87_eq randomness L hL)
    (ml_dsa_87.portable.generate_key_pair.agrees randomness)

/-- **ML-DSA-87 signing in the release build is FIPS 204's** `ML-DSA.Sign`, under the hypotheses of
`sign87_eq`. -/
theorem release_sign_87 (sk : types.MLDSASigningKey 4896#usize) (msg ctx : Slice Std.U8)
    (randomness : Std.Array Std.U8 32#usize) (hrange : skInRange mldsa87 (toByteArray sk.value.val)) (L : ℕ)
    (hlanes : ∀ idx < 56, (rejNTTPolyWithin (3 * L)
      (entrySeed (decodeSk mldsa87 (toByteArray sk.value.val)).rho (idx / 7) (idx % 7))).isSome)
    (hatt : signWithin mldsa87 (3 * L) (toByteArray sk.value.val) (msgRep (some ⟨ctx, none⟩) msg.val)
      (seedOf randomness)) :
    ∃ r, unchecked.ml_dsa_87.portable.sign sk msg ctx randomness = ok r ∧
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .ContextTooLongError
      | some M => match signInternal exact mldsa87 (toByteArray sk.value.val) M (seedOf randomness) with
        | none => r = .Err .RejectionSamplingError
        | some b => ∃ s, r = .Ok s ∧ toByteArray s.value.val = b :=
  release_of_spec (sign87_eq sk msg ctx randomness hrange L hlanes hatt)
    (ml_dsa_87.portable.sign.agrees sk msg ctx randomness)

/-- **ML-DSA-87 verification in the release build is FIPS 204's** `ML-DSA.Verify`, under the
hypotheses of `verify87_eq`. -/
theorem release_verify_87 (vk : types.MLDSAVerificationKey 2592#usize) (msg ctx : Slice Std.U8)
    (sig : types.MLDSASignature 4627#usize) (L : ℕ)
    (hlanes : ∀ idx < 56, (rejNTTPolyWithin (3 * L)
      (entrySeed (pkDecode mldsa87 (toByteArray vk.value.val)).1 (idx / 7) (idx % 7))).isSome)
    (hball : (sampleInBallWithin mldsa87.tau (3 * L) (toByteArray (window sig.value.val 0 64))).isSome) :
    ∃ r, unchecked.ml_dsa_87.portable.verify vk msg ctx sig = ok r ∧
      match formatPure (toByteArray ctx.val) (toByteArray msg.val) with
      | none => r = .Err .VerificationContextTooLongError
      | some M => (r = .Ok () ↔
          verifyInternal exact mldsa87 (toByteArray vk.value.val) M (toByteArray sig.value.val) = true) :=
  release_of_spec (verify87_eq vk msg ctx sig L hlanes hball)
    (ml_dsa_87.portable.verify.agrees vk msg ctx sig)

end Bridge.MlDsa
