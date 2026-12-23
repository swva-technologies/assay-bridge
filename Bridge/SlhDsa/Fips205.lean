module

public import Bridge.SlhDsa.Model

/-!
# `fips205` verifies like the model

The end of the verification proof: for each of the six SHAKE parameter sets of FIPS 205, the
crate's `PublicKey::try_from_bytes` and `Verifier::verify` return on every input, and the verdict is
that of VCVio's SLH-DSA model on the same bytes. No input makes them panic.

No hash function is assumed: the crate computes SHAKE256 with `libcrux-sha3`'s `Shake256Xof`,
which is translated with it and proved in `Bridge.Keccak.Xof`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

/-! ## SLH-DSA-SHAKE-128s -/

/-- The const generic parameters of the crate's SLH-DSA-SHAKE-128s. -/
theorem sizes_shake_128s : Sizes (FipsParameterSet.params .SLHDSA_SHAKE_128s) 12#usize 7#usize
    63#usize 9#usize 14#usize 35#usize 30#usize 16#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHAKE-128s verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_shake_128s (pk : Array Std.U8 32#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 7856#usize) (ctx : Slice Std.U8) :
    ∃ key, slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHAKE_128s (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHAKE_128s
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_shake_128s
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := shakeHashes _) (PL := 32#usize) S.n_val
      (by decide)
      slh_dsa_shake_128s.PK_LEN (by rw [slh_dsa_shake_128s.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_shake_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes]
  · exact verify_eq (vp := vp) (B := shakeHashes _)
      (shakeRefines slh_dsa_shake_128s.HashSuite.Insts.Fips205HashersHashers14353016
        slh_dsa_shake_128s.HASHERS S.n_val S.m_val (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig trivial

/-! ## SLH-DSA-SHAKE-128f -/

/-- The const generic parameters of the crate's SLH-DSA-SHAKE-128f. -/
theorem sizes_shake_128f : Sizes (FipsParameterSet.params .SLHDSA_SHAKE_128f) 6#usize 22#usize
    66#usize 3#usize 33#usize 35#usize 34#usize 16#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHAKE-128f verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_shake_128f (pk : Array Std.U8 32#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 17088#usize) (ctx : Slice Std.U8) :
    ∃ key, slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHAKE_128f (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHAKE_128f
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_shake_128f
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := shakeHashes _) (PL := 32#usize) S.n_val
      (by decide)
      slh_dsa_shake_128f.PK_LEN (by rw [slh_dsa_shake_128f.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_shake_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes]
  · exact verify_eq (vp := vp) (B := shakeHashes _)
      (shakeRefines slh_dsa_shake_128f.HashSuite.Insts.Fips205HashersHashers33353416
        slh_dsa_shake_128f.HASHERS S.n_val S.m_val (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig trivial

/-! ## SLH-DSA-SHAKE-192s -/

/-- The const generic parameters of the crate's SLH-DSA-SHAKE-192s. -/
theorem sizes_shake_192s : Sizes (FipsParameterSet.params .SLHDSA_SHAKE_192s) 14#usize 7#usize
    63#usize 9#usize 17#usize 51#usize 39#usize 24#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHAKE-192s verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_shake_192s (pk : Array Std.U8 48#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 16224#usize) (ctx : Slice Std.U8) :
    ∃ key, slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHAKE_192s (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHAKE_192s
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_shake_192s
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := shakeHashes _) (PL := 48#usize) S.n_val
      (by decide)
      slh_dsa_shake_192s.PK_LEN (by rw [slh_dsa_shake_192s.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_shake_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes]
  · exact verify_eq (vp := vp) (B := shakeHashes _)
      (shakeRefines slh_dsa_shake_192s.HashSuite.Insts.Fips205HashersHashers17513924
        slh_dsa_shake_192s.HASHERS S.n_val S.m_val (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig trivial

/-! ## SLH-DSA-SHAKE-192f -/

/-- The const generic parameters of the crate's SLH-DSA-SHAKE-192f. -/
theorem sizes_shake_192f : Sizes (FipsParameterSet.params .SLHDSA_SHAKE_192f) 8#usize 22#usize
    66#usize 3#usize 33#usize 51#usize 42#usize 24#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHAKE-192f verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_shake_192f (pk : Array Std.U8 48#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 35664#usize) (ctx : Slice Std.U8) :
    ∃ key, slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHAKE_192f (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHAKE_192f
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_shake_192f
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := shakeHashes _) (PL := 48#usize) S.n_val
      (by decide)
      slh_dsa_shake_192f.PK_LEN (by rw [slh_dsa_shake_192f.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_shake_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes]
  · exact verify_eq (vp := vp) (B := shakeHashes _)
      (shakeRefines slh_dsa_shake_192f.HashSuite.Insts.Fips205HashersHashers33514224
        slh_dsa_shake_192f.HASHERS S.n_val S.m_val (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig trivial

/-! ## SLH-DSA-SHAKE-256s -/

/-- The const generic parameters of the crate's SLH-DSA-SHAKE-256s. -/
theorem sizes_shake_256s : Sizes (FipsParameterSet.params .SLHDSA_SHAKE_256s) 14#usize 8#usize
    64#usize 8#usize 22#usize 67#usize 47#usize 32#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHAKE-256s verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_shake_256s (pk : Array Std.U8 64#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 29792#usize) (ctx : Slice Std.U8) :
    ∃ key, slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHAKE_256s (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHAKE_256s
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_shake_256s
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := shakeHashes _) (PL := 64#usize) S.n_val
      (by decide)
      slh_dsa_shake_256s.PK_LEN (by rw [slh_dsa_shake_256s.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_shake_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes]
  · exact verify_eq (vp := vp) (B := shakeHashes _)
      (shakeRefines slh_dsa_shake_256s.HashSuite.Insts.Fips205HashersHashers22674732
        slh_dsa_shake_256s.HASHERS S.n_val S.m_val (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig trivial

/-! ## SLH-DSA-SHAKE-256f -/

/-- The const generic parameters of the crate's SLH-DSA-SHAKE-256f. -/
theorem sizes_shake_256f : Sizes (FipsParameterSet.params .SLHDSA_SHAKE_256f) 9#usize 17#usize
    68#usize 4#usize 35#usize 67#usize 49#usize 32#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHAKE-256f verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_shake_256f (pk : Array Std.U8 64#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 49856#usize) (ctx : Slice Std.U8) :
    ∃ key, slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHAKE_256f (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHAKE_256f
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_shake_256f
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := shakeHashes _) (PL := 64#usize) S.n_val
      (by decide)
      slh_dsa_shake_256f.PK_LEN (by rw [slh_dsa_shake_256f.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_shake_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes]
  · exact verify_eq (vp := vp) (B := shakeHashes _)
      (shakeRefines slh_dsa_shake_256f.HashSuite.Insts.Fips205HashersHashers35674932
        slh_dsa_shake_256f.HASHERS S.n_val S.m_val (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig trivial

end Bridge.SlhDsa
