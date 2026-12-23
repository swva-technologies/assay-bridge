module

public import Bridge.SlhDsa.Fips205
public import Bridge.SlhDsa.Sha2

/-!
# `fips205` verifies like the model: the SHA-2 sets

The counterpart of `Bridge.SlhDsa.Fips205` for the six SHA-2 parameter sets of FIPS 205: the
crate's `PublicKey::try_from_bytes` and `Verifier::verify` return on every input, and the verdict
is that of VCVio's SLH-DSA model on the same bytes. No input makes them panic.

The crate computes SHA-256 and SHA-512 with `libcrux-sha2`'s streaming `Sha256` and `Sha512`,
translated with it and proved in `Bridge.Sha2.Stream256` and `Bridge.Sha2.Stream512`. That code
drops input once the total passes `2 ^ 61 - 1` bytes, so the theorems take a message of fewer than
`2 ^ 59 - 257` bytes, which leaves room for the context and what `H_msg` hashes besides it.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

/-! ## SLH-DSA-SHA2-128s -/

/-- The const generic parameters of the crate's SLH-DSA-SHA2-128s. -/
theorem sizes_sha2_128s : Sizes (FipsParameterSet.params .SLHDSA_SHA2_128s) 12#usize 7#usize
    63#usize 9#usize 14#usize 35#usize 30#usize 16#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHA2-128s verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_sha2_128s (pk : Array Std.U8 32#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 7856#usize) (ctx : Slice Std.U8)
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ key, slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsVerifierArrayU87856.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHA2_128s (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_128s
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_sha2_128s
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := sha2Hashes _) (PL := 32#usize) S.n_val
      (by decide)
      slh_dsa_sha2_128s.PK_LEN (by rw [slh_dsa_sha2_128s.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_sha2_128s.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes]
  · exact verify_eq (vp := vp) (B := sha2Hashes _)
      (sha2Cat1Refines slh_dsa_sha2_128s.HashSuite.Insts.Fips205HashersHashers14353016
        slh_dsa_sha2_128s.HASHERS S.n_val S.m_val (by decide) (by decide)
        (by decide) (by decide) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig (by show _ < _; omega)

/-! ## SLH-DSA-SHA2-128f -/

/-- The const generic parameters of the crate's SLH-DSA-SHA2-128f. -/
theorem sizes_sha2_128f : Sizes (FipsParameterSet.params .SLHDSA_SHA2_128f) 6#usize 22#usize
    66#usize 3#usize 33#usize 35#usize 34#usize 16#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHA2-128f verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_sha2_128f (pk : Array Std.U8 32#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 17088#usize) (ctx : Slice Std.U8)
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ key, slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsVerifierArrayU817088.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHA2_128f (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_128f
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_sha2_128f
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := sha2Hashes _) (PL := 32#usize) S.n_val
      (by decide)
      slh_dsa_sha2_128f.PK_LEN (by rw [slh_dsa_sha2_128f.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_sha2_128f.PublicKey.Insts.Fips205TraitsSerDesArrayU832.try_from_bytes]
  · exact verify_eq (vp := vp) (B := sha2Hashes _)
      (sha2Cat1Refines slh_dsa_sha2_128f.HashSuite.Insts.Fips205HashersHashers33353416
        slh_dsa_sha2_128f.HASHERS S.n_val S.m_val (by decide) (by decide)
        (by decide) (by decide) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig (by show _ < _; omega)

/-! ## SLH-DSA-SHA2-192s -/

/-- The const generic parameters of the crate's SLH-DSA-SHA2-192s. -/
theorem sizes_sha2_192s : Sizes (FipsParameterSet.params .SLHDSA_SHA2_192s) 14#usize 7#usize
    63#usize 9#usize 17#usize 51#usize 39#usize 24#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHA2-192s verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_sha2_192s (pk : Array Std.U8 48#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 16224#usize) (ctx : Slice Std.U8)
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ key, slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsVerifierArrayU816224.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHA2_192s (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_192s
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_sha2_192s
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := sha2Hashes _) (PL := 48#usize) S.n_val
      (by decide)
      slh_dsa_sha2_192s.PK_LEN (by rw [slh_dsa_sha2_192s.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_sha2_192s.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes]
  · exact verify_eq (vp := vp) (B := sha2Hashes _)
      (sha2Cat35Refines slh_dsa_sha2_192s.HashSuite.Insts.Fips205HashersHashers17513924
        slh_dsa_sha2_192s.HASHERS S.n_val S.m_val (by decide) (by decide) (by decide)
        (by decide) (by decide)
        (by decide) (by decide) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig (by show _ < _; omega)

/-! ## SLH-DSA-SHA2-192f -/

/-- The const generic parameters of the crate's SLH-DSA-SHA2-192f. -/
theorem sizes_sha2_192f : Sizes (FipsParameterSet.params .SLHDSA_SHA2_192f) 8#usize 22#usize
    66#usize 3#usize 33#usize 51#usize 42#usize 24#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHA2-192f verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_sha2_192f (pk : Array Std.U8 48#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 35664#usize) (ctx : Slice Std.U8)
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ key, slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsVerifierArrayU835664.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHA2_192f (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_192f
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_sha2_192f
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := sha2Hashes _) (PL := 48#usize) S.n_val
      (by decide)
      slh_dsa_sha2_192f.PK_LEN (by rw [slh_dsa_sha2_192f.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_sha2_192f.PublicKey.Insts.Fips205TraitsSerDesArrayU848.try_from_bytes]
  · exact verify_eq (vp := vp) (B := sha2Hashes _)
      (sha2Cat35Refines slh_dsa_sha2_192f.HashSuite.Insts.Fips205HashersHashers33514224
        slh_dsa_sha2_192f.HASHERS S.n_val S.m_val (by decide) (by decide) (by decide)
        (by decide) (by decide)
        (by decide) (by decide) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig (by show _ < _; omega)

/-! ## SLH-DSA-SHA2-256s -/

/-- The const generic parameters of the crate's SLH-DSA-SHA2-256s. -/
theorem sizes_sha2_256s : Sizes (FipsParameterSet.params .SLHDSA_SHA2_256s) 14#usize 8#usize
    64#usize 8#usize 22#usize 67#usize 47#usize 32#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHA2-256s verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_sha2_256s (pk : Array Std.U8 64#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 29792#usize) (ctx : Slice Std.U8)
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ key, slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsVerifierArrayU829792.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHA2_256s (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_256s
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_sha2_256s
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := sha2Hashes _) (PL := 64#usize) S.n_val
      (by decide)
      slh_dsa_sha2_256s.PK_LEN (by rw [slh_dsa_sha2_256s.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_sha2_256s.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes]
  · exact verify_eq (vp := vp) (B := sha2Hashes _)
      (sha2Cat35Refines slh_dsa_sha2_256s.HashSuite.Insts.Fips205HashersHashers22674732
        slh_dsa_sha2_256s.HASHERS S.n_val S.m_val (by decide) (by decide) (by decide)
        (by decide) (by decide)
        (by decide) (by decide) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig (by show _ < _; omega)

/-! ## SLH-DSA-SHA2-256f -/

/-- The const generic parameters of the crate's SLH-DSA-SHA2-256f. -/
theorem sizes_sha2_256f : Sizes (FipsParameterSet.params .SLHDSA_SHA2_256f) 9#usize 17#usize
    68#usize 4#usize 35#usize 67#usize 49#usize 32#usize := by
  constructor <;> first | exact FipsParameterSet.params_valid _ | decide

/-- **The crate's SLH-DSA-SHA2-256f verification is the model's**, on every public key, message,
signature and context. -/
theorem verify_sha2_256f (pk : Array Std.U8 64#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 49856#usize) (ctx : Slice Std.U8)
    (hm : m.val.length < 2 ^ 59 - 257) :
    ∃ key, slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes pk =
        ok (.Ok key) ∧
      slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsVerifierArrayU849856.verify key m sig ctx =
        ok (modelVerify .SLHDSA_SHA2_256f (toBytes pk.val) (toBytes m.val) (toBytes sig.val)
          (toBytes ctx.val)) := by
  let vp := FipsParameterSet.validatedParams .SLHDSA_SHA2_256f
  have S : Sizes vp.params _ _ _ _ _ _ _ _ := sizes_sha2_256f
  obtain ⟨k, hk, h⟩ :=
    public_key_try_from_bytes_eq (vp := vp) (B := sha2Hashes _) (PL := 64#usize) S.n_val
      (by decide)
      slh_dsa_sha2_256f.PK_LEN (by rw [slh_dsa_sha2_256f.PK_LEN]; decide) (by decide) pk
  refine ⟨_, (Eq.trans ?_ h), ?_⟩
  · rw [slh_dsa_sha2_256f.PublicKey.Insts.Fips205TraitsSerDesArrayU864.try_from_bytes]
  · exact verify_eq (vp := vp) (B := sha2Hashes _)
      (sha2Cat35Refines slh_dsa_sha2_256f.HashSuite.Insts.Fips205HashersHashers35674932
        slh_dsa_sha2_256f.HASHERS S.n_val S.m_val (by decide) (by decide) (by decide)
        (by decide) (by decide)
        (by decide) (by decide) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      S rfl rfl (by decide) (by decide) _ k hk m ctx sig (by show _ < _; omega)

end Bridge.SlhDsa
