module

public import Bridge.MlKem.IndCpaDecrypt
import Mathlib.Data.LawfulXor.Basic

/-!
# The IND-CCA layer of `libcrux-ml-kem`

`generate_keypair` serializes `dk = dk_PKE ‖ ek ‖ H(ek) ‖ z`, `encapsulate` hashes
`(K, r) = G(m ‖ H(ek))` and encrypts `m` with the coins `r`, and `decapsulate` decrypts, re-encrypts
and returns `K'` if the ciphertexts agree and `J(z ‖ c)` otherwise, choosing in constant time.

* `is_non_zero_spec`, `compare_ct_spec`, `select_ct_spec`, `compare_select_spec`: the constant-time
  comparison and selection;
* `H_spec`, `G_spec`: SHA3-256 and SHA3-512;
* `generate_keypair_cca_spec`, `encapsulate_cca_spec`, `decapsulate_cca_spec`: the bytes of the three
  algorithms, `ekOf`, `dkOf`, `encapsOf` and `decapsOf`;
* `validate_public_key_spec`, `validate_private_key_spec`: the key checks of FIPS 203, § 7.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLKEM MLKEM.Concrete
namespace Bridge.MlKem
open libcrux_ml_kem Bridge.Keccak VCVio.Algorithms Bridge.Refine

/-! ## Constant-time comparison and selection -/

/-- The complement of a 16-bit number. -/
theorem u16_not_val (y : Std.U16) : (~~~ y).val = 65535 - y.val := by
  show (~~~ y.bv).toNat = _
  rw [BitVec.toNat_not]
  rfl

/-- The complement of an 8-bit number. -/
theorem u8_not_val (y : Std.U8) : (~~~ y).val = 255 - y.val := by
  show (~~~ y.bv).toNat = _
  rw [BitVec.toNat_not]
  rfl

/-- `inz`: `0` for `0`, `1` otherwise. -/
theorem inz_spec (v : Std.U8) : constant_time_ops.inz v ⦃ r => r.val = if v.val = 0 then 0 else 1 ⦄ := by
  unfold constant_time_ops.inz
  simp only [lift, bind_ok]
  step*
  have hv : v.val < 256 := by scalar_tac
  rw [UScalar.val_and, UScalar.cast_val_eq, i2_post, core.num.U16.wrapping_add_val_eq, u16_not_val,
    UScalar.cast_val_eq]
  simp only [UScalar.size, UScalarTy.numBits, Nat.shiftRight_eq_div_pow, show (1#u16).val = 1 from rfl,
    Nat.reducePow]
  show _ &&& 1 = _
  rw [Nat.and_one_is_mod]
  split <;> omega

/-- `is_non_zero`: `0` for `0`, `1` otherwise. -/
theorem is_non_zero_spec (v : Std.U8) :
    constant_time_ops.is_non_zero v ⦃ r => r.val = if v.val = 0 then 0 else 1 ⦄ := by
  unfold constant_time_ops.is_non_zero constant_time_ops.barrier.ct_barrier_u8
  step with inz_spec as ⟨i, hi⟩
  simp only [core.hint.black_box_mut, bind_ok]
  show WP.spec (do
    let _ ← U8.Insts.Libcrux_secretsZeroizationZeroize.zeroize i
    ok i) _
  rw [bind_zeroize_ok (u8_zeroize_ok _), WP.spec_ok]
  exact hi

/-- The loop of `compare`: the accumulated byte is zero exactly when the bytes read so far agree. -/
theorem compare_loop_spec (lhs rhs : Slice Std.U8) (hl : lhs.length ≤ rhs.length) :
    constant_time_ops.compare_loop ⟨0#usize, lhs.len⟩ lhs rhs 0#u8 ⦃ r =>
      (r.val = 0 ↔ ∀ k < lhs.length, lhs.val[k]! = rhs.val[k]!) ⦄ := by
  unfold constant_time_ops.compare_loop
  refine range_loop_spec _ lhs.len (fun j r => (r.val = 0 ↔ ∀ k < j, lhs.val[k]! = rhs.val[k]!)) _ ?_ ?_
    0#usize 0#u8 (by simp) (by simp)
  · intro j r hj hinv
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j lhs.len hj
    have hj2 : j.val < lhs.length := by simpa using hj
    have hj3 : j.val < rhs.val.length := by
      have : rhs.length = rhs.val.length := rfl
      omega
    have hj4 : j.val < lhs.val.length := hj2
    simp only [constant_time_ops.compare_loop.body, hn, bind_ok]
    step with Slice.index_usize_spec lhs j hj2 as ⟨a, ha⟩
    step with Slice.index_usize_spec rhs j (by omega) as ⟨b, hb⟩
    simp only [lift, bind_ok, WP.spec_ok]
    refine ⟨j', _, hj', ?_, rfl⟩
    rw [UScalar.val_or, UScalar.val_xor, Nat.or_eq_zero_iff, xor_eq_zero_iff, hinv]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkj : k = j.val
      · subst hkj
        rw [getElem!_pos lhs.val _ hj4, getElem!_pos rhs.val _ hj3, ← ha, ← hb]
        exact UScalar.eq_of_val_eq h2
      · exact h1 k (by omega)
    · intro h
      refine ⟨fun k hk => h k (by omega), ?_⟩
      have := h j.val (by omega)
      rw [getElem!_pos lhs.val _ hj4, getElem!_pos rhs.val _ hj3, ← ha, ← hb] at this
      rw [this]
  · intro j r hj hinv
    have hb : constant_time_ops.compare_loop.body lhs rhs ⟨j, lhs.len⟩ r = ok (done r) := by
      simp [constant_time_ops.compare_loop.body, Bridge.Refine.next_of_not_lt j lhs.len (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, by simpa using hinv⟩

/-- `compare_ciphertexts_in_constant_time`: `0` if the bytes agree, `1` otherwise. -/
theorem compare_ct_spec (lhs rhs : Slice Std.U8) (hl : lhs.length = rhs.length) :
    constant_time_ops.compare_ciphertexts_in_constant_time lhs rhs ⦃ r =>
      r.val = if lhs.val = rhs.val then 0 else 1 ⦄ := by
  unfold constant_time_ops.compare_ciphertexts_in_constant_time constant_time_ops.compare
    constant_time_ops.barrier.ct_barrier_u8
  step with compare_loop_spec lhs rhs (le_of_eq hl) as ⟨r, hr⟩
  step with is_non_zero_spec r as ⟨i, hi⟩
  simp only [core.hint.black_box_mut, bind_ok]
  show WP.spec (do
    let _ ← U8.Insts.Libcrux_secretsZeroizationZeroize.zeroize i
    ok i) _
  rw [bind_zeroize_ok (u8_zeroize_ok _), WP.spec_ok, hi]
  have hll : lhs.val.length = rhs.val.length := hl
  have heq : (∀ k < lhs.length, lhs.val[k]! = rhs.val[k]!) ↔ lhs.val = rhs.val := by
    constructor
    · intro h
      apply List.ext_getElem hll
      intro k h1 h2
      have := h k h1
      rwa [getElem!_pos lhs.val k h1, getElem!_pos rhs.val k h2] at this
    · rintro h k _
      rw [h]
  by_cases h : lhs.val = rhs.val
  · simp only [h, hr.2 (heq.2 h), ↓reduceIte]
  · have h' : ¬ r.val = 0 := fun h0 => h (heq.1 (hr.1 h0))
    simp only [h, h', ↓reduceIte]

/-- Bytes kept or cleared by a mask of all ones or all zeros. -/
theorem u8_select (a b : Std.U8) (c : Prop) [Decidable c] :
    (a &&& (if c then 255#u8 else 0#u8)) ||| (b &&& ~~~(if c then 255#u8 else 0#u8)) = if c then a else b := by
  apply UScalar.eq_of_val_eq
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  by_cases hc : c
  · simp only [hc, ↓reduceIte, UScalar.val_or, UScalar.val_and, u8_not_val]
    rw [show (255#u8).val = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha,
      show (255 : ℕ) - (2 ^ 8 - 1) = 0 from rfl, Nat.and_zero, Nat.or_zero]
  · simp only [hc, ↓reduceIte, UScalar.val_or, UScalar.val_and, u8_not_val]
    rw [show (0#u8).val = 0 from rfl, Nat.and_zero, Nat.zero_or, show 255 - 0 = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]

/-- **`select_ct`**: the first 32 bytes if the selector is `0`, the second otherwise. -/
theorem select_ct_spec (lhs rhs : Slice Std.U8) (hl : lhs.length = 32) (hr : rhs.length = 32) (sel : Std.U8) :
    constant_time_ops.select_ct lhs rhs sel ⦃ out =>
      out.val = if sel.val = 0 then lhs.val else rhs.val ⦄ := by
  unfold constant_time_ops.select_ct constant_time_ops.select_ct_loop
  step with is_non_zero_spec sel as ⟨i, hi⟩
  simp only [lift, bind_ok, constants.SHARED_SECRET_SIZE]
  have hmask : core.num.U8.wrapping_sub i 1#u8 = if sel.val = 0 then 255#u8 else 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U8.wrapping_sub_val_eq, hi]
    rw [show UScalar.size UScalarTy.U8 = 256 by rw [UScalar.size_def]; rfl, show (1#u8).val = 1 from rfl]
    split <;> rfl
  rw [hmask]
  generalize hm : (if sel.val = 0 then 255#u8 else 0#u8) = mask
  have hl' : lhs.val.length = 32 := hl
  have hr' : rhs.val.length = 32 := hr
  refine range_loop_spec _ 32#usize (fun j out => out.val.length = 32 ∧
      ∀ k < j, out.val[k]! = (if sel.val = 0 then lhs.val else rhs.val)[k]!) _ ?_ ?_ 0#usize _ (by simp)
    ⟨by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · intro j out hj ⟨hlen, hinv⟩
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j 32#usize hj
    have hj2 : j.val < 32 := by simpa using hj
    simp only [constant_time_ops.select_ct_loop.body, hn, bind_ok]
    step with Slice.index_usize_spec lhs j (by omega) as ⟨a, ha⟩
    simp only [lift, bind_ok]
    step with Slice.index_usize_spec rhs j (by omega) as ⟨b, hb⟩
    step with Std.Array.update_spec out j _ (by simp; omega) as ⟨o2, ho2⟩
    refine ⟨j', o2, hj', by rw [ho2]; simp [hlen], fun k hk => ?_, rfl⟩
    rw [ho2, ← hm, u8_select, ← Std.Array.getElem!_Nat_eq]
    by_cases hkj : k = j.val
    · subst hkj
      rw [Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp; omega⟩]
      split
      · rw [getElem!_pos lhs.val _ (by omega), ha]
      · rw [getElem!_pos rhs.val _ (by omega), hb]
    · rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hkj), Std.Array.getElem!_Nat_eq]
      exact hinv k (by omega)
  · intro j out hj ⟨hlen, hinv⟩
    have hb : constant_time_ops.select_ct_loop.body lhs rhs mask
        ⟨j, 32#usize⟩ out = ok (done out) := by
      simp [constant_time_ops.select_ct_loop.body, Bridge.Refine.next_of_not_lt j 32#usize (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    have hsl : (if sel.val = 0 then lhs.val else rhs.val).length = 32 := by split <;> assumption
    apply List.ext_getElem (by rw [hlen, hsl])
    intro k h1 h2
    have := hinv k (by rw [hlen] at h1; simpa using h1)
    rwa [getElem!_pos _ k h1, getElem!_pos _ k h2] at this

/-- **`compare_ciphertexts_select_shared_secret_in_constant_time`**: the first secret if the ciphertexts
agree, the second otherwise. -/
theorem compare_select_spec (c1 c2 s1 s2 : Slice Std.U8) (hc : c1.length = c2.length)
    (h1 : s1.length = 32) (h2 : s2.length = 32) :
    constant_time_ops.compare_ciphertexts_select_shared_secret_in_constant_time c1 c2 s1 s2 ⦃ out =>
      out.val = if c1.val = c2.val then s1.val else s2.val ⦄ := by
  unfold constant_time_ops.compare_ciphertexts_select_shared_secret_in_constant_time
    constant_time_ops.select_shared_secret_in_constant_time
  step with compare_ct_spec c1 c2 hc as ⟨sel, hsel⟩
  step with select_ct_spec s1 s2 h1 h2 sel as ⟨out, hout⟩
  simp only [core.hint.black_box, bind_ok]
  rw [bind_zeroize_ok (u8_zeroize_ok _), WP.spec_ok, hout, hsel]
  split <;> simp

/-! ## The hash functions `H` and `G` -/

/-- **`H`** is SHA3-256. -/
theorem H_spec (K : Usize) (input : Slice Std.U8) :
    hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.H K input
      ⦃ out => toByteArray out.val = Keccak.sha3Digest256 (toByteArray input.val) ⦄ := by
  simp only [hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.H,
    hash_functions.portable.H, lift, bind_ok, Std.Array.to_slice_mut]
  obtain ⟨o, ho, hov⟩ := sha256_eq (Std.Array.repeat 32#usize 0#u8).to_slice input (by simp)
  show WP.spec (do
    let s1 ← libcrux_sha3.portable.sha256 (Std.Array.repeat 32#usize 0#u8).to_slice input
    ok ((Std.Array.repeat 32#usize 0#u8).from_slice s1)) _
  rw [ho, bind_ok, WP.spec_ok]
  have hol : o.val.length = 32 := by
    have := congrArg ByteArray.size hov
    simp only [size_toByteArray] at this
    rw [this, Keccak.sha3Digest256, Keccak.squeeze_size]
  rw [Array.from_slice_val _ _ (by simpa using hol), hov]

/-- **`G`** is SHA3-512. -/
theorem G_spec (K : Usize) (input : Slice Std.U8) :
    hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.G K input
      ⦃ out => toByteArray out.val = Keccak.sha3Digest512 (toByteArray input.val) ⦄ := by
  simp only [hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.G,
    hash_functions.portable.G, lift, bind_ok, Std.Array.to_slice_mut]
  obtain ⟨o, ho, hov⟩ := sha512_eq (Std.Array.repeat 64#usize 0#u8).to_slice input (by simp)
  show WP.spec (do
    let s1 ← libcrux_sha3.portable.sha512 (Std.Array.repeat 64#usize 0#u8).to_slice input
    ok ((Std.Array.repeat 64#usize 0#u8).from_slice s1)) _
  rw [ho, bind_ok, WP.spec_ok]
  have hol : o.val.length = 64 := by
    have := congrArg ByteArray.size hov
    simp only [size_toByteArray] at this
    rw [this, Keccak.sha3Digest512, Keccak.squeeze_size]
  rw [Array.from_slice_val _ _ (by simpa using hol), hov]

/-! ## Key generation -/

/-- **`serialize_kem_secret_key`**: `dk_PKE ‖ ek ‖ H(ek) ‖ z`. -/
theorem serialize_kem_secret_key_spec {K : Usize} (LEN : Usize) (sk pk z : Slice Std.U8)
    (hlen : LEN.val = sk.length + pk.length + 32 + z.length) :
    ind_cca.serialize_kem_secret_key LEN
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) sk pk z ⦃ r =>
      toByteArray r.val = toByteArray sk.val ++ toByteArray pk.val ++
        Keccak.sha3Digest256 (toByteArray pk.val) ++ toByteArray z.val ⦄ := by
  unfold ind_cca.serialize_kem_secret_key ind_cca.serialize_kem_secret_key_mut
  have hsk : sk.val.length = sk.length := rfl
  have hpk : pk.val.length = pk.length := rfl
  have hz : z.val.length = z.length := rfl
  have hL : LEN.val ≤ Usize.max := by scalar_tac
  step as ⟨i1, hi1⟩
  have hskl : sk.len.val = sk.length := by simp
  have hpkl : pk.len.val = pk.length := by simp
  have hzl : z.len.val = z.length := by simp
  step with Std.Array.index_mut_SliceIndexRangeUsizeSlice.step (Std.Array.repeat LEN 0#u8) ⟨0#usize, i1⟩
    (by simp) (by simp; omega)
    as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s sk (by rw [hsl]; simp [hi1]) as ⟨s1, hs1⟩
  step as ⟨p1, hp1⟩
  step as ⟨i4, hi4⟩
  step with Std.Array.index_mut_SliceIndexRangeUsizeSlice.step (back s1) ⟨p1, i4⟩ (by simp; omega)
    (by simp; omega) as ⟨s2, back1, hs2, hs2l, hback1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s2 pk (by rw [hs2l]; simp; omega) as ⟨s3, hs3⟩
  step as ⟨p2, hp2⟩
  simp only [constants.H_DIGEST_SIZE]
  step as ⟨i6, hi6⟩
  step with Std.Array.index_mut_SliceIndexRangeUsizeSlice.step (back1 s3) ⟨p2, i6⟩ (by simp; omega)
    (by simp; omega) as ⟨s4, back2, hs4, hs4l, hback2⟩
  step with H_spec K pk as ⟨h, hh⟩
  simp only [lift, bind_ok]
  have hhl : h.val.length = 32 := by simp
  step with core.slice.Slice.copy_from_slice.step_spec _ s4 h.to_slice (by rw [hs4l]; simp; omega)
    as ⟨s6, hs6⟩
  step as ⟨i8, hi8⟩
  step with Std.Array.index_mut_SliceIndexRangeUsizeSlice.step (back2 s6) ⟨i6, i8⟩ (by simp; omega)
    (by simp; omega) as ⟨s7, back3, hs7, hs7l, hback3⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s7 z (by rw [hs7l]; simp; omega) as ⟨s8, hs8⟩
  rw [hback3, hs8, hback2, hs6, hback1, hs3, hback, hs1]
  simp only [Std.Array.repeat_val]
  have hhv : h.to_slice.val = h.val := by simp [Std.Array.to_slice]
  rw [hhv]
  rw [setSlice!_zero _ _ (by simp; omega), List.drop_replicate, show p1.val = sk.val.length by rw [hp1]; simp,
    Bridge.Refine.setSlice!_append _ _ _ (by simp; omega), List.drop_replicate,
    show p2.val = (sk.val ++ pk.val).length by rw [hp2, hp1]; simp,
    Bridge.Refine.setSlice!_append _ _ _ (by simp; omega), List.drop_replicate,
    show i6.val = (sk.val ++ pk.val ++ h.val).length by rw [hi6, hp2, hp1]; simp [hhl]; omega,
    Bridge.Refine.setSlice!_append _ _ _ (by simp; omega), List.drop_replicate]
  have hz0 : LEN.val - sk.val.length - pk.val.length - h.val.length - z.val.length = 0 := by omega
  rw [hz0, List.replicate_zero, List.append_nil, ← hh]
  apply ByteArray.ext
  simp [toByteArray]

/-- The model's encapsulation key `ByteEncode₁₂ (t̂) ‖ ρ` for the seed bytes `d`. -/
def ekOf (k eta1 limit : ℕ) (d : ByteArray) : ByteArray :=
  byteEncode12Vec (tHatOf k eta1 limit (hashG (d.push k.toUInt8)).1 (hashG (d.push k.toUInt8)).2) ++
    ofVector (hashG (d.push k.toUInt8)).1

/-- The model's decapsulation key `ByteEncode₁₂ (ŝ) ‖ ek ‖ H(ek) ‖ z` for the seed bytes `d` and `z`. -/
def dkOf (k eta1 limit : ℕ) (d z : ByteArray) : ByteArray :=
  byteEncode12Vec (concreteNTTRingOps.nttVec (noiseOf k eta1 (hashG (d.push k.toUInt8)).2 0)) ++
    ekOf k eta1 limit d ++ Keccak.sha3Digest256 (ekOf k eta1 limit d) ++ z

/-- **`generate_keypair`** (IND-CCA): from `d ‖ z`, the keys `ekOf` and `dkOf` of the model. -/
theorem generate_keypair_cca_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (CPA_PRIVATE_KEY_SIZE PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE ETA1 ETA1_RANDOMNESS_SIZE : Usize)
    (hS : CPA_PRIVATE_KEY_SIZE.val = 384 * K.val) (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32)
    (hSK : PRIVATE_KEY_SIZE.val = 768 * K.val + 96)
    (heta : ETA1.val = 2 ∨ ETA1.val = 3) (hR : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val)
    (randomness : Std.Array Std.U8 64#usize) (limit : ℕ)
    (hlim : ∀ a < K.val, ∀ b < K.val, (sampleNTTWithin limit (entrySeed
      (hashG ((toByteArray (randomness.val.take 32)).push K.val.toUInt8)).1 a b)).isSome) :
    ind_cca.generate_keypair CPA_PRIVATE_KEY_SIZE PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE ETA1 ETA1_RANDOMNESS_SIZE
      portableOps (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      variant.MlKem.Insts.Libcrux_ml_kemVariantVariant randomness ⦃ kp =>
      toByteArray kp.pk.value.val = ekOf K.val ETA1.val limit (toByteArray (randomness.val.take 32)) ∧
      toByteArray kp.sk.value.val = dkOf K.val ETA1.val limit (toByteArray (randomness.val.take 32))
        (toByteArray (randomness.val.drop 32)) ⦄ := by
  unfold ind_cca.generate_keypair
  simp only [constants.CPA_PKE_KEY_GENERATION_SEED_SIZE]
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨0#usize, 32#usize⟩ randomness.to_slice
    (by simp) (by simp) as ⟨d, hd, hdl⟩
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨32#usize⟩ randomness.to_slice
    (by simp) as ⟨z, hz, hzl⟩
  have hdv : d.val = randomness.val.take 32 := by rw [hd]; simp [List.slice]
  step with generate_keypair_spec hK CPA_PRIVATE_KEY_SIZE PUBLIC_KEY_SIZE hS hP ETA1 ETA1_RANDOMNESS_SIZE heta hR d
    (by simpa using hdl) limit (by rw [hdv]; exact hlim) as ⟨skc, pk, hskc, hpk⟩
  simp only [lift, bind_ok]
  step with serialize_kem_secret_key_spec PRIVATE_KEY_SIZE skc.to_slice pk.to_slice z
    (by simp [Slice.length] at hzl ⊢; omega) as ⟨ser, hser⟩
  simp only [types.MlKemPrivateKey.Insts.CoreConvertFromArrayU8SIZE.from, bind_ok,
    types.MlKemPublicKey.Insts.CoreConvertFromArrayU8SIZE.from, types.MlKemKeyPair.from]
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _),
    WP.spec_ok]
  have hpk' : toByteArray pk.val = ekOf K.val ETA1.val limit (toByteArray (randomness.val.take 32)) := by
    rw [hpk, hdv]; rfl
  refine ⟨hpk', ?_⟩
  simp only []
  rw [hser, show skc.to_slice.val = skc.val by simp [Std.Array.to_slice],
    show pk.to_slice.val = pk.val by simp [Std.Array.to_slice], hskc, hpk', hz, hdv,
    show randomness.to_slice.val = randomness.val by simp [Std.Array.to_slice]]
  rfl

/-! ## Encapsulation -/

/-- The bytes of a list's first `n` elements. -/
theorem toByteArray_take (l : List Std.U8) (n : ℕ) :
    toByteArray (l.take n) = (toByteArray l).extract 0 n := by
  apply ByteArray.ext
  simp [toByteArray, ByteArray.extract, ByteArray.copySlice, List.map_take]

/-- The bytes of a list after its first `n` elements. -/
theorem toByteArray_drop (l : List Std.U8) (n : ℕ) :
    toByteArray (l.drop n) = (toByteArray l).extract n l.length := by
  apply ByteArray.ext
  simp [toByteArray, ByteArray.extract, ByteArray.copySlice, List.map_drop]

/-- The bytes of a concatenation. -/
theorem toByteArray_append (a b : List Std.U8) : toByteArray (a ++ b) = toByteArray a ++ toByteArray b := by
  apply ByteArray.ext
  simp [toByteArray]

/-- `entropy_preprocess` of ML-KEM copies its 32 bytes. -/
theorem entropy_preprocess_spec (K : Usize) (randomness : Slice Std.U8) (h : randomness.length = 32) :
    variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.entropy_preprocess
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) randomness
      ⦃ out => out.val = randomness.val ⦄ := by
  unfold variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.entropy_preprocess
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  step with core.slice.Slice.copy_from_slice.step_spec _ (Std.Array.repeat 32#usize 0#u8).to_slice randomness
    (by simp [h]) as ⟨s1, hs1⟩
  rw [hs1]
  simp [Std.Array.from_slice, Slice.length] at h ⊢
  simp [h]

/-- `kdf` of ML-KEM copies the shared secret. -/
theorem kdf_spec (K CIPHERTEXT_SIZE : Usize) (ss : Slice Std.U8) (h : ss.length = 32)
    (c : Std.Array Std.U8 CIPHERTEXT_SIZE) :
    variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.kdf
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) ss c
      ⦃ out => out.val = ss.val ⦄ := by
  unfold variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.kdf
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  step with core.slice.Slice.copy_from_slice.step_spec _ (Std.Array.repeat 32#usize 0#u8).to_slice ss
    (by simp [h]) as ⟨s1, hs1⟩
  rw [hs1]
  simp [Std.Array.from_slice, Slice.length] at h ⊢
  simp [h]

/-- The model's encapsulation from the key bytes `ek` and the message `m`: `(K, r) ← G(m ‖ H(ek))`, the
ciphertext `K-PKE.Encrypt(ek, m, r)` and the shared key `K`. -/
def encapsOf (k du dv eta1 eta2 limit : ℕ) (ek m : ByteArray) : ByteArray × ByteArray :=
  let g := Keccak.sha3Digest512 (m ++ Keccak.sha3Digest256 ek)
  (cipherOf k du dv eta1 eta2 limit (ek.extract 0 (384 * k)) (toVector ek (384 * k) 32) (toVector g 32 32) m,
    g.extract 0 32)

/-- **`encapsulate`** (IND-CCA): the ciphertext and shared key of `encapsOf`. -/
theorem encapsulate_cca_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (CIPHERTEXT_SIZE PUBLIC_KEY_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1 ETA1_RANDOMNESS_SIZE
      ETA2 ETA2_RANDOMNESS_SIZE : Usize)
    (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32) (hT : T_AS_NTT_ENCODED_SIZE.val = 384 * K.val)
    (hdu : du.val = 10 ∨ du.val = 11) (hdv : dv.val = 4 ∨ dv.val = 5) (hB : BLOCK_LEN.val = 32 * du.val)
    (hC1 : C1_LEN.val = K.val * (32 * du.val)) (hC2 : C2_LEN.val = 32 * dv.val)
    (hCT : CIPHERTEXT_SIZE.val = C1_LEN.val + C2_LEN.val)
    (heta1 : ETA1.val = 2 ∨ ETA1.val = 3) (hR1 : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val)
    (heta2 : ETA2.val = 2 ∨ ETA2.val = 3) (hR2 : ETA2_RANDOMNESS_SIZE.val = 64 * ETA2.val)
    (pk : types.MlKemPublicKey PUBLIC_KEY_SIZE) (randomness : Std.Array Std.U8 32#usize) (limit : ℕ)
    (hlim : ∀ a < K.val, ∀ b < K.val, (sampleNTTWithin limit
      (entrySeed (toVector (toByteArray pk.value.val) (384 * K.val) 32) a b)).isSome) :
    ind_cca.encapsulate CIPHERTEXT_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1
      ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE portableOps
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      variant.MlKem.Insts.Libcrux_ml_kemVariantVariant pk randomness ⦃ r =>
      toByteArray r.1.value.val = (encapsOf K.val du.val dv.val ETA1.val ETA2.val limit
        (toByteArray pk.value.val) (toByteArray randomness.val)).1 ∧
      toByteArray r.2.val = (encapsOf K.val du.val dv.val ETA1.val ETA2.val limit
        (toByteArray pk.value.val) (toByteArray randomness.val)).2 ⦄ := by
  unfold ind_cca.encapsulate
  simp only [lift, bind_ok]
  step with entropy_preprocess_spec K randomness.to_slice (by simp) as ⟨m, hm⟩
  step with into_padded_array_spec 64#usize m.to_slice (by simp) as ⟨th, hth⟩
  step with Std.Array.index_mut_SliceIndexRangeFromUsizeSlice th ⟨constants.H_DIGEST_SIZE⟩
    (by simp [constants.H_DIGEST_SIZE]) as ⟨s2, back, hs2, hs2l, hback⟩
  simp only [types.MlKemPublicKey.as_slice, bind_ok]
  step with H_spec K pk.value.to_slice as ⟨hpk, hhpk⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s2 hpk.to_slice
    (by simp [hs2l, constants.H_DIGEST_SIZE]) as ⟨s5, hs5⟩
  step with G_spec K (back s5).to_slice as ⟨g, hg⟩
  step with core.slice.Slice.split_at.spec g.to_slice constants.SHARED_SECRET_SIZE
    (by simp [constants.SHARED_SECRET_SIZE]) as ⟨ss, pr, hssl, hprl, hssv, hprv⟩
  have h32 : (32#usize : Usize).val = 32 := rfl
  simp only [constants.SHARED_SECRET_SIZE, h32] at hssv hprv hssl hprl
  have hgl : g.val.length = 64 := by simp
  have hcoins : ∀ t (ht : t < 32), toUInt8 (pr.val[t]!) = (toVector (toByteArray g.val) 32 32).get ⟨t, ht⟩ := by
    intro t ht
    rw [toVector_get _ _ _ _ ht (by omega), hprv, show g.to_slice.val = g.val by simp [Std.Array.to_slice],
      getElem!_pos (g.val.drop 32) t (by simp; omega), getElem!_pos g.val (32 + t) (by omega), List.getElem_drop]
  have hpkl : pk.value.val.length = 384 * K.val + 32 := by simp [hP]
  step with encrypt_spec hK CIPHERTEXT_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1
    ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE hT hdu hdv hB hC1 hC2 hCT heta1 hR1 heta2 hR2
    pk.value.to_slice (by simp [Slice.length, hP]) (toVector (toByteArray pk.value.val) (384 * K.val) 32)
    (fun t ht => by rw [toVector_get _ _ _ _ ht (by omega)]; simp [Std.Array.to_slice]) limit hlim m pr
    (by simp [Slice.length] at hprl ⊢; omega) _ hcoins as ⟨c, hc⟩
  step with kdf_spec K CIPHERTEXT_SIZE ss (by simp [Slice.length] at hssl ⊢; omega) c as ⟨sh, hsh⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _),
    bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _)]
  simp only [types.MlKemCiphertext.Insts.CoreConvertFromArrayU8SIZE.from, bind_ok, WP.spec_ok]
  have hbs : (back s5).val = m.val ++ hpk.val := by
    rw [hback, hs5, hth, show m.to_slice.length = 32 by simp [Slice.length],
      show m.to_slice.val = m.val by simp [Std.Array.to_slice],
      show hpk.to_slice.val = hpk.val by simp [Std.Array.to_slice],
      show (constants.H_DIGEST_SIZE).val = m.val.length by simp [constants.H_DIGEST_SIZE]]
    rw [Bridge.Refine.setSlice!_append _ _ _ (by simp)]
    simp
  have hgv : toByteArray g.val = Keccak.sha3Digest512 (toByteArray randomness.val ++
      Keccak.sha3Digest256 (toByteArray pk.value.val)) := by
    rw [hg, show (back s5).to_slice.val = (back s5).val by simp [Std.Array.to_slice], hbs, hm,
      show randomness.to_slice.val = randomness.val by simp [Std.Array.to_slice], toByteArray_append, hhpk,
      show pk.value.to_slice.val = pk.value.val by simp [Std.Array.to_slice]]
  refine ⟨?_, ?_⟩
  · simp only [encapsOf]
    rw [hc, ← hgv, ← toByteArray_take, show pk.value.to_slice.val = pk.value.val by simp [Std.Array.to_slice], hm,
      show randomness.to_slice.val = randomness.val by simp [Std.Array.to_slice]]
  · simp only [encapsOf]
    rw [hsh, hssv, ← hgv, ← toByteArray_take, show g.to_slice.val = g.val by simp [Std.Array.to_slice]]

/-! ## Decapsulation -/

/-- The bytes of a list's `n` elements after its first `a`. -/
theorem toByteArray_drop_take (l : List Std.U8) (a n : ℕ) :
    toByteArray ((l.drop a).take n) = (toByteArray l).extract a (a + n) := by
  apply ByteArray.ext
  simp [toByteArray, ByteArray.extract, ByteArray.copySlice, List.map_take, List.map_drop]

/-- Lists of bytes are equal when their bytes are. -/
theorem toByteArray_inj {a b : List Std.U8} : toByteArray a = toByteArray b ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun x : ByteArray => x.data.toList.map ofUInt8) h
    simpa [toByteArray, List.map_map, Function.comp_def] using this
  · rintro rfl
    rfl

/-- **`unpack_private_key`**: the four parts of `dk_PKE ‖ ek ‖ h ‖ z`. -/
theorem unpack_private_key_spec (CPA_SECRET_KEY_SIZE PUBLIC_KEY_SIZE : Usize) (sk : Slice Std.U8)
    (h : CPA_SECRET_KEY_SIZE.val + PUBLIC_KEY_SIZE.val + 32 ≤ sk.length) :
    types.unpack_private_key CPA_SECRET_KEY_SIZE PUBLIC_KEY_SIZE sk ⦃ a b c d =>
      a.val = sk.val.take CPA_SECRET_KEY_SIZE.val ∧
      b.val = (sk.val.drop CPA_SECRET_KEY_SIZE.val).take PUBLIC_KEY_SIZE.val ∧
      c.val = (sk.val.drop (CPA_SECRET_KEY_SIZE.val + PUBLIC_KEY_SIZE.val)).take 32 ∧
      d.val = sk.val.drop (CPA_SECRET_KEY_SIZE.val + PUBLIC_KEY_SIZE.val + 32) ⦄ := by
  unfold types.unpack_private_key
  step with core.slice.Slice.split_at.spec sk CPA_SECRET_KEY_SIZE (by omega) as ⟨a, r1, hal, hr1l, ha, hr1⟩
  step with core.slice.Slice.split_at.spec r1 PUBLIC_KEY_SIZE (by omega) as ⟨b, r2, hbl, hr2l, hb, hr2⟩
  step with core.slice.Slice.split_at.spec r2 constants.H_DIGEST_SIZE
    (by simp only [Slice.length] at hr2l hr1l h ⊢; simp [constants.H_DIGEST_SIZE]; omega) as ⟨c, d, hcl, hdl, hc, hd⟩
  refine ⟨ha, by rw [hb, hr1], ?_, ?_⟩
  · rw [hc, hr2, hr1, List.drop_drop]
    simp [constants.H_DIGEST_SIZE]
  · rw [hd, hr2, hr1, List.drop_drop, List.drop_drop]
    simp [constants.H_DIGEST_SIZE]
    omega

/-- The model's decapsulation from the key bytes `dk = dk_PKE ‖ ek ‖ h ‖ z` and the ciphertext `c`:
`m' = K-PKE.Decrypt(dk_PKE, c)`, `(K', r') ← G(m' ‖ h)`, `K̄ = J(z ‖ c)`, and `K'` if re-encrypting `m'`
with `r'` gives `c`, `K̄` otherwise. -/
def decapsOf (k du dv eta1 eta2 limit : ℕ) (dk c : ByteArray) : ByteArray :=
  let ek := dk.extract (384 * k) (768 * k + 32)
  let m := messageOf k du dv (dk.extract 0 (384 * k)) (c.extract 0 (k * (32 * du))) (c.extract (k * (32 * du)) c.size)
  let g := Keccak.sha3Digest512 (m ++ dk.extract (768 * k + 32) (768 * k + 64))
  let kbar := Keccak.shake256 (dk.extract (768 * k + 64) (768 * k + 96) ++ c) 32
  let c' := cipherOf k du dv eta1 eta2 limit (ek.extract 0 (384 * k)) (toVector ek (384 * k) 32) (toVector g 32 32) m
  if c = c' then g.extract 0 32 else kbar

/-- **`decapsulate`** (IND-CCA): the shared key of `decapsOf`. -/
theorem decapsulate_cca_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    {SECRET_KEY_SIZE CIPHERTEXT_SIZE : Usize}
    (CPA_SECRET_KEY_SIZE PUBLIC_KEY_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1
      ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE IMPLICIT_REJECTION_HASH_INPUT_SIZE : Usize)
    (hSK : SECRET_KEY_SIZE.val = 768 * K.val + 96) (hS : CPA_SECRET_KEY_SIZE.val = 384 * K.val)
    (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32) (hT : T_AS_NTT_ENCODED_SIZE.val = 384 * K.val)
    (hdu : du.val = 10 ∨ du.val = 11) (hdv : dv.val = 4 ∨ dv.val = 5) (hB : BLOCK_LEN.val = 32 * du.val)
    (hC1 : C1_LEN.val = K.val * (32 * du.val)) (hC2 : C2_LEN.val = 32 * dv.val)
    (hCT : CIPHERTEXT_SIZE.val = C1_LEN.val + C2_LEN.val)
    (heta1 : ETA1.val = 2 ∨ ETA1.val = 3) (hR1 : ETA1_RANDOMNESS_SIZE.val = 64 * ETA1.val)
    (heta2 : ETA2.val = 2 ∨ ETA2.val = 3) (hR2 : ETA2_RANDOMNESS_SIZE.val = 64 * ETA2.val)
    (hI : IMPLICIT_REJECTION_HASH_INPUT_SIZE.val = 32 + CIPHERTEXT_SIZE.val)
    (sk : types.MlKemPrivateKey SECRET_KEY_SIZE) (ct : types.MlKemCiphertext CIPHERTEXT_SIZE) (limit : ℕ)
    (hlim : ∀ a < K.val, ∀ b < K.val, (sampleNTTWithin limit
      (entrySeed (toVector ((toByteArray sk.value.val).extract (384 * K.val) (768 * K.val + 32)) (384 * K.val) 32)
        a b)).isSome) :
    ind_cca.decapsulate CPA_SECRET_KEY_SIZE PUBLIC_KEY_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN
      ETA1 ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE IMPLICIT_REJECTION_HASH_INPUT_SIZE portableOps
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      variant.MlKem.Insts.Libcrux_ml_kemVariantVariant sk ct ⦃ r =>
      toByteArray r.val = decapsOf K.val du.val dv.val ETA1.val ETA2.val limit
        (toByteArray sk.value.val) (toByteArray ct.value.val) ⦄ := by
  unfold ind_cca.decapsulate
  simp only [lift, bind_ok]
  have h32 : (32#usize : Usize).val = 32 := rfl
  have hskl : sk.value.val.length = 768 * K.val + 96 := by simp [hSK]
  have hctl : ct.value.val.length = CIPHERTEXT_SIZE.val := by simp
  step with unpack_private_key_spec CPA_SECRET_KEY_SIZE PUBLIC_KEY_SIZE sk.value.to_slice
    (by simp [Slice.length, hS, hSK, hP]; omega) as ⟨sk1, pk1, hh, z, hsk1, hpk1, hhv, hzv⟩
  simp only [show sk.value.to_slice.val = sk.value.val by simp [Std.Array.to_slice], hS, hP] at hsk1 hpk1 hhv hzv
  step with decrypt_spec (K := K) hK C1_LEN du dv hdu hdv hC1 (by rw [hCT, hC1, hC2]) sk1
    (by simp [Slice.length, hsk1, hskl]; omega) ct.value as ⟨m, hm⟩
  step with into_padded_array_spec 64#usize m.to_slice (by simp) as ⟨th, hth⟩
  step with Std.Array.index_mut_SliceIndexRangeFromUsizeSlice th ⟨constants.SHARED_SECRET_SIZE⟩
    (by simp [constants.SHARED_SECRET_SIZE]) as ⟨s2, back, hs2, hs2l, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s2 hh
    (by simp [hs2l, constants.SHARED_SECRET_SIZE, Slice.length, hhv, hskl]; omega) as ⟨s3, hs3⟩
  step with G_spec K (back s3).to_slice as ⟨g, hg⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _)]
  step with core.slice.Slice.split_at.spec g.to_slice constants.SHARED_SECRET_SIZE
    (by simp [constants.SHARED_SECRET_SIZE]) as ⟨ss, pr, hssl, hprl, hssv, hprv⟩
  simp only [constants.SHARED_SECRET_SIZE, h32] at hssv hprv hssl hprl
  step with into_padded_array_spec IMPLICIT_REJECTION_HASH_INPUT_SIZE z
    (by simp [Slice.length, hzv, hskl, hI]; omega) as ⟨th2, hth2⟩
  step with Std.Array.index_mut_SliceIndexRangeFromUsizeSlice th2 ⟨constants.SHARED_SECRET_SIZE⟩
    (by simp [constants.SHARED_SECRET_SIZE, hI]) as ⟨s6, back1, hs6, hs6l, hback1⟩
  simp only [types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ s6 ct.value.to_slice
    (by simp [hs6l, constants.SHARED_SECRET_SIZE, hI]) as ⟨s8, hs8⟩
  step with PRF_spec K 32#usize (back1 s8).to_slice as ⟨kb, hkb⟩
  have e1 : 384 * K.val + (384 * K.val + 32) = 768 * K.val + 32 := by omega
  have e2 : 384 * K.val + (384 * K.val + 32) + 32 = 768 * K.val + 64 := by omega
  rw [e1] at hhv
  rw [e2] at hzv
  have hpkb : toByteArray pk1.val = (toByteArray sk.value.val).extract (384 * K.val) (768 * K.val + 32) := by
    rw [hpk1, toByteArray_drop_take]
    congr 1
  have hgl : g.val.length = 64 := by simp
  have hcoins : ∀ t (ht : t < 32), toUInt8 (pr.val[t]!) = (toVector (toByteArray g.val) 32 32).get ⟨t, ht⟩ := by
    intro t ht
    rw [toVector_get _ _ _ _ ht (by omega), hprv, show g.to_slice.val = g.val by simp [Std.Array.to_slice],
      getElem!_pos (g.val.drop 32) t (by simp; omega), getElem!_pos g.val (32 + t) (by omega), List.getElem_drop]
  step with encrypt_spec hK CIPHERTEXT_SIZE T_AS_NTT_ENCODED_SIZE C1_LEN C2_LEN du dv BLOCK_LEN ETA1
    ETA1_RANDOMNESS_SIZE ETA2 ETA2_RANDOMNESS_SIZE hT hdu hdv hB hC1 hC2 hCT heta1 hR1 heta2 hR2
    pk1 (by simp [Slice.length, hpk1, hskl]; omega) (toVector (toByteArray pk1.val) (384 * K.val) 32)
    (fun t ht => by rw [toVector_get _ _ _ _ ht (by simp [hpk1, hskl]; omega)]) limit (by rw [hpkb]; exact hlim)
    m pr (by simp [Slice.length] at hprl ⊢; omega) _ hcoins as ⟨c', hc'⟩
  simp only [types.MlKemCiphertext.as_slice, bind_ok]
  step with kdf_spec K CIPHERTEXT_SIZE kb.to_slice (by simp) ct.value as ⟨o1, ho1⟩
  step with kdf_spec K CIPHERTEXT_SIZE ss (by simp [Slice.length] at hssl ⊢; omega) ct.value as ⟨o2, ho2⟩
  step with compare_select_spec ct.value.to_slice c'.to_slice o2.to_slice o1.to_slice (by simp) (by simp) (by simp)
    as ⟨out, hout⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), bind_zeroize_ok (array_zeroize_ok _ u8_zeroize_ok _), WP.spec_ok]
  -- The crate's intermediate values as the model's bytes.
  have hbs : (back s3).val = m.val ++ hh.val := by
    rw [hback, hs3, hth, show m.to_slice.length = 32 by simp [Slice.length],
      show m.to_slice.val = m.val by simp [Std.Array.to_slice],
      show (constants.SHARED_SECRET_SIZE).val = m.val.length by simp [constants.SHARED_SECRET_SIZE]]
    rw [Bridge.Refine.setSlice!_append _ _ _ (by simp [hhv, hskl])]
    simp [hhv, hskl]
  have hmB : toByteArray m.val = messageOf K.val du.val dv.val
      ((toByteArray sk.value.val).extract 0 (384 * K.val))
      ((toByteArray ct.value.val).extract 0 (K.val * (32 * du.val)))
      ((toByteArray ct.value.val).extract (K.val * (32 * du.val)) (toByteArray ct.value.val).size) := by
    rw [hm, hsk1, toByteArray_take, toByteArray_take, toByteArray_drop, size_toByteArray]
  have hgv : toByteArray g.val = Keccak.sha3Digest512 (toByteArray m.val ++
      (toByteArray sk.value.val).extract (768 * K.val + 32) (768 * K.val + 64)) := by
    rw [hg, show (back s3).to_slice.val = (back s3).val by simp [Std.Array.to_slice], hbs, toByteArray_append, hhv,
      toByteArray_drop_take]
  have hb1 : (back1 s8).val = z.val ++ ct.value.val := by
    have hzl : z.val.length = 32 := by simp [hzv, hskl]
    rw [hback1, hs8, hth2, show z.length = 32 from hzl,
      show ct.value.to_slice.val = ct.value.val by simp [Std.Array.to_slice],
      show (constants.SHARED_SECRET_SIZE).val = z.val.length by simp [constants.SHARED_SECRET_SIZE, hzl]]
    rw [Bridge.Refine.setSlice!_append _ _ _ (by simp [hI])]
    simp [hI]
  have hkbv : toByteArray kb.val = Keccak.shake256 ((toByteArray sk.value.val).extract (768 * K.val + 64)
      (768 * K.val + 96) ++ toByteArray ct.value.val) 32 := by
    rw [hkb, show (back1 s8).to_slice.val = (back1 s8).val by simp [Std.Array.to_slice], hb1, toByteArray_append,
      hzv, toByteArray_drop, hskl]
  have hc'b : toByteArray c'.val = cipherOf K.val du.val dv.val ETA1.val ETA2.val limit
      (((toByteArray sk.value.val).extract (384 * K.val) (768 * K.val + 32)).extract 0 (384 * K.val))
      (toVector ((toByteArray sk.value.val).extract (384 * K.val) (768 * K.val + 32)) (384 * K.val) 32)
      (toVector (Keccak.sha3Digest512 (messageOf K.val du.val dv.val
        ((toByteArray sk.value.val).extract 0 (384 * K.val))
        ((toByteArray ct.value.val).extract 0 (K.val * (32 * du.val)))
        ((toByteArray ct.value.val).extract (K.val * (32 * du.val)) (toByteArray ct.value.val).size) ++
        (toByteArray sk.value.val).extract (768 * K.val + 32) (768 * K.val + 64))) 32 32)
      (messageOf K.val du.val dv.val
        ((toByteArray sk.value.val).extract 0 (384 * K.val))
        ((toByteArray ct.value.val).extract 0 (K.val * (32 * du.val)))
        ((toByteArray ct.value.val).extract (K.val * (32 * du.val)) (toByteArray ct.value.val).size)) := by
    rw [hc', toByteArray_take, hpkb, hgv, hmB]
  unfold decapsOf
  simp only []
  rw [← hc'b, ← hmB, ← hgv, ← hkbv, hout]
  simp only [show ct.value.to_slice.val = ct.value.val by simp [Std.Array.to_slice],
    show c'.to_slice.val = c'.val by simp [Std.Array.to_slice],
    show o1.to_slice.val = o1.val by simp [Std.Array.to_slice],
    show o2.to_slice.val = o2.val by simp [Std.Array.to_slice], toByteArray_inj]
  by_cases hce : ct.value.val = c'.val
  · simp only [hce, ↓reduceIte, ho2, hssv]
    rw [show g.to_slice.val = g.val by simp [Std.Array.to_slice], toByteArray_take]
  · simp only [hce, ↓reduceIte, ho1]
    rw [show kb.to_slice.val = kb.val by simp [Std.Array.to_slice]]

/-! ## Key validation -/

/-- The 12-bit polynomials of the first `384 K` bytes of a key, each coefficient reduced below `q`. -/
theorem deserialize_ring_elements_reduced_out_spec {K : Usize} (hK : K.val ≤ 4) (pk : Slice Std.U8)
    (hpk : pk.length = 384 * K.val) :
    serialize.deserialize_ring_elements_reduced_out K portableOps pk ⦃ r =>
      ∀ p (hp : p < K.val), DecodedVecAt (toByteArray pk.val) K.val p hp (r[p]!) ⦄ := by
  unfold serialize.deserialize_ring_elements_reduced_out
  step with core.array.from_fn.spec_stateless_getElem! K
      (serialize.deserialize_ring_elements_reduced_out.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
        K portableOps) ()
      (fun _ _ => True) (fun i _ => by
        simp only [serialize.deserialize_ring_elements_reduced_out.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement.call_mut]
        step with poly_zero_spec as ⟨z, _⟩) as ⟨s0, _⟩
  exact deserialize_ring_elements_reduced_spec hK pk hpk s0

/-- **`validate_public_key`**: whether `ByteEncode₁₂ (ByteDecode₁₂ (t̂))` gives back the first `384 K`
bytes of the key (FIPS 203, § 7.2). -/
theorem validate_public_key_spec {K : Usize} (hK : K.val ≤ 4) {PUBLIC_KEY_SIZE : Usize}
    (hP : PUBLIC_KEY_SIZE.val = 384 * K.val + 32) (pk : Std.Array Std.U8 PUBLIC_KEY_SIZE) :
    ind_cca.validate_public_key K portableOps pk ⦃ b =>
      b = (byteEncode12Vec (byteDecode12Vec K.val (toByteArray (pk.val.take (384 * K.val)))) ==
        toByteArray (pk.val.take (384 * K.val))) ⦄ := by
  unfold ind_cca.validate_public_key
  step with ranked_bytes_spec K hK as ⟨i, hi⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i⟩ pk.to_slice
    (by simp [hi, hP]) as ⟨s, hs, hsl⟩
  step with deserialize_ring_elements_reduced_out_spec hK s (by rw [hsl]; simp [hi]) as ⟨t, ht⟩
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨i⟩ pk.to_slice
    (by simp [hi, hP]) as ⟨sd, hsd, hsdl⟩
  have hpkl : pk.val.length = 384 * K.val + 32 := by simp [hP]
  have hsv : s.val = pk.val.take (384 * K.val) := by
    rw [hs, List.slice, Nat.sub_zero, List.drop_zero]
    simp [hi, Std.Array.to_slice]
  rw [hsv] at ht
  step with serialize_public_key_spec hK PUBLIC_KEY_SIZE hP t
    (fun p hp => vBound_of_coeffZ _ _ fun n hn =>
      ⟨by linarith [(ht p hp n hn).2.1], by linarith [(ht p hp n hn).2.2]⟩) sd
    (by rw [hsdl]; simp [hi, hP]) as ⟨ser, hser1, hser2⟩
  rw [eq_bytes]
  simp only [WP.spec_ok]
  have hserl : ser.val.length = 384 * K.val + 32 := by simp [hP]
  have hdrop : ser.val.drop (384 * K.val) = pk.val.drop (384 * K.val) := by
    apply List.ext_getElem (by simp [hserl, hpkl])
    intro k h1 h2
    simp only [List.getElem_drop]
    have hk : k < 32 := by simp [hserl] at h1; omega
    have := hser2 k hk
    rw [hsd, List.getElem!_drop, show pk.to_slice.val = pk.val by simp [Std.Array.to_slice], hi,
      getElem!_pos ser.val (384 * K.val + k) (by omega), getElem!_pos pk.val (384 * K.val + k) (by omega)] at this
    exact this
  have hiff : pk = ser ↔ ser.val.take (384 * K.val) = pk.val.take (384 * K.val) := by
    constructor
    · rintro rfl
      rfl
    · intro h
      apply Std.Array.ext
      rw [← List.take_append_drop (384 * K.val) pk.val, ← List.take_append_drop (384 * K.val) ser.val, h, hdrop]
  have henc : toByteArray (ser.val.take (384 * K.val)) =
      byteEncode12Vec (byteDecode12Vec K.val (toByteArray (pk.val.take (384 * K.val)))) := by
    refine encodedVec_eq_get rfl t _ (fun p hp n hn => (ht p hp n hn).1) _ (by simp [hserl]) ?_
    intro p hp k hk j hj
    rw [getElem!_pos (ser.val.take (384 * K.val)) (384 * p + k) (by simp [hserl]; omega), List.getElem_take,
      ← getElem!_pos ser.val (384 * p + k) (by omega)]
    exact hser1 p hp k hk j hj
  rw [← henc]
  by_cases h : ser.val.take (384 * K.val) = pk.val.take (384 * K.val)
  · simp [hiff.mpr h, h]
  · have h' : toByteArray (ser.val.take (384 * K.val)) ≠ toByteArray (pk.val.take (384 * K.val)) :=
      fun e => h (toByteArray_inj.mp e)
    simp [mt hiff.mp h, h']

/-- `==` of a byte array and a byte slice of the same length. -/
theorem eq_bytes_slice {n : Usize} (a : Std.Array Std.U8 n) (b : Slice Std.U8) (h : n.val = b.length) :
    Array.Insts.CoreCmpPartialEqShared0Slice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  have key : ∀ l l' : List Std.U8, l.length = l'.length →
      List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (List.zip l l') = ok (decide (l = l')) := by
    intro l
    induction l with
    | nil => intro l' h; cases l' with
      | nil => simp [pure]
      | cons _ _ => simp at h
    | cons x l ih =>
      intro l' h
      cases l' with
      | nil => simp at h
      | cons y l' =>
        have := ih l' (by simpa using h)
        by_cases hxy : x = y
        · subst hxy
          simp_all [liftFun2]
        · simp_all [pure, liftFun2]
  rw [Array.Insts.CoreCmpPartialEqShared0Slice.eq, ite_eq_left (by simpa using h)]
  exact key a.val b.val (by simpa using h)

/-- **`validate_private_key`**: whether the hash in the key is `H(ek)` (FIPS 203, § 7.3). -/
theorem validate_private_key_spec {K SECRET_KEY_SIZE CIPHERTEXT_SIZE : Usize} (hK : K.val ≤ 4)
    (hSK : SECRET_KEY_SIZE.val = 768 * K.val + 96) (sk : types.MlKemPrivateKey SECRET_KEY_SIZE)
    (ct : types.MlKemCiphertext CIPHERTEXT_SIZE) :
    ind_cca.validate_private_key (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      sk ct ⦃ b => b = (Keccak.sha3Digest256 ((toByteArray sk.value.val).extract (384 * K.val) (768 * K.val + 32)) ==
        (toByteArray sk.value.val).extract (768 * K.val + 32) (768 * K.val + 64)) ⦄ := by
  unfold ind_cca.validate_private_key ind_cca.validate_private_key_only
  have hskl : sk.value.val.length = 768 * K.val + 96 := by simp [hSK]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i, i2⟩ sk.value.to_slice
    (by simp; omega) (by simp [hSK]; omega) as ⟨ek, hek, hekl⟩
  step with H_spec K ek as ⟨t, ht⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i3, i4⟩ sk.value.to_slice
    (by simp; omega) (by simp [hSK]; omega) as ⟨e, he, hel⟩
  rw [eq_bytes_slice t e (by simp [hel]; omega)]
  simp only [WP.spec_ok]
  have hekv : toByteArray ek.val = (toByteArray sk.value.val).extract (384 * K.val) (768 * K.val + 32) := by
    rw [hek, List.slice, show sk.value.to_slice.val = sk.value.val by simp [Std.Array.to_slice],
      toByteArray_drop_take, hi, hi2, hi1]
    congr 1
    omega
  have hev : toByteArray e.val = (toByteArray sk.value.val).extract (768 * K.val + 32) (768 * K.val + 64) := by
    rw [he, List.slice, show sk.value.to_slice.val = sk.value.val by simp [Std.Array.to_slice],
      toByteArray_drop_take, hi3, hi4, hi1]
    congr 1
    omega
  rw [← hekv, ← hev, ← ht]
  by_cases h : t.val = e.val
  · simp [h]
  · have h' : toByteArray t.val ≠ toByteArray e.val := fun x => h (toByteArray_inj.mp x)
    simp [h, h']

end Bridge.MlKem
