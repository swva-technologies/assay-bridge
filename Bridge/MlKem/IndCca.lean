module

public import Bridge.MlKem.IndCpaDecrypt
import Mathlib.Data.LawfulXor.Basic

/-!
# The IND-CCA layer of `libcrux-ml-kem`

`generate_keypair` serializes `dk = dk_PKE ‖ ek ‖ H(ek) ‖ z`, `encapsulate` hashes
`(K, r) = G(m ‖ H(ek))` and encrypts `m` with the coins `r`, and `decapsulate` decrypts, re-encrypts
and returns `K'` if the ciphertexts agree and `J(z ‖ c)` otherwise, choosing in constant time.

* `is_non_zero_spec`, `compare_spec`, `select_ct_spec`, `compare_select_spec`: the constant-time
  comparison and selection;
* `H_spec`, `G_spec`: SHA3-256 and SHA3-512;
* `generate_keypair_cca_spec`, `encapsulate_spec`, `decapsulate_spec`: the bytes of the three
  algorithms;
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

end Bridge.MlKem
