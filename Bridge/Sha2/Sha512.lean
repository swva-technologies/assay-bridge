module

public import Bridge.Sha2.Sha256
public import Bridge.Sha2.Compress512
import Mathlib.Tactic.IntervalCases

/-!
# `libcrux-sha2`'s SHA-512 is VCVio's

The translated `hash_512` sets the initial hash value (`sha512_init`), compresses the full
128-byte blocks of the message (`sha512_update_nblocks`), copies the rest into a zeroed 256-byte
buffer with `0x80` and the length in bits as a 128-bit big-endian number (`sha512_update_last`),
compresses one or two more blocks, and writes the eight words big-endian (`sha512_finish`). Each
step is proved to be the matching step of `sha512Family_eq`, the model read block by block, using
`update_eq64` for one block.

The results are `Bridge.Sha2.sha512_eq` for `libcrux_sha2::sha512` and `Bridge.Sha2.hash512_eq`
for `Sha512::hash`: on every message of fewer than `2 ^ 32` bytes they return VCVio's
`Sha2.sha512`. Longer messages panic in the crate, when their length is converted to a `u32`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms.Sha2

namespace Bridge.Sha2
open Bridge.Refine libcrux_sha2

/-- `sha512_init` writes the model's initial hash value into the state slice. -/
theorem init_eq64 (t : Slice U64) (ht : t.val = List.replicate 8 0#u64) :
    hacl.sha512_init t = ok (encR64 (initRound512 iv512)) := by
  have h := loop_u32 (fun (iter1, hash1) => hacl.sha512_init_loop.body iter1 hash1)
    (fun i => encV64 fun p => if p < i then iv512[p]! else 0) 0 8 (by omega)
    (fun i _ hi => by
      have hx : Array.index_usize hacl.h512 (usz i) = ok (ofUInt64 iv512[i]!) := by
        rw [index_eq _ _ (ofUInt64 0) (by rw [usz_val (by omega)]; simpa using hi),
          usz_val (by omega), h512_val]
        interval_cases i <;> rfl
      simp only [hacl.sha512_init_loop.body, next_u32 hi (by omega), bind_ok, uncurry, lift,
        cast_u32 (show i < 2 ^ 32 by omega), hx]
      obtain ⟨e, back, hs, hb⟩ :=
        split_at_mut_zero (encV64 fun p => if p < i then iv512[p]! else 0)
      simp only [hs, bind_ok, uncurry, update_encV64 _ _ hi]
      rw [hb _ (by simp [encV64])]
      refine congrArg (fun x => ok (cont (_, x))) (encV_congr64 fun p hp => ?_)
      by_cases h : p = i
      · subst h; simp
      · have : p < i ↔ p < i + 1 := by omega
        simp only [h, this, ite_false])
    (by simp [hacl.sha512_init_loop.body, next_u32_done, uncurry])
  have h0 : t = encV64 fun p => if p < 0 then iv512[p]! else 0 := by
    refine eq_from _ ?_
    rw [ht]
    decide
  rw [hacl.sha512_init, hacl.sha512_init_loop, h0]
  refine h.trans (congrArg ok ?_)
  rw [encR_eq64]
  refine encV_congr64 fun p hp => ?_
  interval_cases p <;> rfl

/-- Compressing one more block. -/
theorem absorb512_succ (st : Array UInt64) (l : List UInt8) (j : ℕ) :
    absorb512 st l (j + 1) = block512 (absorb512 st l j) (fun i => l.getD (j * 128 + i) 0) := by
  simp [absorb512, List.range'_1_concat, List.foldl_append]

/-- `sha512_update_nblocks` compresses the full 128-byte blocks of the message. -/
theorem update_nblocks_eq64 (b : Slice U8) (hb : b.val.length < 2 ^ 32) (st : Array UInt64) :
    hacl.sha512_update_nblocks (u32 b.val.length) b (encR64 (initRound512 st)) =
      ok (encR64 (initRound512 (absorb512 st (b.val.map toUInt8) (b.val.length / 128)))) := by
  have h128 : (128#u32 : U32) = u32 128 := rfl
  have hd : (u32 b.val.length / 128#u32 : Result U32) = ok (u32 (b.val.length / 128)) := by
    rw [h128]; exact u32_div hb (by omega) (by omega)
  have h := loop_u32 (fun (iter1, st1) => hacl.sha512_update_nblocks_loop.body b iter1 st1)
    (fun j => encR64 (initRound512 (absorb512 st (b.val.map toUInt8) j))) 0 (b.val.length / 128)
    (by omega)
    (fun j _ hj => by
      have hj' : j * 128 + 128 ≤ b.val.length := by omega
      simp only [hacl.sha512_update_nblocks_loop.body, next_u32 hj (by omega), bind_ok, uncurry,
        lift, h128, core_mul_u32, cast_u32 (show j * 128 < 2 ^ 32 by omega)]
      rw [split_at_eq _ _ (by rw [usz_val (by omega)]; omega)]
      simp only [bind_ok, uncurry]
      rw [update_eq64 _ (by simp [usz_val (show j * 128 < 2 ^ 32 by omega)]; omega)]
      simp only [bind_ok]
      refine congrArg (fun x => ok (cont (_, encR64 (initRound512 x)))) ?_
      rw [absorb512_succ]
      refine block512_congr _ fun i _ => ?_
      rw [bytesOf_drop, usz_val (by omega)])
    (by simp [hacl.sha512_update_nblocks_loop.body, next_u32_done, uncurry])
  rw [hacl.sha512_update_nblocks, libcrux_sha2.core.num.U32.wrapping_div, hd]
  simp only [bind_ok, hacl.sha512_update_nblocks_loop]
  rw [show (0#u32 : U32) = u32 0 from rfl]
  exact h


/-- Writing the sixteen length bytes at the end of the last one or two blocks. -/
theorem setSlice_tail128 {α : Type} (b be : List α) (x z : α) (n B : ℕ) (hb : b.length = n)
    (hbe : be.length = 16) (hnB : n + 17 ≤ B * 128) (hB : B * 128 ≤ 256) :
    (b ++ x :: List.replicate (256 - n - 1) z).setSlice! (B * 128 - 16) be =
      b ++ x :: List.replicate (B * 128 - 17 - n) z ++ be ++ List.replicate (256 - B * 128) z := by
  have hr : List.replicate (256 - n - 1) z =
      List.replicate (B * 128 - 17 - n) z ++ List.replicate (272 - B * 128) z := by
    rw [← List.replicate_add]; congr 1; omega
  have hp : (b ++ x :: List.replicate (B * 128 - 17 - n) z).length = B * 128 - 16 := by
    simp; omega
  rw [hr, ← List.cons_append, ← List.append_assoc, ← hp,
    setSlice!_append _ _ _ (by simp; omega),
    hbe, List.drop_replicate, show 272 - B * 128 - 16 = 256 - B * 128 by omega]

/-- `128` fits in a `usize`. -/
theorem le_usize_max_128 : 128 ≤ Usize.max := by scalar_tac

/-- The last one or two blocks, once the padded buffer holds the tail `T`. -/
theorem last_blocks64 (T : List UInt8) (A : Array U8 256#usize) (B : ℕ) (hB : B = 1 ∨ B = 2)
    (hB' : B = T.length / 128) (st : Array UInt64)
    (hT : A.val.map toUInt8 = T ++ List.replicate (256 - B * 128) 0) (hTl : T.length = B * 128) :
    (do
      let (_, s9) ← core.slice.Slice.split_at A.to_slice 0#usize
      let (l0, l1) ← core.slice.Slice.split_at s9 128#usize
      let hash1 ← hacl.sha512_update l0 (encR64 (initRound512 st))
      let hash2 ← if u32 B > u32 1 then hacl.sha512_update l1 hash1 else ok hash1
      let _ ← Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
        U8.Insts.Libcrux_secretsZeroizationZeroize A
      ok hash2) = ok (encR64 (initRound512 (absorb512 st T (T.length / 128)))) := by
  have hA : A.val.length = 256 := by simp
  have hget : ∀ k < B * 128, (A.val.map toUInt8).getD k 0 = T.getD k 0 := fun k hk => by
    simp only [hT]
    exact List.getD_append _ _ _ _ (by omega)
  simp only [Array.to_slice]
  rw [split_at_eq _ _ (by simp)]
  simp only [bind_ok, uncurry, Slice.from_val, show (0#usize : Usize).val = 0 from rfl,
    List.drop_zero]
  rw [split_at_eq _ _ (by simp [hA])]
  simp only [bind_ok, uncurry, Slice.from_val, show (128#usize : Usize).val = 128 from rfl]
  rw [update_eq64 _ (by simp only [Slice.from_val, List.length_take, hA]; omega)]
  simp only [bind_ok]
  have h1 : absorb512 st T 1 =
      block512 st (bytesOf (Slice.from (A.val.take 128)
        (Nat.le_trans (List.length_take_le _ _) le_usize_max_128))) := by
    rw [absorb512_succ, show absorb512 st T 0 = st from rfl]
    refine block512_congr _ fun i hi => ?_
    rw [bytesOf_from, Nat.zero_mul, Nat.zero_add, ← hget i (by omega)]
    simp [List.getD_eq_getElem?_getD, hi,
      List.getElem?_eq_getElem (show i < A.val.length by omega)]
  rcases hB with hB | hB <;> subst hB
  · have hgt : ¬ (u32 1 > u32 1) := by
      change ¬ (u32 1).val < (u32 1).val
      omega
    simp only [hgt, ite_false, bind_ok]
    rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩), ← hB', h1]
  · have hgt : u32 2 > u32 1 := by
      change (u32 1).val < (u32 2).val
      rw [u32_val (by omega), u32_val (by omega)]; omega
    simp only [hgt, ite_true]
    rw [update_eq64 _ (by simp only [Slice.from_val, List.length_drop, hA]; omega)]
    simp only [bind_ok]
    rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩), ← hB', absorb512_succ st T 1, h1]
    refine congrArg (fun x => ok (encR64 (initRound512 x))) (block512_congr _ fun i hi => ?_)
    rw [bytesOf_from, Nat.one_mul, ← hget (128 + i) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Rust's `u128::to_be_bytes` is the model's 16-byte big-endian encoding. -/
theorem to_be_bytes128_map (x : U128) :
    (core.num.U128.to_be_bytes x).val.map toUInt8 =
      VCVio.Algorithms.Encoding.natToBytesBE x.val 16 := by
  have hlen : x.bv.toLEBytes.length = 16 := by simp [BitVec.toLEBytes_length]
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  have hi : i < 16 := by simpa using h₂
  simp only [core.num.U128.to_be_bytes, Array.from_val, List.map_map, List.getElem_map,
    BitVec.toBEBytes, List.getElem_reverse, VCVio.Algorithms.Encoding.natToBytesBE,
    List.getElem_range]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hb := BitVec.toLEBytes_getElem_testBit x.bv (16 - 1 - i) j (by omega) ⟨hj, by omega⟩
  simp only [Function.comp_apply, hlen]
  change (x.bv.toLEBytes[16 - 1 - i]).getLsbD j = _
  rw [BitVec.getLsbD, ← Byte.testBit, hb]
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD, UInt8.toBitVec_ofNat', BitVec.getLsbD_ofNat]
  simp only [hj, decide_true, Bool.true_and]
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp only [hj, decide_true, Bool.true_and]
  rw [UScalar.bv_toNat]
  congr 1
  omega

/-- The length in bits, as `sha512_update_last` computes it from the length in bytes. -/
theorem shl_len_val {n : ℕ} (h : n < 2 ^ 64) :
    (core.num.U128.wrapping_shl (UScalar.cast .U128 (u64 n)) 3#u32).val = 8 * n := by
  change (core.num.U128.wrapping_shl (UScalar.cast .U128 (u64 n)) 3#u32).bv.toNat = _
  rw [core.num.U128.wrapping_shl_bv_eq]
  change ((BitVec.setWidth _ (u64 n).bv) <<< (3 % 128)).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  rw [UScalar.bv_toNat, u64_val (by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n < 2 ^ 128 by omega)]
  norm_num
  omega

/-- `store128_be` writes the big-endian bytes of a 128-bit number over sixteen bytes. -/
theorem store128_be_eq (t : Slice U8) (ht : t.val.length = 16) (x : U128) :
    libcrux_hacl_rs.lowstar.endianness.store128_be t x =
      ok (Slice.from (core.num.U128.to_be_bytes x).val (by simp; scalar_tac)) := by
  simp only [libcrux_hacl_rs.lowstar.endianness.store128_be]
  rw [index_mut_range _ _ _ (by simp) (by simp [ht])]
  simp only [bind_ok, uncurry, lift]
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice, ht])]
  simp only [bind_ok]
  refine congrArg ok (from_congr _ ?_)
  simp [List.setSlice!, ht]

/-- The last one or two blocks that `sha512_update_last` compresses: the bytes `d` left after
the full blocks, `0x80`, zeros, and the length `tot` in bits as a big-endian 128-bit number. -/
def lastTail512 (d : List UInt8) (tot : ℕ) : List UInt8 :=
  d ++ 0x80 :: List.replicate (padZeros512 d.length) 0 ++
    VCVio.Algorithms.Encoding.natToBytesBE (8 * tot) 16

/-- `sha512_update_last` pads the first `rem` bytes of `b` with the length `tot` and compresses
the one or two blocks. The rest of `b` is not read, and `rem` may be a whole block. -/
theorem update_last_gen64 (tot rem : ℕ) (htot : tot < 2 ^ 64) (hrem : rem ≤ 128)
    (d : List UInt8) (hd : d.length = rem) (b : Slice U8) (hbl' : rem ≤ b.val.length)
    (hbd : (b.val.take rem).map toUInt8 = d) (st : Array UInt64) :
    hacl.sha512_update_last (UScalar.cast .U128 (u64 tot)) (u32 rem) b
        (encR64 (initRound512 st)) =
      ok (encR64 (initRound512 (absorb512 st (lastTail512 d tot)
        ((lastTail512 d tot).length / 128)))) := by
  have hbl : (b.val.take rem).length = rem := by simp; omega
  have hm : rem < 2 ^ 32 := by omega
  simp only [hacl.sha512_update_last, lift, show (16#u32 : U32) = u32 16 from rfl,
    show (1#u32 : U32) = u32 1 from rfl, show (128#u32 : U32) = u32 128 from rfl,
    core_add_u32, bind_ok, libcrux_hacl_rs.fstar.uint128.shift_left]
  obtain ⟨B, hB, hif⟩ : ∃ B, B = (if rem + 17 ≤ 128 then 1 else 2) ∧
      (if u32 (rem + 16 + 1) ≤ u32 128 then ok (u32 1) else ok 2#u32 : Result U32) =
        ok (u32 B) := by
    refine ⟨_, rfl, ?_⟩
    have hc : (u32 (rem + 16 + 1) ≤ u32 128) ↔ rem + 17 ≤ 128 := by
      change (u32 _).val ≤ (u32 128).val ↔ _
      rw [u32_val (by omega), u32_val (by omega)]
    by_cases h : rem + 17 ≤ 128
    · simp [hc.mpr h, h]
    · simp [show ¬ (u32 (rem + 16 + 1) ≤ u32 128) from fun h' => h (hc.mp h'), h]
      rfl
  have hB12 : B = 1 ∨ B = 2 := by rw [hB]; split <;> simp
  rw [hif]
  have hsub : core.num.U32.wrapping_sub (u32 (B * 128)) (u32 16) = u32 (B * 128 - 16) :=
    u32_sub (by omega)
  have eEnd : usz (B * 128 - 16) + usz 16 = ok (usz (B * 128 - 16 + 16)) :=
    usz_add_ok (by omega)
  simp only [bind_ok, Array.to_slice_mut, core_mul_u32, hsub,
    cast_u32 hm, cast_u32 (show B * 128 - 16 < 2 ^ 32 by omega),
    show (16#usize : Usize) = usz 16 from eq_usz rfl, eEnd, uncurry]
  rw [store128_be_eq _ (by simp [Array.to_slice])]
  rw [array_index_mut_range _ _ _ (by simp [usz_val hm]) (by simp [usz_val hm]; omega)]
  rw [index_range _ _ _ (by simp [usz_val hm]) (by simp [usz_val hm]; omega)]
  simp only [bind_ok, uncurry]
  rw [copy_from_slice_eq _ _ _ (by
    simp only [List.slice, Array.repeat_val, usz_val hm, Slice.from_val,
      show (0#usize : Usize).val = 0 from rfl, show (256#usize : Usize).val = 256 from rfl,
      List.drop_zero, List.length_take, List.length_replicate]; omega)]
  simp only [bind_ok]
  rw [Bridge.Refine.update_eq _ _ _ (by simp [usz_val hm]; omega)]
  have hsl : b.val.slice 0 rem = (b.val.take rem).slice 0 rem := by simp [List.slice]
  simp only [bind_ok, Array.from_val, Slice.from_val, Array.repeat_val, usz_val hm,
    show (0#usize : Usize).val = 0 from rfl, show (256#usize : Usize).val = 256 from rfl, hsl,
    setSlice_set_pad (b.val.take rem) 128#u8 0#u8 rem 256 hbl (by omega)]
  have hB16 : B * 128 - 16 + 16 = B * 128 := by omega
  rw [hB16, array_index_mut_range _ _ _ (by simp [usz_val (show B * 128 - 16 < 2 ^ 32 by omega),
    usz_val (show B * 128 < 2 ^ 32 by omega)])
    (by simp [usz_val (show B * 128 < 2 ^ 32 by omega)]; omega)]
  set v := core.num.U128.wrapping_shl (UScalar.cast .U128 (u64 tot)) 3#u32 with hv
  obtain ⟨s6, hs6, he⟩ := array_index_range ((Array.repeat 16#usize 0#u8).from_slice
    (Slice.from (core.num.U128.to_be_bytes v).val (by simp; scalar_tac)))
    0#usize (usz 16) (by simp [usz_val]) (by simp [usz_val])
  rw [he]
  simp only [bind_ok, uncurry]
  have hbe : (core.num.U128.to_be_bytes v).val.length = 16 := by simp
  have hs6' : s6.val = (core.num.U128.to_be_bytes v).val := by
    rw [hs6]
    simp [Array.from_slice, hbe, usz_val]
  have hnB : rem + 17 ≤ B * 128 := by rw [hB]; split <;> omega
  have hB256 : B * 128 ≤ 256 := by omega
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice, hs6',
    usz_val (show B * 128 < 2 ^ 32 by omega),
    usz_val (show B * 128 - 16 < 2 ^ 32 by omega)]; omega)]
  simp only [bind_ok, Array.from_val, hs6', usz_val (show B * 128 - 16 < 2 ^ 32 by omega),
    setSlice_tail128 (b.val.take rem) _ 128#u8 0#u8 _ B hbl hbe hnB hB256]
  have hT : (b.val.take rem ++ 128#u8 :: List.replicate (B * 128 - 17 - rem) 0#u8 ++
      (core.num.U128.to_be_bytes v).val ++
        List.replicate (256 - B * 128) 0#u8).map toUInt8 =
      lastTail512 d tot ++ List.replicate (256 - B * 128) 0 := by
    have hp : B * 128 - 17 - rem = padZeros512 d.length := by
      rw [hB, padZeros512, hd]; split <;> omega
    simp only [List.map_append, List.map_cons, List.map_replicate, hbd, to_be_bytes128_map,
      hv, shl_len_val htot, hp, lastTail512]
    rfl
  have hTl : (lastTail512 d tot).length = B * 128 := by
    have hu : (VCVio.Algorithms.Encoding.natToBytesBE (8 * tot) 16).length = 16 := by simp
    simp only [lastTail512, List.length_append, List.length_cons, List.length_replicate, hu, hd,
      padZeros512, hB]
    split <;> omega
  exact last_blocks64 _ _ B hB12 (by rw [hTl]; omega) st (by rw [Array.from_val]; exact hT) hTl

/-- The tail of the model's padded message is the last blocks of what follows the full blocks. -/
theorem lastTail512_eq (l : List UInt8) :
    lastTail512 (l.drop (l.length / 128 * 128)) l.length = tail512 l := by
  have h1 := Nat.div_add_mod l.length 128
  have hd : (l.drop (l.length / 128 * 128)).length = l.length % 128 := by simp; omega
  have hp : padZeros512 (l.length % 128) = padZeros512 l.length := by
    simp only [padZeros512]
    omega
  rw [lastTail512, tail512, hd, hp]

/-- `sha512_update_last` pads the rest of the message as the model does and compresses the
last one or two blocks. -/
theorem update_last_eq64 (l : List UInt8) (hl : l.length < 2 ^ 32) (b : Slice U8)
    (hb : b.val.map toUInt8 = l.drop (l.length / 128 * 128)) (st : Array UInt64) :
    hacl.sha512_update_last (UScalar.cast .U128 (u64 l.length)) (u32 (l.length % 128)) b
        (encR64 (initRound512 st)) =
      ok (encR64 (initRound512 (absorb512 st (tail512 l) ((tail512 l).length / 128)))) := by
  have hbl : b.val.length = l.length % 128 := by
    rw [← List.length_map (f := toUInt8), hb, List.length_drop]
    have := Nat.div_add_mod l.length 128
    omega
  rw [update_last_gen64 l.length (l.length % 128) (by omega) (by omega)
    (l.drop (l.length / 128 * 128)) (by simp; have := Nat.div_add_mod l.length 128; omega) b
    (by omega)
    (by rw [← hbl, List.take_length, hb]), lastTail512_eq]


/-- `store64_be` writes the big-endian bytes of a word over the first eight bytes of a longer
slice. -/
theorem store64_be_eq' (t : Slice U8) (ht : 8 ≤ t.val.length) (x : U64) :
    libcrux_hacl_rs.lowstar.endianness.store64_be t x =
      ok (Slice.from (t.val.setSlice! 0 (core.num.U64.to_be_bytes x).val) (by simp)) := by
  simp only [libcrux_hacl_rs.lowstar.endianness.store64_be]
  rw [index_mut_range _ _ _ (by simp) (by simpa using ht)]
  simp only [bind_ok, uncurry, lift]
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice]; omega)]
  simp [Array.to_slice]

/-- The big-endian bytes of the words `v 0`, ..., `v (j - 1)`. -/
def beWords64 (v : ℕ → UInt64) (j : ℕ) : List U8 :=
  (List.range j).flatMap fun p => (core.num.U64.to_be_bytes (ofUInt64 (v p))).val

/-- Each word gives eight bytes. -/
theorem length_beWords64 (v : ℕ → UInt64) (j : ℕ) : (beWords64 v j).length = 8 * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [beWords64, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    simp [ih]; omega

/-- The digest buffer after `j` passes of the finishing loop. -/
def finBuf64 (v : ℕ → UInt64) (j : ℕ) : Array U8 64#usize :=
  Array.from (beWords64 v (min j 8) ++ List.replicate (64 - 8 * min j 8) 0#u8)
    (by simp [length_beWords64]; omega)

/-- One pass of the loop of `sha512_finish` writes the next word. -/
theorem finish_body64 (v : ℕ → UInt64) (j : ℕ) (hj : j < 8) :
    hacl.sha512_finish_loop.body (encV64 v) ⟨u32 j, u32 8⟩ (finBuf64 v j) =
      ok (cont (⟨u32 (j + 1), u32 8⟩, finBuf64 v (j + 1))) := by
  have hj4 : (usz (j * 8)).val = j * 8 := usz_val (by omega)
  simp only [hacl.sha512_finish_loop.body, next_u32 hj (by omega), bind_ok, uncurry, lift,
    show (8#u32 : U32) = u32 8 from rfl, core_mul_u32, cast_u32 (show j * 8 < 2 ^ 32 by omega),
    cast_u32 (show j < 2 ^ 32 by omega), index_encV64 _ _ hj]
  obtain ⟨t, ht, he⟩ :=
    array_index_mut_from (finBuf64 v j) (usz (j * 8)) (by rw [hj4]; simp; omega)
  have hl : (beWords64 v j).length = j * 8 := by rw [length_beWords64]; omega
  have hmin : min j 8 = j := by omega
  have hmin' : min (j + 1) 8 = j + 1 := by omega
  rw [he]
  simp only [bind_ok, uncurry]
  have htl : 8 ≤ t.val.length := by
    rw [ht, hj4]; simp [finBuf64, hmin, length_beWords64]; omega
  rw [store64_be_eq' _ htl]
  simp only [bind_ok, Slice.from_val, ht, hj4]
  refine congrArg (fun x => ok (cont (_, x))) (Aeneas.Std.Array.ext _ _ ?_)
  simp only [finBuf64, Array.from_val, hmin, hmin']
  have hbe : (core.num.U64.to_be_bytes (ofUInt64 (v j))).val.length = 8 := by simp
  rw [← hl, List.drop_left, setSlice!_append _ _ _ (by simp)]
  have hr : List.replicate (64 - 8 * j) (0#u8 : U8) =
      List.replicate 8 0#u8 ++ List.replicate (64 - 8 * (j + 1)) 0#u8 := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hr, setSlice!_zero _ _ (by simp [hbe])]
  simp [beWords64, List.range_succ, List.flatMap_append, hbe]

/-- The loop of `sha512_finish` writes the eight words. -/
theorem finish_loop_eq64 (v : ℕ → UInt64) :
    hacl.sha512_finish_loop ⟨u32 0, u32 8⟩ (encV64 v) (Array.repeat 64#usize 0#u8) =
      ok (finBuf64 v 8) := by
  have h := loop_u32 (fun (iter1, hbuf1) => hacl.sha512_finish_loop.body (encV64 v) iter1 hbuf1)
    (finBuf64 v) 0 8 (by omega) (fun j _ hj => finish_body64 v j hj)
    (by simp [hacl.sha512_finish_loop.body, next_u32_done, uncurry])
  have h0 : finBuf64 v 0 = Array.repeat 64#usize 0#u8 := by
    apply Aeneas.Std.Array.ext
    simp [finBuf64, beWords64, Array.repeat_val]
  rw [h0] at h
  exact h

/-- `sha512_finish` writes the big-endian bytes of the eight words to the output. -/
theorem finish_eq64 (v : ℕ → UInt64) (h : Slice U8) (hh : h.val.length = 64) :
    hacl.sha512_finish (encV64 v) h =
      ok (Slice.from (beWords64 v 8) (by simp [length_beWords64]; scalar_tac)) := by
  have hf : (finBuf64 v 8).val = beWords64 v 8 := by simp [finBuf64]
  simp only [hacl.sha512_finish, show ({ start := 0#u32, «end» := 8#u32 } :
    core.ops.range.Range U32) = ⟨u32 0, u32 8⟩ from rfl, finish_loop_eq64, bind_ok]
  rw [index_mut_range _ _ _ (by simp) (by simp [hh])]
  obtain ⟨s1, hs1, he⟩ := array_index_from (finBuf64 v 8) 0#usize (by simp)
  simp only [bind_ok, uncurry, he]
  rw [index_range _ _ _ (by simp) (by simp [hs1, hf, length_beWords64])]
  simp only [bind_ok]
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice, hs1, hf, length_beWords64, hh])]
  simp only [bind_ok]
  rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩)]
  refine congrArg ok (from_congr _ ?_)
  simp [List.slice, hs1, hf, length_beWords64, List.setSlice!, hh]
  rw [List.take_of_length_le (by simp [length_beWords64]),
    List.take_of_length_le (by simp [length_beWords64])]

/-- The bytes of the state are the model's `stateBytes64`. -/
theorem beWords64_map (st : Array UInt64) :
    (beWords64 (regs64 (initRound512 st)) 8).map toUInt8 = (stateBytes64 st).data.toList := by
  simp only [beWords64, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_singleton, List.map_append, to_be_bytes_map]
  simp [regs64, initRound512, stateBytes64, u64be, List.ofFn_succ]
  and_intros <;> rfl

/-- The model's SHA-512 state after the message `l`, before the digest is written. -/
def finalState512 (init : Array UInt64) (l : List UInt8) : Array UInt64 :=
  absorb512 (absorb512 init l (l.length / 128)) (tail512 l) ((tail512 l).length / 128)

/-- `hash_512` writes the bytes of the model's final state. -/
theorem hash_512_eq (output input : Slice U8) (ho : output.val.length = 64)
    (hi : input.val.length < 2 ^ 32) :
    hacl.hash_512 output input (u32 input.val.length) =
      ok (Slice.from
        (beWords64 (regs64 (initRound512 (finalState512 iv512 (input.val.map toUInt8)))) 8)
        (by simp [length_beWords64]; scalar_tac)) := by
  have h8 : (encR64 (initRound512 iv512)).val.length = 8 := by simp [encR64, encL64]
  simp only [hacl.hash_512, lift, Array.to_slice_mut, bind_ok, uncurry,
    libcrux_hacl_rs.fstar.uint128.uint64_to_uint128]
  rw [init_eq64 _ (by simp [Array.to_slice, Array.repeat_val])]
  simp only [bind_ok]
  have hl : (input.val.map toUInt8).length = input.val.length := List.length_map _
  have hr : core.num.U32.wrapping_rem (u32 input.val.length) 128#u32 =
      ok (u32 (input.val.length % 128)) := by
    rw [show (128#u32 : U32) = u32 128 from rfl]; exact rem_u32 hi (by omega) (by omega)
  have hsub : core.num.U32.wrapping_sub (u32 input.val.length) (u32 (input.val.length % 128)) =
      u32 (input.val.length / 128 * 128) := by
    rw [show input.val.length / 128 * 128 = input.val.length - input.val.length % 128 by
      have := Nat.div_add_mod input.val.length 128; omega]
    exact u32_sub (Nat.mod_le _ _)
  rw [hr, to_slice_from_slice _ _ h8]
  simp only [bind_ok]
  rw [update_nblocks_eq64 _ hi]
  simp only [bind_ok, hsub, cast_u32 (show input.val.length / 128 * 128 < 2 ^ 32 by omega),
    cast_u32_u64 hi]
  rw [split_at_eq _ _ (by rw [usz_val (by omega)]; omega)]
  simp only [bind_ok, uncurry]
  have hs3 : (encR64 (initRound512 (absorb512 iv512 (input.val.map toUInt8)
      (input.val.length / 128)))).val.length = 8 := by simp [encR64, encL64]
  rw [to_slice_from_slice _ _ hs3]
  have hu := update_last_eq64 (input.val.map toUInt8) (by rw [hl]; exact hi)
    (Slice.from (input.val.drop (usz (input.val.length / 128 * 128)).val) (by simp; scalar_tac))
    (by rw [Slice.from_val, usz_val (by omega), List.map_drop, hl])
    (absorb512 iv512 (input.val.map toUInt8) (input.val.length / 128))
  rw [hl] at hu
  rw [hu]
  simp only [bind_ok]
  have hs6 :
      (encR64 (initRound512 (finalState512 iv512 (input.val.map toUInt8)))).val.length = 8 := by
    simp [encR64, encL64]
  rw [show absorb512 (absorb512 iv512 (input.val.map toUInt8) (input.val.length / 128))
    (tail512 (input.val.map toUInt8)) ((tail512 (input.val.map toUInt8)).length / 128) =
    finalState512 iv512 (input.val.map toUInt8) by rw [finalState512, hl],
    to_slice_from_slice _ _ hs6, encR_eq64,
    finish_eq64 _ _ ho]
  simp only [bind_ok]
  rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩)]

/-- The bytes of the final state are the model's SHA-512 digest. -/
theorem digest512 (l : List UInt8) :
    (beWords64 (regs64 (initRound512 (finalState512 iv512 l))) 8).map toUInt8 =
      (sha512 ⟨l.toArray⟩).data.toList := by
  rw [beWords64_map, sha512, sha512Family_eq, ← stateBytes64_size, ByteArray.extract_zero_size]
  rfl

/-- `Sha512::hash` checks that the length fits in a `u32` and calls `hash_512`. -/
theorem digest64_hash (digest payload : Slice U8) (hd : digest.val.length = 64)
    (hp : payload.val.length < 2 ^ 32) :
    impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.hash digest payload =
      hacl.hash_512 digest payload (u32 payload.val.length) := by
  simp only [impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.hash]
  rw [massert_of (show Slice.len digest = 64#usize from
    UScalar.eq_of_val_eq (by simpa using hd))]
  simp only [bind_ok]
  rw [try_from_usize (n := payload.val.length) (by simp) hp]
  simp only [bind_ok, core.result.Result.unwrap]

/-- **`Sha512::hash` of `libcrux-sha2` is VCVio's SHA-512**, on every message under 4 GiB. -/
theorem hash512_eq (digest payload : Slice U8) (hd : digest.val.length = 64)
    (hp : payload.val.length < 2 ^ 32) :
    ∃ d : Slice U8, impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.hash digest payload = ok d ∧
      toByteArray d.val = sha512 (toByteArray payload.val) := by
  rw [digest64_hash _ _ hd hp, hash_512_eq digest payload hd hp]
  refine ⟨_, rfl, ?_⟩
  apply ByteArray.ext
  simp only [toByteArray, Slice.from_val]
  rw [digest512]

/-- **`sha512` of `libcrux-sha2` is VCVio's SHA-512**, on every message under 4 GiB. -/
theorem sha512_eq (payload : Slice U8) (hp : payload.val.length < 2 ^ 32) :
    ∃ d : Array U8 64#usize, impl_hacl.sha512 payload = ok d ∧
      toByteArray d.val = sha512 (toByteArray payload.val) := by
  simp only [impl_hacl.sha512, lift, Array.to_slice_mut, bind_ok, uncurry]
  rw [digest64_hash _ _ (by simp [Array.to_slice]) hp,
    hash_512_eq _ _ (by simp [Array.to_slice]) hp]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_⟩
  apply ByteArray.ext
  simp only [toByteArray]
  rw [show (Array.from_slice (Array.repeat 64#usize 0#u8) (Slice.from (beWords64 (regs64
    (initRound512 (finalState512 iv512 (payload.val.map toUInt8)))) 8)
      (by simp [length_beWords64]; scalar_tac))).val =
    beWords64 (regs64 (initRound512 (finalState512 iv512 (payload.val.map toUInt8)))) 8 by
      simp [Array.from_slice, length_beWords64], digest512]


end Bridge.Sha2
