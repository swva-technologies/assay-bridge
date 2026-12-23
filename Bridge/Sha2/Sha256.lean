module

public import Bridge.Sha2.ShaNi
import Mathlib.Tactic.IntervalCases

/-!
# `libcrux-sha2`'s SHA-256 is VCVio's

The translated `hash_256` sets the initial hash value (`sha256_init`), compresses the full blocks
of the message (`sha256_update_nblocks`), copies the rest into a zeroed 128-byte buffer with
`0x80` and the length in bits (`sha256_update_last`), compresses one or two more blocks, and
writes the eight words big-endian (`sha256_finish`). Each step is proved to be the matching step
of `sha256Family_eq`, the model read block by block, using `update_eq` for one block.

The results are `Bridge.Sha2.sha256_eq` for `libcrux_sha2::sha256` and `Bridge.Sha2.hash256_eq`
for `Sha256::hash`: on every message of fewer than `2 ^ 32` bytes they return VCVio's
`Sha2.sha256`. Longer messages panic in the crate, when their length is converted to a `u32`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms.Sha2

namespace Bridge.Sha2
open Bridge.Refine libcrux_sha2

/-- `sha256_init` writes the model's initial hash value into the state slice. -/
theorem init_eq (t : Slice U32) (ht : t.val = List.replicate 8 0#u32) :
    hacl.sha256_init t = ok (encR (initRound iv)) := by
  have h := loop_u32 (fun (iter1, hash1) => hacl.sha256_init_loop.body iter1 hash1)
    (fun i => encV fun p => if p < i then iv[p]! else 0) 0 8 (by omega)
    (fun i _ hi => by
      have hx : Array.index_usize hacl.h256 (usz i) = ok (ofUInt32 iv[i]!) := by
        rw [index_eq _ _ (ofUInt32 0) (by rw [usz_val (by omega)]; simpa using hi),
          usz_val (by omega), h256_val]
        interval_cases i <;> rfl
      simp only [hacl.sha256_init_loop.body, next_u32 hi (by omega), bind_ok, uncurry, lift,
        cast_u32 (show i < 2 ^ 32 by omega), hx]
      obtain ⟨e, back, hs, hb⟩ := split_at_mut_zero (encV fun p => if p < i then iv[p]! else 0)
      simp only [hs, bind_ok, uncurry, update_encV _ _ hi]
      rw [hb _ (by simp [encV])]
      refine congrArg (fun x => ok (cont (_, x))) (encV_congr fun p hp => ?_)
      by_cases h : p = i
      · subst h; simp
      · have : p < i ↔ p < i + 1 := by omega
        simp only [h, this, ite_false])
    (by simp [hacl.sha256_init_loop.body, next_u32_done, uncurry])
  have h0 : t = encV fun p => if p < 0 then iv[p]! else 0 := by
    refine eq_from _ ?_
    rw [ht]
    decide
  rw [hacl.sha256_init, hacl.sha256_init_loop, h0]
  refine h.trans (congrArg ok ?_)
  rw [encR_eq]
  refine encV_congr fun p hp => ?_
  interval_cases p <;> rfl

/-- `split_at` inside the bounds. -/
theorem split_at_eq {α : Type} (s : Slice α) (a : Usize) (ha : a.val ≤ s.val.length) :
    core.slice.Slice.split_at s a = ok (Slice.from (s.val.take a.val) (by simp),
      Slice.from (s.val.drop a.val) (by simp; scalar_tac)) := by
  have h : a ≤ s.length := by simpa using ha
  simp only [core.slice.Slice.split_at, h, _root_.dite_true, List.splitAt_eq]

/-- The bytes of a suffix of a slice. -/
theorem bytesOf_drop (b : Slice U8) (d : ℕ) (hd) (i : ℕ) :
    bytesOf (Slice.from (b.val.drop d) hd) i = (b.val.map toUInt8).getD (d + i) 0 := by
  simp only [bytesOf, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show (0 : UInt8) = toUInt8 0#u8 from rfl, List.getElem?_map]
  cases (b.val)[d + i]? <;> rfl

/-- Compressing one more block. -/
theorem absorb256_succ (st : Array UInt32) (l : List UInt8) (j : ℕ) :
    absorb256 st l (j + 1) = block256 (absorb256 st l j) (fun i => l.getD (j * 64 + i) 0) := by
  simp [absorb256, List.range'_1_concat, List.foldl_append]

/-- `sha256_update_nblocks` compresses the full 64-byte blocks of the message. -/
theorem update_nblocks_eq (b : Slice U8) (hb : b.val.length < 2 ^ 32) (st : Array UInt32) :
    hacl.sha256_update_nblocks (u32 b.val.length) b (encR (initRound st)) =
      ok (encR (initRound (absorb256 st (b.val.map toUInt8) (b.val.length / 64)))) := by
  have h64 : (64#u32 : U32) = u32 64 := rfl
  have hd : (u32 b.val.length / 64#u32 : Result U32) = ok (u32 (b.val.length / 64)) := by
    rw [h64]; exact u32_div hb (by omega) (by omega)
  have h := loop_u32 (fun (iter1, st1) => hacl.sha256_update_nblocks_loop.body b iter1 st1)
    (fun j => encR (initRound (absorb256 st (b.val.map toUInt8) j))) 0 (b.val.length / 64)
    (by omega)
    (fun j _ hj => by
      have hj' : j * 64 + 64 ≤ b.val.length := by omega
      simp only [hacl.sha256_update_nblocks_loop.body, next_u32 hj (by omega), bind_ok, uncurry,
        lift, h64, core_mul_u32, cast_u32 (show j * 64 < 2 ^ 32 by omega)]
      rw [split_at_eq _ _ (by rw [usz_val (by omega)]; omega)]
      simp only [bind_ok, uncurry]
      rw [update_eq _ (by simp [usz_val (show j * 64 < 2 ^ 32 by omega)]; omega)]
      simp only [bind_ok]
      refine congrArg (fun x => ok (cont (_, encR (initRound x)))) ?_
      rw [absorb256_succ]
      refine block256_congr _ fun i _ => ?_
      rw [bytesOf_drop, usz_val (by omega)])
    (by simp [hacl.sha256_update_nblocks_loop.body, next_u32_done, uncurry])
  rw [hacl.sha256_update_nblocks, libcrux_sha2.core.num.U32.wrapping_div, hd]
  simp only [bind_ok, hacl.sha256_update_nblocks_loop]
  rw [show (0#u32 : U32) = u32 0 from rfl]
  exact h

/-- Rust's `u64::to_be_bytes` is the model's `u64be`. -/
theorem to_be_bytes_map (x : UInt64) :
    (core.num.U64.to_be_bytes (ofUInt64 x)).val.map toUInt8 = (u64be x).data.toList := by
  have h : (core.num.U64.to_be_bytes (ofUInt64 x)).val =
      (core.num.U64.to_le_bytes (ofUInt64 x)).val.reverse := by
    simp [core.num.U64.to_be_bytes, core.num.U64.to_le_bytes, BitVec.toBEBytes]
  rw [h, to_le_bytes_val]
  have hb : ∀ i, i < 8 → leByte x i = (x >>> (i * 8).toUInt64).toUInt8 := fun i hi => by
    apply UInt8.toNat_inj.mp
    simp only [leByte, UInt64.toNat_toUInt8, UInt64.toNat_and]
    simp only [UInt64.toNat_shiftRight, UInt64.reduceToNat]
    rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
  simp only [List.map_reverse, List.map_map, u64be]
  simp [List.range_succ, Function.comp_def, hb]

/-- `store64_be` writes the big-endian bytes of a word over the first eight bytes. -/
theorem store64_be_eq (t : Slice U8) (ht : t.val.length = 8) (x : U64) :
    libcrux_hacl_rs.lowstar.endianness.store64_be t x =
      ok (Slice.from (core.num.U64.to_be_bytes x).val (by simp; scalar_tac)) := by
  simp only [libcrux_hacl_rs.lowstar.endianness.store64_be]
  rw [index_mut_range _ _ _ (by simp) (by simp [ht])]
  simp only [bind_ok, uncurry, lift]
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice, ht])]
  simp only [bind_ok]
  refine congrArg ok (from_congr _ ?_)
  simp [List.setSlice!, ht]

/-- Copying `b` to the start of a zero buffer and writing `x` after it. -/
theorem setSlice_set_pad {α : Type} (b : List α) (x z : α) (n m : ℕ) (hb : b.length = n)
    (hm : n < m) :
    ((List.replicate m z).setSlice! 0 (b.slice 0 n)).set n x =
      b ++ x :: List.replicate (m - n - 1) z := by
  have hs : b.slice 0 n = b := by simp [List.slice, ← hb]
  have hr : List.replicate m z = List.replicate n z ++ List.replicate (m - n) z := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hs, hr, show (0 : ℕ) = ([] : List α).length from rfl,
    ← List.nil_append (List.replicate n z ++ _),
    setSlice!_append _ _ _ (by simp; omega)]
  have hr' : List.replicate (m - n) z = z :: List.replicate (m - n - 1) z := by
    rw [← List.replicate_succ]; congr 1; omega
  simp only [List.nil_append, List.drop_append, List.length_replicate, hb, Nat.sub_self,
    List.drop_replicate, List.replicate_zero, Nat.sub_zero]
  rw [hr', ← hb, List.set_append_right _ _ (by omega)]
  simp

/-- Writing the eight length bytes at the end of the last one or two blocks. -/
theorem setSlice_tail {α : Type} (b be : List α) (x z : α) (n B : ℕ) (hb : b.length = n)
    (hbe : be.length = 8) (hnB : n + 9 ≤ B * 64) (hB : B * 64 ≤ 128) :
    (b ++ x :: List.replicate (128 - n - 1) z).setSlice! (B * 64 - 8) be =
      b ++ x :: List.replicate (B * 64 - 9 - n) z ++ be ++ List.replicate (128 - B * 64) z := by
  have hr : List.replicate (128 - n - 1) z =
      List.replicate (B * 64 - 9 - n) z ++ List.replicate (136 - B * 64) z := by
    rw [← List.replicate_add]; congr 1; omega
  have hp : (b ++ x :: List.replicate (B * 64 - 9 - n) z).length = B * 64 - 8 := by
    simp; omega
  rw [hr, ← List.cons_append, ← List.append_assoc, ← hp,
    setSlice!_append _ _ _ (by simp; omega),
    hbe, List.drop_replicate, show 136 - B * 64 - 8 = 128 - B * 64 by omega]

/-- The bytes of a slice built from a list. -/
theorem bytesOf_from (L : List U8) (h) (i : ℕ) :
    bytesOf (Slice.from L h) i = (L.map toUInt8).getD i 0 := by
  simp only [bytesOf, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> rfl

/-- `64` fits in a `usize`. -/
theorem le_usize_max_64 : 64 ≤ Usize.max := by scalar_tac

/-- The last one or two blocks, once the padded buffer holds the tail `T`. -/
theorem last_blocks (T : List UInt8) (A : Array U8 128#usize) (B : ℕ) (hB : B = 1 ∨ B = 2)
    (hB' : B = T.length / 64) (st : Array UInt32)
    (hT : A.val.map toUInt8 = T ++ List.replicate (128 - B * 64) 0) (hTl : T.length = B * 64) :
    (do
      let (_, s9) ← core.slice.Slice.split_at A.to_slice 0#usize
      let (l0, l1) ← core.slice.Slice.split_at s9 64#usize
      let hash1 ← hacl.sha256_update l0 (encR (initRound st))
      let hash2 ← if u32 B > u32 1 then hacl.sha256_update l1 hash1 else ok hash1
      let _ ← Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
        U8.Insts.Libcrux_secretsZeroizationZeroize A
      ok hash2) = ok (encR (initRound (absorb256 st T (T.length / 64)))) := by
  have hA : A.val.length = 128 := by simp
  have hget : ∀ k < B * 64, (A.val.map toUInt8).getD k 0 = T.getD k 0 := fun k hk => by
    simp only [hT]
    exact List.getD_append _ _ _ _ (by omega)
  simp only [Array.to_slice]
  rw [split_at_eq _ _ (by simp)]
  simp only [bind_ok, uncurry, Slice.from_val, show (0#usize : Usize).val = 0 from rfl,
    List.drop_zero]
  rw [split_at_eq _ _ (by simp [hA])]
  simp only [bind_ok, uncurry, Slice.from_val, show (64#usize : Usize).val = 64 from rfl]
  rw [update_eq _ (by simp only [Slice.from_val, List.length_take, hA]; omega)]
  simp only [bind_ok]
  have h1 : absorb256 st T 1 =
      block256 st (bytesOf (Slice.from (A.val.take 64)
        (Nat.le_trans (List.length_take_le _ _) le_usize_max_64))) := by
    rw [absorb256_succ, show absorb256 st T 0 = st from rfl]
    refine block256_congr _ fun i hi => ?_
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
    rw [update_eq _ (by simp only [Slice.from_val, List.length_drop, hA]; omega)]
    simp only [bind_ok]
    rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩), ← hB', absorb256_succ st T 1, h1]
    refine congrArg (fun x => ok (encR (initRound x))) (block256_congr _ fun i hi => ?_)
    rw [bytesOf_from, Nat.one_mul, ← hget (64 + i) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- `u64::wrapping_shl` is Aeneas's `wrapping_shl`. -/
theorem core_shl_u64 (x : U64) (s : U32) :
    core.num.U64.wrapping_shl x s = Std.U64.wrapping_shl x s := by
  apply UScalar.eq_of_val_eq
  change (core.num.U64.wrapping_shl x s).bv.toNat = (Std.U64.wrapping_shl x s).bv.toNat
  rw [core.num.U64.wrapping_shl_bv_eq, Std.U64.wrapping_shl_bv_eq]

/-- The last one or two blocks that `sha256_update_last` compresses: the bytes `d` left after
the full blocks, `0x80`, zeros, and the length `tot` in bits as a big-endian 64-bit word. -/
def lastTail256 (d : List UInt8) (tot : ℕ) : List UInt8 :=
  d ++ 0x80 :: List.replicate (padZeros256 d.length) 0 ++ (u64be (tot.toUInt64 * 8)).data.toList

/-- `sha256_update_last` pads the first `rem` bytes of `b` with the length `tot` and compresses
the one or two blocks. The rest of `b` is not read, and `rem` may be a whole block. -/
theorem update_last_gen (tot rem : ℕ) (htot : tot < 2 ^ 61) (hrem : rem ≤ 64) (d : List UInt8)
    (hd : d.length = rem) (b : Slice U8) (hbl : rem ≤ b.val.length)
    (hbd : (b.val.take rem).map toUInt8 = d) (st : Array UInt32) :
    hacl.sha256_update_last (u64 tot) (u32 rem) b (encR (initRound st)) =
      ok (encR (initRound (absorb256 st (lastTail256 d tot)
        ((lastTail256 d tot).length / 64)))) := by
  have hbt : (b.val.take rem).length = rem := by simp; omega
  simp only [hacl.sha256_update_last, lift, show (8#u32 : U32) = u32 8 from rfl,
    show (1#u32 : U32) = u32 1 from rfl, show (64#u32 : U32) = u32 64 from rfl,
    show (3#u32 : U32) = u32 3 from rfl, core_add_u32, bind_ok]
  obtain ⟨B, hB, hif⟩ : ∃ B, B = (if rem + 9 ≤ 64 then 1 else 2) ∧
      (if u32 (rem + 8 + 1) ≤ u32 64 then ok (u32 1) else ok 2#u32 : Result U32) =
        ok (u32 B) := by
    refine ⟨_, rfl, ?_⟩
    have hc : (u32 (rem + 8 + 1) ≤ u32 64) ↔ rem + 9 ≤ 64 := by
      change (u32 _).val ≤ (u32 64).val ↔ _
      rw [u32_val (by omega), u32_val (by omega)]
    by_cases h : rem + 9 ≤ 64
    · simp [hc.mpr h, h]
    · simp [show ¬ (u32 (rem + 8 + 1) ≤ u32 64) from fun h' => h (hc.mp h'), h]; rfl
  have hB12 : B = 1 ∨ B = 2 := by rw [hB]; split <;> simp
  rw [hif]
  have hshl : core.num.U64.wrapping_shl (u64 tot) (u32 3) = u64 (tot * 8) := by
    rw [core_shl_u64]; exact u64_shl _ (by omega)
  have hsub : core.num.U32.wrapping_sub (u32 (B * 64)) (u32 8) = u32 (B * 64 - 8) :=
    u32_sub (by omega)
  have hr32 : rem < 2 ^ 32 := by omega
  have eEnd : usz (B * 64 - 8) + usz 8 = ok (usz (B * 64 - 8 + 8)) :=
    usz_add_ok (by omega)
  simp only [bind_ok, Array.to_slice_mut, core_mul_u32, hshl, hsub,
    cast_u32 hr32, cast_u32 (show B * 64 - 8 < 2 ^ 32 by omega),
    show (8#usize : Usize) = usz 8 from eq_usz rfl, eEnd, uncurry]
  rw [store64_be_eq _ (by simp [Array.to_slice])]
  rw [array_index_mut_range _ _ _ (by simp [usz_val hr32]) (by simp [usz_val hr32]; omega)]
  rw [index_range _ _ _ (by simp [usz_val hr32]) (by simp [usz_val hr32]; omega)]
  simp only [bind_ok, uncurry]
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice, Array.repeat_val, usz_val hr32]; omega)]
  simp only [bind_ok]
  rw [Bridge.Refine.update_eq _ _ _ (by simp [usz_val hr32]; omega)]
  have hsl : b.val.slice 0 rem = (b.val.take rem).slice 0 rem := by simp [List.slice]
  simp only [bind_ok, Array.from_val, Slice.from_val, Array.repeat_val, usz_val hr32,
    show (0#usize : Usize).val = 0 from rfl, show (128#usize : Usize).val = 128 from rfl, hsl,
    setSlice_set_pad (b.val.take rem) 128#u8 0#u8 rem 128 hbt (by omega)]
  have hB8 : B * 64 - 8 + 8 = B * 64 := by omega
  rw [hB8, array_index_mut_range _ _ _ (by simp [usz_val (show B * 64 - 8 < 2 ^ 32 by omega),
    usz_val (show B * 64 < 2 ^ 32 by omega)])
    (by simp [usz_val (show B * 64 < 2 ^ 32 by omega)]; omega)]
  obtain ⟨s6, hs6, he⟩ := array_index_range ((Array.repeat 8#usize 0#u8).from_slice
    (Slice.from (core.num.U64.to_be_bytes (u64 (tot * 8))).val (by simp; scalar_tac)))
    0#usize (usz 8) (by simp [usz_val]) (by simp [usz_val])
  rw [he]
  simp only [bind_ok, uncurry]
  have hbe : (core.num.U64.to_be_bytes (u64 (tot * 8))).val.length = 8 := by simp
  have hs6' : s6.val = (core.num.U64.to_be_bytes (u64 (tot * 8))).val := by
    rw [hs6]
    simp [Array.from_slice, hbe, usz_val]
  have hnB : rem + 9 ≤ B * 64 := by rw [hB]; split <;> omega
  have hB128 : B * 64 ≤ 128 := by omega
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice, hs6', usz_val (show B * 64 < 2 ^ 32 by omega),
    usz_val (show B * 64 - 8 < 2 ^ 32 by omega)]; omega)]
  simp only [bind_ok, Array.from_val, hs6', usz_val (show B * 64 - 8 < 2 ^ 32 by omega),
    setSlice_tail (b.val.take rem) _ 128#u8 0#u8 _ B hbt hbe hnB hB128]
  have hT : (b.val.take rem ++ 128#u8 :: List.replicate (B * 64 - 9 - rem) 0#u8 ++
      (core.num.U64.to_be_bytes (u64 (tot * 8))).val ++
        List.replicate (128 - B * 64) 0#u8).map toUInt8 =
      lastTail256 d tot ++ List.replicate (128 - B * 64) 0 := by
    have hu : u64 (tot * 8) = ofUInt64 (tot.toUInt64 * 8) := by
      apply UScalar.eq_of_val_eq
      rw [u64_val (by omega)]
      change _ = (tot.toUInt64 * 8).toNat
      simp
      omega
    have hp : B * 64 - 9 - rem = padZeros256 d.length := by
      rw [hB, padZeros256, hd]; split <;> omega
    simp only [List.map_append, List.map_cons, List.map_replicate, hbd, hu, to_be_bytes_map, hp,
      lastTail256]
    rfl
  have hTl : (lastTail256 d tot).length = B * 64 := by
    have hu : (u64be (tot.toUInt64 * 8)).data.toList.length = 8 := by simp [u64be]
    simp only [lastTail256, List.length_append, List.length_cons, List.length_replicate, hu, hd,
      padZeros256, hB]
    split <;> omega
  exact last_blocks _ _ B hB12 (by rw [hTl]; omega) st (by rw [Array.from_val]; exact hT) hTl

/-- The tail of the model's padded message is the last blocks of what follows the full blocks. -/
theorem lastTail256_eq (l : List UInt8) :
    lastTail256 (l.drop (l.length / 64 * 64)) l.length = tail256 l := by
  have h1 := Nat.div_add_mod l.length 64
  have hd : (l.drop (l.length / 64 * 64)).length = l.length % 64 := by simp; omega
  have hp : padZeros256 (l.length % 64) = padZeros256 l.length := by
    simp only [padZeros256]
    omega
  rw [lastTail256, tail256, hd, hp]

/-- `sha256_update_last` pads the rest of the message as the model does and compresses the
last one or two blocks. -/
theorem update_last_eq (l : List UInt8) (hl : l.length < 2 ^ 32) (b : Slice U8)
    (hb : b.val.map toUInt8 = l.drop (l.length / 64 * 64)) (st : Array UInt32) :
    hacl.sha256_update_last (u64 l.length) (u32 (l.length % 64)) b (encR (initRound st)) =
      ok (encR (initRound (absorb256 st (tail256 l) ((tail256 l).length / 64)))) := by
  have hbl : b.val.length = l.length % 64 := by
    rw [← List.length_map (f := toUInt8), hb, List.length_drop]
    have := Nat.div_add_mod l.length 64
    omega
  rw [update_last_gen l.length (l.length % 64) (by omega) (by omega)
    (l.drop (l.length / 64 * 64)) (by simp; have := Nat.div_add_mod l.length 64; omega) b
    (by omega)
    (by rw [← hbl, List.take_length, hb]), lastTail256_eq]

/-- Rust's `u32::to_be_bytes` is the model's `u32be`. -/
theorem to_be_bytes32_map (x : UInt32) :
    (core.num.U32.to_be_bytes (ofUInt32 x)).val.map toUInt8 = (u32be x).data.toList := by
  have hlen : (x.toBitVec.toLEBytes).length = 4 := by simp [BitVec.toLEBytes_length]
  apply List.ext_getElem
  · simp [u32be]
  intro i h₁ h₂
  have hi : i < 4 := by simpa [u32be] using h₂
  simp only [core.num.U32.to_be_bytes, Array.from_val, List.map_map, List.getElem_map,
    BitVec.toBEBytes, List.getElem_reverse]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj' : j < 8 := hj
  have hb := BitVec.toLEBytes_getElem_testBit (ofUInt32 x).bv (4 - 1 - i) j (by
    change _ < (x.toBitVec.toLEBytes).length; omega) ⟨hj', by omega⟩
  have hl' : (ofUInt32 x).bv.toLEBytes.length = 4 := hlen
  simp only [Function.comp_apply, hl']
  change ((ofUInt32 x).bv.toLEBytes[4 - 1 - i]).getLsbD j = _
  rw [BitVec.getLsbD, ← Byte.testBit, hb]
  change x.toBitVec[8 * (4 - 1 - i) + j] = _
  interval_cases i <;> interval_cases j <;> simp [u32be, BitVec.getLsbD_eq_getElem]

/-- `store32_be` writes the big-endian bytes of a word over the first four bytes. -/
theorem store32_be_eq (t : Slice U8) (ht : 4 ≤ t.val.length) (x : U32) :
    libcrux_hacl_rs.lowstar.endianness.store32_be t x =
      ok (Slice.from (t.val.setSlice! 0 (core.num.U32.to_be_bytes x).val) (by simp)) := by
  simp only [libcrux_hacl_rs.lowstar.endianness.store32_be]
  rw [index_mut_range _ _ _ (by simp) (by simpa using ht)]
  simp only [bind_ok, uncurry, lift]
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice]; omega)]
  simp [Array.to_slice]

/-- Writing `x` at the start of a list. -/
theorem setSlice!_zero {α : Type} (q x : List α) (h : x.length ≤ q.length) :
    q.setSlice! 0 x = x ++ q.drop x.length := by
  simpa using setSlice!_append [] q x h

/-- The big-endian bytes of the words `v 0`, ..., `v (j - 1)`. -/
def beWords (v : ℕ → UInt32) (j : ℕ) : List U8 :=
  (List.range j).flatMap fun p => (core.num.U32.to_be_bytes (ofUInt32 (v p))).val

/-- Each word gives four bytes. -/
theorem length_beWords (v : ℕ → UInt32) (j : ℕ) : (beWords v j).length = 4 * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [beWords, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    simp [ih]; omega

/-- The digest buffer after `j` passes of the finishing loop. -/
def finBuf (v : ℕ → UInt32) (j : ℕ) : Array U8 32#usize :=
  Array.from (beWords v (min j 8) ++ List.replicate (32 - 4 * min j 8) 0#u8)
    (by simp [length_beWords]; omega)

/-- One pass of the loop of `sha256_finish` writes the next word. -/
theorem finish_body (v : ℕ → UInt32) (j : ℕ) (hj : j < 8) :
    hacl.sha256_finish_loop.body (encV v) ⟨u32 j, u32 8⟩ (finBuf v j) =
      ok (cont (⟨u32 (j + 1), u32 8⟩, finBuf v (j + 1))) := by
  have hj4 : (usz (j * 4)).val = j * 4 := usz_val (by omega)
  simp only [hacl.sha256_finish_loop.body, next_u32 hj (by omega), bind_ok, uncurry, lift,
    show (4#u32 : U32) = u32 4 from rfl, core_mul_u32, cast_u32 (show j * 4 < 2 ^ 32 by omega),
    cast_u32 (show j < 2 ^ 32 by omega), index_encV _ _ hj]
  obtain ⟨t, ht, he⟩ :=
    array_index_mut_from (finBuf v j) (usz (j * 4)) (by rw [hj4]; simp; omega)
  have hl : (beWords v j).length = j * 4 := by rw [length_beWords]; omega
  have hmin : min j 8 = j := by omega
  have hmin' : min (j + 1) 8 = j + 1 := by omega
  rw [he]
  simp only [bind_ok, uncurry]
  have htl : 4 ≤ t.val.length := by
    rw [ht, hj4]; simp [finBuf, hmin, length_beWords]; omega
  rw [store32_be_eq _ htl]
  simp only [bind_ok, Slice.from_val, ht, hj4]
  refine congrArg (fun x => ok (cont (_, x))) (Aeneas.Std.Array.ext _ _ ?_)
  simp only [finBuf, Array.from_val, hmin, hmin']
  have hbe : (core.num.U32.to_be_bytes (ofUInt32 (v j))).val.length = 4 := by simp
  rw [← hl, List.drop_left, setSlice!_append _ _ _ (by simp)]
  have hr : List.replicate (32 - 4 * j) (0#u8 : U8) =
      List.replicate 4 0#u8 ++ List.replicate (32 - 4 * (j + 1)) 0#u8 := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hr, setSlice!_zero _ _ (by simp [hbe])]
  simp [beWords, List.range_succ, List.flatMap_append, hbe]

/-- The loop of `sha256_finish` writes the eight words. -/
theorem finish_loop_eq (v : ℕ → UInt32) :
    hacl.sha256_finish_loop ⟨u32 0, u32 8⟩ (encV v) (Array.repeat 32#usize 0#u8) =
      ok (finBuf v 8) := by
  have h := loop_u32 (fun (iter1, hbuf1) => hacl.sha256_finish_loop.body (encV v) iter1 hbuf1)
    (finBuf v) 0 8 (by omega) (fun j _ hj => finish_body v j hj)
    (by simp [hacl.sha256_finish_loop.body, next_u32_done, uncurry])
  have h0 : finBuf v 0 = Array.repeat 32#usize 0#u8 := by
    apply Aeneas.Std.Array.ext
    simp [finBuf, beWords, Array.repeat_val]
  rw [h0] at h
  exact h

/-- `sha256_finish` writes the big-endian bytes of the eight words to the output. -/
theorem finish_eq (v : ℕ → UInt32) (h : Slice U8) (hh : h.val.length = 32) :
    hacl.sha256_finish (encV v) h =
      ok (Slice.from (beWords v 8) (by simp [length_beWords]; scalar_tac)) := by
  have hf : (finBuf v 8).val = beWords v 8 := by simp [finBuf]
  simp only [hacl.sha256_finish, show ({ start := 0#u32, «end» := 8#u32 } :
    core.ops.range.Range U32) = ⟨u32 0, u32 8⟩ from rfl, finish_loop_eq, bind_ok]
  rw [index_mut_range _ _ _ (by simp) (by simp [hh])]
  obtain ⟨s1, hs1, he⟩ := array_index_from (finBuf v 8) 0#usize (by simp)
  simp only [bind_ok, uncurry, he]
  rw [index_range _ _ _ (by simp) (by simp [hs1, hf, length_beWords])]
  simp only [bind_ok]
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice, hs1, hf, length_beWords, hh])]
  simp only [bind_ok]
  rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩)]
  refine congrArg ok (from_congr _ ?_)
  simp [List.slice, hs1, hf, length_beWords, List.setSlice!, hh]
  rw [List.take_of_length_le (by simp [length_beWords]),
    List.take_of_length_le (by simp [length_beWords])]

/-- The bytes of the state are the model's `stateBytes32`. -/
theorem beWords_map (st : Array UInt32) :
    (beWords (regs (initRound st)) 8).map toUInt8 = (stateBytes32 st).data.toList := by
  simp only [beWords, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_singleton, List.map_append, to_be_bytes32_map]
  simp [regs, initRound, stateBytes32, u32be, List.ofFn_succ]
  and_intros <;> rfl

/-- `n as u64` for a `u32`. -/
theorem cast_u32_u64 {n : ℕ} (h : n < 2 ^ 32) : UScalar.cast .U64 (u32 n) = u64 n := by
  apply UScalar.eq_of_val_eq
  change (BitVec.setWidth _ (u32 n).bv).toNat = (u64 n).val
  rw [BitVec.toNat_setWidth, u64_val (by omega)]
  change (u32 n).val % _ = n
  rw [u32_val h]
  exact Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)

/-- Writing a slice of the right length back to an array and reading it again. -/
theorem to_slice_from_slice {α : Type} {n : Usize} (a : Array α n) (s : Slice α)
    (h : s.val.length = n.val) : (a.from_slice s).to_slice = s := by
  simp [Array.from_slice, h, Array.to_slice]

/-- The model's SHA-256 state after the message `l`, before the digest is written. -/
def finalState256 (init : Array UInt32) (l : List UInt8) : Array UInt32 :=
  absorb256 (absorb256 init l (l.length / 64)) (tail256 l) ((tail256 l).length / 64)

/-- `hash_256` writes the bytes of the model's final state. -/
theorem hash_256_eq (output input : Slice U8) (ho : output.val.length = 32)
    (hi : input.val.length < 2 ^ 32) :
    hacl.hash_256 output input (u32 input.val.length) =
      ok (Slice.from (beWords (regs (initRound (finalState256 iv (input.val.map toUInt8)))) 8)
        (by simp [length_beWords]; scalar_tac)) := by
  have h8 : (encR (initRound iv)).val.length = 8 := by simp [encR, encL]
  simp only [hacl.hash_256, lift, Array.to_slice_mut, bind_ok, uncurry]
  rw [init_eq _ (by simp [Array.to_slice, Array.repeat_val])]
  simp only [bind_ok]
  have hl : (input.val.map toUInt8).length = input.val.length := List.length_map _
  have hr : core.num.U32.wrapping_rem (u32 input.val.length) 64#u32 =
      ok (u32 (input.val.length % 64)) := by
    rw [show (64#u32 : U32) = u32 64 from rfl]; exact rem_u32 hi (by omega) (by omega)
  have hsub : core.num.U32.wrapping_sub (u32 input.val.length) (u32 (input.val.length % 64)) =
      u32 (input.val.length / 64 * 64) := by
    rw [show input.val.length / 64 * 64 = input.val.length - input.val.length % 64 by
      have := Nat.div_add_mod input.val.length 64; omega]
    exact u32_sub (Nat.mod_le _ _)
  rw [hr, to_slice_from_slice _ _ h8]
  simp only [bind_ok]
  rw [update_nblocks_eq _ hi]
  simp only [bind_ok, hsub, cast_u32 (show input.val.length / 64 * 64 < 2 ^ 32 by omega),
    cast_u32_u64 hi]
  rw [split_at_eq _ _ (by rw [usz_val (by omega)]; omega)]
  simp only [bind_ok, uncurry]
  have hs3 : (encR (initRound (absorb256 iv (input.val.map toUInt8)
      (input.val.length / 64)))).val.length = 8 := by simp [encR, encL]
  rw [to_slice_from_slice _ _ hs3]
  have hu := update_last_eq (input.val.map toUInt8) (by rw [hl]; exact hi)
    (Slice.from (input.val.drop (usz (input.val.length / 64 * 64)).val) (by simp; scalar_tac))
    (by rw [Slice.from_val, usz_val (by omega), List.map_drop, hl])
    (absorb256 iv (input.val.map toUInt8) (input.val.length / 64))
  rw [hl] at hu
  rw [hu]
  simp only [bind_ok]
  have hs6 : (encR (initRound (finalState256 iv (input.val.map toUInt8)))).val.length = 8 := by
    simp [encR, encL]
  rw [show absorb256 (absorb256 iv (input.val.map toUInt8) (input.val.length / 64))
    (tail256 (input.val.map toUInt8)) ((tail256 (input.val.map toUInt8)).length / 64) =
    finalState256 iv (input.val.map toUInt8) by rw [finalState256, hl],
    to_slice_from_slice _ _ hs6, encR_eq,
    finish_eq _ _ ho]
  simp only [bind_ok]
  rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩)]

/-- The bytes of the final state are the model's SHA-256 digest. -/
theorem digest256 (l : List UInt8) :
    (beWords (regs (initRound (finalState256 iv l))) 8).map toUInt8 =
      (sha256 ⟨l.toArray⟩).data.toList := by
  rw [beWords_map, sha256, sha256Family_eq, ← stateBytes32_size, ByteArray.extract_zero_size]
  rfl

/-- `Sha256::hash` checks that the length fits in a `u32` and calls `hash_256`. -/
theorem digest32_hash (digest payload : Slice U8) (hd : digest.val.length = 32)
    (hp : payload.val.length < 2 ^ 32) :
    impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.hash digest payload =
      hacl.hash_256 digest payload (u32 payload.val.length) := by
  simp only [impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.hash]
  rw [massert_of (show Slice.len digest = 32#usize from
    UScalar.eq_of_val_eq (by simpa using hd))]
  simp only [bind_ok]
  rw [try_from_usize (n := payload.val.length) (by simp) hp]
  simp only [bind_ok, core.result.Result.unwrap]

/-- **`Sha256::hash` of `libcrux-sha2` is VCVio's SHA-256**, on every message under 4 GiB. -/
theorem hash256_eq (digest payload : Slice U8) (hd : digest.val.length = 32)
    (hp : payload.val.length < 2 ^ 32) :
    ∃ d : Slice U8, impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.hash digest payload = ok d ∧
      toByteArray d.val = sha256 (toByteArray payload.val) := by
  rw [digest32_hash _ _ hd hp, hash_256_eq digest payload hd hp]
  refine ⟨_, rfl, ?_⟩
  apply ByteArray.ext
  simp only [toByteArray, Slice.from_val]
  rw [digest256]

/-- **`sha256` of `libcrux-sha2` is VCVio's SHA-256**, on every message under 4 GiB. -/
theorem sha256_eq (payload : Slice U8) (hp : payload.val.length < 2 ^ 32) :
    ∃ d : Array U8 32#usize, impl_hacl.sha256 payload = ok d ∧
      toByteArray d.val = sha256 (toByteArray payload.val) := by
  simp only [impl_hacl.sha256, lift, Array.to_slice_mut, bind_ok, uncurry]
  rw [digest32_hash _ _ (by simp [Array.to_slice]) hp,
    hash_256_eq _ _ (by simp [Array.to_slice]) hp]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_⟩
  apply ByteArray.ext
  simp only [toByteArray]
  rw [show (Array.from_slice (Array.repeat 32#usize 0#u8) (Slice.from (beWords (regs (initRound
    (finalState256 iv (payload.val.map toUInt8)))) 8) (by simp [length_beWords]; scalar_tac))).val =
    beWords (regs (initRound (finalState256 iv (payload.val.map toUInt8)))) 8 by
      simp [Array.from_slice, length_beWords], digest256]

end Bridge.Sha2