module

public import Bridge.Sha2.Sha256

/-!
# The streaming SHA-256 of `libcrux-sha2`

`Sha256::new`, `update` and `finish` of `libcrux-sha2` run HACL*'s streaming state machine: the
state holds the compressed full blocks, a 64-byte buffer and the total length. The buffer is
emptied lazily, so that after a whole number of blocks it still holds the last one. This file
proves that, for every way of cutting a message into parts of under 4 GiB and every message of
under `2^61` bytes, the digest is VCVio's SHA-256 of the message:

* `Streamed256 s l`: the state `s` has absorbed the bytes `l`;
* `new256_eq`, `update256_eq` and `finish256_eq` for the three calls.

Past `2^61 - 1` bytes in all, `update` drops the part and reports an error that `Sha256::update`
ignores; the theorems assume the total stays below.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms.Sha2

namespace Bridge.Sha2
open Bridge.Refine libcrux_sha2

/-! ## Arithmetic of the code -/

/-- A `u64` of value `n` is `u64 n`. -/
theorem eq_u64 {x : Std.U64} {n : ℕ} (h : x.val = n) : x = u64 n := by
  apply UScalar.eq_of_val_eq
  rw [h, u64_val (by have := x.hBounds; simp at this; omega)]

/-- `u64::wrapping_rem` on values. -/
theorem rem_u64 {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h0 : b ≠ 0) :
    core.num.U64.wrapping_rem (u64 a) (u64 b) = ok (u64 (a % b)) := by
  have hb' : (u64 b).val ≠ 0 := by rw [u64_val hb]; exact h0
  change UScalar.rem _ _ = _
  simp only [UScalar.rem, bne_iff_ne, ne_eq, hb', not_false_eq_true, ite_true]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [u64_val (Nat.lt_of_le_of_lt (Nat.mod_le a b) ha)]
  refine BitVec.toNat_umod.trans ?_
  exact congrArg₂ _ (u64_val ha) (u64_val hb)

/-- `64 as u64`. -/
theorem cast_64 : UScalar.cast .U64 64#u32 = u64 64 := by
  rw [show (64#u32 : U32) = u32 64 from rfl, cast_u32_u64 (by omega)]

/-- The number of bytes that the buffer holds after `t` bytes: the bytes after the last full
block, or a whole block if `t` is a positive multiple of 64. -/
def held (t : ℕ) : ℕ := if t % 64 = 0 ∧ 0 < t then 64 else t % 64

/-- The buffer holds at most one block. -/
theorem held_le (t : ℕ) : held t ≤ 64 := by
  unfold held; split <;> omega

/-- The buffer holds no more than has been absorbed. -/
theorem held_le_self (t : ℕ) : held t ≤ t := by
  unfold held; split <;> omega

/-- The bytes before the buffer are whole blocks. -/
theorem held_mod (t : ℕ) : (t - held t) % 64 = 0 := by
  unfold held; split <;> omega

/-- The code's computation of the bytes held. -/
theorem held_ite (t : ℕ) (ht : t < 2 ^ 64) :
    (if u64 (t % 64) = 0#u64 then
      (if u64 t > 0#u64 then ok 64#u32 else ok (UScalar.cast .U32 (u64 (t % 64))))
    else ok (UScalar.cast .U32 (u64 (t % 64))) : Result U32) = ok (u32 (held t)) := by
  have hm : t % 64 < 64 := Nat.mod_lt _ (by omega)
  have h0 : u64 (t % 64) = 0#u64 ↔ t % 64 = 0 := by
    constructor
    · intro h; have := congrArg UScalar.val h; rw [u64_val (by omega)] at this; exact this
    · intro h; rw [h]; rfl
  have hp : u64 t > 0#u64 ↔ 0 < t := by
    change (0#u64).val < (u64 t).val ↔ _
    rw [u64_val ht]; rfl
  rw [cast_u64 (by omega)]
  unfold held
  by_cases ha : t % 64 = 0
  · by_cases hb : 0 < t
    · rw [ite_eq_left (h0.mpr ha), ite_eq_left (hp.mpr hb), ite_eq_left ⟨ha, hb⟩]; rfl
    · rw [ite_eq_left (h0.mpr ha), ite_eq_right (fun h => hb (hp.mp h)),
        ite_eq_right (fun h => hb h.2)]
  · rw [ite_eq_right (fun h => ha (h0.mp h)), ite_eq_right (fun h => ha h.1)]

/-- Bytes added to a buffer that they do not overfill are held with it. -/
theorem held_add_of_le (t c : ℕ) (h : held t + c ≤ 64) : held (t + c) = held t + c := by
  unfold held at *
  split_ifs at * <;> omega

/-- After a positive multiple of 64, only the bytes past it count. -/
theorem held_add_block (t c : ℕ) (ht : t % 64 = 0) (hc : 0 < c) : held (t + c) = held c := by
  unfold held
  split_ifs <;> omega

/-- `split_at_mut` inside the bounds: the two halves, and the function that joins new ones. -/
theorem split_at_mut_eq {α : Type} (s : Slice α) (n : Usize) (h : n.val ≤ s.val.length) :
    ∃ back, core.slice.Slice.split_at_mut s n =
        ok ((Slice.from (s.val.take n.val) (by simp), Slice.from (s.val.drop n.val)
          (by simp; scalar_tac)), back) ∧
      ∀ a b : Slice α, a.val.length = n.val → b.val.length = s.val.length - n.val →
        (back (a, b)).val = a.val ++ b.val := by
  have h' : n ≤ s.length := by simpa using h
  simp only [core.slice.Slice.split_at_mut, h', _root_.dite_true, List.splitAt_eq]
  refine ⟨_, rfl, fun a b ha hb => ?_⟩
  have hc : a.length = (List.take n.val s.val).length ∧
      b.length = (List.drop n.val s.val).length := by
    constructor <;> simp [Slice.length] <;> omega
  simp only [hc, and_self, _root_.dite_true, Slice.from_val]

/-- `sha256_update_nblocks` on a slice of `k` bytes. -/
theorem update_nblocks_len (b : Slice U8) (k : ℕ) (hk : b.val.length = k) (hb : k < 2 ^ 32)
    (st : Array UInt32) :
    hacl.sha256_update_nblocks (u32 k) b (encR (initRound st)) =
      ok (encR (initRound (absorb256 st (b.val.map toUInt8) (k / 64)))) := by
  subst hk; exact update_nblocks_eq b hb st

/-- `u32::wrapping_div` by a nonzero constant. -/
theorem wrapping_div_u32 {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h0 : b ≠ 0) :
    libcrux_sha2.core.num.U32.wrapping_div (u32 a) (u32 b) = ok (u32 (a / b)) := by
  rw [libcrux_sha2.core.num.U32.wrapping_div]
  exact u32_div ha hb h0

/-- Nothing is held at the start. -/
theorem held_zero : held 0 = 0 := rfl

/-- Nothing is held only before the first byte. -/
theorem held_eq_zero {t : ℕ} (h : held t = 0) : t = 0 := by
  unfold held at h; split_ifs at h; omega

/-- A positive length holds a positive number of bytes. -/
theorem held_pos {t : ℕ} (h : 0 < t) : 0 < held t := by
  unfold held; split_ifs <;> omega

/-! ## The state -/

/-- The streaming state `s` has absorbed the bytes `l`: the blocks before the bytes held are
compressed, the bytes held start the buffer, and the total length is that of `l`. -/
structure Streamed256 (s : libcrux_hacl_rs.streaming_types.state_32) (l : List UInt8) :
    Prop where
  len : l.length < 2 ^ 61
  total : s.total_len = u64 l.length
  state : s.block_state.to_slice =
    encR (initRound (absorb256 iv l ((l.length - held l.length) / 64)))
  buf : (s.buf.val.take (held l.length)).map toUInt8 = l.drop (l.length - held l.length)

/-- Compressing no block. -/
theorem absorb256_zero (st : Array UInt32) (l : List UInt8) : absorb256 st l 0 = st := by
  simp [absorb256]

/-- Compressing blocks in two runs. -/
theorem absorb256_add (st : Array UInt32) (l : List UInt8) (n m : ℕ) :
    absorb256 st l (n + m) = absorb256 (absorb256 st l n) (l.drop (n * 64)) m := by
  induction m with
  | zero => rw [Nat.add_zero, absorb256_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, absorb256_succ, absorb256_succ, ih]
    refine block256_congr _ fun i _ => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2
    ring

/-- Only the bytes of the blocks matter. -/
theorem absorb256_congr (st : Array UInt32) {l l' : List UInt8} (n : ℕ)
    (h : ∀ i < n * 64, l.getD i 0 = l'.getD i 0) : absorb256 st l n = absorb256 st l' n := by
  induction n with
  | zero => rw [absorb256_zero, absorb256_zero]
  | succ n ih =>
    rw [absorb256_succ, absorb256_succ, ih fun i hi => h i (by omega)]
    exact block256_congr _ fun i hi => h _ (by rw [Nat.succ_mul]; omega)

/-- Only the bytes of the blocks matter. -/
theorem absorb256_take (st : Array UInt32) (l : List UInt8) (n : ℕ) :
    absorb256 st (l.take (n * 64)) n = absorb256 st l n :=
  absorb256_congr st n fun i hi => by
    simp [List.getD_eq_getElem?_getD, hi]

/-- The last blocks after the lazily held bytes are those of the model. -/
theorem final_of_held (l : List UInt8) :
    absorb256 (absorb256 iv l ((l.length - held l.length) / 64))
        (lastTail256 (l.drop (l.length - held l.length)) l.length)
        ((lastTail256 (l.drop (l.length - held l.length)) l.length).length / 64) =
      finalState256 iv l := by
  have hdm := Nat.div_add_mod l.length 64
  by_cases hh : l.length % 64 = 0 ∧ 0 < l.length
  · have hH : held l.length = 64 := by simp [held, hh]
    have hd : (l.drop (l.length - 64)).length = 64 := by simp; omega
    have hu : (u64be (l.length.toUInt64 * 8)).data.toList.length = 8 := by simp [u64be]
    have hT : (lastTail256 (l.drop (l.length - 64)) l.length).length = 128 := by
      simp only [lastTail256, List.length_append, List.length_cons, List.length_replicate, hu, hd,
        padZeros256]
    have hn : (l.length - 64) / 64 + 1 = l.length / 64 := by omega
    have htl : (tail256 l).length = 64 := by rw [length_tail256]; simp [hh.1]
    rw [hH, hT, finalState256, htl, show 128 / 64 = 0 + 1 + 1 from rfl, absorb256_succ,
      absorb256_succ, absorb256_zero, show (64 / 64 : ℕ) = 0 + 1 from rfl, absorb256_succ,
      absorb256_zero, ← hn, absorb256_succ]
    have e1 : block256 (absorb256 iv l ((l.length - 64) / 64))
        (fun i => (lastTail256 (l.drop (l.length - 64)) l.length).getD (0 * 64 + i) 0) =
        block256 (absorb256 iv l ((l.length - 64) / 64))
          (fun i => l.getD ((l.length - 64) / 64 * 64 + i) 0) := by
      refine block256_congr _ fun i hi => ?_
      simp only [lastTail256, List.append_assoc]
      rw [List.getD_append _ _ _ _ (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2
      omega
    rw [e1]
    refine block256_congr _ fun i hi => ?_
    simp only [lastTail256, tail256, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega), hd, List.drop_eq_nil_of_le (by omega),
      List.nil_append]
    simp only [padZeros256, show (l.length + 1) % 64 = 1 by omega,
      show (64 + 1) % 64 = 1 from rfl]
    congr 1
    omega
  · have hH : held l.length = l.length % 64 := by simp only [held, hh, ite_false]
    rw [hH, show l.length - l.length % 64 = l.length / 64 * 64 by omega,
      Nat.mul_div_cancel _ (by omega), lastTail256_eq]
    rfl

/-! ## `new` and `finish` -/

/-- **`Sha256::new`** has absorbed nothing. -/
theorem new256_eq : ∃ h, impl_hacl.Sha256.new = ok h ∧ Streamed256 h.state [] := by
  have h8 : (encR (initRound iv)).val.length = 8 := by simp [encR, encL]
  have hn : impl_hacl.Sha256.new = ok ⟨{
      block_state := (Array.repeat 8#usize 0#u32).from_slice (encR (initRound iv)),
      buf := Array.repeat 64#usize 0#u8, total_len := UScalar.cast .U64 0#u32 }⟩ := by
    simp only [impl_hacl.Sha256.new, hacl.malloc_256, lift, Array.to_slice_mut, bind_ok,
      uncurry]
    rw [init_eq _ (by simp [Array.to_slice, Array.repeat_val])]
    simp only [bind_ok]
  refine ⟨_, hn, ?_⟩
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · rfl
    · show _ = encR (initRound (absorb256 iv [] 0))
      rw [absorb256_zero]
      exact to_slice_from_slice _ _ h8
    · simp [held]

/-- No block to compress. -/
theorem update_nblocks_nil (b : Slice U8) (hb : b.val = []) (st : Array UInt32) :
    hacl.sha256_update_nblocks 0#u32 b (encR (initRound st)) = ok (encR (initRound st)) := by
  have h := update_nblocks_eq b (by simp [hb]) st
  simp only [hb, List.length_nil, Nat.zero_div, absorb256_zero] at h
  exact h

/-- **`Sha256::finish`** writes VCVio's SHA-256 of the absorbed bytes. -/
theorem finish256_eq (h : impl_hacl.Sha256) (l : List UInt8) (hs : Streamed256 h.state l)
    (digest : Array U8 32#usize) :
    ∃ d : Array U8 32#usize, impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.finish h digest =
      ok d ∧ toByteArray d.val = sha256 ⟨l.toArray⟩ := by
  set L := l.length with hL
  have hlt := hs.len
  have hH := held_le L
  have hHL := held_le_self L
  have hbuf : h.state.buf.val.length = 64 := h.state.buf.property
  simp only [impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.finish, hacl.digest_256, lift,
    Array.to_slice_mut, bind_ok, uncurry, hs.total, cast_64, hs.state]
  rw [rem_u64 (by omega) (by omega) (by omega)]
  simp only [bind_ok]
  rw [held_ite L (by omega)]
  simp only [bind_ok]
  set A := absorb256 iv l ((l.length - held l.length) / 64) with hA
  have h8 : (encR (initRound A)).val.length = 8 := by simp [encR, encL]
  rw [split_at_eq _ _ (by simp)]
  simp only [bind_ok, uncurry]
  rw [array_index_mut_range _ _ _ (by simp) (by simp)]
  rw [index_range _ _ _ (by simp) (by simp [h8])]
  simp only [bind_ok, uncurry]
  rw [copy_from_slice_eq _ _ _ (by simp [List.slice, h8, Array.repeat_val])]
  simp only [bind_ok]
  rw [split_at_eq _ _ (by simp)]
  simp only [bind_ok, uncurry]
  rw [show (64#u32 : U32) = u32 64 from rfl, rem_u32 (by omega) (by omega) (by omega)]
  simp only [bind_ok]
  set tmp : Array U32 8#usize := Array.from ((Array.repeat 8#usize 0#u32).val.setSlice! 0
    ((encR (initRound A)).val.slice 0 8)) (by simp) with htmp
  have hite : (if u32 (held L % 64) = 0#u32 then
      (if u32 (held L) > 0#u32 then ok (tmp, u32 64) else ok (tmp, u32 (held L % 64)))
    else ok (tmp, u32 (held L % 64)) : Result (Array U32 8#usize × U32)) =
      ok (tmp, u32 (held L)) := by
    have hz : u32 (held L % 64) = 0#u32 ↔ held L % 64 = 0 := u32_eq_zero (by omega)
    have hp : u32 (held L) > 0#u32 ↔ 0 < held L := by
      change (0#u32).val < (u32 (held L)).val ↔ _
      rw [u32_val (by omega)]; rfl
    by_cases h1 : held L % 64 = 0
    · by_cases h2 : 0 < held L
      · rw [ite_eq_left (hz.mpr h1), ite_eq_left (hp.mpr h2),
          show held L = 64 by omega]
      · rw [ite_eq_left (hz.mpr h1), ite_eq_right (fun h => h2 (hp.mp h)),
          show held L = 0 by omega]
    · rw [ite_eq_right (fun h => h1 (hz.mp h)), Nat.mod_eq_of_lt (by omega)]
  simp only [Slice.from_val, show (0#usize : Usize).val = 0 from rfl,
    show (8#usize : Usize).val = 8 from rfl]
  rw [← htmp, hite]
  have hs0 : core.num.U32.wrapping_sub (u32 (held L)) (u32 (held L)) = u32 0 := by
    have := u32_sub (le_refl (held L)); rwa [Nat.sub_self] at this
  simp only [bind_ok, uncurry, hs0, cast_u32 (show 0 < 2 ^ 32 by omega)]
  rw [split_at_eq _ _ (by simp [usz_val])]
  simp only [bind_ok, uncurry]
  have htS : tmp.to_slice = encR (initRound A) := by
    rw [encR]
    refine eq_from _ ?_
    have h8' : (encL (initRound A)).length = 8 := by simp [encL]
    simp [Array.to_slice, htmp, List.slice, List.setSlice!, h8', encR, Array.repeat_val]
    rw [List.take_of_length_le (by simp [h8']), List.take_of_length_le (by simp [h8'])]
  rw [htS, update_nblocks_nil _ (by simp [usz_val])]
  simp only [bind_ok]
  have hsub : core.num.U64.wrapping_sub (u64 L) (u64 (held L)) = u64 (L - held L) := u64_sub hHL
  have hadd : core.num.U64.wrapping_add (u64 (L - held L)) (u64 (held L)) = u64 L := by
    have := u64_add (L - held L) (held L); rwa [Nat.sub_add_cancel hHL] at this
  rw [to_slice_from_slice _ _ h8, cast_u32_u64 (n := held L) (by omega), hsub, hadd]
  rw [update_last_gen L (held L) (by omega) hH (l.drop (L - held L)) (by simp; omega) _
    (by simp [Array.to_slice, usz_val]; omega) (by simpa [Array.to_slice, usz_val] using hs.buf)]
  simp only [bind_ok]
  rw [final_of_held, to_slice_from_slice _ _ (by simp [encR, encL]), encR_eq,
    finish_eq _ _ (by simp [Array.to_slice])]
  simp only [bind_ok]
  rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩)]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_⟩
  apply ByteArray.ext
  simp only [toByteArray]
  rw [Array.from_slice_val _ _ (by simp [length_beWords]), Slice.from_val, digest256]

/-! ## `update` -/

/-- **HACL*'s `update_224_256`** appends the bytes of the chunk, if the total stays below
`2^61`. -/
theorem update_224_256_eq (st : libcrux_hacl_rs.streaming_types.state_32) (l : List UInt8)
    (hs : Streamed256 st l) (chunk : Slice U8) (hC : chunk.val.length < 2 ^ 32)
    (hLC : l.length + chunk.val.length < 2 ^ 61) :
    ∃ st', hacl.update_224_256 st chunk (u32 chunk.val.length) =
        ok (libcrux_hacl_rs.streaming_types.error_code.Success, st') ∧
      Streamed256 st' (l ++ chunk.val.map toUInt8) := by
  set L := l.length with hL
  set C := chunk.val.length with hCdef
  set H := held L with hHdef
  have hH := held_le L
  have hHL := held_le_self L
  have hbuf : st.buf.val.length = 64 := st.buf.property
  have hmax : 2305843009213693951#u64 = u64 (2 ^ 61 - 1) := rfl
  have hle : ¬ (u64 C > core.num.U64.wrapping_sub (u64 (2 ^ 61 - 1)) (u64 L)) := by
    have hs : core.num.U64.wrapping_sub (u64 (2 ^ 61 - 1)) (u64 L) = u64 (2 ^ 61 - 1 - L) :=
      u64_sub (by omega)
    rw [hs]
    change ¬ (u64 (2 ^ 61 - 1 - L)).val < (u64 C).val
    rw [u64_val (by omega), u64_val (by omega)]
    omega
  unfold hacl.update_224_256
  rw [hs.total, ← hL]
  simp only [lift, bind_ok, cast_u32_u64 hC, hmax, Array.to_slice_mut, uncurry_apply_pair]
  rw [ite_eq_right hle, cast_64, rem_u64 (by omega) (by omega) (by omega)]
  simp only [bind_ok]
  rw [held_ite L (by omega)]
  simp only [bind_ok]
  have hd : core.num.U32.wrapping_sub 64#u32 (u32 H) = u32 (64 - H) := u32_sub (b := H) hH
  have hcond : (u32 C ≤ u32 (64 - H)) ↔ C ≤ 64 - H := by
    change (u32 C).val ≤ (u32 (64 - H)).val ↔ _
    rw [u32_val (by omega), u32_val (by omega)]
  rw [← hHdef, hd, cast_u32 (show H < 2 ^ 32 by omega), cast_u32 (show C < 2 ^ 32 by omega)]
  have hHv : (usz H).val = H := usz_val (by omega)
  have hCv : (usz C).val = C := usz_val (by omega)
  have h0v : (0#usize : Usize).val = 0 := rfl
  by_cases hA : C ≤ 64 - H
  · rw [ite_eq_left (hcond.mpr hA)]
    obtain ⟨back, hsp, hback⟩ := split_at_mut_eq st.buf.to_slice (usz H)
      (by simp [Array.to_slice, hHv]; omega)
    rw [hsp]
    simp only [bind_ok, uncurry]
    rw [index_mut_range _ _ _ (by simp) (by simp [Array.to_slice, hHv, hCv]; omega),
      index_range _ _ _ (by simp) (by rw [hCv])]
    simp only [bind_ok, uncurry]
    rw [copy_from_slice_eq _ _ _ (by simp [List.slice, Array.to_slice, hHv, hCv]; omega)]
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    have hHC : held (L + C) = H + C := held_add_of_le L C (by omega)
    simp only [Slice.from_val, hHv, hCv, h0v]
    have hbs : st.buf.to_slice.val = st.buf.val := by simp [Array.to_slice]
    have hsl : List.slice 0 C chunk.val = chunk.val := by simp [List.slice, hCdef]
    have hnb : ∀ hp hq, (back (Slice.from (List.take H st.buf.to_slice.val) hp,
        Slice.from ((List.drop H st.buf.to_slice.val).setSlice! 0 (List.slice 0 C chunk.val))
          hq)).val =
        List.take H st.buf.val ++ (chunk.val ++ (List.drop H st.buf.val).drop C) := by
      intro hp hq
      rw [hback _ _ (by simp [hbs]; omega) (by simp [hsl, Array.to_slice]; omega),
        Slice.from_val, Slice.from_val, hbs, hsl, setSlice!_zero _ _ (by simp; omega)]
    have hBS : st.block_state.from_slice st.block_state.to_slice = st.block_state := by
      simp [Array.from_slice, Array.to_slice]
    have hlen : (l ++ chunk.val.map toUInt8).length = L + C := by simp [hL, hCdef]
    refine ⟨by rw [hlen]; omega, ?_, ?_, ?_⟩
    · rw [hlen]; exact u64_add L C
    · rw [hBS, hs.state, hlen, hHC, show L + C - (H + C) = L - H by omega, ← absorb256_take _ l,
        ← absorb256_take _ (l ++ _), List.take_append_of_le_length
          (by have := Nat.div_mul_le_self (L - H) 64; omega)]
    · rw [Array.from_slice_val _ _ (by rw [hnb]; simp; omega), hnb, hlen, hHC,
        show L + C - (H + C) = L - H by omega, List.drop_append_of_le_length (by omega),
        ← hs.buf, ← List.append_assoc, List.take_left' (by simp; omega)]
      simp [hHdef, hL]
  · rw [ite_eq_right fun h => hA (hcond.mp h)]
    have h64 : (64#u32 : U32) = u32 64 := rfl
    by_cases hB : H = 0
    · have hL0 : L = 0 := held_eq_zero (hHdef ▸ hB)
      have hl : l = [] := List.eq_nil_of_length_eq_zero (hL ▸ hL0)
      rw [ite_eq_left (by rw [hB]; rfl)]
      have hne : ¬ ((u32 H != 0#u32) = true) := by rw [hB]; decide
      rw [ite_eq_right hne]
      simp only [bind_ok]
      rw [rem_u64 (by omega) (by omega) (by omega)]
      simp only [bind_ok]
      rw [held_ite C (by omega)]
      simp only [bind_ok]
      set R := held C with hR
      have hRC := held_le_self C
      have hR64 := held_le C
      set n := (C - R) / 64 with hn
      have hn64 : n * 64 = C - R := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (held_mod C))
      have hsub : core.num.U32.wrapping_sub (u32 C) (u32 R) = u32 (C - R) := u32_sub hRC
      have hmul : core.num.U32.wrapping_mul (u32 n) (u32 64) = u32 (n * 64) := u32_mul n 64
      have hsub2 : core.num.U32.wrapping_sub (u32 C) (u32 (n * 64)) = u32 R := by
        rw [show R = C - n * 64 by omega]; exact u32_sub (by omega)
      have hdiv2 : libcrux_sha2.core.num.U32.wrapping_div (u32 (n * 64)) (u32 64) = ok (u32 n) := by
        rw [wrapping_div_u32 (by omega) (by omega) (by omega), Nat.mul_div_cancel _ (by omega)]
      rw [hsub, h64, wrapping_div_u32 (by omega) (by omega) (by omega), ← hn]
      simp only [bind_ok]
      rw [split_at_eq _ _ (by simp)]
      simp only [bind_ok, uncurry]
      rw [hmul, hdiv2, cast_u32 (show n * 64 < 2 ^ 32 by omega), split_at_eq _ _
        (by simp [usz_val (show n * 64 < 2 ^ 32 by omega)]; omega)]
      simp only [bind_ok, uncurry]
      rw [hmul, hs.state, update_nblocks_len _ (n * 64)
        (by simp [usz_val (show n * 64 < 2 ^ 32 by omega)]; omega) (by omega)]
      simp only [bind_ok]
      obtain ⟨back, hsp, hback⟩ := split_at_mut_eq st.buf.to_slice 0#usize (by simp)
      rw [hsp]
      simp only [bind_ok, uncurry]
      rw [hsub2, cast_u32 (show R < 2 ^ 32 by omega)]
      have hRv : (usz R).val = R := usz_val (by omega)
      have hnv : (usz (n * 64)).val = n * 64 := usz_val (by omega)
      rw [index_mut_range _ _ _ (by simp) (by simp [Array.to_slice, hRv]; omega),
        index_range _ _ _ (by simp) (by simp [hRv, hnv]; omega)]
      simp only [bind_ok, uncurry]
      rw [copy_from_slice_eq _ _ _ (by simp [List.slice, Array.to_slice, hRv]; omega)]
      simp only [bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [Slice.from_val, hnv, hRv, h0v, List.drop_zero, Nat.mul_div_cancel _
        (show 0 < 64 by omega), ← hL, hL0, held_zero, Nat.sub_self, Nat.zero_div, absorb256_zero]
      have hbs : st.buf.to_slice.val = st.buf.val := by simp [Array.to_slice]
      have hrest : (chunk.val.drop (n * 64)).length = R := by simp; omega
      have hsl : List.slice 0 R (chunk.val.drop (n * 64)) = chunk.val.drop (n * 64) := by
        simp only [List.slice, List.drop_zero, Nat.sub_zero]
        exact List.take_of_length_le (by omega)
      have hnb : ∀ hp hq, (back (Slice.from (List.take 0 st.buf.to_slice.val) hp,
          Slice.from (st.buf.to_slice.val.setSlice! 0 (List.slice 0 R (chunk.val.drop (n * 64))))
            hq)).val = chunk.val.drop (n * 64) ++ st.buf.val.drop R := by
        intro hp hq
        rw [hback _ _ (by simp) (by simp [hsl, Array.to_slice]), Slice.from_val,
          Slice.from_val, hbs, hsl, setSlice!_zero _ _ (by simp; omega), hrest]
        simp
      have hlen : (l ++ chunk.val.map toUInt8).length = C := by simp [hl, hCdef]
      have hRC' : held (l ++ chunk.val.map toUInt8).length = R := by rw [hlen]
      refine ⟨by rw [hlen]; omega, ?_, ?_, ?_⟩
      · rw [hlen]; have := u64_add 0 C; rwa [Nat.zero_add] at this
      · rw [to_slice_from_slice _ _ (by simp [encR, encL]), hRC', hlen, ← hn, hl,
          List.nil_append, List.map_take, absorb256_take]
      · rw [Array.from_slice_val _ _ (by rw [hnb]; simp; omega), hnb, hRC', hlen, hl,
          List.nil_append, List.take_left' (by simp; omega), List.map_drop, ← hn64]
    · have hne : ¬ (u32 H = 0#u32) := fun h => hB ((u32_eq_zero (by omega)).mp h)
      rw [ite_eq_right hne]
      set D := 64 - H with hD
      have hDv : (usz D).val = D := usz_val (by omega)
      rw [cast_u32 (show D < 2 ^ 32 by omega), split_at_eq _ _ (by simp)]
      simp only [bind_ok, uncurry]
      rw [split_at_eq _ _ (by simp [hDv]; omega)]
      simp only [bind_ok, uncurry]
      obtain ⟨back, hsp, hback⟩ := split_at_mut_eq st.buf.to_slice (usz H)
        (by simp [Array.to_slice, hHv]; omega)
      rw [hsp]
      simp only [bind_ok, uncurry]
      rw [index_mut_range _ _ _ (by simp) (by simp [Array.to_slice, hHv, hDv]; omega),
        index_range _ _ _ (by simp) (by simp [hDv]; omega)]
      simp only [bind_ok, uncurry]
      rw [copy_from_slice_eq _ _ _ (by simp [List.slice, Array.to_slice, hHv, hDv]; omega)]
      simp only [bind_ok]
      have hLD : (L + D) % 64 = 0 ∧ 0 < L + D := by
        have := held_mod L; constructor <;> omega
      have hHLD : held (L + D) = 64 := by simp [held, hLD]
      rw [cast_u32_u64 (show D < 2 ^ 32 by omega)]
      have hadd : core.num.U64.wrapping_add (u64 L) (u64 D) = u64 (L + D) := u64_add L D
      rw [hadd, rem_u64 (by omega) (by omega) (by omega)]
      simp only [bind_ok]
      rw [held_ite (L + D) (by omega), hHLD]
      simp only [bind_ok]
      rw [ite_eq_left (show (u32 64 != 0#u32) = true by decide)]
      generalize hB1 : st.buf.from_slice (back _) = B1
      rw [show hacl.sha256_update_nblocks 64#u32 = hacl.sha256_update_nblocks (u32 64) from rfl,
        hs.state, update_nblocks_len _ 64 (by simp [Array.to_slice]) (by omega)]
      simp only [bind_ok]
      set C' := C - D with hC'
      have hsubD : core.num.U32.wrapping_sub (u32 C) (u32 D) = u32 C' := u32_sub (by omega)
      rw [hsubD, cast_u32_u64 (show C' < 2 ^ 32 by omega), rem_u64 (by omega) (by omega) (by omega)]
      simp only [bind_ok]
      rw [held_ite C' (by omega)]
      simp only [bind_ok]
      set R := held C' with hR
      have hRC := held_le_self C'
      have hR64 := held_le C'
      have hR0 : 0 < R := held_pos (by omega)
      set n := (C' - R) / 64 with hn
      have hn64 : n * 64 = C' - R := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (held_mod C'))
      have hsub : core.num.U32.wrapping_sub (u32 C') (u32 R) = u32 (C' - R) := u32_sub hRC
      have hmul : core.num.U32.wrapping_mul (u32 n) (u32 64) = u32 (n * 64) := u32_mul n 64
      have hsub2 : core.num.U32.wrapping_sub (u32 C') (u32 (n * 64)) = u32 R := by
        rw [show R = C' - n * 64 by omega]; exact u32_sub (by omega)
      have hdiv2 : libcrux_sha2.core.num.U32.wrapping_div (u32 (n * 64)) (u32 64) = ok (u32 n) := by
        rw [wrapping_div_u32 (by omega) (by omega) (by omega), Nat.mul_div_cancel _ (by omega)]
      have hRv : (usz R).val = R := usz_val (by omega)
      have hnv : (usz (n * 64)).val = n * 64 := usz_val (by omega)
      rw [hsub, h64, wrapping_div_u32 (by omega) (by omega) (by omega), ← hn]
      simp only [bind_ok]
      rw [split_at_eq _ _ (by simp)]
      simp only [bind_ok, uncurry]
      rw [hmul, hdiv2, cast_u32 (show n * 64 < 2 ^ 32 by omega), split_at_eq _ _
        (by simp [hnv, hDv]; omega)]
      simp only [bind_ok, uncurry]
      rw [hmul, update_nblocks_len _ (n * 64) (by simp [hnv, hDv]; omega) (by omega)]
      simp only [bind_ok]
      obtain ⟨back2, hsp2, hback2⟩ := split_at_mut_eq B1.to_slice 0#usize (by simp)
      rw [hsp2]
      simp only [bind_ok, uncurry]
      rw [hsub2, cast_u32 (show R < 2 ^ 32 by omega)]
      rw [index_mut_range _ _ _ (by simp) (by simp [Array.to_slice, hRv]; omega),
        index_range _ _ _ (by simp) (by simp [hRv, hnv, hDv]; omega)]
      simp only [bind_ok, uncurry]
      rw [copy_from_slice_eq _ _ _ (by simp [List.slice, Array.to_slice, hRv, hnv, hDv]; omega)]
      simp only [bind_ok]
      refine ⟨_, rfl, ?_⟩
      have hbs : st.buf.to_slice.val = st.buf.val := by simp [Array.to_slice]
      simp only [Slice.from_val, hHv, hDv, h0v, hnv, hRv, List.drop_zero, hbs] at hB1 ⊢
      have hsl1 : List.slice 0 D (chunk.val.take D) = chunk.val.take D := by
        simp only [List.slice, List.drop_zero, Nat.sub_zero, List.take_take, Nat.min_self]
      have hB1v : B1.val = st.buf.val.take H ++ chunk.val.take D := by
        rw [← hB1, Array.from_slice_val _ _ (by
            rw [hback _ _ (by simp; omega) (by simp [Array.to_slice, hsl1]; omega)]
            simp; omega),
          hback _ _ (by simp; omega) (by simp [Array.to_slice, hsl1]; omega),
          Slice.from_val, Slice.from_val, hsl1, setSlice!_zero _ _ (by simp; omega)]
        simp; omega
      have hB1s : B1.to_slice.val = B1.val := by simp [Array.to_slice]
      set M := chunk.val.map toUInt8 with hM
      have hMl : M.length = C := by simp [hM, hCdef]
      have hlen : (l ++ M).length = L + C := by simp [hL, hMl]
      have hHC : held (L + C) = R := by
        rw [show L + C = L + D + C' by omega]; exact held_add_block _ _ hLD.1 (by omega)
      have hk : (L - H) / 64 * 64 = L - H :=
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (held_mod L))
      refine ⟨by rw [hlen]; omega, ?_, ?_, ?_⟩
      · rw [hlen, show L + C = L + D + C' by omega]; exact u64_add _ _
      · have hblk : (L + C - R) / 64 = (L - H) / 64 + 1 + n := by omega
        have hsb : (st.buf.val.map toUInt8).take H = l.drop (L - H) := by
          rw [← List.map_take]; exact hs.buf
        have e1 : absorb256 iv (l ++ M) ((L - H) / 64) = absorb256 iv l ((L - H) / 64) := by
          rw [← absorb256_take _ l, ← absorb256_take _ (l ++ M),
            List.take_append_of_le_length (by omega)]
        have hd1 : (l ++ M).drop ((L - H) / 64 * 64) = l.drop (L - H) ++ M := by
          rw [hk, List.drop_append_of_le_length (by omega)]
        have hd2 : (l ++ M).drop (((L - H) / 64 + 1) * 64) = M.drop D := by
          rw [Nat.succ_mul, hk, List.drop_append, List.drop_eq_nil_of_le (by omega),
            List.nil_append, ← hL]
          congr 1; omega
        have e2 : ∀ st0, absorb256 st0 ((l ++ M).drop ((L - H) / 64 * 64)) 1 =
            absorb256 st0 (B1.to_slice.val.map toUInt8) 1 := by
          intro st0
          rw [← absorb256_take _ ((l ++ M).drop _), ← absorb256_take _ (B1.to_slice.val.map _),
            hd1, hB1s, hB1v, List.map_append, List.map_take, hsb, List.map_take, ← hM]
          have hx : (l.drop (L - H)).length = H := by simp [← hL]; omega
          congr 1
          rw [List.take_append, List.take_append, hx, List.take_take]
          congr 2; omega
        have e3 : ∀ st0, absorb256 st0 ((l ++ M).drop (((L - H) / 64 + 1) * 64)) n =
            absorb256 st0 ((chunk.val.drop D).take (n * 64) |>.map toUInt8) n := by
          intro st0
          rw [hd2, ← absorb256_take _ (M.drop D), hM, List.map_take, List.map_drop]
        rw [to_slice_from_slice _ _ (by simp [encR, encL]), hlen, hHC, hblk, absorb256_add,
          absorb256_add, e1, e2, e3, ← hL, ← hHdef, Nat.mul_div_cancel _ (by omega)]
      · have hrest : ((chunk.val.drop D).drop (n * 64)).length = R := by simp; omega
        have hsl : List.slice 0 R ((chunk.val.drop D).drop (n * 64)) =
            (chunk.val.drop D).drop (n * 64) := by
          simp only [List.slice, List.drop_zero, Nat.sub_zero]
          exact List.take_of_length_le (by omega)
        have hB1l : B1.val.length = 64 := B1.property
        have hnb : ∀ hp hq, (back2 (Slice.from (List.take 0 B1.to_slice.val) hp,
            Slice.from (B1.to_slice.val.setSlice! 0
              (List.slice 0 R ((chunk.val.drop D).drop (n * 64)))) hq)).val =
            (chunk.val.drop D).drop (n * 64) ++ B1.val.drop R := by
          intro hp hq
          rw [hback2 _ _ (by simp) (by simp [Array.to_slice]), Slice.from_val,
            Slice.from_val, hB1s, hsl, setSlice!_zero _ _ (by simp; omega), hrest]
          simp
        rw [Array.from_slice_val _ _ (by rw [hnb]; simp; omega), hnb, hlen, hHC,
          List.take_left' hrest]
        rw [show L + C - R = l.length + (D + n * 64) by omega]
        simp [hM, List.map_drop, List.drop_drop]

/-- **`Sha256::update`** appends the bytes of a part of under 4 GiB, if the total stays below
`2^61`. -/
theorem update256_eq (h : impl_hacl.Sha256) (l : List UInt8) (hs : Streamed256 h.state l)
    (p : Slice U8) (hp : p.val.length < 2 ^ 32) (hlp : l.length + p.val.length < 2 ^ 61) :
    ∃ h', impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.update h p = ok h' ∧
      Streamed256 h'.state (l ++ p.val.map toUInt8) := by
  obtain ⟨st', h1, h2⟩ := update_224_256_eq h.state l hs p hp hlp
  refine ⟨⟨st'⟩, ?_, h2⟩
  simp only [impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.update,
    try_from_usize (x := Slice.len p) (by simp) hp, bind_ok, core.result.Result.unwrap,
    hacl.update_256, h1, uncurry_apply_pair]

end Bridge.Sha2
