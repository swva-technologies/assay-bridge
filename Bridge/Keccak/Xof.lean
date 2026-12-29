module

public import Bridge.Keccak.Hash

/-!
# The incremental SHAKE256 of `libcrux-sha3`

`Shake256Xof` absorbs its input in parts: it keeps the bytes that do not yet fill a block in a
buffer, and absorbs each block as soon as it is full. After the parts, `absorb_final` pads what is
left, and `squeeze` writes the output. This file proves that, for every way of cutting a message
into parts, the result is VCVio's SHAKE256 of the message:

* `XofAbsorbed st l`: the state `st` has absorbed the bytes `l`, that is, the full blocks of `l` are
  in the lanes and the rest is in the buffer;
* `xof_absorb_eq`: absorbing a slice extends `l` by its bytes;
* `shake256Xof_eq`: `new`, absorbing parts, `absorb_final` with no bytes and one `squeeze` give
  SHAKE256 of the concatenation of the parts.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms

namespace Bridge.Keccak

open Bridge.Refine libcrux_sha3 libcrux_sha3.generic_keccak

/-! ## Blocks of a message -/

/-- One more block. -/
theorem absorbBlocks_succ (l : List UInt8) (q n : ℕ) (a : _root_.Array UInt64) :
    absorbBlocks l q (n + 1) a =
      Keccak.f1600 (xorBlock (absorbBlocks l q n a) q fun i => l.getD (n * (8 * q) + i) 0) := by
  unfold absorbBlocks
  rw [List.range'_1_concat, List.foldl_append, Nat.zero_add, List.foldl_cons, List.foldl_nil]

/-- No block. -/
theorem absorbBlocks_zero (l : List UInt8) (q : ℕ) (a : _root_.Array UInt64) :
    absorbBlocks l q 0 a = a := by
  simp only [absorbBlocks, List.range'_zero, List.foldl_nil]

/-- Only the bytes of the blocks matter. -/
theorem absorbBlocks_congr {l l' : List UInt8} (q n : ℕ) (a : _root_.Array UInt64)
    (h : ∀ i < n * (8 * q), l.getD i 0 = l'.getD i 0) :
    absorbBlocks l q n a = absorbBlocks l' q n a := by
  induction n with
  | zero => simp only [absorbBlocks, List.range'_zero, List.foldl_nil]
  | succ n ih =>
    rw [absorbBlocks_succ, absorbBlocks_succ, ih fun i hi => h i (by nlinarith)]
    refine congrArg Keccak.f1600 (xorBlock_congr _ _ fun i hi => h _ ?_)
    nlinarith

/-- The blocks after the first `n` are those of the rest of the message. -/
theorem absorbBlocks_add (l : List UInt8) (q n m : ℕ) (a : _root_.Array UInt64) :
    absorbBlocks l q (n + m) a =
      absorbBlocks (l.drop (n * (8 * q))) q m (absorbBlocks l q n a) := by
  induction m with
  | zero => simp only [absorbBlocks, Nat.add_zero, List.range'_zero, List.foldl_nil]
  | succ m ih =>
    rw [← Nat.add_assoc, absorbBlocks_succ, absorbBlocks_succ, ih]
    refine congrArg Keccak.f1600 (xorBlock_congr _ _ fun i hi => ?_)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2
    ring

/-! ## The state of the incremental API -/

/-- The state of the incremental sponge of one lane and rate `r`. -/
abbrev XofState (r : Usize) : Type := xof.KeccakXofState U64 1#usize r

/-- The state `st` with the lanes `a`. -/
abbrev withLanes {r : Usize} (st : XofState r) (a : _root_.Array UInt64) : XofState r :=
  { st with inner := ofLanes a }

/-- The loop of `absorb_blocks` absorbs `nb` full blocks of `input`, the first at `c`. -/
theorem absorb_blocks_eq (r : Usize) (q : ℕ) (hr : r.val = 8 * q) (hq : q ≤ 25)
    (st : XofState r) (a : _root_.Array UInt64) (ha : a.size = 25) (hst : st.inner = ofLanes a)
    (input : Slice U8) (c nb : Usize) (hlen : c.val + nb.val * r.val ≤ input.val.length) :
    xof.KeccakXofStateSTATE1RATE.absorb_blocks laneInst absorbInst st input c nb =
      ok (withLanes st (absorbBlocks ((input.val.map toUInt8).drop c.val) q nb.val a)) := by
  have hmax : input.val.length ≤ Usize.max := input.property
  have key := loop_range_eq_foldl_of_inv
    (fun (iter1, self1) => xof.KeccakXofStateSTATE1RATE.absorb_blocks_loop.body laneInst
      absorbInst input c iter1 self1)
    (fun t : _root_.Array UInt64 => withLanes st t)
    (fun t b => Keccak.f1600 (xorBlock t q fun i => byteAt input (b * r.val + c.val + i)))
    (fun t => t.size = 25) 0#usize nb ?_ ?_ a ha
  · simp only [xof.KeccakXofStateSTATE1RATE.absorb_blocks,
      xof.KeccakXofStateSTATE1RATE.absorb_blocks_loop]
    have hst' : st = withLanes st a := by rw [withLanes, ← hst]
    rw [hst'] at key ⊢
    refine key.trans (congrArg (fun x => ok (withLanes (withLanes st a) x)) ?_)
    simp only [absorbBlocks, show (0#usize).val = 0 from rfl, Nat.sub_zero]
    refine List.foldl_ext _ _ _ fun t b hb => ?_
    have hb' : b < nb.val := by simpa using hb
    refine congrArg Keccak.f1600 (xorBlock_congr _ _ fun i hi => ?_)
    have h1 : b * r.val + r.val ≤ nb.val * r.val := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb'
    rw [byteAt_eq_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
      hr]
    congr 2
    rw [hr] at h1
    ring
  · intro i t _ hi ht
    refine ⟨size_f1600 _, ?_⟩
    obtain ⟨i', hi', hnext⟩ := next_of_lt i nb hi
    refine ⟨i', hi', ?_⟩
    have hir : i.val * r.val + r.val ≤ nb.val * r.val := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have v1 := val_wrapping_mul i r (by omega)
    have v2 := val_wrapping_add (Usize.wrapping_mul i r) c (by rw [v1]; omega)
    have e1 : i * r = ok _ := usize_mul (by omega)
    have e2 : Usize.wrapping_mul i r + c = ok _ := usize_add (by rw [v1]; omega)
    simp only [xof.KeccakXofStateSTATE1RATE.absorb_blocks_loop.body, hnext, bind_ok,
      uncurry_apply_pair, e1, e2, KeccakStateU641.Insts.Libcrux_sha3TraitsAbsorb1.load_block]
    rw [show Array.index_usize (Array.make 1#usize [input]) 0#usize = ok input from
      index_make _ _ 0#usize (by simp)]
    simp only [bind_ok]
    rw [load_block_eq r t ht input _ q hr hq (by rw [v2, v1]; omega)]
    simp only [bind_ok]
    rw [keccakf1600_ofLanes _ (size_xorBlock _ _ _)]
    simp only [bind_ok, v2, v1]
  · intro i t hi
    simp [xof.KeccakXofStateSTATE1RATE.absorb_blocks_loop.body, next_of_not_lt i _ hi]

/-! ## Filling the buffer -/

/-- The buffer of the one lane. -/
def buf0 {r : Usize} (st : XofState r) : Array U8 r := st.buf.val.getD 0 (Array.repeat r 0#u8)

/-- `&s[..b]` inside the bounds. -/
theorem slice_index_to (s : Slice U8) (b : Usize) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s ⟨b⟩ =
      ok (Slice.from (s.val.take b.val) (by scalar_tac)) := by
  have h : b ≤ s.length := by simpa using hb
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [ite_eq_left h]
  simp [List.slice]

/-- The one-element array of the input. -/
theorem index_input (s : Slice U8) :
    Array.index_usize (Array.make 1#usize [s]) 0#usize = ok s :=
  index_make _ _ 0#usize (by simp)

/-- `fill_buffer` completes a block when the buffer holds some bytes and the input has enough. -/
theorem fill_buffer_fill {r : Usize} (st : XofState r) (s : Slice U8) (hk : st.buf_len.val ≠ 0)
    (hkr : st.buf_len.val ≤ r.val) (hS : r.val - st.buf_len.val ≤ s.val.length) :
    ∃ b : Array U8 r, b.val = (buf0 st).val.take st.buf_len.val ++
        s.val.take (r.val - st.buf_len.val) ∧
      xof.KeccakXofStateSTATE1RATE.fill_buffer laneInst st (Array.make 1#usize [s]) =
        ok (Usize.wrapping_sub r st.buf_len,
          { st with buf := st.buf.set 0#usize b, buf_len := r }) := by
  have v := val_wrapping_sub r st.buf_len hkr
  have hne : st.buf_len != 0#usize := by simp; scalar_tac
  have hge : Slice.len s ≥ Usize.wrapping_sub r st.buf_len := by scalar_tac
  obtain ⟨t, ht, htm⟩ := array_index_mut_from (buf0 st) st.buf_len hkr
  have hb0 : (buf0 st).val.length = r.val := (buf0 st).property
  refine ⟨Array.from
    ((buf0 st).val.setSlice! st.buf_len.val (s.val.take (r.val - st.buf_len.val)))
    (by simp), ?_, ?_⟩
  · have hl : ((buf0 st).val.take st.buf_len.val).length = st.buf_len.val := by simp; omega
    have hx : (s.val.take (r.val - st.buf_len.val)).length = r.val - st.buf_len.val := by
      simp; omega
    have h := setSlice!_append ((buf0 st).val.take st.buf_len.val)
      ((buf0 st).val.drop st.buf_len.val) (s.val.take (r.val - st.buf_len.val))
      (by rw [hx]; simp)
    rw [List.take_append_drop, hl, hx] at h
    rw [Array.from_val, h, List.append_assoc, List.drop_drop]
    simp; omega
  · have e : r - st.buf_len = ok _ := usize_sub hkr
    simp only [xof.KeccakXofStateSTATE1RATE.fill_buffer, index_input, bind_ok, e, hne,
      ite_true]
    rw [ite_eq_left hge]
    rw [index_mut_eq _ _ (Array.repeat r 0#u8) (by decide)]
    simp only [bind_ok, uncurry_apply_pair]
    rw [show st.buf.val.getD (0#usize).val (Array.repeat r 0#u8) = buf0 st from rfl, htm]
    simp only [bind_ok, uncurry_apply_pair]
    rw [slice_index_to _ _ (by rw [v]; exact hS)]
    simp only [bind_ok]
    rw [copy_from_slice_eq _ _ _ (by simp [ht, v]; omega)]
    simp only [bind_ok, Slice.from_val, v]

/-- Otherwise `fill_buffer` does nothing. -/
theorem fill_buffer_none {r : Usize} (st : XofState r) (s : Slice U8)
    (hkr : st.buf_len.val ≤ r.val)
    (h : st.buf_len.val = 0 ∨ s.val.length < r.val - st.buf_len.val) :
    xof.KeccakXofStateSTATE1RATE.fill_buffer laneInst st (Array.make 1#usize [s]) =
      ok (0#usize, st) := by
  have v := val_wrapping_sub r st.buf_len hkr
  have e : r - st.buf_len = ok _ := usize_sub hkr
  simp only [xof.KeccakXofStateSTATE1RATE.fill_buffer, index_input, bind_ok, e]
  rcases h with h | h
  · have : (st.buf_len != 0#usize) = false := by simp; scalar_tac
    rw [this]; rfl
  · split_ifs with h1 h2
    · exfalso; scalar_tac
    · rfl
    · rfl

/-! ## Absorbing the buffer -/

/-- The buffer as an array of one slice. -/
theorem buf_to_slices_eq {r : Usize} (buf : Array (Array U8 r) 1#usize) :
    xof.buf_to_slices buf =
      ok (Array.make 1#usize [(buf.val.getD 0 (Array.repeat r 0#u8)).to_slice]) := by
  have hs := core.array.from_fn.spec_stateless 1#usize
    (xof.buf_to_slices.closure.Insts.CoreOpsFunctionFnMutTupleUsizeShared1SliceU8 1#usize r) buf
    (post := fun _ x => x = ((buf.val.getD 0 (Array.repeat r 0#u8)).to_slice, buf))
    (fun i hi => by
      have hi0 : i = 0#usize := by scalar_tac
      subst hi0
      simp only [
        xof.buf_to_slices.closure.Insts.CoreOpsFunctionFnMutTupleUsizeShared1SliceU8.call_mut]
      rw [index_eq _ _ (Array.repeat r 0#u8) (by decide)]
      simp [lift])
    (fun _ x hx => by rw [hx])
  obtain ⟨a, ha, hp⟩ := exists_ok_of_spec hs
  simp only [xof.buf_to_slices]
  rw [ha]
  refine congrArg ok (Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) ?_))
  intro j h₁ h₂
  have := hp j h₁
  have hj : j = 0 := by simp at h₁; omega
  subst hj
  simp only [Prod.mk.injEq, and_true] at this
  simp [Array.make, this]

/-- `absorb_buffer` absorbs a full buffer and empties it. -/
theorem absorb_buffer_full (r : Usize) (q : ℕ) (hr : r.val = 8 * q) (hq : q ≤ 25)
    (st : XofState r) (a : _root_.Array UInt64) (ha : a.size = 25) (hst : st.inner = ofLanes a)
    (hk : st.buf_len = r) :
    xof.KeccakXofStateSTATE1RATE.absorb_buffer laneInst absorbInst st =
      ok (withLanes { st with buf_len := 0#usize }
        (Keccak.f1600 (xorBlock a q fun i => toUInt8 ((buf0 st).val.getD i 0#u8)))) := by
  simp only [xof.KeccakXofStateSTATE1RATE.absorb_buffer, hk, ite_true, buf_to_slices_eq, bind_ok,
    KeccakStateU641.Insts.Libcrux_sha3TraitsAbsorb1.load_block]
  rw [index_make _ _ 0#usize (by simp)]
  simp only [bind_ok, hst]
  rw [load_block_eq r a ha _ 0#usize q hr hq (by simp)]
  simp only [bind_ok]
  rw [keccakf1600_ofLanes _ (size_xorBlock _ _ _)]
  simp only [bind_ok]
  refine congrArg (fun x => ok (withLanes { st with buf_len := 0#usize } (Keccak.f1600 x)))
    (xorBlock_congr _ _ fun i _ => ?_)
  simp [byteAt, buf0, Array.to_slice]

/-- `absorb_buffer` does nothing to a buffer that is not full. -/
theorem absorb_buffer_not (r : Usize) (st : XofState r) (hk : st.buf_len ≠ r) :
    xof.KeccakXofStateSTATE1RATE.absorb_buffer laneInst absorbInst st = ok st := by
  simp [xof.KeccakXofStateSTATE1RATE.absorb_buffer, hk]

/-! ## Absorbing a part -/

/-- The state `st` has absorbed the bytes `l`: the full blocks of `l` are in the lanes, and the
rest of `l` is at the start of the buffer. Nothing has been squeezed. -/
structure XofAbsorbed (r : Usize) (q : ℕ) (st : XofState r) (l : List UInt8) : Prop where
  inner : st.inner = ofLanes (absorbBlocks l q (l.length / r.val) (_root_.Array.replicate 25 0))
  len : st.buf_len.val = l.length % r.val
  buf : ∀ i < l.length % r.val,
    toUInt8 ((buf0 st).val.getD i 0#u8) = l.getD (l.length / r.val * r.val + i) 0
  pos : st.squeeze_pos = r
  sponge : st.sponge = false

/-- The end of `absorb_full`: the full blocks of the input from `c` on. -/
theorem absorb_full_rest (r : Usize) (q : ℕ) (hr : r.val = 8 * q) (hq : 0 < q) (hq' : q ≤ 25)
    (st : XofState r) (a : _root_.Array UInt64) (ha : a.size = 25) (hst : st.inner = ofLanes a)
    (s : Slice U8) (c : Usize) (hc : c.val ≤ s.val.length) :
    ∃ rem : Usize, rem.val = (s.val.length - c.val) % r.val ∧
      (do
        let s1 ← Array.index_usize (Array.make 1#usize [s]) 0#usize
        let i := Slice.len s1
        let input_to_consume ← i - c
        let num_blocks ← input_to_consume / r
        let remainder ← input_to_consume % r
        let self3 ← xof.KeccakXofStateSTATE1RATE.absorb_blocks laneInst absorbInst st s1 c
          num_blocks
        ok (remainder, self3)) =
      ok (rem, withLanes st (absorbBlocks ((s.val.map toUInt8).drop c.val) q
        ((s.val.length - c.val) / r.val) a)) := by
  have v := val_wrapping_sub (Slice.len s) c (by simpa using hc)
  have hL : (Slice.len s).val = s.val.length := by simp
  rw [hL] at v
  obtain ⟨nb, hnb, hdiv⟩ := div_eq (Usize.wrapping_sub (Slice.len s) c) r (by omega)
  obtain ⟨rem, hrem, hmod⟩ := mod_eq (Usize.wrapping_sub (Slice.len s) c) r (by omega)
  rw [v] at hnb hrem
  refine ⟨rem, hrem, ?_⟩
  have hle : c.val + nb.val * r.val ≤ s.val.length := by
    rw [hnb]
    have := Nat.div_mul_le_self (s.val.length - c.val) r.val
    omega
  have e : Slice.len s - c = ok _ := usize_sub (by simpa using hc)
  simp only [index_input, bind_ok, e, hdiv, hmod]
  rw [absorb_blocks_eq r q hr hq' st a ha hst s c nb hle, hnb, bind_ok]

/-- What `absorb_full` leaves: the full blocks of `l'` in the lanes, the first bytes of its rest in
the buffer, and the number `rem` of bytes of the rest still to copy. -/
structure FullAbsorbed (r : Usize) (q : ℕ) (st : XofState r) (rem : Usize) (l' : List UInt8) :
    Prop where
  inner : st.inner = ofLanes (absorbBlocks l' q (l'.length / r.val) (_root_.Array.replicate 25 0))
  len : st.buf_len.val + rem.val = l'.length % r.val
  buf : ∀ i < st.buf_len.val,
    toUInt8 ((buf0 st).val.getD i 0#u8) = l'.getD (l'.length / r.val * r.val + i) 0
  pos : st.squeeze_pos = r
  sponge : st.sponge = false

/-- Reading inside a prefix. -/
theorem getD_take {β : Type} (l : List β) (n i : ℕ) {d : β} (hi : i < n) :
    (l.take n).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ite_true]

/-- **`absorb_full`** absorbs every block that the buffer and the input complete. -/
theorem absorb_full_eq (r : Usize) (q : ℕ) (hr : r.val = 8 * q) (hq : 0 < q) (hq' : q ≤ 25)
    (st : XofState r) (l : List UInt8) (h : XofAbsorbed r q st l) (s : Slice U8) :
    ∃ rem st', xof.KeccakXofStateSTATE1RATE.absorb_full laneInst absorbInst st
        (Array.make 1#usize [s]) = ok (rem, st') ∧ rem.val ≤ s.val.length ∧
      FullAbsorbed r q st' rem (l ++ s.val.map toUInt8) := by
  set m := s.val.map toUInt8 with hm
  set L := l.length with hLdef
  set S := s.val.length with hSdef
  have hmS : m.length = S := by simp [hm, hSdef]
  have hr0 : 0 < r.val := by omega
  have hk : st.buf_len.val = L % r.val := h.len
  have hkr : L % r.val < r.val := Nat.mod_lt _ hr0
  have hdm := Nat.div_add_mod' L r.val
  have hlen' : (l ++ m).length = L + S := by simp [hmS, hLdef]
  have hzero : (_root_.Array.replicate 25 (0 : UInt64)).size = 25 := by simp
  set A0 := absorbBlocks l q (L / r.val) (_root_.Array.replicate 25 0) with hA0
  have hA0s : A0.size = 25 := size_absorbBlocks _ _ _ _ hzero
  -- the blocks of `l` are those of `l ++ m`
  have hA0' : A0 = absorbBlocks (l ++ m) q (L / r.val) (_root_.Array.replicate 25 0) :=
    absorbBlocks_congr _ _ _ fun i hi => (List.getD_append _ _ _ _ (by
      rw [← hr] at hi; have := Nat.div_mul_le_self L r.val; omega)).symm
  have hassert : massert (st.buf_len ≤ r) = ok () :=
    massert_of (show st.buf_len.val ≤ r.val by omega)
  by_cases hA : L % r.val ≠ 0 ∧ r.val - L % r.val ≤ S
  · -- the buffer and the start of the input make a block
    obtain ⟨b, hb, hfill⟩ := fill_buffer_fill st s (by omega) (by omega) (by omega)
    set c := Usize.wrapping_sub r st.buf_len with hcdef
    have vc : c.val = r.val - L % r.val := by rw [hcdef, val_wrapping_sub _ _ (by omega), hk]
    set st1 := { st with buf := st.buf.set 0#usize b, buf_len := r }
    have hb1 : buf0 st1 = b := by
      simp [buf0, st1, List.getD_eq_getElem?_getD]
    set A1 := Keccak.f1600 (xorBlock A0 q fun i => toUInt8 ((buf0 st1).val.getD i 0#u8))
    have hA1 : A1 = absorbBlocks (l ++ m) q (L / r.val + 1) (_root_.Array.replicate 25 0) := by
      rw [absorbBlocks_succ, ← hA0', ← hr]
      refine congrArg Keccak.f1600 (xorBlock_congr _ _ fun i hi => ?_)
      rw [hb1, hb]
      have hb0 : (buf0 st).val.length = r.val := (buf0 st).property
      have hbl : ((buf0 st).val.take st.buf_len.val).length = L % r.val := by
        rw [List.length_take, hk]; omega
      by_cases hik : i < L % r.val
      · rw [List.getD_append _ _ _ _ (by omega), getD_take _ _ _ (by omega),
          h.buf i hik, List.getD_append _ _ _ _ (by omega)]
      · rw [List.getD_append_right _ _ _ _ (by omega), hbl, getD_take _ _ _ (by omega),
          List.getD_append_right _ _ _ _ (by omega)]
        rw [show L / r.val * r.val + i - l.length = i - L % r.val by omega]
        simp only [hm, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases s.val[i - L % r.val]? <;> rfl
    obtain ⟨rem, hrem, hrest⟩ := absorb_full_rest r q hr hq hq'
      (withLanes { st1 with buf_len := 0#usize } A1) A1 (size_f1600 _) rfl s c (by omega)
    refine ⟨rem, withLanes (withLanes { st1 with buf_len := 0#usize } A1)
      (absorbBlocks ((s.val.map toUInt8).drop c.val) q ((s.val.length - c.val) / r.val) A1), ?_,
      by rw [hrem]; exact (Nat.mod_le _ _).trans (by omega), ?_⟩
    · simp only [xof.KeccakXofStateSTATE1RATE.absorb_full, hassert, hfill, bind_ok,
        uncurry_apply_pair]
      rw [absorb_buffer_full r q hr hq' st1 A0 hA0s h.inner rfl]
      simp only [bind_ok]
      exact hrest
    · have hq2 : L / r.val * r.val + r.val = L + c.val := by rw [vc]; omega
      have hdiv : (L + S) / r.val = L / r.val + 1 + (S - c.val) / r.val := by
        have := Nat.div_add_mod' (S - c.val) r.val
        rw [show L + S = (S - c.val) % r.val + (L / r.val + 1 + (S - c.val) / r.val) * r.val by
          rw [Nat.add_mul, Nat.add_mul]; omega, Nat.add_mul_div_right _ _ hr0,
          Nat.div_eq_of_lt (Nat.mod_lt _ hr0), Nat.zero_add]
      have hmod : (L + S) % r.val = (S - c.val) % r.val := by
        rw [show L + S = (L / r.val + 1) * r.val + (S - c.val) by rw [Nat.add_mul]; omega,
          Nat.add_comm, Nat.add_mul_mod_self_right]
      refine ⟨?_, ?_, ?_, h.pos, h.sponge⟩
      · simp only [hlen', hdiv, hA1, absorbBlocks_add]
        congr 2
        have hle : l.length ≤ (L / r.val + 1) * r.val := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [← hr, List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append,
          show (L / r.val + 1) * r.val - l.length = c.val by rw [Nat.add_mul, Nat.one_mul]; omega]
      · simp only [hlen', hmod, hrem, show (0#usize).val = 0 from rfl, Nat.zero_add]
        rfl
      · intro i hi
        simp at hi
  · -- nothing is completed before the full blocks of the input
    have hnone := fill_buffer_none st s (by omega) (by
      by_cases h0 : L % r.val = 0
      · left; omega
      · right; omega)
    have hne : st.buf_len ≠ r := fun he => by rw [he] at hk; omega
    have hk' : st.buf_len.val = L % r.val := hk
    obtain ⟨rem, hrem, hrest⟩ := absorb_full_rest r q hr hq hq' st A0 hA0s h.inner s 0#usize
      (Nat.zero_le _)
    simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, List.drop_zero] at hrem hrest
    refine ⟨rem, withLanes st (absorbBlocks (s.val.map toUInt8) q (s.val.length / r.val) A0), ?_,
      by rw [hrem]; exact Nat.mod_le _ _, ?_⟩
    · simp only [xof.KeccakXofStateSTATE1RATE.absorb_full, hassert, hnone, bind_ok,
        uncurry_apply_pair]
      rw [absorb_buffer_not r st hne]
      simp only [bind_ok]
      exact hrest
    · by_cases h0 : L % r.val = 0
      · -- the buffer is empty: the blocks of the input continue those of `l`
        have hdiv : (L + S) / r.val = L / r.val + S / r.val := by
          rw [show L + S = S + L / r.val * r.val by omega, Nat.add_mul_div_right _ _ hr0,
            Nat.add_comm]
        have hmod : (L + S) % r.val = S % r.val := by
          rw [show L + S = S + L / r.val * r.val by omega, Nat.add_mul_mod_self_right]
        refine ⟨?_, ?_, ?_, h.pos, h.sponge⟩
        · simp only [hlen', hdiv, absorbBlocks_add, ← hA0']
          congr 2
          rw [← hr, show L / r.val * r.val = l.length by omega, List.drop_left]
        · simp only [hk', h0, hlen', hmod, hrem, Nat.zero_add]
          rfl
        · intro i hi
          simp [hk', h0] at hi
      · -- the input does not complete the buffer
        have hSlt : S < r.val - L % r.val := by omega
        have hdiv : (L + S) / r.val = L / r.val := by
          rw [show L + S = (L % r.val + S) + L / r.val * r.val by omega,
            Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod : (L + S) % r.val = L % r.val + S := by
          rw [show L + S = (L % r.val + S) + L / r.val * r.val by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hS0 : S / r.val = 0 := Nat.div_eq_of_lt (by omega)
        refine ⟨?_, ?_, ?_, h.pos, h.sponge⟩
        · show ofLanes (absorbBlocks (s.val.map toUInt8) q (s.val.length / r.val) A0) = _
          rw [hlen', hdiv, ← hSdef, hS0, absorbBlocks_zero, hA0']
        · simp only [hk', hlen', hmod, hrem]
          rw [Nat.mod_eq_of_lt (show S < r.val by omega)]
        · intro i hi
          simp only [buf0] at hi ⊢
          rw [hk'] at hi
          have hb := h.buf i hi
          simp only [buf0] at hb
          rw [hb, hlen', hdiv, List.getD_append _ _ _ _ (by omega)]

/-- **`absorb`** extends the absorbed bytes by those of the slice. -/
theorem xof_absorb_eq (r : Usize) (q : ℕ) (hr : r.val = 8 * q) (hq : 0 < q) (hq' : q ≤ 25)
    (st : XofState r) (l : List UInt8) (h : XofAbsorbed r q st l) (s : Slice U8) :
    ∃ st', xof.KeccakXofStateSTATE1RATE.absorb laneInst absorbInst st (Array.make 1#usize [s]) =
      ok st' ∧ XofAbsorbed r q st' (l ++ s.val.map toUInt8) := by
  obtain ⟨rem, st1, hfull, hremS, hf⟩ := absorb_full_eq r q hr hq hq' st l h s
  set l' := l ++ s.val.map toUInt8 with hl'
  have hr0 : 0 < r.val := by omega
  have hlt := Nat.mod_lt l'.length hr0
  have hdm := Nat.div_add_mod' l'.length r.val
  have hSl : s.val.length ≤ l'.length := by simp [hl']
  by_cases h0 : rem > 0#usize
  · have hmax : s.val.length ≤ Usize.max := s.property
    have v1 := val_wrapping_add st1.buf_len rem (by have := hf.len; scalar_tac)
    have v2 := val_wrapping_sub (Slice.len s) rem (by simpa using hremS)
    have hL : (Slice.len s).val = s.val.length := by simp
    rw [hL] at v2
    have hb0 : (buf0 st1).val.length = r.val := (buf0 st1).property
    set t := Slice.from (s.val.slice (s.val.length - rem.val) s.val.length) (by scalar_tac)
      with htdef
    have htl : t.val.length = rem.val := by
      simp [htdef, List.slice]; omega
    refine ⟨{ st1 with buf := st1.buf.set 0#usize (Array.from ((buf0 st1).val.setSlice!
        st1.buf_len.val t.val) (by simp)), buf_len := Usize.wrapping_add st1.buf_len rem }, ?_,
      ?_⟩
    · have e1 : st1.buf_len + rem = ok _ := usize_add (by have := hf.len; scalar_tac)
      have e2 : Slice.len s - rem = ok _ := usize_sub (by simpa using hremS)
      have hassert : massert (Usize.wrapping_add st1.buf_len rem ≤ r) = ok () :=
        massert_of (show (Usize.wrapping_add st1.buf_len rem).val ≤ r.val by
          have := hf.len
          omega)
      simp only [xof.KeccakXofStateSTATE1RATE.absorb, hfull, bind_ok, uncurry_apply_pair,
        ite_eq_left h0, index_input, e1, e2, hassert]
      rw [index_mut_eq _ _ (Array.repeat r 0#u8) (by decide)]
      simp only [bind_ok, uncurry_apply_pair]
      rw [show st1.buf.val.getD (0#usize).val (Array.repeat r 0#u8) = buf0 st1 from rfl,
        array_index_mut_range _ _ _ (by omega) (by rw [v1]; have := hf.len; omega)]
      simp only [bind_ok, uncurry_apply_pair]
      rw [index_range s _ _ (by rw [v2]; omega) (by rw [hL])]
      simp only [bind_ok, v2, hL]
      rw [copy_from_slice_eq _ _ _ (by
        simp only [Slice.from_val, List.slice, List.length_take, List.length_drop, v1, hb0]
        have := hf.len
        omega)]
      simp only [bind_ok, Slice.from_val, htdef]
    · have hk := hf.len
      have hsl : t.val = (List.range rem.val).map fun j =>
          s.val.getD (s.val.length - rem.val + j) 0#u8 := by
        rw [htdef, Slice.from_val, slice_eq_map _ _ _ 0#u8 le_rfl,
          show s.val.length - (s.val.length - rem.val) = rem.val by omega]
      refine ⟨hf.inner, by rw [v1]; exact hk, fun i hi => ?_, hf.pos, hf.sponge⟩
      have hb' : buf0 { st1 with buf := st1.buf.set 0#usize (Array.from ((buf0 st1).val.setSlice!
          st1.buf_len.val t.val) (by simp)), buf_len := Usize.wrapping_add st1.buf_len rem } =
          Array.from ((buf0 st1).val.setSlice! st1.buf_len.val t.val) (by simp) := by
        have h1 : st1.buf.val.length = 1 := st1.buf.property
        unfold buf0
        simp [List.getD_eq_getElem?_getD, h1]
      rw [hb', Array.from_val, hsl, setSlice!_eq_overwrite _ _ _ _ (by rw [hb0]; omega),
        getD_overwrite _ _ _ _ _ _ (by rw [hb0]; omega)]
      split_ifs with hik
      · have hll : l'.length = l.length + s.val.length := by simp [hl']
        rw [← byteAt, byteAt_eq_getD, List.getD_append_right _ _ _ _ (by omega)]
        congr 1
        omega
      · exact hf.buf i (by omega)
  · have hr0' : rem.val = 0 := by scalar_tac
    have hk := hf.len
    refine ⟨st1, by simp only [xof.KeccakXofStateSTATE1RATE.absorb, hfull, bind_ok,
      uncurry_apply_pair, ite_eq_right h0], hf.inner, by omega, fun i hi => hf.buf i (by omega),
      hf.pos, hf.sponge⟩

/-! ## A new state and the last block -/

/-- **`new`** has absorbed nothing. -/
theorem xof_new_eq (r : Usize) (q : ℕ) :
    ∃ st, xof.KeccakXofStateSTATE1RATE.new r laneInst = ok st ∧ XofAbsorbed r q st [] := by
  refine ⟨_, by simp only [xof.KeccakXofStateSTATE1RATE.new, new_eq, bind_ok,
    xof.KeccakXofStateSTATE1RATE.zero_block]; rfl, ?_, ?_, ?_, rfl, rfl⟩
  · simp [absorbBlocks_zero]
  · simp
  · intro i hi; simp at hi

/-- **`absorb_final`** absorbs the last bytes `s` and then the padded last block: the lanes are
those of the model's sponge after absorbing all the bytes. -/
theorem xof_absorb_final_eq (r : Usize) (q : ℕ) (hr : r.val = 8 * q) (hq : 0 < q) (hq' : q ≤ 25)
    (pad : U8) (st : XofState r) (l₀ : List UInt8) (h : XofAbsorbed r q st l₀) (s : Slice U8) :
    ∃ st', xof.KeccakXofStateSTATE1RATE.absorb_final pad laneInst absorbInst st
        (Array.make 1#usize [s]) = ok st' ∧
      st'.inner = ofLanes (Keccak.absorb ⟨(l₀ ++ s.val.map toUInt8).toArray⟩ r.val (toUInt8 pad)) ∧
      st'.squeeze_pos = r ∧ st'.sponge = false := by
  obtain ⟨st1, h1, ha⟩ := xof_absorb_eq r q hr hq hq' st l₀ h s
  generalize l₀ ++ s.val.map toUInt8 = l at ha ⊢
  have hr0 : 0 < r.val := by omega
  have hk := ha.len
  have hlt := Nat.mod_lt l.length hr0
  have hb0 : (buf0 st1).val.length = r.val := (buf0 st1).property
  have hzero : (_root_.Array.replicate 25 (0 : UInt64)).size = 25 := by simp
  refine ⟨{ st1 with inner := ofLanes (Keccak.absorb ⟨l.toArray⟩ r.val (toUInt8 pad)) }, ?_,
    rfl,
    ha.pos, ha.sponge⟩
  simp only [xof.KeccakXofStateSTATE1RATE.absorb_final, h1, bind_ok, buf_to_slices_eq,
    KeccakStateU641.Insts.Libcrux_sha3TraitsAbsorb1.load_last]
  rw [index_make _ _ 0#usize (by simp)]
  simp only [bind_ok, ha.inner]
  rw [load_last_eq r pad _ (size_absorbBlocks _ _ _ _ hzero) _ 0#usize st1.buf_len q hr hq'
    (by omega) (by simp [Array.to_slice]; omega)]
  simp only [bind_ok]
  rw [keccakf1600_ofLanes _ (size_xorBlock _ _ _)]
  simp only [bind_ok]
  rw [hr, absorb_eq _ q _ hq hq', ← hr]
  refine congrArg (fun x => ok { st1 with inner := ofLanes (Keccak.f1600 x) })
    (xorBlock_congr _ _ fun i _ => ?_)
  simp only [lastBlock, hk, byteAt, Array.to_slice, show (0#usize).val = 0 from rfl, Nat.zero_add]
  split_ifs <;> first
    | rfl
    | (simp only [List.getElem_cons_zero, Slice.from_val]
       rw [← ha.buf i ‹i < l.length % r.val›]; rfl)

/-! ## Squeezing -/

/-- The portable instance of squeezing from the state. -/
abbrev squeezeInst : traits.Squeeze RustState U64 :=
  KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64

/-- The loop of `squeeze` writes the full blocks after the first, from the start of the output. -/
theorem squeeze_loop_eq (r n : Usize) (a : _root_.Array UInt64) (ha : a.size = 25)
    (hr : r.val ≤ 200) (hn0 : 1 ≤ n.val) (l : List U8) (s : Slice U8)
    (hs : s.val = overwrite l 0 r.val (xofOut a r.val)) (hn : n.val * r.val ≤ l.length) :
    ∃ s' : Slice U8, xof.KeccakXofStateSTATE1RATE.squeeze_loop r laneInst squeezeInst
        ⟨1#usize, n⟩ (ofLanes a) s 0#usize = ok (ofLanes (Keccak.f1600^[n.val - 1] a), s') ∧
      s'.val = overwrite l 0 (n.val * r.val) (xofOut a r.val) := by
  have hl : s.val.length = l.length := by simp [hs]
  have hmax : s.val.length ≤ Usize.max := s.property
  let step : _root_.Array UInt64 × Slice U8 → ℕ → _root_.Array UInt64 × Slice U8 :=
    fun t i =>
    (Keccak.f1600 t.1,
      Slice.from (overwrite t.2.val (i * r.val) r.val (outByte (Keccak.f1600 t.1))) (by simp))
  have hstep : ∀ m, ((List.range' 1 m).foldl step (a, s)).1 = Keccak.f1600^[m] a ∧
      ((List.range' 1 m).foldl step (a, s)).2.val =
        overwrite l 0 ((m + 1) * r.val) (xofOut a r.val) := by
    intro m
    induction m with
    | zero => simp [hs]
    | succ m ih =>
      rw [List.range'_concat, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step, Slice.from_val, ih, Nat.one_mul,
        ← Function.iterate_succ_apply' Keccak.f1600 m a, true_and]
      rw [Nat.add_comm 1 m, overwrite_block a l r.val (m + 1) r.val le_rfl, ← Nat.succ_mul]
  have key := loop_range_eq_foldl_of_inv
    (fun (iter1, ks1, out1) => xof.KeccakXofStateSTATE1RATE.squeeze_loop.body r laneInst
      squeezeInst 0#usize iter1 ks1 out1)
    (fun t : _root_.Array UInt64 × Slice U8 => (ofLanes t.1, t.2)) step
    (fun t => t.2.val.length = l.length ∧ t.1.size = 25) 1#usize n ?_ ?_ (a, s) ⟨hl, ha⟩
  · have h := hstep (n.val - 1)
    refine ⟨((List.range' 1 (n.val - 1)).foldl step (a, s)).2, ?_, ?_⟩
    · rw [← h.1]
      exact key
    · rw [h.2, show n.val - 1 + 1 = n.val by omega]
  · intro i t _ hi ht
    refine ⟨⟨by simp [step, ht.1], size_f1600 _⟩, ?_⟩
    obtain ⟨i', hi', hnext⟩ := next_of_lt i n hi
    refine ⟨i', hi', ?_⟩
    have hir : i.val * r.val + r.val ≤ l.length := by
      calc i.val * r.val + r.val = (i.val + 1) * r.val := by ring
        _ ≤ n.val * r.val := Nat.mul_le_mul_right _ hi
        _ ≤ _ := hn
    have v := val_wrapping_mul i r (by omega)
    have v0 := val_wrapping_add 0#usize (Usize.wrapping_mul i r) (by
      rw [v, show (0#usize).val = 0 from rfl]; omega)
    obtain ⟨o, ho, hov⟩ := store_block_eq r (Keccak.f1600 t.1) (size_f1600 _) t.2
      (Usize.wrapping_add 0#usize (Usize.wrapping_mul i r)) r hr (by
        rw [v0, v, show (0#usize).val = 0 from rfl]; omega)
    have e1 : i * r = ok _ := usize_mul (by omega)
    have e2 : 0#usize + Usize.wrapping_mul i r = ok _ := usize_add (by
      rw [v, show (0#usize).val = 0 from rfl]; omega)
    simp only [xof.KeccakXofStateSTATE1RATE.squeeze_loop.body, hnext, bind_ok,
      uncurry_apply_pair, e1, e2, KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze]
    rw [keccakf1600_ofLanes _ ht.2]
    simp only [bind_ok, ho, step]
    refine congrArg (fun x => ok (cont ((⟨i', n⟩ : core.ops.range.Range Usize), _, x))) ?_
    rw [v0, v, show (0#usize).val = 0 from rfl, Nat.zero_add] at hov
    exact eq_from _ hov
  · intro i t hi
    simp [xof.KeccakXofStateSTATE1RATE.squeeze_loop.body, next_of_not_lt i _ hi]

/-- **The first `squeeze` after `absorb_final`** writes the start of the model's output, for every
output length. -/
theorem xof_squeeze_eq (r : Usize) (hr0 : 0 < r.val) (hr : r.val ≤ 200) (st : XofState r)
    (a : _root_.Array UInt64) (ha : a.size = 25) (hst : st.inner = ofLanes a)
    (hpos : st.squeeze_pos = r) (hsp : st.sponge = false) (out : Slice U8) :
    ∃ st' out', xof.KeccakXofStateSTATE1RATE.squeeze laneInst squeezeInst st out =
        ok (st', out') ∧ out'.val = (List.range out.val.length).map (xofOut a r.val) := by
  have hL : (Slice.len out).val = out.val.length := by simp
  have hmax : out.val.length ≤ Usize.max := out.property
  have h0 : (0#usize).val = 0 := rfl
  by_cases hz : Slice.len out = 0#usize
  · have hz' : out.val.length = 0 := by rw [← hL, hz]; rfl
    refine ⟨st, out, by simp only [xof.KeccakXofStateSTATE1RATE.squeeze, hz, ite_true], ?_⟩
    rw [hz', List.eq_nil_of_length_eq_zero hz']
    rfl
  have hn0 : out.val.length ≠ 0 := fun h => hz (by scalar_tac)
  have v1 := val_wrapping_sub (Slice.len out) 0#usize (by rw [h0]; omega)
  rw [h0, Nat.sub_zero, hL] at v1
  obtain ⟨nb, hnb, hdiv⟩ := div_eq (Usize.wrapping_sub (Slice.len out) 0#usize) r (by omega)
  rw [v1] at hnb
  have hnbr : nb.val * r.val ≤ out.val.length := by rw [hnb]; exact Nat.div_mul_le_self _ _
  have v2 := val_wrapping_mul nb r (by omega)
  have v3 := val_wrapping_add 0#usize (Usize.wrapping_mul nb r) (by rw [v2, h0]; omega)
  rw [v2, h0, Nat.zero_add] at v3
  have hdm := Nat.div_add_mod' out.val.length r.val
  have hlt := Nat.mod_lt out.val.length hr0
  have hbuf : st.squeeze_buf.val.length = r.val := st.squeeze_buf.property
  have hnot : ¬ st.squeeze_pos < r := by rw [hpos]; exact lt_irrefl _
  have hne : ¬ (0#usize = Slice.len out) := fun h => hz h.symm
  have e1 : Slice.len out - 0#usize = ok _ := usize_sub (by rw [h0]; omega)
  have e2 : nb * r = ok _ := usize_mul (by omega)
  have e3 : 0#usize + Usize.wrapping_mul nb r = ok _ := usize_add (by rw [v2, h0]; omega)
  simp only [xof.KeccakXofStateSTATE1RATE.squeeze, ite_eq_right hz, ite_eq_right hnot, bind_ok,
    hsp, Bool.false_eq_true, ite_false, lift, hst]
  simp only [uncurry_apply_pair, e1]
  rw [ite_eq_right hne, bind_ok, hdiv]
  simp only [bind_ok, e2, e3, Array.to_slice_mut,
    KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze]
  by_cases hb0 : nb = 0#usize
  · rw [ite_eq_left hb0]
    have hnbv : nb.val = 0 := by rw [hb0]; rfl
    have hsm : out.val.length < r.val := by
      rw [hnbv] at hnb; exact (Nat.div_eq_zero_iff_lt hr0).mp hnb.symm
    obtain ⟨o, ho, hov⟩ := store_block_eq r a ha st.squeeze_buf.to_slice 0#usize r hr (by simp)
    simp only [uncurry_apply_pair]
    rw [ho]
    simp only [bind_ok]
    rw [index_mut_range _ _ _ (by rw [h0]; omega) (by rw [hL])]
    simp only [bind_ok, uncurry_apply_pair]
    have hol : o.val.length = r.val := by simp [hov]
    rw [array_index_to _ _ (by rw [v1]; omega)]
    simp only [bind_ok]
    have hfs : (st.squeeze_buf.from_slice o).val = o.val := Array.from_slice_val _ _ hol
    rw [copy_from_slice_eq _ _ _ (by
      simp only [Slice.from_val, List.slice, hfs, v1, hL]; simp; omega)]
    simp only [bind_ok]
    refine ⟨_, _, rfl, ?_⟩
    simp only [Slice.from_val, hfs, hov, v1, h0, List.slice, List.drop_zero, Nat.sub_zero]
    have htl : (st.squeeze_buf.to_slice).val.length = r.val := by simp [hbuf]
    rw [← htl, overwrite_all, htl, ← List.map_take, List.take_range, Nat.min_eq_left hsm.le]
    rw [setSlice!_eq_overwrite _ _ _ _ (by simp), overwrite_all]
    refine List.map_congr_left fun k hk => ?_
    simpa using outByte_iterate a r.val 0 k (by have := List.mem_range.mp hk; omega)
  · rw [ite_eq_right hb0]
    have hnv : 1 ≤ nb.val := by scalar_tac
    have hle : 1 * r.val ≤ nb.val * r.val := Nat.mul_le_mul_right _ hnv
    have hnr : nb.val * r.val + out.val.length % r.val = out.val.length := by
      rw [hnb]; exact Nat.div_add_mod' _ _
    obtain ⟨o, ho, hov⟩ := store_block_eq r a ha out 0#usize r hr (by omega)
    have hov' : o.val = overwrite out.val 0 r.val (xofOut a r.val) := by
      rw [hov, h0]
      refine overwrite_congr _ _ _ fun k hk => ?_
      simpa using outByte_iterate a r.val 0 k hk
    obtain ⟨s', hs, hsv⟩ := squeeze_loop_eq r nb a ha hr hnv out.val o hov' (by omega)
    rw [ho]
    simp only [bind_ok]
    rw [hs]
    simp only [bind_ok, uncurry_apply_pair]
    have v4 := val_wrapping_sub (Slice.len out)
      (Usize.wrapping_add 0#usize (Usize.wrapping_mul nb r))
      (by rw [v3, hL]; omega)
    rw [v3, hL] at v4
    have e4 : Slice.len out - Usize.wrapping_add 0#usize (Usize.wrapping_mul nb r) = ok _ :=
      usize_sub (by rw [v3, hL]; omega)
    rw [e4, bind_ok]
    have hsl : s'.val.length = out.val.length := by simp [hsv]
    by_cases ht : out.val.length - nb.val * r.val = 0
    · have ht' : ¬ (Usize.wrapping_sub (Slice.len out)
          (Usize.wrapping_add 0#usize (Usize.wrapping_mul nb r)) > 0#usize) := by scalar_tac
      rw [ite_eq_right ht']
      refine ⟨_, _, rfl, ?_⟩
      rw [hsv, show nb.val * r.val = out.val.length by omega, overwrite_all]
    · have ht' : Usize.wrapping_sub (Slice.len out)
          (Usize.wrapping_add 0#usize (Usize.wrapping_mul nb r)) > 0#usize := by scalar_tac
      rw [ite_eq_left ht']
      have hf : Keccak.f1600 (Keccak.f1600^[nb.val - 1] a) = Keccak.f1600^[nb.val] a := by
        rw [← Function.iterate_succ_apply' Keccak.f1600, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hnv]
      rw [keccakf1600_ofLanes _ (size_iterate a ha _), hf]
      simp only [bind_ok]
      obtain ⟨o2, ho2, hov2⟩ := store_block_eq r (Keccak.f1600^[nb.val] a) (size_iterate a ha _)
        st.squeeze_buf.to_slice 0#usize r hr (by simp)
      rw [ho2]
      simp only [bind_ok]
      rw [index_mut_range _ _ _ (by rw [v3]; omega) (by rw [hL, hsl])]
      simp only [bind_ok, uncurry_apply_pair]
      have hol : o2.val.length = r.val := by simp [hov2]
      rw [array_index_to _ _ (by rw [v4]; omega)]
      simp only [bind_ok]
      have hfs : (st.squeeze_buf.from_slice o2).val = o2.val := Array.from_slice_val _ _ hol
      rw [copy_from_slice_eq _ _ _ (by
        simp only [Slice.from_val, List.slice, hfs, v4, v3, hL]; simp; omega)]
      simp only [bind_ok]
      refine ⟨_, _, rfl, ?_⟩
      have htl : (st.squeeze_buf.to_slice).val.length = r.val := by simp [hbuf]
      simp only [Slice.from_val, hfs, hov2, v4, v3, h0, List.slice, List.drop_zero, Nat.sub_zero]
      rw [← htl, overwrite_all, htl, ← List.map_take, List.take_range,
        Nat.min_eq_left (by omega), setSlice!_eq_overwrite _ _ _ _ (by rw [hsl]; omega), hsv,
        overwrite_block _ _ _ _ _ (by omega), show nb.val * r.val + (out.val.length -
          nb.val * r.val) = out.val.length by omega, overwrite_all]

/-! ## `Shake256Xof` -/

/-- The hasher `x` has absorbed the bytes `l`. -/
abbrev ShakeAbsorbed (x : portable.incremental.Shake256Xof) (l : List UInt8) : Prop :=
  XofAbsorbed 136#usize 17 x.state l

/-- **`Shake256Xof::new`** has absorbed nothing. -/
theorem shake256Xof_new_eq :
    ∃ x, portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.new =
      ok x ∧ ShakeAbsorbed x [] := by
  obtain ⟨st, h, ha⟩ := xof_new_eq 136#usize 17
  refine ⟨⟨st⟩, ?_, ha⟩
  simp only [portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.new, h,
    bind_ok]

/-- **`Shake256Xof::absorb`** appends the bytes of the slice. -/
theorem shake256Xof_absorb_eq (x : portable.incremental.Shake256Xof) (l : List UInt8)
    (h : ShakeAbsorbed x l) (s : Slice U8) :
    ∃ x',
      portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb x s =
      ok x' ∧ ShakeAbsorbed x' (l ++ s.val.map toUInt8) := by
  obtain ⟨st, h1, ha⟩ := xof_absorb_eq 136#usize 17 rfl (by decide) (by decide) x.state l h s
  refine ⟨⟨st⟩, ?_, ha⟩
  simp only [portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb,
    h1, bind_ok]

/-- **`Shake256Xof::absorb_final`, then one `squeeze`, is SHAKE256** of the absorbed bytes and
the last ones, for every output length. -/
theorem shake256Xof_absorb_final_squeeze_eq (x : portable.incremental.Shake256Xof) (l : List UInt8)
    (h : ShakeAbsorbed x l) (s : Slice U8) (out : Slice U8) :
    ∃ x' x'' out',
      portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb_final x
        s = ok x' ∧
      portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.squeeze x' out =
        ok (x'', out') ∧
      toByteArray out'.val = Keccak.shake256 ⟨(l ++ s.val.map toUInt8).toArray⟩ out.val.length := by
  obtain ⟨st, h1, hin, hpos, hsp⟩ :=
    xof_absorb_final_eq 136#usize 17 rfl (by decide) (by decide) 31#u8 x.state l h s
  generalize l ++ s.val.map toUInt8 = l at hin ⊢
  set A := Keccak.absorb ⟨l.toArray⟩ (136#usize).val (toUInt8 31#u8) with hA
  have hsize : A.size = 25 := by
    rw [hA, show (136#usize).val = 8 * 17 from rfl, absorb_eq _ 17 _ (by decide) (by decide)]
    exact size_f1600 _
  obtain ⟨st', o, h2, hov⟩ := xof_squeeze_eq 136#usize (by decide) (by decide) st A hsize hin
    hpos hsp out
  refine ⟨⟨st⟩, ⟨st'⟩, o, ?_, ?_, ?_⟩
  · simp only [
      portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb_final,
      h1, bind_ok]
  · simp only [
      portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.squeeze,
      h2, bind_ok, uncurry_apply_pair]
  · apply ByteArray.ext
    apply _root_.Array.toList_inj.mp
    rw [Keccak.shake256, toList_squeezeXof _ _ _ (by omega), toByteArray, hov]
    simp [xofOut, Function.comp_def, hA]
    intro _ _
    rfl

/-- **`Shake256Xof::absorb_final` with no bytes, then one `squeeze`, is SHAKE256** of the absorbed
bytes, for every output length. -/
theorem shake256Xof_finish_eq (x : portable.incremental.Shake256Xof) (l : List UInt8)
    (h : ShakeAbsorbed x l) (s : Slice U8) (hs : s.val = []) (out : Slice U8) :
    ∃ x' x'' out',
      portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb_final x
        s = ok x' ∧
      portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.squeeze x' out =
        ok (x'', out') ∧
      toByteArray out'.val = Keccak.shake256 ⟨l.toArray⟩ out.val.length := by
  have e := shake256Xof_absorb_final_squeeze_eq x l h s out
  rwa [hs, List.map_nil, List.append_nil] at e

end Bridge.Keccak
