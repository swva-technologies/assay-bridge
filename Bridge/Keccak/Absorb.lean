module

public import Bridge.Keccak.Permutation
public import Bridge.Keccak.Sponge
public import Bridge.Refine.Slice

/-!
# Absorbing in the translated code

`load_block` XORs a block of the input into the state, and `load_last` does the same with the
padded rest of the input. Both are `xorBlock` on the lanes, so the absorbing half of `keccak1`
is the model's `absorb`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms

namespace Bridge.Keccak

open Bridge.Refine libcrux_sha3 libcrux_sha3.generic_keccak

/-! ## Loops over the lanes -/

/-- The lanes of a state built from an array of 25 lanes. -/
theorem val_ofLanes (a : _root_.Array UInt64) (ha : a.size = 25) :
    (ofLanes a).st.val = a.toList.map ofUInt64 := by
  have h := lanes_ofLanes a ha
  have h' : (ofLanes a).st.val.map toUInt64 = a.toList := by
    simpa [lanes] using congrArg _root_.Array.toList h
  rw [← h', List.map_map]
  exact (List.map_id _).symm

/-- A list of 25 words is the state of its lanes. -/
theorem eq_ofLanes (t : Array U64 25#usize) (a : _root_.Array UInt64) (ha : a.size = 25)
    (h : t.val = a.toList.map ofUInt64) : t = (ofLanes a).st :=
  Aeneas.Std.Array.ext _ _ (h.trans (val_ofLanes a ha).symm)

/-- Replace lane `i` by a function of it. -/
def setLane (g : ℕ → U64 → U64) (t : Array U64 25#usize) (i : ℕ) : Array U64 25#usize :=
  Array.from (t.val.set i (g i (t.val.getD i 0#u64))) (by simp)

/-- A loop that rewrites the first `q` lanes one by one. -/
theorem val_foldl_setLane (g : ℕ → U64 → U64) (t : Array U64 25#usize) (q : ℕ) :
    ((List.range' 0 q).foldl (setLane g) t).val =
      (List.range 25).map fun i =>
        if i < q then g i (t.val.getD i 0#u64) else t.val.getD i 0#u64 := by
  have ht : t.val.length = 25 := t.property
  induction q with
  | zero =>
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have : i < t.val.length := by simpa using h₁
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  | succ q ih =>
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, setLane, Array.from_val, ih]
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have hi : i < 25 := by simpa using h₂
    simp only [List.getElem_set, List.getElem_map, List.getElem_range, Nat.zero_add]
    rcases lt_trichotomy i q with h | h | h
    · have h1 : ¬ q = i := by omega
      have h2 : i < q + 1 := by omega
      simp only [h, h1, h2, ite_true, ite_false]
    · subst h
      simp [hi]
    · have h1 : ¬ q = i := by omega
      have h2 : ¬ i < q + 1 := by omega
      have h3 : ¬ i < q := by omega
      simp only [h1, h2, h3, ite_false]

/-! ## Loading a block -/

/-- The bytes of a slice as the model's bytes, reading `0` past the end. -/
def byteAt (s : Slice U8) (i : ℕ) : UInt8 := toUInt8 (s.val.getD i 0#u8)

/-- Reading eight bytes of a slice as an array, for the code that follows. -/
theorem read_word {β : Type} (blocks : Slice U8) (o e : Usize) (he : e.val = o.val + 8)
    (hb : e.val ≤ blocks.val.length) (k : U64 → Result β) :
    (do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) blocks
        ⟨o, e⟩
      let w ← core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s
      let b ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError w
      k (core.num.U64.from_le_bytes b)) =
      k (ofUInt64 (leWord fun i => byteAt blocks (o.val + i))) := by
  have hl : (blocks.val.slice o.val e.val).length = (8#usize).val := by
    simp [List.slice]
    omega
  rw [index_range _ _ _ (by omega) hb]
  have ht : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8
      (Slice.from (blocks.val.slice o.val e.val) (by scalar_tac)) =
      ok (.Ok (Array.from (blocks.val.slice o.val e.val) hl)) := by
    simp [core.array.TryFromArrayCopySlice.try_from, hl]
  simp only [bind_ok, ht, core.result.Result.unwrap, from_le_bytes_eq]
  refine congrArg k (congrArg ofUInt64 (leWord_congr fun i hi => ?_))
  have hi' : i < e.val - o.val := by omega
  simp [byteAt, List.slice, List.getD_eq_getElem?_getD, hi']

/-- The first loop of `load_block` reads the words of the block. -/
theorem load_block_loop0_eq (blocks : Slice U8) (start e : Usize) (t : Array U64 25#usize)
    (he : e.val ≤ 25) (hlen : start.val + 8 * e.val ≤ blocks.val.length) :
    simd.portable.load_block_loop0 ⟨0#usize, e⟩ blocks start t =
      ok ((List.range' 0 e.val).foldl (setLane fun i _ =>
        ofUInt64 (leWord fun k => byteAt blocks (start.val + (8 * i + k)))) t) := by
  have hmax : blocks.val.length ≤ Usize.max := blocks.property
  refine loop_range_eq_foldl _ id _ e ?_ ?_ 0#usize t
  · intro i t hi
    obtain ⟨i', hi', hnext⟩ := next_of_lt i e hi
    refine ⟨i', hi', ?_⟩
    have h8 : (8#usize).val = 8 := rfl
    have v1 := val_wrapping_mul 8#usize i (by rw [h8]; omega)
    rw [h8] at v1
    have v2 := val_wrapping_add start (Usize.wrapping_mul 8#usize i) (by omega)
    have v3 := val_wrapping_add (Usize.wrapping_add start (Usize.wrapping_mul 8#usize i)) 8#usize
      (by omega)
    rw [h8] at v3
    have e1 : 8#usize * i = ok _ := usize_mul (by rw [h8]; omega)
    have e2 : start + Usize.wrapping_mul 8#usize i = ok _ := usize_add (by omega)
    have e3 : Usize.wrapping_add start (Usize.wrapping_mul 8#usize i) + 8#usize = ok _ :=
      usize_add (by rw [h8]; omega)
    simp only [simd.portable.load_block_loop0.body, hnext, bind_ok, uncurry_apply_pair, lift, e1,
      e2, e3, id]
    change (do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) blocks
        ⟨Usize.wrapping_add start (Usize.wrapping_mul 8#usize i),
          Usize.wrapping_add (Usize.wrapping_add start (Usize.wrapping_mul 8#usize i)) 8#usize⟩
      let w ← core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s
      let b ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError w
      let t' ← Array.update t i (core.num.U64.from_le_bytes b)
      ok (cont ((⟨i', e⟩ : core.ops.range.Range Usize), t'))) = _
    refine (read_word blocks _ _ (by omega) (by omega) fun w => do
      let t' ← Array.update t i w
      ok (cont ((⟨i', e⟩ : core.ops.range.Range Usize), t'))).trans ?_
    simp only [update_eq t i _ (show i.val < 25 by omega), bind_ok, setLane, v2, v1,
      Nat.add_assoc]
  · intro i t hi
    simp [simd.portable.load_block_loop0.body, next_of_not_lt i _ hi]

/-- The second loop of `load_block` XORs those words into the state. -/
theorem load_block_loop1_eq (e : Usize) (t flat : Array U64 25#usize) (he : e.val ≤ 25) :
    simd.portable.load_block_loop1 ⟨0#usize, e⟩ t flat =
      ok ((List.range' 0 e.val).foldl (setLane fun i x => x ^^^ flat.val.getD i 0#u64) t) := by
  refine loop_range_eq_foldl _ id _ e ?_ ?_ 0#usize t
  · intro i t hi
    obtain ⟨i', hi', hnext⟩ := next_of_lt i e hi
    refine ⟨i', hi', ?_⟩
    obtain ⟨c, hc, hdiv⟩ := div_eq i 5#usize (by decide)
    obtain ⟨d, hd, hmod⟩ := mod_eq i 5#usize (by decide)
    change c.val = i.val / 5 at hc
    change d.val = i.val % 5 at hd
    obtain ⟨k, hk, hget, hset⟩ := ij_eq c d (by omega)
    have v : k.val = i.val := by omega
    simp [simd.portable.load_block_loop1.body, hnext, hdiv, hmod, lift, hget, hset,
      index_eq _ _ 0#u64, update_eq, v, show i.val < 25 by omega, setLane]
  · intro i t hi
    simp [simd.portable.load_block_loop1.body, next_of_not_lt i _ hi]

/-- `load_block` XORs one block into the state. -/
theorem load_block_eq (r : Usize) (a : _root_.Array UInt64) (ha : a.size = 25)
    (blocks : Slice U8) (start : Usize) (q : ℕ) (hr : r.val = 8 * q) (hq : q ≤ 25)
    (hlen : start.val + r.val ≤ blocks.val.length) :
    simd.portable.load_block r (ofLanes a).st blocks start =
      ok (ofLanes (xorBlock a q fun i => byteAt blocks (start.val + i))).st := by
  obtain ⟨c, hc, hdiv⟩ := div_eq r 8#usize (by decide)
  have h8 : (8#usize).val = 8 := rfl
  have hcq : c.val = q := by rw [hc, h8, hr]; omega
  obtain ⟨m, hm, hmod⟩ := mod_eq r 8#usize (by decide)
  have hm0 : m = 0#usize := UScalar.eq_of_val_eq (by rw [hm, h8, hr]; simp)
  have hmax : blocks.val.length ≤ Usize.max := blocks.property
  have v := val_wrapping_add start r (by omega)
  simp only [simd.portable.load_block, hdiv, hmod, usize_add (hlen.trans hmax), bind_ok]
  rw [massert_of (show Usize.wrapping_add start r ≤ Slice.len blocks by scalar_tac), massert_of hm0]
  simp only [bind_ok]
  rw [load_block_loop0_eq _ _ _ _ (by omega) (by omega)]
  simp only [bind_ok]
  rw [load_block_loop1_eq _ _ _ (by omega)]
  refine congrArg ok (eq_ofLanes _ _ (by simp) ?_)
  rw [val_foldl_setLane, val_foldl_setLane, val_ofLanes a ha, hcq]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have hi : i < 25 := by simpa using h₁
  by_cases h : i < q
  · simp [xorBlock, h, hi, ha, ofUInt64_xor]
  · simp [xorBlock, h, hi, ha]

/-! ## The last block -/

/-- Zeroizing an array succeeds when zeroizing an element does, and only its success matters where
the zeroized array is dropped. -/
theorem bind_zeroize {T β : Type} {n : Usize} (inst : libcrux_secrets.zeroization.Zeroize T)
    (a : Array T n) (h : ∀ x, ∃ y, inst.zeroize x = ok y) (b : Result β) :
    (do
      let _ ← Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize inst a
      b) = b := by
  have hm := List.mapM_with_length_spec (post := fun _ _ => True) (f := inst.zeroize)
    (l := a.val) (fun i hi => by obtain ⟨y, hy⟩ := h a.val[i]; simp [hy])
  simp only [Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize]
  cases hr : List.mapM_with_length inst.zeroize a.val <;> simp_all

/-- `load_last` pads what is left of the input and XORs it into the state. -/
theorem load_last_eq (r : Usize) (pad : U8) (a : _root_.Array UInt64) (ha : a.size = 25)
    (blocks : Slice U8) (start len : Usize) (q : ℕ) (hr : r.val = 8 * q) (hq : q ≤ 25)
    (hlen : len.val < r.val) (hb : start.val + len.val ≤ blocks.val.length) :
    simd.portable.load_last r pad (ofLanes a).st blocks start len =
      ok (ofLanes (xorBlock a q fun i =>
        let c := if i < len.val then byteAt blocks (start.val + i)
          else if i = len.val then toUInt8 pad else 0
        if i = r.val - 1 then c ||| 0x80 else c)).st := by
  have hmax : blocks.val.length ≤ Usize.max := blocks.property
  have v1 := val_wrapping_add start len (by omega)
  have h1 : (1#usize).val = 1 := rfl
  have v2 := val_wrapping_sub r 1#usize (by omega)
  rw [h1] at v2
  have h0 : (0#usize).val = 0 := rfl
  have hsl : (blocks.val.slice start.val (Usize.wrapping_add start len).val).length = len.val := by
    simp only [List.slice, List.length_take, List.length_drop, v1]
    omega
  simp only [simd.portable.load_last, lift, usize_add (hb.trans hmax),
    usize_sub (show (1#usize).val ≤ r.val by omega), bind_ok]
  rw [massert_of (show Usize.wrapping_add start len ≤ Slice.len blocks by scalar_tac), bind_ok]
  rw [array_index_mut_range _ _ _ (by omega) (by omega),
    index_range blocks _ _ (by omega) (by omega)]
  simp only [bind_ok, uncurry_apply_pair]
  rw [copy_from_slice_eq _ _ _ (by simp only [Slice.from_val, hsl]; simp [List.slice]; omega)]
  simp only [bind_ok]
  rw [update_eq _ _ _ (by omega)]
  simp only [bind_ok]
  rw [index_eq _ _ 0#u8 (by omega)]
  simp only [bind_ok]
  rw [update_eq _ _ _ (by omega)]
  simp only [bind_ok]
  rw [load_block_eq r a ha _ _ q hr hq (by simp)]
  simp only [bind_ok]
  refine (bind_zeroize _ _ (fun _ => ⟨_, rfl⟩) _).trans ?_
  refine congrArg (fun x => ok (ofLanes x).st) ?_
  refine xorBlock_congr _ _ fun i hi => ?_
  have hir : i < r.val := by omega
  have hs : (List.replicate r.val 0#u8).setSlice! 0 (blocks.val.slice start.val
      (start.val + len.val)) = overwrite (List.replicate r.val 0#u8) 0 len.val fun k =>
        blocks.val.getD (start.val + k) 0#u8 := by
    rw [slice_eq_map _ _ _ 0#u8 hb, Nat.add_sub_cancel_left,
      setSlice!_eq_overwrite _ _ _ _ (by simp; omega)]
  have hget : ∀ (l : List U8) (j : ℕ) (x : U8) (k : ℕ), k < l.length →
      (l.set j x).getD k 0#u8 = if j = k then x else l.getD k 0#u8 := by
    intro l j x k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    split_ifs <;> simp_all
  have hz : ∀ k, (List.replicate r.val 0#u8).getD k 0#u8 = 0#u8 := by
    intro k
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  have hor : ∀ x : U8, toUInt8 (x ||| 128#u8) = toUInt8 x ||| 0x80 := fun x => rfl
  simp only [byteAt, Array.to_slice, Slice.from_val, Array.from_val, Array.repeat_val, v1, v2, h0,
    Nat.zero_add, hs]
  rw [hget _ _ _ _ (by simp; omega), hget _ _ _ _ (by simp; omega),
    hget _ _ _ _ (by simp; omega), getD_overwrite _ _ _ _ _ _ (by simp; omega),
    getD_overwrite _ _ _ _ _ _ (by simp; omega), hz, hz]
  have hc : ∀ k, toUInt8 (if len.val = k then pad else if 0 ≤ k ∧ k < 0 + len.val then
      blocks.val.getD (start.val + (k - 0)) 0#u8 else 0#u8) =
      if k < len.val then toUInt8 (blocks.val.getD (start.val + k) 0#u8)
        else if k = len.val then toUInt8 pad else 0 := by
    intro k
    simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
    split_ifs <;> first | rfl | omega
  by_cases hi' : i = r.val - 1
  · rw [ite_eq_left hi'.symm, ite_eq_left hi', hor, hc, hi']
  · rw [ite_eq_right (Ne.symm hi'), ite_eq_right hi', hc]

/-! ## The absorb phase -/

/-- The portable instance of absorbing into the state: one message. -/
abbrev absorbInst : traits.Absorb RustState 1#usize :=
  KeccakStateU641.Insts.Libcrux_sha3TraitsAbsorb1

/-- The bytes read from a slice are those of the message. -/
theorem byteAt_eq_getD (s : Slice U8) (i : ℕ) : byteAt s i = (s.val.map toUInt8).getD i 0 := by
  simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.val[i]? <;> rfl

/-- The permutation on a state given by its lanes. -/
theorem keccakf1600_ofLanes (a : _root_.Array UInt64) (ha : a.size = 25) :
    KeccakState.keccakf1600 laneInst (ofLanes a) = ok (ofLanes (Keccak.f1600 a)) := by
  rw [keccakf1600_eq_f1600, lanes_ofLanes a ha]

/-- `absorb_block` XORs a block into the state and permutes. -/
theorem absorb_block_eq (r : Usize) (a : _root_.Array UInt64) (ha : a.size = 25)
    (input : Slice U8) (start : Usize) (q : ℕ) (hr : r.val = 8 * q) (hq : q ≤ 25)
    (hlen : start.val + r.val ≤ input.val.length) :
    KeccakState.absorb_block r laneInst absorbInst (ofLanes a) (Array.make 1#usize [input]) start =
      ok (ofLanes (Keccak.f1600 (xorBlock a q fun i => byteAt input (start.val + i)))) := by
  simp only [KeccakState.absorb_block, KeccakStateU641.Insts.Libcrux_sha3TraitsAbsorb1.load_block]
  rw [show Array.index_usize (Array.make 1#usize [input]) 0#usize = ok input from
    index_make _ _ 0#usize (by simp)]
  simp only [bind_ok]
  rw [load_block_eq r a ha _ start q hr hq hlen]
  simp only [bind_ok]
  exact keccakf1600_ofLanes _ (size_xorBlock _ _ _)

/-- `absorb_final` XORs the padded last block into the state and permutes. -/
theorem absorb_final_eq (r : Usize) (pad : U8) (a : _root_.Array UInt64) (ha : a.size = 25)
    (input : Slice U8) (start len : Usize) (q : ℕ) (hr : r.val = 8 * q) (hq : q ≤ 25)
    (hlen : len.val < r.val) (hb : start.val + len.val ≤ input.val.length) :
    KeccakState.absorb_final r pad laneInst absorbInst (ofLanes a) (Array.make 1#usize [input])
        start len =
      ok (ofLanes (Keccak.f1600 (xorBlock a q fun i =>
        let c := if i < len.val then byteAt input (start.val + i)
          else if i = len.val then toUInt8 pad else 0
        if i = r.val - 1 then c ||| 0x80 else c))) := by
  simp only [KeccakState.absorb_final, KeccakStateU641.Insts.Libcrux_sha3TraitsAbsorb1.load_last,
    massert_of (show (1#usize : Usize) > 0#usize by decide), massert_of (show len < r from hlen),
    bind_ok]
  rw [show Array.index_usize (Array.make 1#usize [input]) 0#usize = ok input from
    index_make _ _ 0#usize (by simp)]
  simp only [bind_ok]
  rw [load_last_eq r pad a ha _ start len q hr hq hlen hb]
  simp only [bind_ok]
  exact keccakf1600_ofLanes _ (size_xorBlock _ _ _)

/-- `new` returns the zero state. -/
theorem new_eq : KeccakState.new laneInst = ok (ofLanes (_root_.Array.replicate 25 0)) := by
  have hz : KeccakState.new laneInst = ok ⟨Array.repeat 25#usize 0#u64⟩ := by
    simp [KeccakState.new, U64.Insts.Libcrux_sha3TraitsKeccakItem1.zero]
  rw [hz]
  refine congrArg (fun x : Array U64 25#usize => ok (⟨x⟩ : RustState)) (Aeneas.Std.Array.ext _ _ ?_)
  refine Eq.trans ?_ (val_ofLanes _ (by simp)).symm
  simp only [Array.repeat_val, _root_.Array.toList_replicate, List.map_replicate]
  rfl

/-- The first loop of `keccak1` absorbs the full blocks. -/
theorem keccak1_loop0_eq (r n : Usize) (input : Slice U8) (a : _root_.Array UInt64)
    (ha : a.size = 25) (q : ℕ) (hr : r.val = 8 * q) (hq : q ≤ 25)
    (hn : n.val * r.val ≤ input.val.length) :
    portable.keccak1_loop0 r ⟨0#usize, n⟩ input (ofLanes a) =
      ok (ofLanes (absorbBlocks (input.val.map toUInt8) q n.val a)) := by
  have hmax : input.val.length ≤ Usize.max := input.property
  refine loop_range_eq_foldl_of_inv _ ofLanes _ (fun a => a.size = 25) 0#usize n ?_ ?_ a ha
  · intro i t _ hi ht
    refine ⟨size_f1600 _, ?_⟩
    obtain ⟨i', hi', hnext⟩ := next_of_lt i n hi
    refine ⟨i', hi', ?_⟩
    have hir : i.val * r.val + r.val ≤ input.val.length := by
      calc i.val * r.val + r.val = (i.val + 1) * r.val := by ring
        _ ≤ n.val * r.val := Nat.mul_le_mul_right _ hi
        _ ≤ _ := hn
    have v := val_wrapping_mul i r (by omega)
    have e : i * r = ok _ := usize_mul (by omega)
    simp only [portable.keccak1_loop0.body, hnext, bind_ok, uncurry_apply_pair, e]
    rw [absorb_block_eq r t ht input _ q hr hq (by omega)]
    simp only [bind_ok, v, hr, byteAt_eq_getD]
  · intro i t hi
    simp [portable.keccak1_loop0.body, next_of_not_lt i _ hi]

/-- **The absorb phase of `keccak1` is the model's `absorb`**, for every message: the full blocks,
then the padded last block, which starts at index `s` and has `m` message bytes. -/
theorem absorb_phase (r n m s : Usize) (pad : U8) (input : Slice U8) (q : ℕ)
    (hr : r.val = 8 * q) (hq : 0 < q) (hq' : q ≤ 25) (hn : n.val = input.val.length / r.val)
    (hm : m.val = input.val.length % r.val) (hs : s.val = input.val.length - m.val) :
    ∃ s1, portable.keccak1_loop0 r ⟨0#usize, n⟩ input
        (ofLanes (_root_.Array.replicate 25 0)) = ok s1 ∧
      KeccakState.absorb_final r pad laneInst absorbInst s1 (Array.make 1#usize [input]) s m =
        ok (ofLanes (Keccak.absorb (toByteArray input.val) r.val (toUInt8 pad))) := by
  have hdm := Nat.div_add_mod' input.val.length r.val
  have hlt := Nat.mod_lt input.val.length (show 0 < r.val by omega)
  have hs' : s.val = input.val.length / r.val * r.val := by omega
  refine ⟨_, keccak1_loop0_eq r n input _ (by simp) q hr hq' (by rw [hn]; omega), ?_⟩
  rw [absorb_final_eq r pad _ (size_absorbBlocks _ _ _ _ (by simp)) input s m q hr hq'
    (by omega) (by omega)]
  rw [toByteArray, hr, absorb_eq _ q _ hq hq', List.length_map, hn, hr]
  refine congrArg (fun x => ok (ofLanes (Keccak.f1600 x))) (xorBlock_congr _ _ fun i _ => ?_)
  simp only [lastBlock, List.length_map, hm, hs', hr, byteAt_eq_getD]

end Bridge.Keccak
