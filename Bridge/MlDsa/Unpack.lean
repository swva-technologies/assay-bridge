module

public import Bridge.MlDsa.Pack
import Mathlib.Tactic.IntervalCases

/-!
# Bit unpacking in `libcrux-ml-dsa`

The crate unpacks bytes into the lanes of a unit chunk by chunk, and the 32 units of a polynomial
one after the other. A lane's field is the number `bitsNat w bit` whose bit `t < w` is bit
`wn + t` of the bytes (`byteBit`); lane `n` holds that number (`t1`), or a constant minus it
(`t0`, `η`, `γ₁`). The model's unpacking states coefficient `n` in the same form
(`Bridge.MlDsa.EncodingBits`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa
open libcrux_ml_dsa Bridge.Refine

/-- Bit `k` of the bytes `l`, least significant bit first. -/
def byteBit (l : List Std.U8) (k : ℕ) : Bool := (l[k / 8]!).bv.getLsbD (k % 8)

/-- The number whose bit `t < w` is `bit t`. -/
def bitsNat (w : ℕ) (bit : ℕ → Bool) : ℕ :=
  (BitVec.ofBoolListLE ((List.range w).map bit)).toNat

/-- A number of `w` bits is below `2^w`. -/
theorem bitsNat_lt (w : ℕ) (bit : ℕ → Bool) : bitsNat w bit < 2 ^ w := by
  have := (BitVec.ofBoolListLE ((List.range w).map bit)).isLt
  simpa [bitsNat] using this

/-- The bits of `bitsNat w bit`. -/
theorem bitsNat_testBit (w : ℕ) (bit : ℕ → Bool) (m : ℕ) :
    (bitsNat w bit).testBit m = (decide (m < w) && bit m) := by
  rw [bitsNat, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  by_cases h : m < w
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

/-- `bitsNat w` reads only the first `w` bits. -/
theorem bitsNat_congr (w : ℕ) {bit bit' : ℕ → Bool} (h : ∀ t < w, bit t = bit' t) :
    bitsNat w bit = bitsNat w bit' :=
  Nat.eq_of_testBit_eq fun m => by
    rw [bitsNat_testBit, bitsNat_testBit]
    by_cases hm : m < w
    · simp [hm, h m hm]
    · simp [hm]

/-- An `i32` whose bits are those of a number below `2^31` holds that number. -/
theorem i32_val_of_bits (r : Std.I32) (N : ℕ) (hN : N < 2 ^ 31)
    (h : ∀ m < 32, r.bv.getLsbD m = N.testBit m) : r.val = N := by
  have hbv : r.bv = BitVec.ofNat 32 N := by
    apply BitVec.eq_of_getLsbD_eq
    intro m hm
    rw [h m hm, BitVec.getLsbD_ofNat]
    simp [hm]
  have e : r.val = r.bv.toInt := rfl
  have hmsb : (BitVec.ofNat 32 N).msb = false := by
    rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega
  rw [e, hbv, BitVec.toInt_eq_toNat_of_msb hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **Loop rule for an unpacker that reads chunk `j` of `B` bytes into lanes `Cj`, …,
`Cj + C - 1`**: each lane satisfies `P` on the bits of its field. -/
theorem deser_chunks_spec
    (body : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact Std.U8) × SU →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate
        (core.slice.iter.ChunksExact Std.U8) × SU) SU))
    (bytes : Slice Std.U8) (C B w : ℕ) (hw : C * w = 8 * B)
    (ce : core.slice.iter.ChunksExact Std.U8)
    (hce : ∀ j < ce.chunks.length, (ce.chunks[j]!).val = (bytes.val.drop (B * j)).take B)
    (hlen : ce.chunks.length * C ≤ 8)
    (P : (ℕ → Bool) → Std.I32 → Prop)
    (hP : ∀ bit bit' x, (∀ t < w, bit t = bit' t) → P bit x → P bit' x)
    (hstep : ∀ (j : Usize) (su : SU), j.val < ce.chunks.length →
      body (chunkAt ce.chunks ce.remainder j, su) ⦃ r => ∃ (j' : Usize) (su' : SU),
        j'.val = j.val + 1 ∧ r = cont (chunkAt ce.chunks ce.remainder j', su') ∧
        (∀ n < 8, (n < C * j.val ∨ C * j.val + C ≤ n) → su'.values.val[n]! = su.values.val[n]!) ∧
        ∀ c < C, P (fun t => byteBit (ce.chunks[j.val]!).val (w * c + t))
          (su'.values.val[C * j.val + c]!) ⦄)
    (hdone : ∀ (j : Usize) (su : SU), j.val = ce.chunks.length →
      body (chunkAt ce.chunks ce.remainder j, su) = ok (done su))
    (su0 : SU) :
    loop body (⟨ce, 0#usize⟩, su0) ⦃ r =>
      ∀ n < C * ce.chunks.length, P (fun t => byteBit bytes.val (w * n + t)) (r.values.val[n]!) ⦄ := by
  refine chunk_loop_spec body ce.chunks ce.remainder
    (fun j su => ∀ n < C * j, P (fun t => byteBit bytes.val (w * n + t)) (su.values.val[n]!)) _ ?_ ?_
    su0 (fun n hn => absurd hn (by simp))
  · rintro j su hj hinv
    apply WP.spec_mono (hstep j su hj)
    rintro r ⟨j', su', hj', rfl, hframe, hnew⟩
    refine ⟨j', su', hj', fun n hn => ?_, rfl⟩
    have hjC : C * j.val + C ≤ 8 := by
      have := Nat.mul_le_mul_right C (show j.val + 1 ≤ ce.chunks.length by omega)
      rw [Nat.add_mul, one_mul] at this; rw [Nat.mul_comm]; omega
    by_cases hnj : n < C * j.val
    · rw [hframe n (by omega) (Or.inl hnj)]
      exact hinv n hnj
    · obtain ⟨c, rfl⟩ : ∃ c, n = C * j.val + c := ⟨n - C * j.val, by omega⟩
      have hc : c < C := by rw [Nat.mul_add, Nat.mul_one] at hn; omega
      refine hP _ _ _ (fun t ht => ?_) (hnew c hc)
      simp only [byteBit]
      have hkey : w * (C * j.val + c) + t = 8 * (B * j.val) + (w * c + t) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm w C, hw]; ring
      have hq : (w * c + t) / 8 < B := by
        have : w * c + t < 8 * B := by
          rw [← hw]
          have : w * c + w ≤ C * w := by rw [Nat.mul_comm C w, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
          omega
        omega
      rw [hkey, Nat.mul_add_div (by norm_num), Nat.mul_add_mod, hce j.val hj]
      congr 1
      by_cases hl : B * j.val + (w * c + t) / 8 < bytes.val.length
      · rw [getElem!_pos (List.take B (List.drop (B * j.val) bytes.val)) ((w * c + t) / 8)
          (by simp; omega), List.getElem_take, List.getElem_drop, getElem!_pos bytes.val _ hl]
      · rw [getElem!_neg (List.take B (List.drop (B * j.val) bytes.val)) ((w * c + t) / 8)
          (by simp; omega), getElem!_neg bytes.val _ hl]
  · rintro j su hj hinv
    rw [hdone j su hj, WP.spec_ok]
    exact ⟨su, rfl, fun n hn => hinv n (by rw [Nat.mul_comm] at hn; rwa [Nat.mul_comm])⟩

/-- One chunk of `t1` unpacking: five bytes into four lanes. -/
theorem t1_deserialize_body (cs : List (Slice Std.U8)) (rem : Slice Std.U8) (j : Usize)
    (hj : j.val < cs.length) (hcs : cs.length ≤ Usize.max) (hcl : (cs[j.val]!).length = 5)
    (su : SU) (hj2 : j.val < 2) :
    simd.portable.encoding.t1.deserialize_loop.body 1023#i32 (chunkAt cs rem j) su ⦃ r =>
      ∃ (j' : Usize) (su' : SU), j'.val = j.val + 1 ∧ r = cont (chunkAt cs rem j', su') ∧
      (∀ n < 8, (n < 4 * j.val ∨ 4 * j.val + 4 ≤ n) → su'.values.val[n]! = su.values.val[n]!) ∧
      ∀ c < 4, (su'.values.val[4 * j.val + c]!).val =
        bitsNat 10 (fun t => byteBit (cs[j.val]!).val (10 * c + t)) ⦄ := by
  generalize hc : cs[j.val]! = c at hcl ⊢
  unfold simd.portable.encoding.t1.deserialize_loop.body
  step with chunk_next_lt cs rem j hj hcs as ⟨o, it, j', hj', ho, hit⟩
  subst ho hit
  rw [hc]
  have hcv : c.val.length = 5 := hcl
  step*
  have hsv : su.values.val.length = 8 := by simp
  refine ⟨j', ⟨a3⟩, hj', rfl, fun n hn hn' => ?_, fun k hk => ?_⟩
  · simp only [← Std.Array.getElem!_Nat_eq]
    rw [a3_post, a2_post, a1_post, a_post]
    repeat rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
  · have hlane : ∀ (x : Std.I32), (∀ m < 32, x.bv.getLsbD m =
        (decide (m < 10) && byteBit c.val (10 * k + m))) →
        x.val = bitsNat 10 (fun t => byteBit c.val (10 * k + t)) := fun x hx =>
      i32_val_of_bits x _ (lt_trans (bitsNat_lt 10 _) (by norm_num))
        (fun m hm => by rw [hx m hm, bitsNat_testBit])
    simp only [← Std.Array.getElem!_Nat_eq]
    rw [a3_post, a2_post, a1_post, a_post]
    apply hlane
    intro m hm
    simp only [byteBit]
    interval_cases k <;>
    · repeat (first
        | rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
        | rw [Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨by omega, by simp; omega⟩])
      interval_cases m <;> simp [UScalar.hcast_bv_eq, BitVec.getElem_setWidth, BitVec.getElem_sshiftRight,
        BitVec.getElem_shiftLeft, BitVec.getElem_and, BitVec.getElem_or, hcv, ← i1_post, ← i2_post,
        ← i3_post, ← i4_post, ← i5_post, byte0_post, byte1_post, byte2_post, byte3_post, byte4_post,
        i6_post1, i7_post1, i9_post1, i10_post1, i11_post1, i12_post1, i14_post1, i15_post1, i16_post1,
        i17_post1, i19_post1, i20_post1, i21_post1, i22_post1, i24_post1]

/-- **`t1` unpacking of a unit**: lane `n` is the number in bits `10n`, …, `10n + 9`. -/
theorem t1_deserialize_spec (serialized : Slice Std.U8) (hs : serialized.length = 10) (su : SU) :
    simd.portable.encoding.t1.deserialize serialized su ⦃ r => ∀ n < 8,
      (r.values.val[n]!).val = bitsNat 10 (fun t => byteBit serialized.val (10 * n + t)) ⦄ := by
  unfold simd.portable.encoding.t1.deserialize simd.portable.encoding.t1.deserialize_loop
  have hl : Slice.len serialized = 10#usize := by scalar_tac
  simp only [hl, massert, ↓reduceIte, bind_ok, constants.BITS_IN_UPPER_PART_OF_T,
    constants.FIELD_MODULUS_MINUS_ONE_BIT_LENGTH, constants.BITS_IN_LOWER_PART_OF_T]
  step as ⟨i1, hi1⟩
  obtain rfl : i1 = 10#usize := by scalar_tac
  have e : (1#i32 <<< (10#usize) : Result Std.I32) = ok 1024#i32 := by rfl
  simp only [e, bind_ok]
  step as ⟨mask, hmask⟩
  obtain rfl : mask = 1023#i32 := IScalar.eq_of_val_eq (by rw [hmask]; rfl)
  step with chunks_exact_spec serialized 5#usize (by decide) as ⟨ce, hlen, hce⟩
  rw [enumerate_eq]
  simp only [bind_ok]
  have h2 : ce.chunks.length = 2 := by rw [hlen, hs]
  have hsv : serialized.val.length = 10 := hs
  refine WP.spec_mono (deser_chunks_spec _ serialized 4 5 10 (by decide) ce hce (by omega)
    (fun bit x => x.val = bitsNat 10 bit) ?_ ?_ ?_ su) (fun r hr n hn => hr n (by omega))
  · intro bit bit' x hb hx
    rw [hx, bitsNat_congr 10 hb]
  · intro j s hj
    have hcl : (ce.chunks[j.val]!).length = 5 := by
      simp only [Slice.length, hce j.val hj, List.length_take, List.length_drop]; simp; omega
    exact t1_deserialize_body ce.chunks ce.remainder j hj (by scalar_tac) hcl s (by omega)
  · intro j s hj
    simp only [simd.portable.encoding.t1.deserialize_loop.body]
    rw [chunk_next_ge _ _ _ (by omega)]
    simp

/-- The body of the loop that unpacks the units of a polynomial one after the other, `W` bytes
each, with the unit unpacker `f`. -/
def deserBody (W : Usize) (f : Slice Std.U8 → SU → Result SU) (serialized : Slice Std.U8)
    (x : core.ops.range.Range Usize × Units) :
    Result (ControlFlow (core.ops.range.Range Usize × Units) Units) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize x.1
  match o with
  | none => ok (done x.2)
  | some i =>
    let i1 ← i * W
    let i2 ← i + 1#usize
    let i3 ← i2 * W
    let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      serialized { start := i1, «end» := i3 }
    let (t, index_mut_back) ← Array.index_mut_usize x.2 i
    let t1 ← f s t
    ok (cont (iter1, index_mut_back t1))

/-- Bits of the `i`-th run of `w` bytes are bits of the whole. -/
theorem byteBit_slice (l : List Std.U8) (w i n t : ℕ) (hn : n < 8) (ht : t < w)
    (hl : w * (i + 1) ≤ l.length) :
    byteBit (l.slice (w * i) (w * (i + 1))) (w * n + t) = byteBit l (w * (8 * i + n) + t) := by
  simp only [byteBit]
  have hq : (w * n + t) / 8 < w := by
    have : w * n + t < 8 * w := by nlinarith
    omega
  have hkey : w * (8 * i + n) + t = 8 * (w * i) + (w * n + t) := by ring
  rw [hkey, Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
  congr 1
  have hlen : (l.slice (w * i) (w * (i + 1))).length = w := by
    simp [List.slice]; rw [Nat.mul_add, Nat.mul_one] at hl ⊢; omega
  rw [getElem!_pos (l.slice (w * i) (w * (i + 1))) _ (by omega),
    getElem!_pos l _ (by rw [Nat.mul_add, Nat.mul_one] at hl; omega)]
  simp [List.slice, List.getElem_take, List.getElem_drop]

/-- **Unpacking the 32 units of a polynomial**, `w` bytes each, with a unit unpacker whose lanes
satisfy `P` on the bits of their fields. -/
theorem deser_poly_spec (W : Usize) (w : ℕ) (hW : W.val = w) (f : Slice Std.U8 → SU → Result SU)
    (P : (ℕ → Bool) → Std.I32 → Prop)
    (hf : ∀ (s : Slice Std.U8) (su : SU), s.length = w →
      f s su ⦃ r => ∀ n < 8, P (fun t => byteBit s.val (w * n + t)) (r.values.val[n]!) ⦄)
    (hP : ∀ bit bit' x, (∀ t < w, bit t = bit' t) → P bit x → P bit' x)
    (serialized : Slice Std.U8) (hs : 32 * w ≤ serialized.length) (re0 : Units) :
    loop (deserBody W f serialized) (⟨0#usize, 32#usize⟩, re0) ⦃ r => ∀ m < 256,
      P (fun t => byteBit serialized.val (w * m + t)) ((r[m / 8]!).values.val[m % 8]!) ⦄ := by
  have hsl : 32 * w ≤ serialized.val.length := hs
  refine WP.spec_mono (units_loop_spec _
    (fun i _ y => ∀ n < 8, P (fun t => byteBit serialized.val (w * (8 * i + n) + t)) (y.values.val[n]!))
    re0 ?_ ?_) (fun r hr m hm => ?_)
  · intro i p hi
    simp [deserBody, Bridge.Refine.next_of_not_lt i 32#usize (by simpa using hi)]
  · intro i p hi hp
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 32#usize (by simpa using hi)
    simp only [deserBody, hn, bind_ok]
    have hb1 : w * (i.val + 1) ≤ 32 * w := by nlinarith
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hidx := index_range serialized i1 i3 (by rw [hi1, hi3, hi2, hW]; nlinarith)
      (by rw [hi3, hi2, hW]; nlinarith)
    simp only [core.slice.index.Slice.index] at hidx
    rw [hidx]
    simp only [bind_ok]
    step as ⟨t, back, ht, hback⟩
    have hsl' : (List.slice i1.val i3.val serialized.val).length = w := by
      simp only [List.slice, List.length_take, List.length_drop, hi1, hi3, hi2, hW]
      have : i.val * w + w ≤ serialized.val.length := by nlinarith
      rw [Nat.add_mul, one_mul]; omega
    step with hf (Slice.from (List.slice i1.val i3.val serialized.val) (by scalar_tac)) t
      (by simp only [Slice.length, Slice.from_val]; exact hsl') as ⟨y, hy⟩
    refine ⟨i', y, hi', fun n hn => ?_, by rw [hback]⟩
    refine hP _ _ _ (fun s hs' => ?_) (hy n hn)
    simp only [Slice.from_val, hi1, hi3, hi2, hW]
    rw [Nat.mul_comm i.val w, show (i.val + 1) * w = w * (i.val + 1) by ring]
    exact byteBit_slice _ w i.val n s hn hs' (by omega)
  · have h := hr (m / 8) (by omega) (m % 8) (Nat.mod_lt _ (by norm_num))
    rw [show 8 * (m / 8) + m % 8 = m by omega] at h
    exact h

/-- **`t1` unpacking of a polynomial**: coefficient `m` is the number in bits `10m`, …,
`10m + 9` of the 320 bytes. -/
theorem poly_t1_deserialize_spec (serialized : Slice Std.U8) (hs : serialized.length = 320)
    (result : Poly) :
    encoding.t1.deserialize portableOps serialized result ⦃ r => ∀ m < 256,
      coeffZ r.simd_units m = bitsNat 10 (fun t => byteBit serialized.val (10 * m + t)) ⦄ := by
  unfold encoding.t1.deserialize encoding.t1.deserialize_loop
  simp only [lift, bind_ok]
  have hl : Slice.len (Std.Array.to_slice result.simd_units) = 32#usize := by scalar_tac
  rw [hl]
  have hbody : (fun x : core.ops.range.Range Usize × Units =>
      encoding.t1.deserialize_loop.body portableOps serialized x.1 x.2) =
      deserBody encoding.t1.deserialize.WINDOW
        (fun s u => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.t1_deserialize s u)
        serialized := by
    funext x
    unfold encoding.t1.deserialize_loop.body deserBody
    rfl
  rw [hbody]
  step with deser_poly_spec encoding.t1.deserialize.WINDOW 10
    (by simp [encoding.t1.deserialize.WINDOW])
    (fun s u => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.t1_deserialize s u)
    (fun bit x => x.val = bitsNat 10 bit)
    (fun s u hs => by
      simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.t1_deserialize]
      exact t1_deserialize_spec s hs u)
    (fun bit bit' x hb hx => by rw [hx, bitsNat_congr 10 hb]) serialized (by omega) result.simd_units
    as ⟨a, ha⟩
  intro m hm
  have h := ha m hm
  simp only [coeffZ, lane, Std.Array.getElem!_Nat_eq] at h ⊢
  exact h

/-- The `t0` unpacker's mask is `2^13 - 1`. -/
@[step]
theorem t0_mask_spec : simd.portable.encoding.t0.deserialize.BITS_IN_LOWER_PART_OF_T_MASK ⦃ r =>
    r = 8191#i32 ⦄ := by
  unfold simd.portable.encoding.t0.deserialize.BITS_IN_LOWER_PART_OF_T_MASK
    constants.BITS_IN_LOWER_PART_OF_T
  simp only [lift, bind_ok]
  step*

/-- Masking with a nonnegative constant `k` gives a number in `[0, k]`. -/
theorem i32_and_bound (x y : Std.I32) (k : ℕ) (hk : k < 2 ^ 31) (h : x.bv = y.bv &&& BitVec.ofNat 32 k) :
    0 ≤ x.val ∧ x.val ≤ k := by
  have hle : x.bv.toNat ≤ k := by
    rw [h, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_le_right
  have hmsb : x.bv.msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  have e : x.val = x.bv.toInt := rfl
  rw [e, BitVec.toInt_eq_toNat_of_msb hmsb]
  omega

/-- A value masked with `8191` is inside `change_t0_interval`'s precondition. -/
theorem and8191_bound (y : Std.I32) :
    -2 ^ 30 ≤ (y &&& 8191#i32).val ∧ (y &&& 8191#i32).val ≤ 2 ^ 30 := by
  have := i32_and_bound (y &&& 8191#i32) y 8191 (by norm_num) (IScalar.bv_and _ _)
  omega

set_option maxHeartbeats 1000000 in
/-- **`t0` unpacking of a unit**: lane `n` is `2^12` minus the number in bits `13n`, …,
`13n + 12`. -/
theorem t0_deserialize_spec (serialized : Slice Std.U8) (hs : serialized.length = 13) (su : SU) :
    simd.portable.encoding.t0.deserialize serialized su ⦃ r => ∀ n < 8,
      (r.values.val[n]!).val = 4096 - bitsNat 13 (fun t => byteBit serialized.val (13 * n + t)) ⦄ := by
  unfold simd.portable.encoding.t0.deserialize
  have hl : Slice.len serialized = 13#usize := by scalar_tac
  have hsv : serialized.val.length = 13 := hs
  simp only [hl, massert, ↓reduceIte, bind_ok, lift]
  step*
  all_goals try (rw [i15_post]; exact and8191_bound _)
  intro n hn
  subst i15_post
  simp only [← Std.Array.getElem!_Nat_eq]
  rw [a7_post, a6_post, a5_post, a4_post, a3_post, a2_post, a1_post, a_post]
  interval_cases n <;>
  · repeat (first
      | (rw [Std.Array.getElem!_Nat_set_ne]; on_goal 2 => (simp; done))
      | (rw [Std.Array.getElem!_Nat_set_eq]; on_goal 2 => simp))
    simp only [i27_post, i28_post, i29_post, i30_post, i31_post, i32_post, i33_post, i34_post]
    congr 1
    refine i32_val_of_bits _ _ (lt_trans (bitsNat_lt 13 _) (by norm_num)) (fun m hm => ?_)
    rw [bitsNat_testBit]; simp only [byteBit]
    interval_cases m <;> simp [UScalar.hcast_bv_eq, BitVec.getElem_setWidth, BitVec.getElem_sshiftRight,
      BitVec.getElem_shiftLeft, BitVec.getElem_and, BitVec.getElem_or, hsv, ← i1_post, ← i2_post,
      ← i3_post, ← i4_post, ← i5_post, ← i6_post, ← i7_post, ← i8_post, ← i9_post, ← i10_post,
      ← i11_post, ← i12_post, ← i13_post,
      i14_post1, coefficient1_post1, i16_post1, i17_post1, coefficient2_post1, i18_post1,
      coefficient3_post1, i19_post1, i20_post1, coefficient4_post1, i21_post1, i22_post1,
      coefficient5_post1, i23_post1, coefficient6_post1, i24_post1, i25_post1, coefficient7_post1,
      i26_post1]

/-- **`t0` unpacking of a polynomial**: coefficient `m` is `2^12` minus the number in bits
`13m`, …, `13m + 12` of the 416 bytes. -/
theorem poly_t0_deserialize_spec (serialized : Slice Std.U8) (hs : serialized.length = 416)
    (result : Poly) :
    encoding.t0.deserialize portableOps serialized result ⦃ r => ∀ m < 256,
      coeffZ r.simd_units m = 4096 - bitsNat 13 (fun t => byteBit serialized.val (13 * m + t)) ⦄ := by
  unfold encoding.t0.deserialize encoding.t0.deserialize_loop
  simp only [lift, bind_ok]
  have hl : Slice.len (Std.Array.to_slice result.simd_units) = 32#usize := by scalar_tac
  rw [hl]
  have hbody : (fun x : core.ops.range.Range Usize × Units =>
      encoding.t0.deserialize_loop.body portableOps serialized x.1 x.2) =
      deserBody encoding.t0.OUTPUT_BYTES_PER_SIMD_UNIT
        (fun s u => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.t0_deserialize s u)
        serialized := by
    funext x
    unfold encoding.t0.deserialize_loop.body deserBody
    rfl
  rw [hbody]
  step with deser_poly_spec encoding.t0.OUTPUT_BYTES_PER_SIMD_UNIT 13
    (by simp [encoding.t0.OUTPUT_BYTES_PER_SIMD_UNIT])
    (fun s u => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.t0_deserialize s u)
    (fun bit x => x.val = 4096 - bitsNat 13 bit)
    (fun s u hs => by
      simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.t0_deserialize]
      exact t0_deserialize_spec s hs u)
    (fun bit bit' x hb hx => by rw [hx, bitsNat_congr 13 hb]) serialized (by omega) result.simd_units
    as ⟨a, ha⟩
  intro m hm
  have h := ha m hm
  simp only [coeffZ, lane, Std.Array.getElem!_Nat_eq] at h ⊢
  exact h

/-! ## `η`: the bits of `η - s` -/

/-- A value masked with `7` is in `[0, 7]`. -/
theorem and7_bound (y : Std.I32) :
    0 ≤ (y &&& 7#i32).val ∧ (y &&& 7#i32).val ≤ 7 :=
  i32_and_bound (y &&& 7#i32) y 7 (by norm_num) (IScalar.bv_and _ _)

/-- `2` minus a value masked with `7` does not overflow. -/
theorem and7_sub_max (y : Std.I32) : (2#i32).val - (y &&& 7#i32).val ≤ I32.max := by
  have := and7_bound y; scalar_tac

set_option maxHeartbeats 1000000 in
/-- **`η = 2` unpacking of a unit**: lane `n` is `2` minus the number in bits `3n`, `3n + 1`,
`3n + 2`. -/
theorem error_eta2_deserialize_spec (serialized : Slice Std.U8) (hs : serialized.length = 3)
    (su : SU) :
    simd.portable.encoding.error.deserialize_when_eta_is_2 serialized su ⦃ r => ∀ n < 8,
      (r.values.val[n]!).val = 2 - bitsNat 3 (fun t => byteBit serialized.val (3 * n + t)) ⦄ := by
  unfold simd.portable.encoding.error.deserialize_when_eta_is_2
  have hl : Slice.len serialized = 3#usize := by scalar_tac
  have hsv : serialized.val.length = 3 := hs
  have he : simd.portable.encoding.error.deserialize_when_eta_is_2.ETA = 2#i32 := by
    unfold simd.portable.encoding.error.deserialize_when_eta_is_2.ETA; rfl
  simp only [hl, he, massert, ↓reduceIte, bind_ok, lift]
  step*
  all_goals try exact and7_sub_max _
  intro n hn
  simp only [← Std.Array.getElem!_Nat_eq]
  rw [a7_post, a6_post, a5_post, a4_post, a3_post, a2_post, a1_post, a_post]
  interval_cases n <;>
  · repeat (first
      | (rw [Std.Array.getElem!_Nat_set_ne]; on_goal 2 => (simp; done))
      | (rw [Std.Array.getElem!_Nat_set_eq]; on_goal 2 => simp))
    simp only [i5_post, i8_post, i13_post, i16_post, i19_post, i24_post, i27_post, i30_post]
    congr 1
    refine i32_val_of_bits _ _ (lt_trans (bitsNat_lt 3 _) (by norm_num)) (fun m hm => ?_)
    rw [bitsNat_testBit]; simp only [byteBit]
    interval_cases m <;> simp [UScalar.hcast_bv_eq, BitVec.getElem_setWidth, BitVec.getElem_sshiftRight,
      BitVec.getElem_shiftLeft, BitVec.getElem_and, BitVec.getElem_or, hsv, ← i1_post, ← i2_post, ← i3_post,
      i6_post1, i9_post1, i10_post1, i14_post1, i17_post1, i20_post1, i21_post1, i25_post1, i28_post1]

/-- A byte cast to `i32` keeps its value. -/
theorem u8_hcast_i32_val (x : Std.U8) : (UScalar.hcast .I32 x).val = x.val := by
  have := UScalar.hcast_inBounds_spec .I32 x (by scalar_tac)
  simpa [lift] using this

/-- One step of the `η = 4` unpacker: byte `j` gives lanes `2j` and `2j + 1`. -/
theorem error_eta4_deserialize_body (s : Slice Std.U8) (hs : s.length = 4) (j : Usize)
    (hj : j.val < 4) (su : SU) :
    simd.portable.encoding.error.deserialize_when_eta_is_4_loop.body (iterAt s j) su ⦃ r =>
      ∃ (j' : Usize) (su' : SU), j'.val = j.val + 1 ∧ r = cont (iterAt s j', su') ∧
      (∀ n < 8, (n < 2 * j.val ∨ 2 * j.val + 2 ≤ n) → su'.values.val[n]! = su.values.val[n]!) ∧
      ∀ c < 2, (su'.values.val[2 * j.val + c]!).val =
        4 - bitsNat 4 (fun t => byteBit s.val (4 * (2 * j.val + c) + t)) ⦄ := by
  unfold simd.portable.encoding.error.deserialize_when_eta_is_4_loop.body
  step with iter_next_lt s j (by omega) as ⟨o, it, j', hj', ho, hit⟩
  subst ho hit
  have he : simd.portable.encoding.error.deserialize_when_eta_is_4.ETA = 4#i32 := by
    unfold simd.portable.encoding.error.deserialize_when_eta_is_4.ETA; rfl
  simp only [he, Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand,
    Shared0U8.Insts.CoreOpsBitShrI32U8.shr, lift, bind_ok]
  step*
  all_goals try (rw [u8_hcast_i32_val]; scalar_tac)
  have hsv : su.values.val.length = 8 := by simp
  refine ⟨j', ⟨a1⟩, hj', rfl, fun n hn hn' => ?_, fun c hc => ?_⟩
  · simp only [← Std.Array.getElem!_Nat_eq]
    rw [a1_post, a_post]
    repeat rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
  · have hd : ∀ m < 4, (4 * (2 * j.val + c) + m) / 8 = j.val ∧
        (4 * (2 * j.val + c) + m) % 8 = 4 * c + m := fun m hm => by omega
    simp only [← Std.Array.getElem!_Nat_eq]
    rw [a1_post, a_post]
    interval_cases c
    · rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega),
        Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨by omega, by simp; omega⟩, i3_post]
      congr 1
      refine i32_val_of_bits _ _ (lt_trans (bitsNat_lt 4 _) (by norm_num)) (fun m hm => ?_)
      rw [bitsNat_testBit]
      by_cases h4 : m < 4
      · simp only [byteBit, (hd m h4).1, (hd m h4).2]
        interval_cases m <;> simp [UScalar.hcast_bv_eq]
      · have : (15#32).getLsbD m = false := by
          simp only [BitVec.getLsbD_ofNat]
          rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 15 < 2 ^ 4)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
          simp
        simp [h4, UScalar.hcast_bv_eq, this]
    · rw [Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨by omega, by simp; omega⟩, i7_post]
      congr 1
      refine i32_val_of_bits _ _ (lt_trans (bitsNat_lt 4 _) (by norm_num)) (fun m hm => ?_)
      rw [bitsNat_testBit]
      by_cases h4 : m < 4
      · simp only [byteBit, (hd m h4).1, (hd m h4).2]
        interval_cases m <;> simp [UScalar.hcast_bv_eq, i5_post1]
      · simp [h4, UScalar.hcast_bv_eq, i5_post1]
        intro _
        exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- **`η = 4` unpacking of a unit**: lane `n` is `4` minus the number in bits `4n`, …,
`4n + 3`. -/
theorem error_eta4_deserialize_spec (serialized : Slice Std.U8) (hs : serialized.length = 4)
    (su : SU) :
    simd.portable.encoding.error.deserialize_when_eta_is_4 serialized su ⦃ r => ∀ n < 8,
      (r.values.val[n]!).val = 4 - bitsNat 4 (fun t => byteBit serialized.val (4 * n + t)) ⦄ := by
  unfold simd.portable.encoding.error.deserialize_when_eta_is_4
    simd.portable.encoding.error.deserialize_when_eta_is_4_loop
  have hl : Slice.len serialized = 4#usize := by scalar_tac
  simp only [hl, massert, ↓reduceIte, bind_ok, core.slice.Slice.iter, enumerate_eq]
  refine iter_loop_spec _ serialized
    (fun (j : ℕ) (su' : SU) => ∀ n < 2 * j, (su'.values.val[n]!).val =
      (4 : ℤ) - (bitsNat 4 (fun t => byteBit serialized.val (4 * n + t)) : ℤ)) _ ?_ ?_ su (by simp)
  · intro j st hj hinv
    apply WP.spec_mono (error_eta4_deserialize_body serialized hs j (by omega) st)
    rintro r ⟨j', su', hj', rfl, hkeep, hnew⟩
    refine ⟨j', su', hj', fun n hn => ?_, rfl⟩
    by_cases h : n < 2 * j.val
    · rw [hkeep n (by omega) (Or.inl h)]; exact hinv n h
    · obtain ⟨c, hc, rfl⟩ : ∃ c, c < 2 ∧ n = 2 * j.val + c := ⟨n - 2 * j.val, by omega, by omega⟩
      exact hnew c hc
  · intro j st hj hinv
    simp only [simd.portable.encoding.error.deserialize_when_eta_is_4_loop.body]
    rw [iter_next_ge _ _ (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done st)) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, fun n hn => hinv n (by omega)⟩

/-- **`η` unpacking of a unit**, for either `η`. -/
theorem error_deserialize_spec (eta : constants.Eta) (serialized : Slice Std.U8)
    (hs : serialized.length = etaWidth eta) (su : SU) :
    simd.portable.encoding.error.deserialize eta serialized su ⦃ r => ∀ n < 8,
      (r.values.val[n]!).val = etaInt eta -
        bitsNat (etaWidth eta) (fun t => byteBit serialized.val (etaWidth eta * n + t)) ⦄ := by
  cases eta
  · exact error_eta2_deserialize_spec serialized hs su
  · exact error_eta4_deserialize_spec serialized hs su

/-- **`η` unpacking of a polynomial**: coefficient `m` is `η` minus the number in the `m`-th run
of `etaWidth η` bits. -/
theorem poly_error_deserialize_spec (eta : constants.Eta) (serialized : Slice Std.U8)
    (hs : serialized.length = 32 * etaWidth eta) (result : Poly) :
    encoding.error.deserialize portableOps eta serialized result ⦃ r => ∀ m < 256,
      coeffZ r.simd_units m = etaInt eta -
        bitsNat (etaWidth eta) (fun t => byteBit serialized.val (etaWidth eta * m + t)) ⦄ := by
  unfold encoding.error.deserialize encoding.error.deserialize_loop
  simp only [lift, bind_ok]
  have hl : Slice.len (Std.Array.to_slice result.simd_units) = 32#usize := by scalar_tac
  rw [hl]
  have key : ∀ (W : Usize), W.val = etaWidth eta →
      loop (deserBody W
        (fun s u => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.error_deserialize eta s u)
        serialized) (⟨0#usize, 32#usize⟩, result.simd_units) ⦃ r => ∀ m < 256,
      coeffZ r m = etaInt eta -
        bitsNat (etaWidth eta) (fun t => byteBit serialized.val (etaWidth eta * m + t)) ⦄ := by
    intro W hW
    refine WP.spec_mono (deser_poly_spec W (etaWidth eta) hW _
      (fun bit x => x.val = etaInt eta - bitsNat (etaWidth eta) bit)
      (fun s u hs => by
        simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.error_deserialize]
        exact error_deserialize_spec eta s hs u)
      (fun bit bit' x hb hx => by rw [hx, bitsNat_congr (etaWidth eta) hb]) serialized (by omega)
      result.simd_units) (fun r hr m hm => ?_)
    have h := hr m hm
    simp only [coeffZ, lane, Std.Array.getElem!_Nat_eq] at h ⊢
    exact h
  have hbody : ∀ W : Usize, (fun x : core.ops.range.Range Usize × Units =>
      encoding.error.deserialize_loop.body portableOps eta serialized W x.1 x.2) =
      deserBody W
        (fun s u => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.error_deserialize eta s u)
        serialized := by
    intro W
    funext x
    unfold encoding.error.deserialize_loop.body deserBody
    rfl
  cases eta <;> simp only [encoding.error.chunk_size, bind_ok] <;> rw [hbody]
  · step with key 3#usize (by simp [etaWidth]) as ⟨a, ha⟩
    exact ha
  · step with key 4#usize (by simp [etaWidth]) as ⟨a, ha⟩
    exact ha

/-! ## `z`: the bits of `γ₁ - z` -/

/-- The unpacker's constant `2^17`. -/
theorem dgamma1_17_eq : simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17.GAMMA1 =
    ok 131072#i32 := by
  unfold simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17.GAMMA1; rfl

/-- The unpacker's mask `2^18 - 1`. -/
@[step]
theorem dgamma1_17_mask_spec :
    simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17.GAMMA1_TIMES_2_BITMASK ⦃ r =>
      r = 262143#i32 ⦄ := by
  unfold simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17.GAMMA1_TIMES_2_BITMASK
  rw [dgamma1_17_eq]
  step*

/-- A constant minus a masked value does not overflow. -/
theorem masked_sub_bounds (g y m : Std.I32) {k : ℕ} (hm : m.bv = BitVec.ofNat 32 k)
    (x : Std.I32) (hx : x.bv = y.bv &&& m.bv) (hk : k < 2 ^ 30 ∧ 0 ≤ g.val ∧ g.val < 2 ^ 30) :
    I32.min ≤ g.val - x.val ∧ g.val - x.val ≤ I32.max := by
  rw [hm] at hx
  have := i32_and_bound x y k (by omega) hx
  scalar_tac

set_option maxHeartbeats 2000000 in
/-- One chunk of `γ₁ = 2^17` unpacking: nine bytes into four lanes. -/
theorem gamma1_17_deserialize_body (cs : List (Slice Std.U8)) (rem : Slice Std.U8) (j : Usize)
    (hj : j.val < cs.length) (hcs : cs.length ≤ Usize.max) (hcl : (cs[j.val]!).length = 9)
    (su : SU) (hj2 : j.val < 2) :
    simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17_loop.body
      (chunkAt cs rem j) su ⦃ r =>
      ∃ (j' : Usize) (su' : SU), j'.val = j.val + 1 ∧ r = cont (chunkAt cs rem j', su') ∧
      (∀ n < 8, (n < 4 * j.val ∨ 4 * j.val + 4 ≤ n) → su'.values.val[n]! = su.values.val[n]!) ∧
      ∀ c < 4, (su'.values.val[4 * j.val + c]!).val =
        2 ^ 17 - bitsNat 18 (fun t => byteBit (cs[j.val]!).val (18 * c + t)) ⦄ := by
  generalize hc : cs[j.val]! = c at hcl ⊢
  unfold simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17_loop.body
  step with chunk_next_lt cs rem j hj hcs as ⟨o, it, j', hj', ho, hit⟩
  subst ho hit
  rw [hc]
  have hcv : c.val.length = 9 := hcl
  simp only [dgamma1_17_eq, bind_ok]
  step*
  all_goals try (first
    | exact (masked_sub_bounds 131072#i32 _ _ (k := 262143) (by rw [i8_post]; rfl) _
        coefficient03_post1 (by decide)).1
    | exact (masked_sub_bounds 131072#i32 _ _ (k := 262143) (by rw [i8_post]; rfl) _
        coefficient03_post1 (by decide)).2
    | exact (masked_sub_bounds 131072#i32 _ _ (k := 262143) (by rw [i8_post]; rfl) _
        coefficient13_post1 (by decide)).1
    | exact (masked_sub_bounds 131072#i32 _ _ (k := 262143) (by rw [i8_post]; rfl) _
        coefficient13_post1 (by decide)).2
    | exact (masked_sub_bounds 131072#i32 _ _ (k := 262143) (by rw [i8_post]; rfl) _
        coefficient23_post1 (by decide)).1
    | exact (masked_sub_bounds 131072#i32 _ _ (k := 262143) (by rw [i8_post]; rfl) _
        coefficient23_post1 (by decide)).2
    | exact (masked_sub_bounds 131072#i32 _ _ (k := 262143) (by rw [i8_post]; rfl) _
        coefficient33_post1 (by decide)).1
    | exact (masked_sub_bounds 131072#i32 _ _ (k := 262143) (by rw [i8_post]; rfl) _
        coefficient33_post1 (by decide)).2)
  have hsv : su.values.val.length = 8 := by simp
  refine ⟨j', ⟨a3⟩, hj', rfl, fun n hn hn' => ?_, fun k hk => ?_⟩
  · simp only [← Std.Array.getElem!_Nat_eq]
    rw [a3_post, a2_post, a1_post, a_post]
    repeat rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
  · have hlane : ∀ (x : Std.I32), (∀ m < 32, x.bv.getLsbD m =
        (decide (m < 18) && byteBit c.val (18 * k + m))) →
        (131072 : ℤ) - x.val = 2 ^ 17 - bitsNat 18 (fun t => byteBit c.val (18 * k + t)) :=
      fun x hx => by
        rw [i32_val_of_bits x _ (lt_trans (bitsNat_lt 18 _) (by norm_num))
          (fun m hm => by rw [hx m hm, bitsNat_testBit])]
        norm_num
    simp only [← Std.Array.getElem!_Nat_eq]
    rw [a3_post, a2_post, a1_post, a_post]
    interval_cases k <;>
    · repeat (first
        | rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
        | rw [Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨by omega, by simp; omega⟩])
      first | rw [i31_post] | rw [i33_post] | rw [i35_post] | rw [i37_post]
      apply hlane
      intro m hm
      simp only [byteBit]
      interval_cases m <;> simp [UScalar.hcast_bv_eq, BitVec.getElem_setWidth,
        BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_and,
        BitVec.getElem_or, hcv, i8_post, ← i1_post, ← i2_post, ← i5_post, ← i10_post, ← i13_post,
        ← i17_post, ← i20_post, ← i24_post, ← i27_post,
        coefficient0_post, i3_post, i6_post, i9_post, i11_post, i14_post, i16_post, i18_post,
        i21_post, i23_post, i25_post, i28_post,
        i4_post1, coefficient01_post1, i7_post1, coefficient02_post1, coefficient03_post1,
        coefficient1_post1, i12_post1, coefficient11_post1, i15_post1, coefficient12_post1,
        coefficient13_post1, coefficient2_post1, i19_post1, coefficient21_post1, i22_post1,
        coefficient22_post1, coefficient23_post1, coefficient3_post1, i26_post1,
        coefficient31_post1, i29_post1, coefficient32_post1, coefficient33_post1]

/-- **`γ₁ = 2^17` unpacking of a unit**: lane `n` is `2^17` minus the number in bits `18n`, …,
`18n + 17`. -/
theorem gamma1_17_deserialize_spec (serialized : Slice Std.U8) (hs : serialized.length = 18)
    (su : SU) :
    simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17 serialized su ⦃ r =>
      ∀ n < 8, (r.values.val[n]!).val =
        2 ^ 17 - bitsNat 18 (fun t => byteBit serialized.val (18 * n + t)) ⦄ := by
  unfold simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17
    simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17_loop
  have hl : Slice.len serialized = 18#usize := by scalar_tac
  simp only [hl, massert, ↓reduceIte, bind_ok]
  step with chunks_exact_spec serialized 9#usize (by decide) as ⟨ce, hlen, hce⟩
  rw [enumerate_eq]
  simp only [bind_ok]
  have h2 : ce.chunks.length = 2 := by rw [hlen, hs]
  have hsv : serialized.val.length = 18 := hs
  refine WP.spec_mono (deser_chunks_spec _ serialized 4 9 18 (by decide) ce hce (by omega)
    (fun bit x => x.val = 2 ^ 17 - bitsNat 18 bit) ?_ ?_ ?_ su) (fun r hr n hn => hr n (by omega))
  · intro bit bit' x hb hx
    rw [hx, bitsNat_congr 18 hb]
  · intro j s hj
    have hcl : (ce.chunks[j.val]!).length = 9 := by
      simp only [Slice.length, hce j.val hj, List.length_take, List.length_drop]; simp; omega
    exact gamma1_17_deserialize_body ce.chunks ce.remainder j hj (by scalar_tac) hcl s (by omega)
  · intro j s hj
    simp only [simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17_loop.body]
    rw [chunk_next_ge _ _ _ (by omega)]
    simp

/-- A byte widened to 32 bits has a clear sign bit. -/
theorem u8_setWidth32_msb (x : BitVec 8) : (BitVec.setWidth 32 x).msb = false := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
  simp

/-- The unpacker's constant `2^19`. -/
theorem dgamma1_19_eq : simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19.GAMMA1 =
    ok 524288#i32 := by
  unfold simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19.GAMMA1; rfl

/-- The unpacker's mask `2^20 - 1`. -/
@[step]
theorem dgamma1_19_mask_spec :
    simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19.GAMMA1_TIMES_2_BITMASK ⦃ r =>
      r = 1048575#i32 ⦄ := by
  unfold simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19.GAMMA1_TIMES_2_BITMASK
  rw [dgamma1_19_eq]
  step*

set_option maxHeartbeats 2000000 in
/-- One chunk of `γ₁ = 2^19` unpacking: five bytes into two lanes. -/
theorem gamma1_19_deserialize_body (cs : List (Slice Std.U8)) (rem : Slice Std.U8) (j : Usize)
    (hj : j.val < cs.length) (hcs : cs.length ≤ Usize.max) (hcl : (cs[j.val]!).length = 5)
    (su : SU) (hj4 : j.val < 4) :
    simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19_loop.body
      (chunkAt cs rem j) su ⦃ r =>
      ∃ (j' : Usize) (su' : SU), j'.val = j.val + 1 ∧ r = cont (chunkAt cs rem j', su') ∧
      (∀ n < 8, (n < 2 * j.val ∨ 2 * j.val + 2 ≤ n) → su'.values.val[n]! = su.values.val[n]!) ∧
      ∀ c < 2, (su'.values.val[2 * j.val + c]!).val =
        2 ^ 19 - bitsNat 20 (fun t => byteBit (cs[j.val]!).val (20 * c + t)) ⦄ := by
  generalize hc : cs[j.val]! = c at hcl ⊢
  unfold simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19_loop.body
  step with chunk_next_lt cs rem j hj hcs as ⟨o, it, j', hj', ho, hit⟩
  subst ho hit
  rw [hc]
  have hcv : c.val.length = 5 := hcl
  simp only [dgamma1_19_eq, bind_ok]
  step*
  all_goals try exact (masked_sub_bounds 524288#i32 _ _ (k := 1048575) (by rw [i8_post]; rfl) _
    coefficient03_post1 (by decide)).2
  all_goals try (
    have hv : coefficient12.val = (bitsNat 20 (fun t => byteBit c.val (20 + t)) : ℤ) :=
      i32_val_of_bits _ _ (lt_trans (bitsNat_lt 20 _) (by norm_num)) (fun m hm => by
        rw [bitsNat_testBit]; simp only [byteBit]
        interval_cases m <;> simp [UScalar.hcast_bv_eq, BitVec.getElem_setWidth,
          BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_or, hcv,
          u8_setWidth32_msb, ← i5_post, ← i10_post, ← i13_post, i9_post, i11_post, i14_post,
          coefficient1_post1, i12_post1, coefficient11_post1, i15_post1, coefficient12_post1])
    have := bitsNat_lt 20 (fun t => byteBit c.val (20 + t))
    scalar_tac)
  have hsv : su.values.val.length = 8 := by simp
  refine ⟨j', ⟨a1⟩, hj', rfl, fun n hn hn' => ?_, fun k hk => ?_⟩
  · simp only [← Std.Array.getElem!_Nat_eq]
    rw [a1_post, a_post]
    repeat rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
  · have hlane : ∀ (x : Std.I32), (∀ m < 32, x.bv.getLsbD m =
        (decide (m < 20) && byteBit c.val (20 * k + m))) →
        (524288 : ℤ) - x.val = 2 ^ 19 - bitsNat 20 (fun t => byteBit c.val (20 * k + t)) :=
      fun x hx => by
        rw [i32_val_of_bits x _ (lt_trans (bitsNat_lt 20 _) (by norm_num))
          (fun m hm => by rw [hx m hm, bitsNat_testBit])]
        norm_num
    simp only [← Std.Array.getElem!_Nat_eq]
    rw [a1_post, a_post]
    interval_cases k <;>
    · repeat (first
        | rw [Std.Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
        | rw [Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨by omega, by simp; omega⟩])
      first | rw [i17_post] | rw [i19_post]
      apply hlane
      intro m hm
      simp only [byteBit]
      interval_cases m <;> simp [UScalar.hcast_bv_eq, BitVec.getElem_setWidth,
          BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_and,
          BitVec.getElem_or, hcv, i8_post, u8_setWidth32_msb, ← i1_post, ← i2_post, ← i5_post, ← i10_post, ← i13_post,
          coefficient0_post, i3_post, i6_post, i9_post, i11_post, i14_post,
          i4_post1, coefficient01_post1, i7_post1, coefficient02_post1, coefficient03_post1,
          coefficient1_post1, i12_post1, coefficient11_post1, i15_post1, coefficient12_post1]

/-- **`γ₁ = 2^19` unpacking of a unit**: lane `n` is `2^19` minus the number in bits `20n`, …,
`20n + 19`. -/
theorem gamma1_19_deserialize_spec (serialized : Slice Std.U8) (hs : serialized.length = 20)
    (su : SU) :
    simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19 serialized su ⦃ r =>
      ∀ n < 8, (r.values.val[n]!).val =
        2 ^ 19 - bitsNat 20 (fun t => byteBit serialized.val (20 * n + t)) ⦄ := by
  unfold simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19
    simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19_loop
  have hl : Slice.len serialized = 20#usize := by scalar_tac
  simp only [hl, massert, ↓reduceIte, bind_ok]
  step with chunks_exact_spec serialized 5#usize (by decide) as ⟨ce, hlen, hce⟩
  rw [enumerate_eq]
  simp only [bind_ok]
  have h4 : ce.chunks.length = 4 := by rw [hlen, hs]
  have hsv : serialized.val.length = 20 := hs
  refine WP.spec_mono (deser_chunks_spec _ serialized 2 5 20 (by decide) ce hce (by omega)
    (fun bit x => x.val = 2 ^ 19 - bitsNat 20 bit) ?_ ?_ ?_ su) (fun r hr n hn => hr n (by omega))
  · intro bit bit' x hb hx
    rw [hx, bitsNat_congr 20 hb]
  · intro j s hj
    have hcl : (ce.chunks[j.val]!).length = 5 := by
      simp only [Slice.length, hce j.val hj, List.length_take, List.length_drop]; simp; omega
    exact gamma1_19_deserialize_body ce.chunks ce.remainder j hj (by scalar_tac) hcl s (by omega)
  · intro j s hj
    simp only [simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19_loop.body]
    rw [chunk_next_ge _ _ _ (by omega)]
    simp

/-- **`γ₁` unpacking of a unit**, for either exponent. -/
theorem gamma1_deserialize_spec (ge : Usize) (hge : ge.val = 17 ∨ ge.val = 19)
    (serialized : Slice Std.U8) (hs : serialized.length = ge.val + 1) (su : SU) :
    simd.portable.encoding.gamma1.deserialize serialized su ge ⦃ r => ∀ n < 8,
      (r.values.val[n]!).val = 2 ^ ge.val -
        bitsNat (ge.val + 1) (fun t => byteBit serialized.val ((ge.val + 1) * n + t)) ⦄ := by
  rcases hge with h | h
  · simp only [simd.portable.encoding.gamma1.deserialize, h]
    rw [h] at hs
    exact gamma1_17_deserialize_spec serialized hs su
  · simp only [simd.portable.encoding.gamma1.deserialize, h]
    rw [h] at hs
    exact gamma1_19_deserialize_spec serialized hs su

/-- **`γ₁` unpacking of a polynomial**: coefficient `m` is `γ₁` minus the number in the `m`-th
run of `e + 1` bits, `γ₁ = 2^e`. -/
theorem poly_gamma1_deserialize_spec (ge : Usize) (hge : ge.val = 17 ∨ ge.val = 19)
    (serialized : Slice Std.U8) (hs : serialized.length = 32 * (ge.val + 1)) (result : Poly) :
    encoding.gamma1.deserialize portableOps ge serialized result ⦃ r => ∀ m < 256,
      coeffZ r.simd_units m = 2 ^ ge.val -
        bitsNat (ge.val + 1) (fun t => byteBit serialized.val ((ge.val + 1) * m + t)) ⦄ := by
  unfold encoding.gamma1.deserialize encoding.gamma1.deserialize_loop
  simp only [lift, bind_ok]
  have hl : Slice.len (Std.Array.to_slice result.simd_units) = 32#usize := by scalar_tac
  rw [hl]
  have hge' : ge.val < 20 := by omega
  have hW : ge + 1#usize = ok (usz (ge.val + 1)) := by
    have e := usz_add_ok (a := ge.val) (b := 1) (by omega)
    rwa [usz_of_val, ← eq_usz (x := 1#usize) (by simp)] at e
  have hbody : (fun x : core.ops.range.Range Usize × Units =>
      encoding.gamma1.deserialize_loop.body portableOps ge serialized x.1 x.2) =
      deserBody (usz (ge.val + 1))
        (fun s u => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.gamma1_deserialize s u ge)
        serialized := by
    funext x
    unfold encoding.gamma1.deserialize_loop.body deserBody
    simp only [hW, bind_ok]
    rfl
  rw [hbody]
  step with deser_poly_spec (usz (ge.val + 1)) (ge.val + 1) (usz_val (by omega))
    (fun s u => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.gamma1_deserialize s u ge)
    (fun bit x => x.val = 2 ^ ge.val - bitsNat (ge.val + 1) bit)
    (fun s u hs => by
      simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.gamma1_deserialize]
      exact gamma1_deserialize_spec ge hge s hs u)
    (fun bit bit' x hb hx => by rw [hx, bitsNat_congr (ge.val + 1) hb]) serialized (by omega)
    result.simd_units as ⟨a, ha⟩
  intro m hm
  have h := ha m hm
  simp only [coeffZ, lane, Std.Array.getElem!_Nat_eq] at h ⊢
  exact h

end Bridge.MlDsa
