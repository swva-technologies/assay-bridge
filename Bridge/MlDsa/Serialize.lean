module

public import Bridge.MlDsa.Rounding
public import Bridge.Refine.Chunks
public import Bridge.MlDsa.EncodingBits
public import Bridge.Refine.Byte
import Mathlib.Tactic.IntervalCases

/-!
# Bit packing in `libcrux-ml-dsa`, unit by unit

The crate packs the eight lanes of a unit into bytes and unpacks them back, chunk by chunk:
`t1` (10 bits), `t0` (13 bits), the secret vectors (3 or 4 bits), the mask and the response
(18 or 20 bits) and the commitment (6 or 4 bits). Every packer is stated bit by bit: bit `t` of
byte `k` is bit `(8k + t) mod w` of lane `⌊(8k + t) / w⌋` (`ByteBits`), the form in which
`Bridge.MlDsa.EncodingBits` states the model's packing.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa
open libcrux_ml_dsa Bridge.Refine

/-- Bit `t` of byte `k` of `bytes` is bit `(8k + t) mod w` of the number that `F` reads from lane
`⌊(8k + t) / w⌋` of `lanes`. -/
def ByteBitsF (w : ℕ) (F : Std.I32 → ℕ → Bool) (lanes : List Std.I32) (bytes : List Std.U8) :
    Prop :=
  ∀ k < bytes.length, ∀ t < 8, (bytes[k]!).bv.getLsbD t = F (lanes[(8 * k + t) / w]!) ((8 * k + t) % w)

/-- Bit `t` of byte `k` is bit `(8k + t) mod w` of lane `⌊(8k + t) / w⌋`. -/
abbrev ByteBits (w : ℕ) : List Std.I32 → List Std.U8 → Prop :=
  ByteBitsF w fun x m => x.bv.getLsbD m

/-- **Loop rule for a packer that writes chunk `j` of `C` lanes to bytes `Bj`, …, `Bj + B - 1`.** -/
theorem ser_chunks_spec
    (body : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact Std.I32) ×
      Slice Std.U8 → Result (ControlFlow (core.iter.adapters.enumerate.Enumerate
        (core.slice.iter.ChunksExact Std.I32) × Slice Std.U8) (Slice Std.U8)))
    (F : Std.I32 → ℕ → Bool) (lanes : Slice Std.I32) (C B w N : ℕ) (hw : C * w = 8 * B)
    (ce : core.slice.iter.ChunksExact Std.I32)
    (hce : ∀ j < ce.chunks.length, (ce.chunks[j]!).val = (lanes.val.drop (C * j)).take C)
    (hN : N = ce.chunks.length * B)
    (hstep : ∀ (j : Usize) (s : Slice Std.U8), j.val < ce.chunks.length → s.length = N →
      body (chunkAt ce.chunks ce.remainder j, s) ⦃ r => ∃ (j' : Usize) (s' : Slice Std.U8),
        j'.val = j.val + 1 ∧ r = cont (chunkAt ce.chunks ce.remainder j', s') ∧ s'.length = N ∧
        (∀ k < N, (k < B * j.val ∨ B * j.val + B ≤ k) → s'.val[k]! = s.val[k]!) ∧
        ∀ b < B, ∀ t < 8, (s'.val[B * j.val + b]!).bv.getLsbD t =
          F ((ce.chunks[j.val]!).val[(8 * b + t) / w]!) ((8 * b + t) % w) ⦄)
    (hdone : ∀ (j : Usize) (s : Slice Std.U8), j.val = ce.chunks.length →
      body (chunkAt ce.chunks ce.remainder j, s) = ok (done s))
    (s0 : Slice Std.U8) (hs0 : s0.length = N) :
    loop body (⟨ce, 0#usize⟩, s0) ⦃ r => r.length = N ∧ ByteBitsF w F lanes.val r.val ⦄ := by
  have hB : 0 < B ∨ N = 0 := by
    rcases Nat.eq_zero_or_pos B with h | h
    · right; rw [hN, h, Nat.mul_zero]
    · left; exact h
  refine chunk_loop_spec body ce.chunks ce.remainder
    (fun j s => s.length = N ∧ ∀ k < B * j, ∀ t < 8, (s.val[k]!).bv.getLsbD t =
      F (lanes.val[(8 * k + t) / w]!) ((8 * k + t) % w)) _ ?_ ?_ s0
    ⟨hs0, fun k hk => absurd hk (by simp)⟩
  · rintro j s hj ⟨hl, hinv⟩
    apply WP.spec_mono (hstep j s hj hl)
    rintro r ⟨j', s', hj', rfl, hl', hframe, hbits⟩
    refine ⟨j', s', hj', ⟨hl', fun k hk t ht => ?_⟩, rfl⟩
    have hjB : B * j.val + B ≤ N := by
      rw [hN, Nat.mul_comm _ B, ← Nat.mul_succ]; exact Nat.mul_le_mul_left B hj
    have hk' : k < B * j.val + B := by rw [Nat.mul_add, Nat.mul_one] at hk; exact hk
    by_cases hkj : k < B * j.val
    · rw [hframe k (by omega) (Or.inl hkj)]
      exact hinv k hkj t ht
    · obtain ⟨b, rfl⟩ : ∃ b, k = B * j.val + b := ⟨k - B * j.val, by omega⟩
      have hb : b < B := by omega
      rw [hbits b hb t ht, hce j.val hj]
      have hq : (8 * b + t) / w < C := by
        rcases Nat.eq_zero_or_pos w with hw0 | hw0
        · rw [hw0, Nat.div_zero]
          rcases Nat.eq_zero_or_pos C with hC | hC
          · rw [hC, Nat.zero_mul] at hw; omega
          · exact hC
        · have h8 : 8 * b + t < C * w := by rw [hw]; omega
          exact Nat.div_lt_of_lt_mul (by linarith)
      have hkey : (8 * (B * j.val + b) + t) = w * (C * j.val) + (8 * b + t) := by
        rw [show w * (C * j.val) = (C * w) * j.val by ring, hw]; ring
      rcases Nat.eq_zero_or_pos w with hw0 | hw0
      · exfalso; rw [hw0, Nat.mul_zero] at hw; omega
      rw [hkey, Nat.mul_add_div hw0, Nat.mul_add_mod]
      by_cases hlen : C * j.val + (8 * b + t) / w < lanes.val.length
      · rw [getElem!_pos (List.take C (List.drop (C * j.val) lanes.val)) ((8 * b + t) / w)
          (by simp; omega), List.getElem_take, List.getElem_drop, getElem!_pos lanes.val _ hlen]
      · rw [getElem!_neg (List.take C (List.drop (C * j.val) lanes.val)) ((8 * b + t) / w)
          (by simp; omega), getElem!_neg lanes.val _ hlen]
  · rintro j s hj ⟨hl, hinv⟩
    rw [hdone j s hj, WP.spec_ok]
    refine ⟨s, rfl, hl, fun k hk t ht => hinv k (by rw [hN] at hl; simp [Slice.length] at hl; rw [Nat.mul_comm]; omega) t ht⟩

/-- The default `enumerate` starts counting at zero. -/
theorem enumerate_eq {I Item : Type} (inst : core.iter.traits.iterator.Iterator I Item) (it : I) :
    core.iter.traits.iterator.Iterator.enumerate.trait_default inst it = ok ⟨it, 0#usize⟩ := rfl

/-- The chunks of the lanes of a unit. -/
theorem unit_chunks (u : SU) (C : Usize) (hC : 0 < C.val) :
    core.slice.Slice.chunks_exact (Std.Array.to_slice u.values) C ⦃ ce =>
      ce.chunks.length = 8 / C.val ∧
      ∀ j < ce.chunks.length, (ce.chunks[j]!).val = (u.values.val.drop (C.val * j)).take C.val ⦄ := by
  apply WP.spec_mono (chunks_exact_spec _ C hC)
  rintro ce ⟨h1, h2⟩
  exact ⟨by rw [h1]; simp [Slice.length], fun j hj => by rw [h2 j hj, Std.Array.val_to_slice]⟩

/-! ## `t1`: 10 bits -/

set_option maxHeartbeats 1000000 in
/-- One chunk of `t1` packing: four lanes into five bytes. -/
theorem t1_serialize_body (cs : List (Slice Std.I32)) (rem : Slice Std.I32) (j : Usize)
    (hj : j.val < cs.length) (hcs : cs.length ≤ Usize.max) (hcl : (cs[j.val]!).length = 4)
    (s : Slice Std.U8) (hs : s.length = 10) (hj2 : j.val < 2) :
    simd.portable.encoding.t1.serialize_loop.body (chunkAt cs rem j) s ⦃ r =>
      ∃ (j' : Usize) (s' : Slice Std.U8), j'.val = j.val + 1 ∧ r = cont (chunkAt cs rem j', s') ∧
      s'.length = 10 ∧ (∀ k < 10, (k < 5 * j.val ∨ 5 * j.val + 5 ≤ k) → s'.val[k]! = s.val[k]!) ∧
      ∀ b < 5, ∀ t < 8, (s'.val[5 * j.val + b]!).bv.getLsbD t =
        ((cs[j.val]!).val[(8 * b + t) / 10]!).bv.getLsbD ((8 * b + t) % 10) ⦄ := by
  generalize hc : cs[j.val]! = c at hcl ⊢
  unfold simd.portable.encoding.t1.serialize_loop.body
  step with chunk_next_lt cs rem j hj hcs as ⟨o, it, j', hj', ho, hit⟩
  subst ho hit
  rw [hc]
  step*
  all_goals try (simp_all; omega)
  have hcv : c.val.length = 4 := hcl
  refine ⟨j', _, hj', rfl, by simp_all, ?_, ?_⟩
  · intro k hk hk'
    rw [← Slice.getElem!_Nat_eq, ← Slice.getElem!_Nat_eq]
    rw [s_post, serialized4_post, serialized3_post, serialized2_post, serialized1_post]
    rw [Slice.getElem!_Nat_set_ne _ _ _ _ (by omega), Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
      Slice.getElem!_Nat_set_ne _ _ _ _ (by omega), Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
      Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]
  · intro b hb t ht
    have g0 : c.val[0]! = c.val[0] := getElem!_pos c.val 0 (by omega)
    have g1 : c.val[1]! = c.val[1] := getElem!_pos c.val 1 (by omega)
    have g2 : c.val[2]! = c.val[2] := getElem!_pos c.val 2 (by omega)
    have g3 : c.val[3]! = c.val[3] := getElem!_pos c.val 3 (by omega)
    have q0 : c.val[0]? = some c.val[0] := List.getElem?_eq_getElem (by omega)
    have q1 : c.val[1]? = some c.val[1] := List.getElem?_eq_getElem (by omega)
    have q2 : c.val[2]? = some c.val[2] := List.getElem?_eq_getElem (by omega)
    have q3 : c.val[3]? = some c.val[3] := List.getElem?_eq_getElem (by omega)
    rw [← Slice.getElem!_Nat_eq]
    clear hc
    subst_vars
    interval_cases b <;>
    · repeat (first
        | rw [Slice.getElem!_Nat_set_eq _ _ _ _ ⟨by omega, by first | omega | (simp only [Slice.set_length]; omega)⟩]
        | rw [Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)])
      interval_cases t <;> simp [IScalar.hcast_bv_eq, BitVec.getElem_signExtend, BitVec.getElem_sshiftRight,
        BitVec.getElem_shiftLeft, BitVec.getElem_and, BitVec.getElem_or, *]

/-- **`t1` packing of a unit**: ten bytes, bit by bit. -/
theorem t1_serialize_spec (u : SU) (out : Slice Std.U8) (hout : out.length = 10) :
    simd.portable.encoding.t1.serialize u out ⦃ r => r.length = 10 ∧ ByteBits 10 u.values.val r.val ⦄ := by
  unfold simd.portable.encoding.t1.serialize simd.portable.encoding.t1.serialize_loop
  have hl : Slice.len out = 10#usize := by scalar_tac
  simp only [hl, massert, ↓reduceIte, bind_ok, lift]
  step with unit_chunks u 4#usize (by decide) as ⟨ce, hlen, hce⟩
  rw [enumerate_eq]
  simp only [bind_ok]
  have h2 : ce.chunks.length = 2 := hlen
  have e : u.values.val = (Std.Array.to_slice u.values).val := (Std.Array.val_to_slice _).symm
  rw [e]
  refine ser_chunks_spec _ (fun x m => x.bv.getLsbD m) (Std.Array.to_slice u.values) 4 5 10 10 (by decide) ce
    (fun j hj => by rw [hce j hj, e]) (by rw [h2]) ?_ ?_ out hout
  · intro j s hj hs
    have hcl : (ce.chunks[j.val]!).length = 4 := by
      simp only [Slice.length, hce j.val hj, List.length_take, List.length_drop]; simp; omega
    exact t1_serialize_body ce.chunks ce.remainder j hj (by scalar_tac) hcl s hs (by omega)
  · intro j s hj
    simp only [simd.portable.encoding.t1.serialize_loop.body]
    rw [chunk_next_ge _ _ _ (by omega)]
    simp

/-! ## The units of a polynomial -/

/-- The enumeration of the slice `s` at position `j`. -/
abbrev iterAt {T : Type} (s : Slice T) (j : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) := ⟨⟨s, j.val⟩, j⟩

theorem iter_next_lt {T : Type} [Inhabited T] (s : Slice T) (j : Usize) (hj : j.val < s.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter T) (iterAt s j) ⦃ o it =>
      ∃ j' : Usize, j'.val = j.val + 1 ∧ o = some (j, s.val[j.val]!) ∧ it = iterAt s j' ⦄ := by
  have hj' : j.val < s.len.val := by simpa using hj
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, iterAt, hj', ↓reduceDIte, bind_ok]
  step*
  refine ⟨count', count'_post, ?_, ?_⟩
  · rw [getElem!_pos s.val j.val hj]; rfl
  · simp [count'_post]

theorem iter_next_ge {T : Type} (s : Slice T) (j : Usize) (hj : s.length ≤ j.val) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter T) (iterAt s j) = ok (none, iterAt s j) := by
  have hj' : ¬ j.val < s.val.length := by simp [Slice.length] at hj; omega
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, iterAt, hj']

/-- **Loop rule for the enumeration of a slice, with an invariant.** -/
theorem iter_loop_spec {T σ β : Type} [Inhabited T]
    (body : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) × σ →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) × σ) β))
    (s : Slice T) (Inv : ℕ → σ → Prop) (Post : β → Prop)
    (hstep : ∀ (j : Usize) (st : σ), j.val < s.length → Inv j.val st →
      body (iterAt s j, st) ⦃ r => ∃ (j' : Usize) (st' : σ), j'.val = j.val + 1 ∧
        Inv (j.val + 1) st' ∧ r = ControlFlow.cont (iterAt s j', st') ⦄)
    (hdone : ∀ (j : Usize) (st : σ), j.val = s.length → Inv s.length st →
      body (iterAt s j, st) ⦃ r => ∃ b, r = ControlFlow.done b ∧ Post b ⦄)
    (st0 : σ) (h0 : Inv 0 st0) :
    loop body (⟨⟨s, 0⟩, 0#usize⟩, st0) ⦃ Post ⦄ := by
  apply loop.spec_decr_nat (fun x => s.length - x.1.count.val)
    (fun x => x.1 = iterAt s x.1.count ∧ x.1.count.val ≤ s.length ∧ Inv x.1.count.val x.2)
  · rintro ⟨it, st⟩ ⟨hit, hj, hinv⟩
    dsimp only at hit hj hinv ⊢
    rw [hit]
    by_cases h : it.count.val < s.length
    · apply WP.spec_mono (hstep it.count st h hinv)
      rintro r ⟨j', st', hj', hs', rfl⟩
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩ <;> simp only [hj'] <;> omega
    · have he : it.count.val = s.length := by omega
      rw [he] at hinv
      apply WP.spec_mono (hdone it.count st he hinv)
      rintro r ⟨b, rfl, hb⟩
      exact hb
  · exact ⟨by simp [iterAt], by simp, by simpa using h0⟩

/-- `&mut s[a..b]` inside the bounds, as the translation reduces it. -/
theorem range_index_mut {α : Type} (s : Slice α) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ s =
      ok (Slice.from (s.val.slice a.val b.val) (by scalar_tac),
        fun s' => Slice.from (s.val.setSlice! a.val s'.val) (by simp)) := by
  have := index_mut_range s a b hab hb
  simpa [core.slice.index.Slice.index_mut] using this

/-- The body of the loop that packs the units of a polynomial one after the other, `W` bytes each,
with the unit packer `f`. -/
def serBody (W : Usize) (f : SU → Slice Std.U8 → Result (Slice Std.U8))
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter SU))
    (serialized : Slice Std.U8) :
    Result (ControlFlow ((core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter SU)) ×
      (Slice Std.U8)) (Slice Std.U8)) := do
  let (o, iter1) ← core.iter.adapters.enumerate.IteratorEnumerate.next
    (core.iter.traits.iterator.IteratorSliceIter SU) iter
  match o with
  | none => ok (done serialized)
  | some p =>
    let (i, simd_unit) := p
    let i1 ← i * W
    let i2 ← i + 1#usize
    let i3 ← i2 * W
    let (s, index_mut_back) ← core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) serialized { start := i1, «end» := i3 }
    let s1 ← f simd_unit s
    ok (cont (iter1, index_mut_back s1))

/-- **Packing the 32 units of a polynomial**, `w` bytes each: the bytes hold the numbers of the
units one after the other. -/
theorem ser_poly_spec (W : Usize) (w : ℕ) (hW : W.val = w) (hw0 : 0 < w) (f : SU → Slice Std.U8 → Result (Slice Std.U8))
    (vals : SU → ℕ → ℕ) (Q : SU → Prop)
    (hf : ∀ u (s : Slice Std.U8), Q u → s.length = w →
      f u s ⦃ r => r.length = w ∧ PackedBits w (vals u) (r.val.map toUInt8) ⦄)
    (re : Units) (hQ : ∀ i < 32, Q re[i]!) (serialized : Slice Std.U8) (hs : serialized.length = 32 * w) :
    loop (fun x => serBody W f x.1 x.2) (⟨⟨Std.Array.to_slice re, 0⟩, 0#usize⟩, serialized) ⦃ r =>
      r.length = 32 * w ∧ PackedBits w (fun n => vals re[n / 8]! (n % 8)) (r.val.map toUInt8) ⦄ := by
  have hrl : (Std.Array.to_slice re).length = 32 := by simp
  refine iter_loop_spec _ (Std.Array.to_slice re)
    (fun j s => s.length = 32 * w ∧ ∀ k < w * j, ∀ t < 8,
      (toUInt8 (s.val[k]!)).toNat.testBit t =
        (vals re[(8 * k + t) / w / 8]! ((8 * k + t) / w % 8)).testBit ((8 * k + t) % w)) _ ?_ ?_
    serialized ⟨hs, fun k hk => absurd hk (by simp)⟩
  · rintro j s hj ⟨hl, hinv⟩
    have hj32 : j.val < 32 := by rwa [hrl] at hj
    simp only [serBody]
    step with iter_next_lt _ j hj as ⟨o, it, j', hj', ho, hit⟩
    subst ho hit
    have hsl : s.val.length = 32 * w := hl
    have hmax : s.val.length ≤ Usize.max := s.property
    have hb1 : (j.val + 1) * w ≤ 32 * w := Nat.mul_le_mul_right _ (by omega)
    have hb0 : j.val * w + w = (j.val + 1) * w := by ring
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    rw [range_index_mut _ _ _ (by rw [hi1, hi3, hi2]; nlinarith) (by rw [hi3, hi2, hW]; omega)]
    simp only [bind_ok]
    have hsl' : (List.slice i1.val i3.val s.val).length = w := by
      simp only [List.slice, List.length_take, List.length_drop, hi1, hi3, hi2, hW]; omega
    step with hf (Std.Array.to_slice re).val[j.val]! (Slice.from (List.slice i1.val i3.val s.val) (by scalar_tac))
      (by rw [Std.Array.val_to_slice, ← Std.Array.getElem!_Nat_eq]; exact hQ j.val hj32) (by simp only [Slice.length, Slice.from_val]; exact hsl') as ⟨r, hrl, hrb⟩
    have hrl' : r.val.length = w := hrl
    have hi1' : i1.val = w * j.val := by rw [hi1, hW, Nat.mul_comm]
    refine ⟨j', _, hj', by simp [Slice.length, hsl], fun k hk t ht => ?_, rfl⟩
    simp only [Slice.from_val]
    rw [setSlice!_getElem! _ _ _ _ (by rw [hrl', hi1', hsl]; nlinarith), hi1', hrl']
    by_cases hkj : k < w * j.val
    · simp only [show ¬(w * j.val ≤ k ∧ k < w * j.val + w) by omega, ↓reduceIte]
      exact hinv k hkj t ht
    · obtain ⟨b, rfl⟩ : ∃ b, k = w * j.val + b := ⟨k - w * j.val, by omega⟩
      have hb : b < w := by rw [Nat.mul_add, Nat.mul_one] at hk; omega
      simp only [show w * j.val ≤ w * j.val + b ∧ w * j.val + b < w * j.val + w by omega, and_self,
        ↓reduceIte, show w * j.val + b - w * j.val = b by omega]
      have e := hrb b (by simpa [hrl'] using hb) t ht
      rw [List.getD_eq_getElem _ _ (by simpa [hrl'] using hb), List.getElem_map,
        ← getElem!_pos r.val b (by omega)] at e
      rw [e]
      have hq : (8 * b + t) / w < 8 := Nat.div_lt_of_lt_mul (by nlinarith)
      have hkey : 8 * (w * j.val + b) + t = w * (8 * j.val) + (8 * b + t) := by ring
      rw [hkey, Nat.mul_add_div hw0, Nat.mul_add_mod, Nat.mul_add_div (by norm_num : 0 < 8),
        Nat.div_eq_of_lt hq, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
      congr 2
      rw [Std.Array.val_to_slice, ← Std.Array.getElem!_Nat_eq]
  · rintro j s hj ⟨hl, hinv⟩
    have hb : serBody W f (iterAt (Std.Array.to_slice re) j) s = ok (done s) := by
      simp only [serBody]
      rw [iter_next_ge _ _ (by omega)]
      simp
    dsimp only
    rw [hb, WP.spec_ok]
    refine ⟨s, rfl, hl, fun i hi t ht => ?_⟩
    have hsl : s.val.length = 32 * w := hl
    have hi' : i < s.val.length := by simpa using hi
    rw [List.getD_eq_getElem _ _ hi, List.getElem_map, ← getElem!_pos s.val i hi']
    exact hinv i (by rw [hrl]; omega) t ht

/-! ## From bits of lanes to the numbers of the model -/

/-- The bits of a nonnegative `i32` are those of its value. -/
theorem i32_testBit (x : Std.I32) (h : 0 ≤ x.val) (m : ℕ) :
    x.val.toNat.testBit m = x.bv.getLsbD m := by
  have hmsb : x.bv.msb = false := by
    by_contra hm
    have := (BitVec.toInt_neg_iff (x := x.bv)).2
      (BitVec.msb_eq_true_iff_two_mul_ge.mp (by simpa using hm))
    have h' : 0 ≤ x.bv.toInt := h
    omega
  have e : x.val = (x.bv.toNat : ℤ) := BitVec.toInt_eq_toNat_of_msb hmsb
  rw [e, Int.toNat_natCast, BitVec.testBit_toNat]

/-- The bits of a byte are those of its value. -/
theorem u8_testBit (b : Std.U8) (m : ℕ) : (toUInt8 b).toNat.testBit m = b.bv.getLsbD m := by
  rw [← BitVec.testBit_toNat]; rfl

/-- **Numbers of lanes**: bytes holding the bits of the numbers `g` gives the lanes hold the numbers. -/
theorem packed_of_byteBitsF (w : ℕ) (g : Std.I32 → ℕ) (lanes : List Std.I32) (bytes : List Std.U8)
    (h : ByteBitsF w (fun x m => (g x).testBit m) lanes bytes) :
    PackedBits w (fun n => g (lanes[n]!)) (bytes.map toUInt8) := by
  intro k hk t ht
  have hk' : k < bytes.length := by simpa using hk
  rw [List.getD_eq_getElem _ _ hk, List.getElem_map, u8_testBit, ← getElem!_pos bytes k hk',
    h k hk' t ht]

/-- **Bits of lanes**: bytes holding the lanes' bit patterns hold their unsigned values. -/
theorem packed_of_byteBits (w : ℕ) (lanes : List Std.I32) (bytes : List Std.U8)
    (h : ByteBits w lanes bytes) :
    PackedBits w (fun n => (lanes[n]!).bv.toNat) (bytes.map toUInt8) := by
  intro k hk t ht
  have hk' : k < bytes.length := by simpa using hk
  rw [List.getD_eq_getElem _ _ hk, List.getElem_map, u8_testBit, ← getElem!_pos bytes k hk',
    h k hk' t ht, BitVec.testBit_toNat]

/-- A nonnegative lane's value is its bit pattern read unsigned. -/
theorem i32_toNat_eq (x : Std.I32) (h : 0 ≤ x.val) : x.val.toNat = x.bv.toNat :=
  Nat.eq_of_testBit_eq fun m => by rw [i32_testBit x h, BitVec.testBit_toNat]

/-- `t1` packing of a unit: its lanes' bit patterns, 10 bits each. -/
theorem t1_serialize_packed (u : SU) (out : Slice Std.U8) (hout : out.length = 10) :
    simd.portable.encoding.t1.serialize u out ⦃ r => r.length = 10 ∧
      PackedBits 10 (fun n => (u.values.val[n]!).bv.toNat) (r.val.map toUInt8) ⦄ := by
  apply WP.spec_mono (t1_serialize_spec u out hout)
  rintro r ⟨hl, hb⟩
  exact ⟨hl, packed_of_byteBits 10 _ _ hb⟩

/-- `ser_poly_spec` for a loop whose body is `serBody W f`. -/
theorem ser_poly_spec' {body : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter SU) ×
      Slice Std.U8 → Result (ControlFlow (core.iter.adapters.enumerate.Enumerate
        (core.slice.iter.Iter SU) × Slice Std.U8) (Slice Std.U8))}
    (W : Usize) (w : ℕ) (hW : W.val = w) (hw0 : 0 < w) (f : SU → Slice Std.U8 → Result (Slice Std.U8))
    (hbody : body = fun x => serBody W f x.1 x.2) (vals : SU → ℕ → ℕ) (Q : SU → Prop)
    (hf : ∀ u (s : Slice Std.U8), Q u → s.length = w →
      f u s ⦃ r => r.length = w ∧ PackedBits w (vals u) (r.val.map toUInt8) ⦄)
    (re : Units) (hQ : ∀ i < 32, Q re[i]!) (serialized : Slice Std.U8) (hs : serialized.length = 32 * w) :
    loop body (⟨⟨Std.Array.to_slice re, 0⟩, 0#usize⟩, serialized) ⦃ r =>
      r.length = 32 * w ∧ PackedBits w (fun n => vals re[n / 8]! (n % 8)) (r.val.map toUInt8) ⦄ := by
  subst hbody; exact ser_poly_spec W w hW hw0 f vals Q hf re hQ serialized hs

/-- Bytes holding a polynomial's lanes, read unsigned, hold its coefficients when they are
nonnegative. -/
theorem packed_coeffs (w : ℕ) (hw : 0 < w) (re : Units) (l : List UInt8) (hl : l.length = 32 * w)
    (hre : ∀ n < 256, 0 ≤ coeffZ re n)
    (h : PackedBits w (fun n => ((re[n / 8]!).values.val[n % 8]!).bv.toNat) l) :
    PackedBits w (fun n => (coeffZ re n).toNat) l := by
  refine PackedBits.congr hw (N := 256) (by rw [hl]; omega) (fun n hn => ?_) h
  have e := hre n hn
  simp only [coeffZ, lane, Std.Array.getElem!_Nat_eq] at e ⊢
  rw [i32_toNat_eq _ e]

/-- **`t1` packing of a polynomial** with coefficients in `[0, 2^10)`: 320 bytes holding the
coefficients, 10 bits each. -/
theorem poly_t1_serialize_spec (re : Poly) (serialized : Slice Std.U8) (hs : serialized.length = 320)
    (hre : ∀ n < 256, 0 ≤ coeffZ re.simd_units n) :
    encoding.t1.serialize portableOps re serialized ⦃ r => r.length = 320 ∧
      PackedBits 10 (fun n => (coeffZ re.simd_units n).toNat) (r.val.map toUInt8) ⦄ := by
  unfold encoding.t1.serialize encoding.t1.serialize_loop
  simp only [lift, bind_ok, core.slice.Slice.iter, enumerate_eq]
  refine WP.spec_mono (P₀ := fun r => r.length = 320 ∧ PackedBits 10
    (fun n => ((re.simd_units[n / 8]!).values.val[n % 8]!).bv.toNat) (r.val.map toUInt8)) ?_
    (fun r ⟨hl, hb⟩ => ⟨hl, packed_coeffs 10 (by decide) _ _ (by simpa using hl) hre hb⟩)
  refine ser_poly_spec' encoding.t1.serialize.OUTPUT_BYTES_PER_SIMD_UNIT 10
    (by simp [encoding.t1.serialize.OUTPUT_BYTES_PER_SIMD_UNIT]) (by decide)
    (fun u s => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.t1_serialize u s)
    (by
      funext x
      unfold encoding.t1.serialize_loop.body serBody
      congr 1
      funext y
      rcases y with ⟨_ | ⟨i, u⟩, it⟩
      · rfl
      · rfl)
    (fun u n => (u.values.val[n]!).bv.toNat) (fun _ => True) (fun u s _ hs => ?_) re.simd_units
    (fun _ _ => trivial) serialized hs
  simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.t1_serialize]
  exact t1_serialize_packed u s hs

end Bridge.MlDsa
