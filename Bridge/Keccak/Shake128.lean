module

public import Bridge.Keccak.Xof

/-!
# The incremental SHAKE128 of `libcrux-sha3`

ML-KEM samples its matrix from SHAKE128 through the incremental interface: `shake128_init`,
`shake128_absorb_final` with a message shorter than a block, then `shake128_squeeze_first_three_blocks`
and `shake128_squeeze_next_block` as often as needed. This file proves that they write VCVio's
SHAKE128 of the message, block by block:

* `shake128_absorb_final_eq`: the state after the message is the model's absorbed state `A`;
* `shake128_squeeze_first_three_blocks_eq`: bytes `0`, …, `503` of the output, and the state
  `f1600^[2] A`;
* `shake128_squeeze_next_block_eq`: from the state `f1600^[i] A`, the bytes of block `i + 1`;
* `xofOut_shake128`: these bytes are those of `Keccak.shake128`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms

namespace Bridge.Keccak
open libcrux_sha3 libcrux_sha3.generic_keccak Bridge.Refine

/-- The state that SHAKE128 has after absorbing `data`. -/
def shake128State (data : List U8) : _root_.Array UInt64 :=
  Keccak.absorb (toByteArray data) 168 (toUInt8 31#u8)

theorem size_shake128State (data : List U8) : (shake128State data).size = 25 := by
  rw [shake128State, toByteArray, show (168 : ℕ) = 8 * 21 by rfl, absorb_eq _ 21 _ (by decide) (by decide)]
  exact size_f1600 _

/-- `shake128_init` is the zero state. -/
theorem shake128_init_eq :
    portable.incremental.shake128_init = ok ⟨ofLanes (_root_.Array.replicate 25 0)⟩ := by
  simp [portable.incremental.shake128_init, new_eq]

/-- **`shake128_absorb_final` on the zero state absorbs a message shorter than a block.** -/
theorem shake128_absorb_final_eq (data : Slice U8) (h : data.val.length < 168) :
    portable.incremental.shake128_absorb_final ⟨ofLanes (_root_.Array.replicate 25 0)⟩ data =
      ok ⟨ofLanes (shake128State data.val)⟩ := by
  have hA : shake128State data.val = Keccak.f1600 (xorBlock (_root_.Array.replicate 25 0) 21
      (lastBlock (data.val.map toUInt8) 168 (toUInt8 31#u8))) := by
    have e := absorb_eq (data.val.map toUInt8) 21 (toUInt8 31#u8) (by decide) (by decide)
    have hl : (data.val.map toUInt8).length / (8 * 21) = 0 := by simp; omega
    rw [hl, absorbBlocks_zero] at e
    exact e
  simp only [portable.incremental.shake128_absorb_final]
  rw [absorb_final_eq 168#usize 31#u8 _ (by simp) data 0#usize (Slice.len data) 21 rfl (by decide)
    (by simpa using h) (by simp), hA]
  simp only [bind_ok]
  refine congrArg (fun a => ok (⟨ofLanes (Keccak.f1600 a)⟩ : portable.KeccakState))
    (xorBlock_congr _ _ fun i hi => ?_)
  have hm : (data.val.map toUInt8).length % 168 = data.val.length := by simp; omega
  have hd : (data.val.map toUInt8).length / 168 = 0 := by simp; omega
  have h0 : (0#usize).val = 0 := rfl
  have h168 : (168#usize).val = 168 := rfl
  have hlen : (Slice.len data).val = data.val.length := by simp
  simp only [lastBlock, hm, hd, Nat.zero_mul, Nat.zero_add, byteAt_eq_getD, h0, h168, hlen]

theorem overwrite_zero_len {α : Type} (l : List α) (a : ℕ) (g : ℕ → α) : overwrite l a 0 g = l := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp [overwrite]

/-- **`shake128_squeeze_first_three_blocks`** writes bytes `0`, …, `503` of the output and leaves
the state permuted twice. -/
theorem shake128_squeeze_first_three_blocks_eq (a : _root_.Array UInt64) (ha : a.size = 25)
    (out : Slice U8) (h : 504 ≤ out.val.length) :
    ∃ out' : Slice U8, portable.incremental.shake128_squeeze_first_three_blocks ⟨ofLanes a⟩ out =
      ok (⟨ofLanes (Keccak.f1600^[2] a)⟩, out') ∧ out'.val = overwrite out.val 0 504 (xofOut a 168) := by
  obtain ⟨o1, h1, hv1⟩ := store_block_eq 168#usize a ha out 0#usize 168#usize (by decide) (by simp; omega)
  obtain ⟨o2, h2, hv2⟩ := store_block_eq 168#usize (Keccak.f1600 a) (size_f1600 _) o1 168#usize 168#usize
    (by decide) (by rw [hv1]; simp; omega)
  obtain ⟨c, hc, hcv⟩ := exists_ok_of_spec (UScalar.mul_spec (x := 2#usize) (y := 168#usize)
    (by simp; scalar_tac))
  have hcv' : c.val = 336 := by rw [hcv]; rfl
  obtain ⟨o3, h3, hv3⟩ := store_block_eq 168#usize (Keccak.f1600^[2] a) (size_iterate a ha 2) o2 c
    168#usize (by decide) (by rw [hv2, hv1, hcv']; simp; omega)
  refine ⟨o3, ?_, ?_⟩
  · simp only [portable.incremental.shake128_squeeze_first_three_blocks,
      portable.KeccakStateU641.squeeze_first_three_blocks,
      KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze, h1, bind_ok,
      keccakf1600_ofLanes a ha, h2, keccakf1600_ofLanes _ (size_f1600 a)]
    rw [hc]
    simp only [bind_ok, show Keccak.f1600 (Keccak.f1600 a) = Keccak.f1600^[2] a from rfl, h3]
    rfl
  · have b0 := overwrite_block a out.val 168 0 168 le_rfl
    have b1 := overwrite_block a out.val 168 1 168 le_rfl
    have b2 := overwrite_block a out.val 168 2 168 le_rfl
    simp only [Nat.zero_mul, overwrite_zero_len, Nat.zero_add, Function.iterate_zero_apply,
      Function.iterate_one, Nat.one_mul] at b0 b1 b2
    rw [hv3, hv2, hv1]
    simp only [show (0#usize).val = 0 from rfl, show (168#usize).val = 168 from rfl,
      hcv']
    rw [b0, b1]
    exact b2

/-- **`shake128_squeeze_next_block`** from the state permuted `i` times writes block `i + 1` of the
output. -/
theorem shake128_squeeze_next_block_eq (a : _root_.Array UInt64) (ha : a.size = 25) (i : ℕ)
    (out : Slice U8) (h : 168 ≤ out.val.length) :
    ∃ out' : Slice U8,
      portable.incremental.shake128_squeeze_next_block ⟨ofLanes (Keccak.f1600^[i] a)⟩ out =
        ok (⟨ofLanes (Keccak.f1600^[i + 1] a)⟩, out') ∧
      out'.val = overwrite out.val 0 168 fun k => xofOut a 168 ((i + 1) * 168 + k) := by
  obtain ⟨o1, h1, hv1⟩ := store_block_eq 168#usize (Keccak.f1600^[i + 1] a) (size_iterate a ha _) out
    0#usize 168#usize (by decide) (by simp; omega)
  refine ⟨o1, ?_, ?_⟩
  · simp only [portable.incremental.shake128_squeeze_next_block,
      portable.KeccakStateU641.squeeze_next_block,
      KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze,
      keccakf1600_ofLanes _ (size_iterate a ha i), bind_ok]
    rw [← Function.iterate_succ_apply' Keccak.f1600 i a, h1]
    simp
  · rw [hv1]
    exact overwrite_congr _ _ _ fun k hk => outByte_iterate a 168 (i + 1) k hk

/-- Byte `k` of the unbounded output is byte `k` of `Keccak.shake128` with more than `k` bytes. -/
theorem xofOut_shake128 (data : List U8) (n k : ℕ) (hk : k < n) :
    toUInt8 (xofOut (shake128State data) 168 k) = (Keccak.shake128 (toByteArray data) n).data.getD k 0 := by
  have e := toList_squeezeXof (Keccak.absorb (toByteArray data) 168 (toUInt8 31#u8)) 168 n (by decide)
  rw [show Keccak.shake128 (toByteArray data) n =
    Keccak.squeezeXof (Keccak.absorb (toByteArray data) 168 (toUInt8 31#u8)) 168 n from rfl]
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, e]
  simp [hk, xofOut, shake128State]

end Bridge.Keccak
