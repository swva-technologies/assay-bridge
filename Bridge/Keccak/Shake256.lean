module

public import Bridge.Keccak.Shake128

/-!
# The incremental SHAKE256 of `libcrux-sha3`, and five SHAKE128 blocks at once

ML-DSA samples its secret vectors, its mask and its challenge from SHAKE256 through the
incremental interface: `shake256_init`, `shake256_absorb_final` with a message shorter than a
block, then `shake256_squeeze_first_block` and `shake256_squeeze_next_block` as often as needed.
It samples its matrix from SHAKE128, starting with `shake128_squeeze_first_five_blocks`. This file
proves that they write VCVio's SHAKE of the message, block by block:

* `shake256_absorb_final_eq`: the state after the message is the model's absorbed state;
* `shake256_squeeze_first_block_eq`: bytes `0`, …, `135` of the output, the state unchanged;
* `shake256_squeeze_next_block_eq`: from the state `f1600^[i] A`, the bytes of block `i + 1`;
* `xofOut_shake256`: these bytes are those of `Keccak.shake256`;
* `shake128_squeeze_first_five_blocks_eq`: bytes `0`, …, `839` of SHAKE128, and the state
  `f1600^[4] A`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms

namespace Bridge.Keccak
open libcrux_sha3 libcrux_sha3.generic_keccak Bridge.Refine

/-- The state that SHAKE256 has after absorbing `data`. -/
def shake256State (data : List U8) : _root_.Array UInt64 :=
  Keccak.absorb (toByteArray data) 136 (toUInt8 31#u8)

theorem size_shake256State (data : List U8) : (shake256State data).size = 25 := by
  rw [shake256State, toByteArray, show (136 : ℕ) = 8 * 17 by rfl, absorb_eq _ 17 _ (by decide) (by decide)]
  exact size_f1600 _

/-- `shake256_init` is the zero state. -/
theorem shake256_init_eq :
    portable.incremental.shake256_init = ok ⟨ofLanes (_root_.Array.replicate 25 0)⟩ := by
  simp [portable.incremental.shake256_init, new_eq]

/-- **`shake256_absorb_final` on the zero state absorbs a message shorter than a block.** -/
theorem shake256_absorb_final_eq (data : Slice U8) (h : data.val.length < 136) :
    portable.incremental.shake256_absorb_final ⟨ofLanes (_root_.Array.replicate 25 0)⟩ data =
      ok ⟨ofLanes (shake256State data.val)⟩ := by
  have hA : shake256State data.val = Keccak.f1600 (xorBlock (_root_.Array.replicate 25 0) 17
      (lastBlock (data.val.map toUInt8) 136 (toUInt8 31#u8))) := by
    have e := absorb_eq (data.val.map toUInt8) 17 (toUInt8 31#u8) (by decide) (by decide)
    have hl : (data.val.map toUInt8).length / (8 * 17) = 0 := by simp; omega
    rw [hl, absorbBlocks_zero] at e
    exact e
  simp only [portable.incremental.shake256_absorb_final]
  rw [absorb_final_eq 136#usize 31#u8 _ (by simp) data 0#usize (Slice.len data) 17 rfl (by decide)
    (by simpa using h) (by simp), hA]
  simp only [bind_ok]
  refine congrArg (fun a => ok (⟨ofLanes (Keccak.f1600 a)⟩ : portable.KeccakState))
    (xorBlock_congr _ _ fun i hi => ?_)
  have hm : (data.val.map toUInt8).length % 136 = data.val.length := by simp; omega
  have hd : (data.val.map toUInt8).length / 136 = 0 := by simp; omega
  have h0 : (0#usize).val = 0 := rfl
  have h136 : (136#usize).val = 136 := rfl
  have hlen : (Slice.len data).val = data.val.length := by simp
  simp only [lastBlock, hm, hd, Nat.zero_mul, Nat.zero_add, byteAt_eq_getD, h0, h136, hlen]

/-- **`shake256_squeeze_first_block`** writes bytes `0`, …, `135` of the output and leaves the
state as it is. -/
theorem shake256_squeeze_first_block_eq (a : _root_.Array UInt64) (ha : a.size = 25)
    (out : Slice U8) (h : 136 ≤ out.val.length) :
    ∃ out' : Slice U8, portable.incremental.shake256_squeeze_first_block ⟨ofLanes a⟩ out =
      ok (⟨ofLanes a⟩, out') ∧ out'.val = overwrite out.val 0 136 (xofOut a 136) := by
  obtain ⟨o1, h1, hv1⟩ := store_block_eq 136#usize a ha out 0#usize 136#usize (by decide) (by simp; omega)
  refine ⟨o1, ?_, ?_⟩
  · simp only [portable.incremental.shake256_squeeze_first_block,
      portable.KeccakStateU641.squeeze_first_block,
      KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze, h1, bind_ok]
  · rw [hv1]
    exact overwrite_congr _ _ _ fun k hk => by
      simpa using outByte_iterate a 136 0 k hk

/-- **`shake256_squeeze_next_block`** from the state permuted `i` times writes block `i + 1` of the
output. -/
theorem shake256_squeeze_next_block_eq (a : _root_.Array UInt64) (ha : a.size = 25) (i : ℕ)
    (out : Slice U8) (h : 136 ≤ out.val.length) :
    ∃ out' : Slice U8,
      portable.incremental.shake256_squeeze_next_block ⟨ofLanes (Keccak.f1600^[i] a)⟩ out =
        ok (⟨ofLanes (Keccak.f1600^[i + 1] a)⟩, out') ∧
      out'.val = overwrite out.val 0 136 fun k => xofOut a 136 ((i + 1) * 136 + k) := by
  obtain ⟨o1, h1, hv1⟩ := store_block_eq 136#usize (Keccak.f1600^[i + 1] a) (size_iterate a ha _) out
    0#usize 136#usize (by decide) (by simp; omega)
  refine ⟨o1, ?_, ?_⟩
  · simp only [portable.incremental.shake256_squeeze_next_block,
      portable.KeccakStateU641.squeeze_next_block,
      KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze,
      keccakf1600_ofLanes _ (size_iterate a ha i), bind_ok]
    rw [← Function.iterate_succ_apply' Keccak.f1600 i a, h1]
    simp
  · rw [hv1]
    exact overwrite_congr _ _ _ fun k hk => outByte_iterate a 136 (i + 1) k hk

/-- Byte `k` of the unbounded output is byte `k` of `Keccak.shake256` with more than `k` bytes. -/
theorem xofOut_shake256 (data : List U8) (n k : ℕ) (hk : k < n) :
    toUInt8 (xofOut (shake256State data) 136 k) = (Keccak.shake256 (toByteArray data) n).data.getD k 0 := by
  have e := toList_squeezeXof (Keccak.absorb (toByteArray data) 136 (toUInt8 31#u8)) 136 n (by decide)
  rw [show Keccak.shake256 (toByteArray data) n =
    Keccak.squeezeXof (Keccak.absorb (toByteArray data) 136 (toUInt8 31#u8)) 136 n from rfl]
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, e]
  simp [hk, xofOut, shake256State]

/-- **`shake128_squeeze_first_five_blocks`** writes bytes `0`, …, `839` of the output and leaves
the state permuted four times. -/
theorem shake128_squeeze_first_five_blocks_eq (a : _root_.Array UInt64) (ha : a.size = 25)
    (out : Slice U8) (h : 840 ≤ out.val.length) :
    ∃ out' : Slice U8, portable.incremental.shake128_squeeze_first_five_blocks ⟨ofLanes a⟩ out =
      ok (⟨ofLanes (Keccak.f1600^[4] a)⟩, out') ∧ out'.val = overwrite out.val 0 840 (xofOut a 168) := by
  obtain ⟨o1, h1, hv1⟩ := store_block_eq 168#usize a ha out 0#usize 168#usize (by decide) (by simp; omega)
  obtain ⟨o2, h2, hv2⟩ := store_block_eq 168#usize (Keccak.f1600 a) (size_f1600 _) o1 168#usize 168#usize
    (by decide) (by rw [hv1]; simp; omega)
  obtain ⟨c, hc, hcv⟩ := exists_ok_of_spec (UScalar.mul_spec (x := 2#usize) (y := 168#usize)
    (by simp; scalar_tac))
  have hcv' : c.val = 336 := by rw [hcv]; rfl
  obtain ⟨o3, h3, hv3⟩ := store_block_eq 168#usize (Keccak.f1600^[2] a) (size_iterate a ha 2) o2 c
    168#usize (by decide) (by rw [hv2, hv1, hcv']; simp; omega)
  obtain ⟨d, hd, hdv⟩ := exists_ok_of_spec (UScalar.mul_spec (x := 3#usize) (y := 168#usize)
    (by simp; scalar_tac))
  have hdv' : d.val = 504 := by rw [hdv]; rfl
  obtain ⟨o4, h4, hv4⟩ := store_block_eq 168#usize (Keccak.f1600^[3] a) (size_iterate a ha 3) o3 d
    168#usize (by decide) (by rw [hv3, hv2, hv1, hcv', hdv']; simp; omega)
  obtain ⟨e, he, hev⟩ := exists_ok_of_spec (UScalar.mul_spec (x := 4#usize) (y := 168#usize)
    (by simp; scalar_tac))
  have hev' : e.val = 672 := by rw [hev]; rfl
  obtain ⟨o5, h5, hv5⟩ := store_block_eq 168#usize (Keccak.f1600^[4] a) (size_iterate a ha 4) o4 e
    168#usize (by decide) (by rw [hv4, hv3, hv2, hv1, hcv', hdv', hev']; simp; omega)
  refine ⟨o5, ?_, ?_⟩
  · simp only [portable.incremental.shake128_squeeze_first_five_blocks,
      portable.KeccakStateU641.squeeze_first_five_blocks,
      KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze, h1, bind_ok,
      keccakf1600_ofLanes a ha, h2, keccakf1600_ofLanes _ (size_f1600 a)]
    rw [hc]
    simp only [bind_ok, show Keccak.f1600 (Keccak.f1600 a) = Keccak.f1600^[2] a from rfl, h3,
      keccakf1600_ofLanes _ (size_iterate a ha 2)]
    rw [hd]
    simp only [bind_ok, show Keccak.f1600 (Keccak.f1600^[2] a) = Keccak.f1600^[3] a from rfl, h4,
      keccakf1600_ofLanes _ (size_iterate a ha 3)]
    rw [he]
    simp only [bind_ok, show Keccak.f1600 (Keccak.f1600^[3] a) = Keccak.f1600^[4] a from rfl, h5]
    rfl
  · have b0 := overwrite_block a out.val 168 0 168 le_rfl
    have b1 := overwrite_block a out.val 168 1 168 le_rfl
    have b2 := overwrite_block a out.val 168 2 168 le_rfl
    have b3 := overwrite_block a out.val 168 3 168 le_rfl
    have b4 := overwrite_block a out.val 168 4 168 le_rfl
    simp only [Nat.zero_mul, overwrite_zero_len, Nat.zero_add, Function.iterate_zero_apply,
      Function.iterate_one, Nat.one_mul] at b0 b1 b2 b3 b4
    rw [hv5, hv4, hv3, hv2, hv1]
    simp only [show (0#usize).val = 0 from rfl, show (168#usize).val = 168 from rfl,
      hcv', hdv', hev']
    rw [b0, b1, b2, b3]
    exact b4

end Bridge.Keccak
