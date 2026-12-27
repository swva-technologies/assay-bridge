module

public import Bridge.MlKem.Vector
import Mathlib.Tactic.IntervalCases

/-!
# Serialization of the portable vectors of `libcrux-ml-kem`
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlKem
open libcrux_ml_kem

@[step]
theorem as_u8_spec (x : Std.I16) :
    I16.Insts.Libcrux_secretsIntCastOps.as_u8 x ⦃ r => r.bv = x.bv.signExtend 8 ⦄ := by
  simp [I16.Insts.Libcrux_secretsIntCastOps.as_u8, IScalar.hcast]

@[step]
theorem as_i16_spec (x : Std.U8) :
    U8.Insts.Libcrux_secretsIntCastOps.as_i16 x ⦃ r => r.bv = x.bv.setWidth 16 ⦄ := by
  simp [U8.Insts.Libcrux_secretsIntCastOps.as_i16, UScalar.hcast]

@[step]
theorem i16_as_i16_spec (x : Std.I16) :
    I16.Insts.Libcrux_secretsIntCastOps.as_i16 x ⦃ r => r.bv = x.bv ⦄ := by
  simp [I16.Insts.Libcrux_secretsIntCastOps.as_i16, IScalar.cast_bv_eq]

/-- The bits of an `i16` above `d` are zero. -/
def LowBits (x : Std.I16) (d : ℕ) : Prop := ∀ k (hk : k < 16), d ≤ k → x.bv[k] = false

theorem serialize_12_int_spec (v : Slice Std.I16) (hv : 2 ≤ v.length)
    (h0 : LowBits v.val[0]! 12) (h1 : LowBits v.val[1]! 12) :
    vector.portable.serialize.serialize_12_int v ⦃ r =>
      (∀ j < 8, r.1.bv.getLsbD j = (v.val[(0 + j) / 12]!).bv.getLsbD ((0 + j) % 12)) ∧
      (∀ j < 8, r.2.1.bv.getLsbD j = (v.val[(8 + j) / 12]!).bv.getLsbD ((8 + j) % 12)) ∧
      (∀ j < 8, r.2.2.bv.getLsbD j = (v.val[(16 + j) / 12]!).bv.getLsbD ((16 + j) % 12)) ⦄ := by
  unfold vector.portable.serialize.serialize_12_int
  step*
  have hl : 2 ≤ v.val.length := hv
  rw [getElem!_pos v.val 0 (by omega)] at h0
  have := h0 12 (by omega) (by omega)
  have := h0 13 (by omega) (by omega)
  have := h0 14 (by omega) (by omega)
  have := h0 15 (by omega) (by omega)
  rw [getElem!_pos v.val 1 (by omega)] at h1
  have := h1 12 (by omega) (by omega)
  have := h1 13 (by omega) (by omega)
  have := h1 14 (by omega) (by omega)
  have := h1 15 (by omega) (by omega)
  clear h0 h1
  have g0 : v.val[0]? = some v.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : v.val[1]? = some v.val[1] := List.getElem?_eq_getElem (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> intro j hj <;> interval_cases j <;>
    simp [BitVec.getElem_signExtend, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_and,
    BitVec.getElem_or, *]


theorem serialize_12_spec (v : PV) (hv : ∀ l < 16, LowBits v.elements[l]! 12) :
    vector.portable.serialize.serialize_12 v ⦃ r =>
      ∀ i < 24, ∀ j < 8, r[i]!.bv.getLsbD j = (v.elements[(8 * i + j) / 12]!).bv.getLsbD ((8 * i + j) % 12) ⦄ := by
  unfold vector.portable.serialize.serialize_12
  have hL : v.elements.to_slice.val.length = 16 := by simp
  step as ⟨s0, hs0, hl0⟩
  step with serialize_12_int_spec s0 (by omega) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 0 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 1 (by omega)) as ⟨r0, p0_0, p0_1, p0_2⟩
  step as ⟨s1, hs1, hl1⟩
  step with serialize_12_int_spec s1 (by omega) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 2 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 3 (by omega)) as ⟨r1, p1_0, p1_1, p1_2⟩
  step as ⟨s2, hs2, hl2⟩
  step with serialize_12_int_spec s2 (by omega) (by rw [hs2, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 4 (by omega)) (by rw [hs2, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 5 (by omega)) as ⟨r2, p2_0, p2_1, p2_2⟩
  step as ⟨s3, hs3, hl3⟩
  step with serialize_12_int_spec s3 (by omega) (by rw [hs3, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 6 (by omega)) (by rw [hs3, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 7 (by omega)) as ⟨r3, p3_0, p3_1, p3_2⟩
  step as ⟨s4, hs4, hl4⟩
  step with serialize_12_int_spec s4 (by omega) (by rw [hs4, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 8 (by omega)) (by rw [hs4, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 9 (by omega)) as ⟨r4, p4_0, p4_1, p4_2⟩
  step as ⟨s5, hs5, hl5⟩
  step with serialize_12_int_spec s5 (by omega) (by rw [hs5, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 10 (by omega)) (by rw [hs5, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 11 (by omega)) as ⟨r5, p5_0, p5_1, p5_2⟩
  step as ⟨s6, hs6, hl6⟩
  step with serialize_12_int_spec s6 (by omega) (by rw [hs6, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 12 (by omega)) (by rw [hs6, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 13 (by omega)) as ⟨r6, p6_0, p6_1, p6_2⟩
  step as ⟨s7, hs7, hl7⟩
  step with serialize_12_int_spec s7 (by omega) (by rw [hs7, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 14 (by omega)) (by rw [hs7, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 15 (by omega)) as ⟨r7, p7_0, p7_1, p7_2⟩
  obtain ⟨b0_0, b0_1, b0_2⟩ := r0
  obtain ⟨b1_0, b1_1, b1_2⟩ := r1
  obtain ⟨b2_0, b2_1, b2_2⟩ := r2
  obtain ⟨b3_0, b3_1, b3_2⟩ := r3
  obtain ⟨b4_0, b4_1, b4_2⟩ := r4
  obtain ⟨b5_0, b5_1, b5_2⟩ := r5
  obtain ⟨b6_0, b6_1, b6_2⟩ := r6
  obtain ⟨b7_0, b7_1, b7_2⟩ := r7
  apply (WP.spec_ok _).2
  intro i hi j hj
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq]
  interval_cases i
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[0]! = b0_0 from rfl, p0_0 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (0 + j) / 12 = (8 * 0 + j) / 12 by omega, show (0 + j) % 12 = (8 * 0 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[1]! = b0_1 from rfl, p0_1 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (8 + j) / 12 = (8 * 1 + j) / 12 by omega, show (8 + j) % 12 = (8 * 1 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[2]! = b0_2 from rfl, p0_2 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (16 + j) / 12 = (8 * 2 + j) / 12 by omega, show (16 + j) % 12 = (8 * 2 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[3]! = b1_0 from rfl, p1_0 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 2 + (0 + j) / 12 = (8 * 3 + j) / 12 by omega, show (0 + j) % 12 = (8 * 3 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[4]! = b1_1 from rfl, p1_1 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 2 + (8 + j) / 12 = (8 * 4 + j) / 12 by omega, show (8 + j) % 12 = (8 * 4 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[5]! = b1_2 from rfl, p1_2 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 2 + (16 + j) / 12 = (8 * 5 + j) / 12 by omega, show (16 + j) % 12 = (8 * 5 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[6]! = b2_0 from rfl, p2_0 j hj, hs2,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 4 + (0 + j) / 12 = (8 * 6 + j) / 12 by omega, show (0 + j) % 12 = (8 * 6 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[7]! = b2_1 from rfl, p2_1 j hj, hs2,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 4 + (8 + j) / 12 = (8 * 7 + j) / 12 by omega, show (8 + j) % 12 = (8 * 7 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[8]! = b2_2 from rfl, p2_2 j hj, hs2,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 4 + (16 + j) / 12 = (8 * 8 + j) / 12 by omega, show (16 + j) % 12 = (8 * 8 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[9]! = b3_0 from rfl, p3_0 j hj, hs3,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 6 + (0 + j) / 12 = (8 * 9 + j) / 12 by omega, show (0 + j) % 12 = (8 * 9 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[10]! = b3_1 from rfl, p3_1 j hj, hs3,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 6 + (8 + j) / 12 = (8 * 10 + j) / 12 by omega, show (8 + j) % 12 = (8 * 10 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[11]! = b3_2 from rfl, p3_2 j hj, hs3,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 6 + (16 + j) / 12 = (8 * 11 + j) / 12 by omega, show (16 + j) % 12 = (8 * 11 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[12]! = b4_0 from rfl, p4_0 j hj, hs4,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (0 + j) / 12 = (8 * 12 + j) / 12 by omega, show (0 + j) % 12 = (8 * 12 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[13]! = b4_1 from rfl, p4_1 j hj, hs4,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (8 + j) / 12 = (8 * 13 + j) / 12 by omega, show (8 + j) % 12 = (8 * 13 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[14]! = b4_2 from rfl, p4_2 j hj, hs4,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (16 + j) / 12 = (8 * 14 + j) / 12 by omega, show (16 + j) % 12 = (8 * 14 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[15]! = b5_0 from rfl, p5_0 j hj, hs5,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 10 + (0 + j) / 12 = (8 * 15 + j) / 12 by omega, show (0 + j) % 12 = (8 * 15 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[16]! = b5_1 from rfl, p5_1 j hj, hs5,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 10 + (8 + j) / 12 = (8 * 16 + j) / 12 by omega, show (8 + j) % 12 = (8 * 16 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[17]! = b5_2 from rfl, p5_2 j hj, hs5,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 10 + (16 + j) / 12 = (8 * 17 + j) / 12 by omega, show (16 + j) % 12 = (8 * 17 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[18]! = b6_0 from rfl, p6_0 j hj, hs6,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 12 + (0 + j) / 12 = (8 * 18 + j) / 12 by omega, show (0 + j) % 12 = (8 * 18 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[19]! = b6_1 from rfl, p6_1 j hj, hs6,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 12 + (8 + j) / 12 = (8 * 19 + j) / 12 by omega, show (8 + j) % 12 = (8 * 19 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[20]! = b6_2 from rfl, p6_2 j hj, hs6,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 12 + (16 + j) / 12 = (8 * 20 + j) / 12 by omega, show (16 + j) % 12 = (8 * 20 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[21]! = b7_0 from rfl, p7_0 j hj, hs7,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 14 + (0 + j) / 12 = (8 * 21 + j) / 12 by omega, show (0 + j) % 12 = (8 * 21 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[22]! = b7_1 from rfl, p7_1 j hj, hs7,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 14 + (8 + j) / 12 = (8 * 22 + j) / 12 by omega, show (8 + j) % 12 = (8 * 22 + j) % 12 by omega]
  · rw [show (Array.make 24#usize _ _ : Std.Array Std.U8 24#usize).val[23]! = b7_2 from rfl, p7_2 j hj, hs7,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 14 + (16 + j) / 12 = (8 * 23 + j) / 12 by omega, show (16 + j) % 12 = (8 * 23 + j) % 12 by omega]



set_option maxHeartbeats 2000000 in
theorem serialize_11_int_spec (v : Slice Std.I16) (hv : 8 ≤ v.length)
    (h0 : LowBits v.val[0]! 11) (h1 : LowBits v.val[1]! 11) (h2 : LowBits v.val[2]! 11) (h3 : LowBits v.val[3]! 11) (h4 : LowBits v.val[4]! 11) (h5 : LowBits v.val[5]! 11) (h6 : LowBits v.val[6]! 11) (h7 : LowBits v.val[7]! 11) :
    vector.portable.serialize.serialize_11_int v ⦃ r =>
      (∀ j < 8, r.1.bv.getLsbD j = (v.val[(0 + j) / 11]!).bv.getLsbD ((0 + j) % 11)) ∧
      (∀ j < 8, r.2.1.bv.getLsbD j = (v.val[(8 + j) / 11]!).bv.getLsbD ((8 + j) % 11)) ∧
      (∀ j < 8, r.2.2.1.bv.getLsbD j = (v.val[(16 + j) / 11]!).bv.getLsbD ((16 + j) % 11)) ∧
      (∀ j < 8, r.2.2.2.1.bv.getLsbD j = (v.val[(24 + j) / 11]!).bv.getLsbD ((24 + j) % 11)) ∧
      (∀ j < 8, r.2.2.2.2.1.bv.getLsbD j = (v.val[(32 + j) / 11]!).bv.getLsbD ((32 + j) % 11)) ∧
      (∀ j < 8, r.2.2.2.2.2.1.bv.getLsbD j = (v.val[(40 + j) / 11]!).bv.getLsbD ((40 + j) % 11)) ∧
      (∀ j < 8, r.2.2.2.2.2.2.1.bv.getLsbD j = (v.val[(48 + j) / 11]!).bv.getLsbD ((48 + j) % 11)) ∧
      (∀ j < 8, r.2.2.2.2.2.2.2.1.bv.getLsbD j = (v.val[(56 + j) / 11]!).bv.getLsbD ((56 + j) % 11)) ∧
      (∀ j < 8, r.2.2.2.2.2.2.2.2.1.bv.getLsbD j = (v.val[(64 + j) / 11]!).bv.getLsbD ((64 + j) % 11)) ∧
      (∀ j < 8, r.2.2.2.2.2.2.2.2.2.1.bv.getLsbD j = (v.val[(72 + j) / 11]!).bv.getLsbD ((72 + j) % 11)) ∧
      (∀ j < 8, r.2.2.2.2.2.2.2.2.2.2.bv.getLsbD j = (v.val[(80 + j) / 11]!).bv.getLsbD ((80 + j) % 11)) ⦄ := by
  unfold vector.portable.serialize.serialize_11_int
  step*
  have hl : 8 ≤ v.val.length := hv
  rw [getElem!_pos v.val 0 (by omega)] at h0
  have := h0 11 (by omega) (by omega)
  have := h0 12 (by omega) (by omega)
  have := h0 13 (by omega) (by omega)
  have := h0 14 (by omega) (by omega)
  have := h0 15 (by omega) (by omega)
  rw [getElem!_pos v.val 1 (by omega)] at h1
  have := h1 11 (by omega) (by omega)
  have := h1 12 (by omega) (by omega)
  have := h1 13 (by omega) (by omega)
  have := h1 14 (by omega) (by omega)
  have := h1 15 (by omega) (by omega)
  rw [getElem!_pos v.val 2 (by omega)] at h2
  have := h2 11 (by omega) (by omega)
  have := h2 12 (by omega) (by omega)
  have := h2 13 (by omega) (by omega)
  have := h2 14 (by omega) (by omega)
  have := h2 15 (by omega) (by omega)
  rw [getElem!_pos v.val 3 (by omega)] at h3
  have := h3 11 (by omega) (by omega)
  have := h3 12 (by omega) (by omega)
  have := h3 13 (by omega) (by omega)
  have := h3 14 (by omega) (by omega)
  have := h3 15 (by omega) (by omega)
  rw [getElem!_pos v.val 4 (by omega)] at h4
  have := h4 11 (by omega) (by omega)
  have := h4 12 (by omega) (by omega)
  have := h4 13 (by omega) (by omega)
  have := h4 14 (by omega) (by omega)
  have := h4 15 (by omega) (by omega)
  rw [getElem!_pos v.val 5 (by omega)] at h5
  have := h5 11 (by omega) (by omega)
  have := h5 12 (by omega) (by omega)
  have := h5 13 (by omega) (by omega)
  have := h5 14 (by omega) (by omega)
  have := h5 15 (by omega) (by omega)
  rw [getElem!_pos v.val 6 (by omega)] at h6
  have := h6 11 (by omega) (by omega)
  have := h6 12 (by omega) (by omega)
  have := h6 13 (by omega) (by omega)
  have := h6 14 (by omega) (by omega)
  have := h6 15 (by omega) (by omega)
  rw [getElem!_pos v.val 7 (by omega)] at h7
  have := h7 11 (by omega) (by omega)
  have := h7 12 (by omega) (by omega)
  have := h7 13 (by omega) (by omega)
  have := h7 14 (by omega) (by omega)
  have := h7 15 (by omega) (by omega)
  clear h0 h1 h2 h3 h4 h5 h6 h7
  have g0 : v.val[0]? = some v.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : v.val[1]? = some v.val[1] := List.getElem?_eq_getElem (by omega)
  have g2 : v.val[2]? = some v.val[2] := List.getElem?_eq_getElem (by omega)
  have g3 : v.val[3]? = some v.val[3] := List.getElem?_eq_getElem (by omega)
  have g4 : v.val[4]? = some v.val[4] := List.getElem?_eq_getElem (by omega)
  have g5 : v.val[5]? = some v.val[5] := List.getElem?_eq_getElem (by omega)
  have g6 : v.val[6]? = some v.val[6] := List.getElem?_eq_getElem (by omega)
  have g7 : v.val[7]? = some v.val[7] := List.getElem?_eq_getElem (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro j hj <;> interval_cases j <;>
    simp [BitVec.getElem_signExtend, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.msb_eq_getLsbD_last, *]


theorem serialize_11_spec (v : PV) (hv : ∀ l < 16, LowBits v.elements[l]! 11) :
    vector.portable.serialize.serialize_11 v ⦃ r =>
      ∀ i < 22, ∀ j < 8, r[i]!.bv.getLsbD j = (v.elements[(8 * i + j) / 11]!).bv.getLsbD ((8 * i + j) % 11) ⦄ := by
  unfold vector.portable.serialize.serialize_11
  have hL : v.elements.to_slice.val.length = 16 := by simp
  step as ⟨s0, hs0, hl0⟩
  step with serialize_11_int_spec s0 (by omega) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 0 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 1 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 2 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 3 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 4 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 5 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 6 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 7 (by omega)) as ⟨r0, p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7, p0_8, p0_9, p0_10⟩
  step as ⟨s1, hs1, hl1⟩
  step with serialize_11_int_spec s1 (by omega) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 8 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 9 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 10 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 11 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 12 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 13 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 14 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 15 (by omega)) as ⟨r1, p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7, p1_8, p1_9, p1_10⟩
  obtain ⟨b0_0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6, b0_7, b0_8, b0_9, b0_10⟩ := r0
  obtain ⟨b1_0, b1_1, b1_2, b1_3, b1_4, b1_5, b1_6, b1_7, b1_8, b1_9, b1_10⟩ := r1
  apply (WP.spec_ok _).2
  intro i hi j hj
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq]
  interval_cases i
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[0]! = b0_0 from rfl, p0_0 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (0 + j) / 11 = (8 * 0 + j) / 11 by omega, show (0 + j) % 11 = (8 * 0 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[1]! = b0_1 from rfl, p0_1 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (8 + j) / 11 = (8 * 1 + j) / 11 by omega, show (8 + j) % 11 = (8 * 1 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[2]! = b0_2 from rfl, p0_2 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (16 + j) / 11 = (8 * 2 + j) / 11 by omega, show (16 + j) % 11 = (8 * 2 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[3]! = b0_3 from rfl, p0_3 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (24 + j) / 11 = (8 * 3 + j) / 11 by omega, show (24 + j) % 11 = (8 * 3 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[4]! = b0_4 from rfl, p0_4 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (32 + j) / 11 = (8 * 4 + j) / 11 by omega, show (32 + j) % 11 = (8 * 4 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[5]! = b0_5 from rfl, p0_5 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (40 + j) / 11 = (8 * 5 + j) / 11 by omega, show (40 + j) % 11 = (8 * 5 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[6]! = b0_6 from rfl, p0_6 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (48 + j) / 11 = (8 * 6 + j) / 11 by omega, show (48 + j) % 11 = (8 * 6 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[7]! = b0_7 from rfl, p0_7 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (56 + j) / 11 = (8 * 7 + j) / 11 by omega, show (56 + j) % 11 = (8 * 7 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[8]! = b0_8 from rfl, p0_8 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (64 + j) / 11 = (8 * 8 + j) / 11 by omega, show (64 + j) % 11 = (8 * 8 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[9]! = b0_9 from rfl, p0_9 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (72 + j) / 11 = (8 * 9 + j) / 11 by omega, show (72 + j) % 11 = (8 * 9 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[10]! = b0_10 from rfl, p0_10 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (80 + j) / 11 = (8 * 10 + j) / 11 by omega, show (80 + j) % 11 = (8 * 10 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[11]! = b1_0 from rfl, p1_0 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (0 + j) / 11 = (8 * 11 + j) / 11 by omega, show (0 + j) % 11 = (8 * 11 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[12]! = b1_1 from rfl, p1_1 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (8 + j) / 11 = (8 * 12 + j) / 11 by omega, show (8 + j) % 11 = (8 * 12 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[13]! = b1_2 from rfl, p1_2 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (16 + j) / 11 = (8 * 13 + j) / 11 by omega, show (16 + j) % 11 = (8 * 13 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[14]! = b1_3 from rfl, p1_3 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (24 + j) / 11 = (8 * 14 + j) / 11 by omega, show (24 + j) % 11 = (8 * 14 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[15]! = b1_4 from rfl, p1_4 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (32 + j) / 11 = (8 * 15 + j) / 11 by omega, show (32 + j) % 11 = (8 * 15 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[16]! = b1_5 from rfl, p1_5 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (40 + j) / 11 = (8 * 16 + j) / 11 by omega, show (40 + j) % 11 = (8 * 16 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[17]! = b1_6 from rfl, p1_6 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (48 + j) / 11 = (8 * 17 + j) / 11 by omega, show (48 + j) % 11 = (8 * 17 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[18]! = b1_7 from rfl, p1_7 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (56 + j) / 11 = (8 * 18 + j) / 11 by omega, show (56 + j) % 11 = (8 * 18 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[19]! = b1_8 from rfl, p1_8 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (64 + j) / 11 = (8 * 19 + j) / 11 by omega, show (64 + j) % 11 = (8 * 19 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[20]! = b1_9 from rfl, p1_9 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (72 + j) / 11 = (8 * 20 + j) / 11 by omega, show (72 + j) % 11 = (8 * 20 + j) % 11 by omega]
  · rw [show (Array.make 22#usize _ _ : Std.Array Std.U8 22#usize).val[21]! = b1_10 from rfl, p1_10 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (80 + j) / 11 = (8 * 21 + j) / 11 by omega, show (80 + j) % 11 = (8 * 21 + j) % 11 by omega]



theorem serialize_10_int_spec (v : Slice Std.I16) (hv : 4 ≤ v.length)
    (h0 : LowBits v.val[0]! 10) (h1 : LowBits v.val[1]! 10) (h2 : LowBits v.val[2]! 10) (h3 : LowBits v.val[3]! 10) :
    vector.portable.serialize.serialize_10_int v ⦃ r =>
      (∀ j < 8, r.1.bv.getLsbD j = (v.val[(0 + j) / 10]!).bv.getLsbD ((0 + j) % 10)) ∧
      (∀ j < 8, r.2.1.bv.getLsbD j = (v.val[(8 + j) / 10]!).bv.getLsbD ((8 + j) % 10)) ∧
      (∀ j < 8, r.2.2.1.bv.getLsbD j = (v.val[(16 + j) / 10]!).bv.getLsbD ((16 + j) % 10)) ∧
      (∀ j < 8, r.2.2.2.1.bv.getLsbD j = (v.val[(24 + j) / 10]!).bv.getLsbD ((24 + j) % 10)) ∧
      (∀ j < 8, r.2.2.2.2.bv.getLsbD j = (v.val[(32 + j) / 10]!).bv.getLsbD ((32 + j) % 10)) ⦄ := by
  unfold vector.portable.serialize.serialize_10_int
  step*
  have hl : 4 ≤ v.val.length := hv
  rw [getElem!_pos v.val 0 (by omega)] at h0
  have := h0 10 (by omega) (by omega)
  have := h0 11 (by omega) (by omega)
  have := h0 12 (by omega) (by omega)
  have := h0 13 (by omega) (by omega)
  have := h0 14 (by omega) (by omega)
  have := h0 15 (by omega) (by omega)
  rw [getElem!_pos v.val 1 (by omega)] at h1
  have := h1 10 (by omega) (by omega)
  have := h1 11 (by omega) (by omega)
  have := h1 12 (by omega) (by omega)
  have := h1 13 (by omega) (by omega)
  have := h1 14 (by omega) (by omega)
  have := h1 15 (by omega) (by omega)
  rw [getElem!_pos v.val 2 (by omega)] at h2
  have := h2 10 (by omega) (by omega)
  have := h2 11 (by omega) (by omega)
  have := h2 12 (by omega) (by omega)
  have := h2 13 (by omega) (by omega)
  have := h2 14 (by omega) (by omega)
  have := h2 15 (by omega) (by omega)
  rw [getElem!_pos v.val 3 (by omega)] at h3
  have := h3 10 (by omega) (by omega)
  have := h3 11 (by omega) (by omega)
  have := h3 12 (by omega) (by omega)
  have := h3 13 (by omega) (by omega)
  have := h3 14 (by omega) (by omega)
  have := h3 15 (by omega) (by omega)
  clear h0 h1 h2 h3
  have g0 : v.val[0]? = some v.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : v.val[1]? = some v.val[1] := List.getElem?_eq_getElem (by omega)
  have g2 : v.val[2]? = some v.val[2] := List.getElem?_eq_getElem (by omega)
  have g3 : v.val[3]? = some v.val[3] := List.getElem?_eq_getElem (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro j hj <;> interval_cases j <;>
    simp [BitVec.getElem_signExtend, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_and,
    BitVec.getElem_or, *]


theorem serialize_10_spec (v : PV) (hv : ∀ l < 16, LowBits v.elements[l]! 10) :
    vector.portable.serialize.serialize_10 v ⦃ r =>
      ∀ i < 20, ∀ j < 8, r[i]!.bv.getLsbD j = (v.elements[(8 * i + j) / 10]!).bv.getLsbD ((8 * i + j) % 10) ⦄ := by
  unfold vector.portable.serialize.serialize_10
  have hL : v.elements.to_slice.val.length = 16 := by simp
  step as ⟨s0, hs0, hl0⟩
  step with serialize_10_int_spec s0 (by omega) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 0 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 1 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 2 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 3 (by omega)) as ⟨r0, p0_0, p0_1, p0_2, p0_3, p0_4⟩
  step as ⟨s1, hs1, hl1⟩
  step with serialize_10_int_spec s1 (by omega) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 4 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 5 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 6 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 7 (by omega)) as ⟨r1, p1_0, p1_1, p1_2, p1_3, p1_4⟩
  step as ⟨s2, hs2, hl2⟩
  step with serialize_10_int_spec s2 (by omega) (by rw [hs2, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 8 (by omega)) (by rw [hs2, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 9 (by omega)) (by rw [hs2, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 10 (by omega)) (by rw [hs2, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 11 (by omega)) as ⟨r2, p2_0, p2_1, p2_2, p2_3, p2_4⟩
  step as ⟨s3, hs3, hl3⟩
  step with serialize_10_int_spec s3 (by omega) (by rw [hs3, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 12 (by omega)) (by rw [hs3, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 13 (by omega)) (by rw [hs3, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 14 (by omega)) (by rw [hs3, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 15 (by omega)) as ⟨r3, p3_0, p3_1, p3_2, p3_3, p3_4⟩
  obtain ⟨b0_0, b0_1, b0_2, b0_3, b0_4⟩ := r0
  obtain ⟨b1_0, b1_1, b1_2, b1_3, b1_4⟩ := r1
  obtain ⟨b2_0, b2_1, b2_2, b2_3, b2_4⟩ := r2
  obtain ⟨b3_0, b3_1, b3_2, b3_3, b3_4⟩ := r3
  apply (WP.spec_ok _).2
  intro i hi j hj
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq]
  interval_cases i
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[0]! = b0_0 from rfl, p0_0 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (0 + j) / 10 = (8 * 0 + j) / 10 by omega, show (0 + j) % 10 = (8 * 0 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[1]! = b0_1 from rfl, p0_1 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (8 + j) / 10 = (8 * 1 + j) / 10 by omega, show (8 + j) % 10 = (8 * 1 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[2]! = b0_2 from rfl, p0_2 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (16 + j) / 10 = (8 * 2 + j) / 10 by omega, show (16 + j) % 10 = (8 * 2 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[3]! = b0_3 from rfl, p0_3 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (24 + j) / 10 = (8 * 3 + j) / 10 by omega, show (24 + j) % 10 = (8 * 3 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[4]! = b0_4 from rfl, p0_4 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (32 + j) / 10 = (8 * 4 + j) / 10 by omega, show (32 + j) % 10 = (8 * 4 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[5]! = b1_0 from rfl, p1_0 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 4 + (0 + j) / 10 = (8 * 5 + j) / 10 by omega, show (0 + j) % 10 = (8 * 5 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[6]! = b1_1 from rfl, p1_1 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 4 + (8 + j) / 10 = (8 * 6 + j) / 10 by omega, show (8 + j) % 10 = (8 * 6 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[7]! = b1_2 from rfl, p1_2 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 4 + (16 + j) / 10 = (8 * 7 + j) / 10 by omega, show (16 + j) % 10 = (8 * 7 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[8]! = b1_3 from rfl, p1_3 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 4 + (24 + j) / 10 = (8 * 8 + j) / 10 by omega, show (24 + j) % 10 = (8 * 8 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[9]! = b1_4 from rfl, p1_4 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 4 + (32 + j) / 10 = (8 * 9 + j) / 10 by omega, show (32 + j) % 10 = (8 * 9 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[10]! = b2_0 from rfl, p2_0 j hj, hs2,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (0 + j) / 10 = (8 * 10 + j) / 10 by omega, show (0 + j) % 10 = (8 * 10 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[11]! = b2_1 from rfl, p2_1 j hj, hs2,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (8 + j) / 10 = (8 * 11 + j) / 10 by omega, show (8 + j) % 10 = (8 * 11 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[12]! = b2_2 from rfl, p2_2 j hj, hs2,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (16 + j) / 10 = (8 * 12 + j) / 10 by omega, show (16 + j) % 10 = (8 * 12 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[13]! = b2_3 from rfl, p2_3 j hj, hs2,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (24 + j) / 10 = (8 * 13 + j) / 10 by omega, show (24 + j) % 10 = (8 * 13 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[14]! = b2_4 from rfl, p2_4 j hj, hs2,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (32 + j) / 10 = (8 * 14 + j) / 10 by omega, show (32 + j) % 10 = (8 * 14 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[15]! = b3_0 from rfl, p3_0 j hj, hs3,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 12 + (0 + j) / 10 = (8 * 15 + j) / 10 by omega, show (0 + j) % 10 = (8 * 15 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[16]! = b3_1 from rfl, p3_1 j hj, hs3,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 12 + (8 + j) / 10 = (8 * 16 + j) / 10 by omega, show (8 + j) % 10 = (8 * 16 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[17]! = b3_2 from rfl, p3_2 j hj, hs3,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 12 + (16 + j) / 10 = (8 * 17 + j) / 10 by omega, show (16 + j) % 10 = (8 * 17 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[18]! = b3_3 from rfl, p3_3 j hj, hs3,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 12 + (24 + j) / 10 = (8 * 18 + j) / 10 by omega, show (24 + j) % 10 = (8 * 18 + j) % 10 by omega]
  · rw [show (Array.make 20#usize _ _ : Std.Array Std.U8 20#usize).val[19]! = b3_4 from rfl, p3_4 j hj, hs3,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 12 + (32 + j) / 10 = (8 * 19 + j) / 10 by omega, show (32 + j) % 10 = (8 * 19 + j) % 10 by omega]



set_option maxHeartbeats 2000000 in
theorem serialize_5_int_spec (v : Slice Std.I16) (hv : 8 ≤ v.length)
    (h0 : LowBits v.val[0]! 5) (h1 : LowBits v.val[1]! 5) (h2 : LowBits v.val[2]! 5) (h3 : LowBits v.val[3]! 5) (h4 : LowBits v.val[4]! 5) (h5 : LowBits v.val[5]! 5) (h6 : LowBits v.val[6]! 5) (h7 : LowBits v.val[7]! 5) :
    vector.portable.serialize.serialize_5_int v ⦃ r =>
      (∀ j < 8, r.1.bv.getLsbD j = (v.val[(0 + j) / 5]!).bv.getLsbD ((0 + j) % 5)) ∧
      (∀ j < 8, r.2.1.bv.getLsbD j = (v.val[(8 + j) / 5]!).bv.getLsbD ((8 + j) % 5)) ∧
      (∀ j < 8, r.2.2.1.bv.getLsbD j = (v.val[(16 + j) / 5]!).bv.getLsbD ((16 + j) % 5)) ∧
      (∀ j < 8, r.2.2.2.1.bv.getLsbD j = (v.val[(24 + j) / 5]!).bv.getLsbD ((24 + j) % 5)) ∧
      (∀ j < 8, r.2.2.2.2.bv.getLsbD j = (v.val[(32 + j) / 5]!).bv.getLsbD ((32 + j) % 5)) ⦄ := by
  unfold vector.portable.serialize.serialize_5_int
  step*
  have hl : 8 ≤ v.val.length := hv
  rw [getElem!_pos v.val 0 (by omega)] at h0
  have := h0 5 (by omega) (by omega)
  have := h0 6 (by omega) (by omega)
  have := h0 7 (by omega) (by omega)
  have := h0 8 (by omega) (by omega)
  have := h0 9 (by omega) (by omega)
  have := h0 10 (by omega) (by omega)
  have := h0 11 (by omega) (by omega)
  have := h0 12 (by omega) (by omega)
  have := h0 13 (by omega) (by omega)
  have := h0 14 (by omega) (by omega)
  have := h0 15 (by omega) (by omega)
  rw [getElem!_pos v.val 1 (by omega)] at h1
  have := h1 5 (by omega) (by omega)
  have := h1 6 (by omega) (by omega)
  have := h1 7 (by omega) (by omega)
  have := h1 8 (by omega) (by omega)
  have := h1 9 (by omega) (by omega)
  have := h1 10 (by omega) (by omega)
  have := h1 11 (by omega) (by omega)
  have := h1 12 (by omega) (by omega)
  have := h1 13 (by omega) (by omega)
  have := h1 14 (by omega) (by omega)
  have := h1 15 (by omega) (by omega)
  rw [getElem!_pos v.val 2 (by omega)] at h2
  have := h2 5 (by omega) (by omega)
  have := h2 6 (by omega) (by omega)
  have := h2 7 (by omega) (by omega)
  have := h2 8 (by omega) (by omega)
  have := h2 9 (by omega) (by omega)
  have := h2 10 (by omega) (by omega)
  have := h2 11 (by omega) (by omega)
  have := h2 12 (by omega) (by omega)
  have := h2 13 (by omega) (by omega)
  have := h2 14 (by omega) (by omega)
  have := h2 15 (by omega) (by omega)
  rw [getElem!_pos v.val 3 (by omega)] at h3
  have := h3 5 (by omega) (by omega)
  have := h3 6 (by omega) (by omega)
  have := h3 7 (by omega) (by omega)
  have := h3 8 (by omega) (by omega)
  have := h3 9 (by omega) (by omega)
  have := h3 10 (by omega) (by omega)
  have := h3 11 (by omega) (by omega)
  have := h3 12 (by omega) (by omega)
  have := h3 13 (by omega) (by omega)
  have := h3 14 (by omega) (by omega)
  have := h3 15 (by omega) (by omega)
  rw [getElem!_pos v.val 4 (by omega)] at h4
  have := h4 5 (by omega) (by omega)
  have := h4 6 (by omega) (by omega)
  have := h4 7 (by omega) (by omega)
  have := h4 8 (by omega) (by omega)
  have := h4 9 (by omega) (by omega)
  have := h4 10 (by omega) (by omega)
  have := h4 11 (by omega) (by omega)
  have := h4 12 (by omega) (by omega)
  have := h4 13 (by omega) (by omega)
  have := h4 14 (by omega) (by omega)
  have := h4 15 (by omega) (by omega)
  rw [getElem!_pos v.val 5 (by omega)] at h5
  have := h5 5 (by omega) (by omega)
  have := h5 6 (by omega) (by omega)
  have := h5 7 (by omega) (by omega)
  have := h5 8 (by omega) (by omega)
  have := h5 9 (by omega) (by omega)
  have := h5 10 (by omega) (by omega)
  have := h5 11 (by omega) (by omega)
  have := h5 12 (by omega) (by omega)
  have := h5 13 (by omega) (by omega)
  have := h5 14 (by omega) (by omega)
  have := h5 15 (by omega) (by omega)
  rw [getElem!_pos v.val 6 (by omega)] at h6
  have := h6 5 (by omega) (by omega)
  have := h6 6 (by omega) (by omega)
  have := h6 7 (by omega) (by omega)
  have := h6 8 (by omega) (by omega)
  have := h6 9 (by omega) (by omega)
  have := h6 10 (by omega) (by omega)
  have := h6 11 (by omega) (by omega)
  have := h6 12 (by omega) (by omega)
  have := h6 13 (by omega) (by omega)
  have := h6 14 (by omega) (by omega)
  have := h6 15 (by omega) (by omega)
  rw [getElem!_pos v.val 7 (by omega)] at h7
  have := h7 5 (by omega) (by omega)
  have := h7 6 (by omega) (by omega)
  have := h7 7 (by omega) (by omega)
  have := h7 8 (by omega) (by omega)
  have := h7 9 (by omega) (by omega)
  have := h7 10 (by omega) (by omega)
  have := h7 11 (by omega) (by omega)
  have := h7 12 (by omega) (by omega)
  have := h7 13 (by omega) (by omega)
  have := h7 14 (by omega) (by omega)
  have := h7 15 (by omega) (by omega)
  clear h0 h1 h2 h3 h4 h5 h6 h7
  have g0 : v.val[0]? = some v.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : v.val[1]? = some v.val[1] := List.getElem?_eq_getElem (by omega)
  have g2 : v.val[2]? = some v.val[2] := List.getElem?_eq_getElem (by omega)
  have g3 : v.val[3]? = some v.val[3] := List.getElem?_eq_getElem (by omega)
  have g4 : v.val[4]? = some v.val[4] := List.getElem?_eq_getElem (by omega)
  have g5 : v.val[5]? = some v.val[5] := List.getElem?_eq_getElem (by omega)
  have g6 : v.val[6]? = some v.val[6] := List.getElem?_eq_getElem (by omega)
  have g7 : v.val[7]? = some v.val[7] := List.getElem?_eq_getElem (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro j hj <;> interval_cases j <;>
    simp [BitVec.getElem_signExtend, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.getElem_or, *]


theorem serialize_5_spec (v : PV) (hv : ∀ l < 16, LowBits v.elements[l]! 5) :
    vector.portable.serialize.serialize_5 v ⦃ r =>
      ∀ i < 10, ∀ j < 8, r[i]!.bv.getLsbD j = (v.elements[(8 * i + j) / 5]!).bv.getLsbD ((8 * i + j) % 5) ⦄ := by
  unfold vector.portable.serialize.serialize_5
  have hL : v.elements.to_slice.val.length = 16 := by simp
  step as ⟨s0, hs0, hl0⟩
  step with serialize_5_int_spec s0 (by omega) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 0 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 1 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 2 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 3 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 4 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 5 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 6 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 7 (by omega)) as ⟨r0, p0_0, p0_1, p0_2, p0_3, p0_4⟩
  step as ⟨s1, hs1, hl1⟩
  step with serialize_5_int_spec s1 (by omega) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 8 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 9 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 10 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 11 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 12 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 13 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 14 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 15 (by omega)) as ⟨r1, p1_0, p1_1, p1_2, p1_3, p1_4⟩
  obtain ⟨b0_0, b0_1, b0_2, b0_3, b0_4⟩ := r0
  obtain ⟨b1_0, b1_1, b1_2, b1_3, b1_4⟩ := r1
  apply (WP.spec_ok _).2
  intro i hi j hj
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq]
  interval_cases i
  · rw [show (Array.make 10#usize _ _ : Std.Array Std.U8 10#usize).val[0]! = b0_0 from rfl, p0_0 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (0 + j) / 5 = (8 * 0 + j) / 5 by omega, show (0 + j) % 5 = (8 * 0 + j) % 5 by omega]
  · rw [show (Array.make 10#usize _ _ : Std.Array Std.U8 10#usize).val[1]! = b0_1 from rfl, p0_1 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (8 + j) / 5 = (8 * 1 + j) / 5 by omega, show (8 + j) % 5 = (8 * 1 + j) % 5 by omega]
  · rw [show (Array.make 10#usize _ _ : Std.Array Std.U8 10#usize).val[2]! = b0_2 from rfl, p0_2 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (16 + j) / 5 = (8 * 2 + j) / 5 by omega, show (16 + j) % 5 = (8 * 2 + j) % 5 by omega]
  · rw [show (Array.make 10#usize _ _ : Std.Array Std.U8 10#usize).val[3]! = b0_3 from rfl, p0_3 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (24 + j) / 5 = (8 * 3 + j) / 5 by omega, show (24 + j) % 5 = (8 * 3 + j) % 5 by omega]
  · rw [show (Array.make 10#usize _ _ : Std.Array Std.U8 10#usize).val[4]! = b0_4 from rfl, p0_4 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (32 + j) / 5 = (8 * 4 + j) / 5 by omega, show (32 + j) % 5 = (8 * 4 + j) % 5 by omega]
  · rw [show (Array.make 10#usize _ _ : Std.Array Std.U8 10#usize).val[5]! = b1_0 from rfl, p1_0 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (0 + j) / 5 = (8 * 5 + j) / 5 by omega, show (0 + j) % 5 = (8 * 5 + j) % 5 by omega]
  · rw [show (Array.make 10#usize _ _ : Std.Array Std.U8 10#usize).val[6]! = b1_1 from rfl, p1_1 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (8 + j) / 5 = (8 * 6 + j) / 5 by omega, show (8 + j) % 5 = (8 * 6 + j) % 5 by omega]
  · rw [show (Array.make 10#usize _ _ : Std.Array Std.U8 10#usize).val[7]! = b1_2 from rfl, p1_2 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (16 + j) / 5 = (8 * 7 + j) / 5 by omega, show (16 + j) % 5 = (8 * 7 + j) % 5 by omega]
  · rw [show (Array.make 10#usize _ _ : Std.Array Std.U8 10#usize).val[8]! = b1_3 from rfl, p1_3 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (24 + j) / 5 = (8 * 8 + j) / 5 by omega, show (24 + j) % 5 = (8 * 8 + j) % 5 by omega]
  · rw [show (Array.make 10#usize _ _ : Std.Array Std.U8 10#usize).val[9]! = b1_4 from rfl, p1_4 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (32 + j) / 5 = (8 * 9 + j) / 5 by omega, show (32 + j) % 5 = (8 * 9 + j) % 5 by omega]



set_option maxHeartbeats 2000000 in
theorem serialize_4_int_spec (v : Slice Std.I16) (hv : 8 ≤ v.length)
    (h0 : LowBits v.val[0]! 4) (h1 : LowBits v.val[1]! 4) (h2 : LowBits v.val[2]! 4) (h3 : LowBits v.val[3]! 4) (h4 : LowBits v.val[4]! 4) (h5 : LowBits v.val[5]! 4) (h6 : LowBits v.val[6]! 4) (h7 : LowBits v.val[7]! 4) :
    vector.portable.serialize.serialize_4_int v ⦃ r =>
      (∀ j < 8, r.1.bv.getLsbD j = (v.val[(0 + j) / 4]!).bv.getLsbD ((0 + j) % 4)) ∧
      (∀ j < 8, r.2.1.bv.getLsbD j = (v.val[(8 + j) / 4]!).bv.getLsbD ((8 + j) % 4)) ∧
      (∀ j < 8, r.2.2.1.bv.getLsbD j = (v.val[(16 + j) / 4]!).bv.getLsbD ((16 + j) % 4)) ∧
      (∀ j < 8, r.2.2.2.bv.getLsbD j = (v.val[(24 + j) / 4]!).bv.getLsbD ((24 + j) % 4)) ⦄ := by
  unfold vector.portable.serialize.serialize_4_int
  step*
  have hl : 8 ≤ v.val.length := hv
  rw [getElem!_pos v.val 0 (by omega)] at h0
  have := h0 4 (by omega) (by omega)
  have := h0 5 (by omega) (by omega)
  have := h0 6 (by omega) (by omega)
  have := h0 7 (by omega) (by omega)
  have := h0 8 (by omega) (by omega)
  have := h0 9 (by omega) (by omega)
  have := h0 10 (by omega) (by omega)
  have := h0 11 (by omega) (by omega)
  have := h0 12 (by omega) (by omega)
  have := h0 13 (by omega) (by omega)
  have := h0 14 (by omega) (by omega)
  have := h0 15 (by omega) (by omega)
  rw [getElem!_pos v.val 1 (by omega)] at h1
  have := h1 4 (by omega) (by omega)
  have := h1 5 (by omega) (by omega)
  have := h1 6 (by omega) (by omega)
  have := h1 7 (by omega) (by omega)
  have := h1 8 (by omega) (by omega)
  have := h1 9 (by omega) (by omega)
  have := h1 10 (by omega) (by omega)
  have := h1 11 (by omega) (by omega)
  have := h1 12 (by omega) (by omega)
  have := h1 13 (by omega) (by omega)
  have := h1 14 (by omega) (by omega)
  have := h1 15 (by omega) (by omega)
  rw [getElem!_pos v.val 2 (by omega)] at h2
  have := h2 4 (by omega) (by omega)
  have := h2 5 (by omega) (by omega)
  have := h2 6 (by omega) (by omega)
  have := h2 7 (by omega) (by omega)
  have := h2 8 (by omega) (by omega)
  have := h2 9 (by omega) (by omega)
  have := h2 10 (by omega) (by omega)
  have := h2 11 (by omega) (by omega)
  have := h2 12 (by omega) (by omega)
  have := h2 13 (by omega) (by omega)
  have := h2 14 (by omega) (by omega)
  have := h2 15 (by omega) (by omega)
  rw [getElem!_pos v.val 3 (by omega)] at h3
  have := h3 4 (by omega) (by omega)
  have := h3 5 (by omega) (by omega)
  have := h3 6 (by omega) (by omega)
  have := h3 7 (by omega) (by omega)
  have := h3 8 (by omega) (by omega)
  have := h3 9 (by omega) (by omega)
  have := h3 10 (by omega) (by omega)
  have := h3 11 (by omega) (by omega)
  have := h3 12 (by omega) (by omega)
  have := h3 13 (by omega) (by omega)
  have := h3 14 (by omega) (by omega)
  have := h3 15 (by omega) (by omega)
  rw [getElem!_pos v.val 4 (by omega)] at h4
  have := h4 4 (by omega) (by omega)
  have := h4 5 (by omega) (by omega)
  have := h4 6 (by omega) (by omega)
  have := h4 7 (by omega) (by omega)
  have := h4 8 (by omega) (by omega)
  have := h4 9 (by omega) (by omega)
  have := h4 10 (by omega) (by omega)
  have := h4 11 (by omega) (by omega)
  have := h4 12 (by omega) (by omega)
  have := h4 13 (by omega) (by omega)
  have := h4 14 (by omega) (by omega)
  have := h4 15 (by omega) (by omega)
  rw [getElem!_pos v.val 5 (by omega)] at h5
  have := h5 4 (by omega) (by omega)
  have := h5 5 (by omega) (by omega)
  have := h5 6 (by omega) (by omega)
  have := h5 7 (by omega) (by omega)
  have := h5 8 (by omega) (by omega)
  have := h5 9 (by omega) (by omega)
  have := h5 10 (by omega) (by omega)
  have := h5 11 (by omega) (by omega)
  have := h5 12 (by omega) (by omega)
  have := h5 13 (by omega) (by omega)
  have := h5 14 (by omega) (by omega)
  have := h5 15 (by omega) (by omega)
  rw [getElem!_pos v.val 6 (by omega)] at h6
  have := h6 4 (by omega) (by omega)
  have := h6 5 (by omega) (by omega)
  have := h6 6 (by omega) (by omega)
  have := h6 7 (by omega) (by omega)
  have := h6 8 (by omega) (by omega)
  have := h6 9 (by omega) (by omega)
  have := h6 10 (by omega) (by omega)
  have := h6 11 (by omega) (by omega)
  have := h6 12 (by omega) (by omega)
  have := h6 13 (by omega) (by omega)
  have := h6 14 (by omega) (by omega)
  have := h6 15 (by omega) (by omega)
  rw [getElem!_pos v.val 7 (by omega)] at h7
  have := h7 4 (by omega) (by omega)
  have := h7 5 (by omega) (by omega)
  have := h7 6 (by omega) (by omega)
  have := h7 7 (by omega) (by omega)
  have := h7 8 (by omega) (by omega)
  have := h7 9 (by omega) (by omega)
  have := h7 10 (by omega) (by omega)
  have := h7 11 (by omega) (by omega)
  have := h7 12 (by omega) (by omega)
  have := h7 13 (by omega) (by omega)
  have := h7 14 (by omega) (by omega)
  have := h7 15 (by omega) (by omega)
  clear h0 h1 h2 h3 h4 h5 h6 h7
  have g0 : v.val[0]? = some v.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : v.val[1]? = some v.val[1] := List.getElem?_eq_getElem (by omega)
  have g2 : v.val[2]? = some v.val[2] := List.getElem?_eq_getElem (by omega)
  have g3 : v.val[3]? = some v.val[3] := List.getElem?_eq_getElem (by omega)
  have g4 : v.val[4]? = some v.val[4] := List.getElem?_eq_getElem (by omega)
  have g5 : v.val[5]? = some v.val[5] := List.getElem?_eq_getElem (by omega)
  have g6 : v.val[6]? = some v.val[6] := List.getElem?_eq_getElem (by omega)
  have g7 : v.val[7]? = some v.val[7] := List.getElem?_eq_getElem (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro j hj <;> interval_cases j <;>
    simp [BitVec.getElem_signExtend, BitVec.getElem_shiftLeft,
    BitVec.getElem_or, *]


theorem serialize_4_spec (v : PV) (hv : ∀ l < 16, LowBits v.elements[l]! 4) :
    vector.portable.serialize.serialize_4 v ⦃ r =>
      ∀ i < 8, ∀ j < 8, r[i]!.bv.getLsbD j = (v.elements[(8 * i + j) / 4]!).bv.getLsbD ((8 * i + j) % 4) ⦄ := by
  unfold vector.portable.serialize.serialize_4
  have hL : v.elements.to_slice.val.length = 16 := by simp
  step as ⟨s0, hs0, hl0⟩
  step with serialize_4_int_spec s0 (by omega) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 0 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 1 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 2 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 3 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 4 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 5 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 6 (by omega)) (by rw [hs0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 7 (by omega)) as ⟨r0, p0_0, p0_1, p0_2, p0_3⟩
  step as ⟨s1, hs1, hl1⟩
  step with serialize_4_int_spec s1 (by omega) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 8 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 9 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 10 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 11 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 12 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 13 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 14 (by omega)) (by rw [hs1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; simpa using hv 15 (by omega)) as ⟨r1, p1_0, p1_1, p1_2, p1_3⟩
  obtain ⟨b0_0, b0_1, b0_2, b0_3⟩ := r0
  obtain ⟨b1_0, b1_1, b1_2, b1_3⟩ := r1
  apply (WP.spec_ok _).2
  intro i hi j hj
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq]
  interval_cases i
  · rw [show (Array.make 8#usize _ _ : Std.Array Std.U8 8#usize).val[0]! = b0_0 from rfl, p0_0 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (0 + j) / 4 = (8 * 0 + j) / 4 by omega, show (0 + j) % 4 = (8 * 0 + j) % 4 by omega]
  · rw [show (Array.make 8#usize _ _ : Std.Array Std.U8 8#usize).val[1]! = b0_1 from rfl, p0_1 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (8 + j) / 4 = (8 * 1 + j) / 4 by omega, show (8 + j) % 4 = (8 * 1 + j) % 4 by omega]
  · rw [show (Array.make 8#usize _ _ : Std.Array Std.U8 8#usize).val[2]! = b0_2 from rfl, p0_2 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (16 + j) / 4 = (8 * 2 + j) / 4 by omega, show (16 + j) % 4 = (8 * 2 + j) % 4 by omega]
  · rw [show (Array.make 8#usize _ _ : Std.Array Std.U8 8#usize).val[3]! = b0_3 from rfl, p0_3 j hj, hs0,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 0 + (24 + j) / 4 = (8 * 3 + j) / 4 by omega, show (24 + j) % 4 = (8 * 3 + j) % 4 by omega]
  · rw [show (Array.make 8#usize _ _ : Std.Array Std.U8 8#usize).val[4]! = b1_0 from rfl, p1_0 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (0 + j) / 4 = (8 * 4 + j) / 4 by omega, show (0 + j) % 4 = (8 * 4 + j) % 4 by omega]
  · rw [show (Array.make 8#usize _ _ : Std.Array Std.U8 8#usize).val[5]! = b1_1 from rfl, p1_1 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (8 + j) / 4 = (8 * 5 + j) / 4 by omega, show (8 + j) % 4 = (8 * 5 + j) % 4 by omega]
  · rw [show (Array.make 8#usize _ _ : Std.Array Std.U8 8#usize).val[6]! = b1_2 from rfl, p1_2 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (16 + j) / 4 = (8 * 6 + j) / 4 by omega, show (16 + j) % 4 = (8 * 6 + j) % 4 by omega]
  · rw [show (Array.make 8#usize _ _ : Std.Array Std.U8 8#usize).val[7]! = b1_3 from rfl, p1_3 j hj, hs1,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Array.val_to_slice]
    rw [show 8 + (24 + j) / 4 = (8 * 7 + j) / 4 by omega, show (24 + j) % 4 = (8 * 7 + j) % 4 by omega]



set_option maxHeartbeats 2000000 in
theorem serialize_1_spec (v : PV) (hv : ∀ l < 16, LowBits v.elements[l]! 1) :
    vector.portable.serialize.serialize_1 v ⦃ r =>
      ∀ i < 2, ∀ j < 8, r[i]!.bv.getLsbD j = (v.elements[(8 * i + j) / 1]!).bv.getLsbD ((8 * i + j) % 1) ⦄ := by
  unfold vector.portable.serialize.serialize_1
  step*
  have hL : v.elements.val.length = 16 := by simp
  have g0 : v.elements[0]! = v.elements.val[0] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 0 (by omega)]
  have h0 := hv 0 (by omega)
  rw [g0] at h0
  have := h0 1 (by omega) (by omega)
  have := h0 2 (by omega) (by omega)
  have := h0 3 (by omega) (by omega)
  have := h0 4 (by omega) (by omega)
  have := h0 5 (by omega) (by omega)
  have := h0 6 (by omega) (by omega)
  have := h0 7 (by omega) (by omega)
  have g1 : v.elements[1]! = v.elements.val[1] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 1 (by omega)]
  have h1 := hv 1 (by omega)
  rw [g1] at h1
  have := h1 1 (by omega) (by omega)
  have := h1 2 (by omega) (by omega)
  have := h1 3 (by omega) (by omega)
  have := h1 4 (by omega) (by omega)
  have := h1 5 (by omega) (by omega)
  have := h1 6 (by omega) (by omega)
  have := h1 7 (by omega) (by omega)
  have g2 : v.elements[2]! = v.elements.val[2] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 2 (by omega)]
  have h2 := hv 2 (by omega)
  rw [g2] at h2
  have := h2 1 (by omega) (by omega)
  have := h2 2 (by omega) (by omega)
  have := h2 3 (by omega) (by omega)
  have := h2 4 (by omega) (by omega)
  have := h2 5 (by omega) (by omega)
  have := h2 6 (by omega) (by omega)
  have := h2 7 (by omega) (by omega)
  have g3 : v.elements[3]! = v.elements.val[3] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 3 (by omega)]
  have h3 := hv 3 (by omega)
  rw [g3] at h3
  have := h3 1 (by omega) (by omega)
  have := h3 2 (by omega) (by omega)
  have := h3 3 (by omega) (by omega)
  have := h3 4 (by omega) (by omega)
  have := h3 5 (by omega) (by omega)
  have := h3 6 (by omega) (by omega)
  have := h3 7 (by omega) (by omega)
  have g4 : v.elements[4]! = v.elements.val[4] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 4 (by omega)]
  have h4 := hv 4 (by omega)
  rw [g4] at h4
  have := h4 1 (by omega) (by omega)
  have := h4 2 (by omega) (by omega)
  have := h4 3 (by omega) (by omega)
  have := h4 4 (by omega) (by omega)
  have := h4 5 (by omega) (by omega)
  have := h4 6 (by omega) (by omega)
  have := h4 7 (by omega) (by omega)
  have g5 : v.elements[5]! = v.elements.val[5] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 5 (by omega)]
  have h5 := hv 5 (by omega)
  rw [g5] at h5
  have := h5 1 (by omega) (by omega)
  have := h5 2 (by omega) (by omega)
  have := h5 3 (by omega) (by omega)
  have := h5 4 (by omega) (by omega)
  have := h5 5 (by omega) (by omega)
  have := h5 6 (by omega) (by omega)
  have := h5 7 (by omega) (by omega)
  have g6 : v.elements[6]! = v.elements.val[6] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 6 (by omega)]
  have h6 := hv 6 (by omega)
  rw [g6] at h6
  have := h6 1 (by omega) (by omega)
  have := h6 2 (by omega) (by omega)
  have := h6 3 (by omega) (by omega)
  have := h6 4 (by omega) (by omega)
  have := h6 5 (by omega) (by omega)
  have := h6 6 (by omega) (by omega)
  have := h6 7 (by omega) (by omega)
  have g7 : v.elements[7]! = v.elements.val[7] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 7 (by omega)]
  have h7 := hv 7 (by omega)
  rw [g7] at h7
  have := h7 1 (by omega) (by omega)
  have := h7 2 (by omega) (by omega)
  have := h7 3 (by omega) (by omega)
  have := h7 4 (by omega) (by omega)
  have := h7 5 (by omega) (by omega)
  have := h7 6 (by omega) (by omega)
  have := h7 7 (by omega) (by omega)
  have g8 : v.elements[8]! = v.elements.val[8] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 8 (by omega)]
  have h8 := hv 8 (by omega)
  rw [g8] at h8
  have := h8 1 (by omega) (by omega)
  have := h8 2 (by omega) (by omega)
  have := h8 3 (by omega) (by omega)
  have := h8 4 (by omega) (by omega)
  have := h8 5 (by omega) (by omega)
  have := h8 6 (by omega) (by omega)
  have := h8 7 (by omega) (by omega)
  have g9 : v.elements[9]! = v.elements.val[9] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 9 (by omega)]
  have h9 := hv 9 (by omega)
  rw [g9] at h9
  have := h9 1 (by omega) (by omega)
  have := h9 2 (by omega) (by omega)
  have := h9 3 (by omega) (by omega)
  have := h9 4 (by omega) (by omega)
  have := h9 5 (by omega) (by omega)
  have := h9 6 (by omega) (by omega)
  have := h9 7 (by omega) (by omega)
  have g10 : v.elements[10]! = v.elements.val[10] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 10 (by omega)]
  have h10 := hv 10 (by omega)
  rw [g10] at h10
  have := h10 1 (by omega) (by omega)
  have := h10 2 (by omega) (by omega)
  have := h10 3 (by omega) (by omega)
  have := h10 4 (by omega) (by omega)
  have := h10 5 (by omega) (by omega)
  have := h10 6 (by omega) (by omega)
  have := h10 7 (by omega) (by omega)
  have g11 : v.elements[11]! = v.elements.val[11] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 11 (by omega)]
  have h11 := hv 11 (by omega)
  rw [g11] at h11
  have := h11 1 (by omega) (by omega)
  have := h11 2 (by omega) (by omega)
  have := h11 3 (by omega) (by omega)
  have := h11 4 (by omega) (by omega)
  have := h11 5 (by omega) (by omega)
  have := h11 6 (by omega) (by omega)
  have := h11 7 (by omega) (by omega)
  have g12 : v.elements[12]! = v.elements.val[12] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 12 (by omega)]
  have h12 := hv 12 (by omega)
  rw [g12] at h12
  have := h12 1 (by omega) (by omega)
  have := h12 2 (by omega) (by omega)
  have := h12 3 (by omega) (by omega)
  have := h12 4 (by omega) (by omega)
  have := h12 5 (by omega) (by omega)
  have := h12 6 (by omega) (by omega)
  have := h12 7 (by omega) (by omega)
  have g13 : v.elements[13]! = v.elements.val[13] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 13 (by omega)]
  have h13 := hv 13 (by omega)
  rw [g13] at h13
  have := h13 1 (by omega) (by omega)
  have := h13 2 (by omega) (by omega)
  have := h13 3 (by omega) (by omega)
  have := h13 4 (by omega) (by omega)
  have := h13 5 (by omega) (by omega)
  have := h13 6 (by omega) (by omega)
  have := h13 7 (by omega) (by omega)
  have g14 : v.elements[14]! = v.elements.val[14] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 14 (by omega)]
  have h14 := hv 14 (by omega)
  rw [g14] at h14
  have := h14 1 (by omega) (by omega)
  have := h14 2 (by omega) (by omega)
  have := h14 3 (by omega) (by omega)
  have := h14 4 (by omega) (by omega)
  have := h14 5 (by omega) (by omega)
  have := h14 6 (by omega) (by omega)
  have := h14 7 (by omega) (by omega)
  have g15 : v.elements[15]! = v.elements.val[15] := by rw [Array.getElem!_Nat_eq, getElem!_pos v.elements.val 15 (by omega)]
  have h15 := hv 15 (by omega)
  rw [g15] at h15
  have := h15 1 (by omega) (by omega)
  have := h15 2 (by omega) (by omega)
  have := h15 3 (by omega) (by omega)
  have := h15 4 (by omega) (by omega)
  have := h15 5 (by omega) (by omega)
  have := h15 6 (by omega) (by omega)
  have := h15 7 (by omega) (by omega)
  clear hv
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    simp [Array.make, BitVec.getElem_signExtend, BitVec.getElem_shiftLeft, BitVec.getElem_or, *]

theorem deserialize_12_int_spec (b : Slice Std.U8) (hb : 3 ≤ b.length) :
    vector.portable.serialize.deserialize_12_int b ⦃ r =>
      (∀ k < 16, r.1.bv.getLsbD k = if k < 12 then (b.val[(0 + k) / 8]!).bv.getLsbD ((0 + k) % 8) else false) ∧
      (∀ k < 16, r.2.bv.getLsbD k = if k < 12 then (b.val[(12 + k) / 8]!).bv.getLsbD ((12 + k) % 8) else false) ⦄ := by
  unfold vector.portable.serialize.deserialize_12_int
  step*
  have hl : 3 ≤ b.val.length := hb
  have g0 : b.val[0]? = some b.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : b.val[1]? = some b.val[1] := List.getElem?_eq_getElem (by omega)
  have g2 : b.val[2]? = some b.val[2] := List.getElem?_eq_getElem (by omega)
  refine ⟨?_, ?_⟩ <;> intro k hk <;> interval_cases k <;>
    simp [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.getElem_setWidth, BitVec.msb_eq_getLsbD_last, *]


theorem deserialize_12_spec (b : Slice Std.U8) (hb : 24 ≤ b.length) :
    vector.portable.serialize.deserialize_12 b ⦃ r => ∀ l < 16, ∀ k < 16, (r.elements[l]!).bv.getLsbD k =
      if k < 12 then (b.val[(12 * l + k) / 8]!).bv.getLsbD ((12 * l + k) % 8) else false ⦄ := by
  unfold vector.portable.serialize.deserialize_12
  have hL : 24 ≤ b.val.length := hb
  step as ⟨s0, hs0, hl0⟩
  step with deserialize_12_int_spec s0 (by omega) as ⟨r0, p0_0, p0_1⟩
  step as ⟨s1, hs1, hl1⟩
  step with deserialize_12_int_spec s1 (by omega) as ⟨r1, p1_0, p1_1⟩
  step as ⟨s2, hs2, hl2⟩
  step with deserialize_12_int_spec s2 (by omega) as ⟨r2, p2_0, p2_1⟩
  step as ⟨s3, hs3, hl3⟩
  step with deserialize_12_int_spec s3 (by omega) as ⟨r3, p3_0, p3_1⟩
  step as ⟨s4, hs4, hl4⟩
  step with deserialize_12_int_spec s4 (by omega) as ⟨r4, p4_0, p4_1⟩
  step as ⟨s5, hs5, hl5⟩
  step with deserialize_12_int_spec s5 (by omega) as ⟨r5, p5_0, p5_1⟩
  step as ⟨s6, hs6, hl6⟩
  step with deserialize_12_int_spec s6 (by omega) as ⟨r6, p6_0, p6_1⟩
  step as ⟨s7, hs7, hl7⟩
  step with deserialize_12_int_spec s7 (by omega) as ⟨r7, p7_0, p7_1⟩
  obtain ⟨b0_0, b0_1⟩ := r0
  obtain ⟨b1_0, b1_1⟩ := r1
  obtain ⟨b2_0, b2_1⟩ := r2
  obtain ⟨b3_0, b3_1⟩ := r3
  obtain ⟨b4_0, b4_1⟩ := r4
  obtain ⟨b5_0, b5_1⟩ := r5
  obtain ⟨b6_0, b6_1⟩ := r6
  obtain ⟨b7_0, b7_1⟩ := r7
  apply (WP.spec_ok _).2
  intro l hl k hk
  rw [Array.getElem!_Nat_eq]
  interval_cases l
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[0]! = b0_0 from rfl, p0_0 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (0 + k) / 8 = (12 * 0 + k) / 8 by omega, show (0 + k) % 8 = (12 * 0 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[1]! = b0_1 from rfl, p0_1 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (12 + k) / 8 = (12 * 1 + k) / 8 by omega, show (12 + k) % 8 = (12 * 1 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[2]! = b1_0 from rfl, p1_0 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 3 + (0 + k) / 8 = (12 * 2 + k) / 8 by omega, show (0 + k) % 8 = (12 * 2 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[3]! = b1_1 from rfl, p1_1 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 3 + (12 + k) / 8 = (12 * 3 + k) / 8 by omega, show (12 + k) % 8 = (12 * 3 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[4]! = b2_0 from rfl, p2_0 k hk, hs2]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 6 + (0 + k) / 8 = (12 * 4 + k) / 8 by omega, show (0 + k) % 8 = (12 * 4 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[5]! = b2_1 from rfl, p2_1 k hk, hs2]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 6 + (12 + k) / 8 = (12 * 5 + k) / 8 by omega, show (12 + k) % 8 = (12 * 5 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[6]! = b3_0 from rfl, p3_0 k hk, hs3]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 9 + (0 + k) / 8 = (12 * 6 + k) / 8 by omega, show (0 + k) % 8 = (12 * 6 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[7]! = b3_1 from rfl, p3_1 k hk, hs3]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 9 + (12 + k) / 8 = (12 * 7 + k) / 8 by omega, show (12 + k) % 8 = (12 * 7 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[8]! = b4_0 from rfl, p4_0 k hk, hs4]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 12 + (0 + k) / 8 = (12 * 8 + k) / 8 by omega, show (0 + k) % 8 = (12 * 8 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[9]! = b4_1 from rfl, p4_1 k hk, hs4]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 12 + (12 + k) / 8 = (12 * 9 + k) / 8 by omega, show (12 + k) % 8 = (12 * 9 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[10]! = b5_0 from rfl, p5_0 k hk, hs5]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 15 + (0 + k) / 8 = (12 * 10 + k) / 8 by omega, show (0 + k) % 8 = (12 * 10 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[11]! = b5_1 from rfl, p5_1 k hk, hs5]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 15 + (12 + k) / 8 = (12 * 11 + k) / 8 by omega, show (12 + k) % 8 = (12 * 11 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[12]! = b6_0 from rfl, p6_0 k hk, hs6]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 18 + (0 + k) / 8 = (12 * 12 + k) / 8 by omega, show (0 + k) % 8 = (12 * 12 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[13]! = b6_1 from rfl, p6_1 k hk, hs6]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 18 + (12 + k) / 8 = (12 * 13 + k) / 8 by omega, show (12 + k) % 8 = (12 * 13 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[14]! = b7_0 from rfl, p7_0 k hk, hs7]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 21 + (0 + k) / 8 = (12 * 14 + k) / 8 by omega, show (0 + k) % 8 = (12 * 14 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[15]! = b7_1 from rfl, p7_1 k hk, hs7]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 21 + (12 + k) / 8 = (12 * 15 + k) / 8 by omega, show (12 + k) % 8 = (12 * 15 + k) % 8 by omega]
    · rfl


set_option maxHeartbeats 2000000 in
theorem deserialize_11_int_spec (b : Slice Std.U8) (hb : 11 ≤ b.length) :
    vector.portable.serialize.deserialize_11_int b ⦃ r =>
      (∀ k < 16, r.1.bv.getLsbD k = if k < 11 then (b.val[(0 + k) / 8]!).bv.getLsbD ((0 + k) % 8) else false) ∧
      (∀ k < 16, r.2.1.bv.getLsbD k = if k < 11 then (b.val[(11 + k) / 8]!).bv.getLsbD ((11 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.1.bv.getLsbD k = if k < 11 then (b.val[(22 + k) / 8]!).bv.getLsbD ((22 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.1.bv.getLsbD k = if k < 11 then (b.val[(33 + k) / 8]!).bv.getLsbD ((33 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.1.bv.getLsbD k = if k < 11 then (b.val[(44 + k) / 8]!).bv.getLsbD ((44 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.1.bv.getLsbD k = if k < 11 then (b.val[(55 + k) / 8]!).bv.getLsbD ((55 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.2.1.bv.getLsbD k = if k < 11 then (b.val[(66 + k) / 8]!).bv.getLsbD ((66 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.2.2.bv.getLsbD k = if k < 11 then (b.val[(77 + k) / 8]!).bv.getLsbD ((77 + k) % 8) else false) ⦄ := by
  unfold vector.portable.serialize.deserialize_11_int
  step*
  have hl : 11 ≤ b.val.length := hb
  have g0 : b.val[0]? = some b.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : b.val[1]? = some b.val[1] := List.getElem?_eq_getElem (by omega)
  have g2 : b.val[2]? = some b.val[2] := List.getElem?_eq_getElem (by omega)
  have g3 : b.val[3]? = some b.val[3] := List.getElem?_eq_getElem (by omega)
  have g4 : b.val[4]? = some b.val[4] := List.getElem?_eq_getElem (by omega)
  have g5 : b.val[5]? = some b.val[5] := List.getElem?_eq_getElem (by omega)
  have g6 : b.val[6]? = some b.val[6] := List.getElem?_eq_getElem (by omega)
  have g7 : b.val[7]? = some b.val[7] := List.getElem?_eq_getElem (by omega)
  have g8 : b.val[8]? = some b.val[8] := List.getElem?_eq_getElem (by omega)
  have g9 : b.val[9]? = some b.val[9] := List.getElem?_eq_getElem (by omega)
  have g10 : b.val[10]? = some b.val[10] := List.getElem?_eq_getElem (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k hk <;> interval_cases k <;>
    simp [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.getElem_setWidth, BitVec.msb_eq_getLsbD_last, *]


theorem deserialize_11_spec (b : Slice Std.U8) (hb : 22 ≤ b.length) :
    vector.portable.serialize.deserialize_11 b ⦃ r => ∀ l < 16, ∀ k < 16, (r.elements[l]!).bv.getLsbD k =
      if k < 11 then (b.val[(11 * l + k) / 8]!).bv.getLsbD ((11 * l + k) % 8) else false ⦄ := by
  unfold vector.portable.serialize.deserialize_11
  have hL : 22 ≤ b.val.length := hb
  step as ⟨s0, hs0, hl0⟩
  step with deserialize_11_int_spec s0 (by omega) as ⟨r0, p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7⟩
  step as ⟨s1, hs1, hl1⟩
  step with deserialize_11_int_spec s1 (by omega) as ⟨r1, p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7⟩
  obtain ⟨b0_0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6, b0_7⟩ := r0
  obtain ⟨b1_0, b1_1, b1_2, b1_3, b1_4, b1_5, b1_6, b1_7⟩ := r1
  apply (WP.spec_ok _).2
  intro l hl k hk
  rw [Array.getElem!_Nat_eq]
  interval_cases l
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[0]! = b0_0 from rfl, p0_0 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (0 + k) / 8 = (11 * 0 + k) / 8 by omega, show (0 + k) % 8 = (11 * 0 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[1]! = b0_1 from rfl, p0_1 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (11 + k) / 8 = (11 * 1 + k) / 8 by omega, show (11 + k) % 8 = (11 * 1 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[2]! = b0_2 from rfl, p0_2 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (22 + k) / 8 = (11 * 2 + k) / 8 by omega, show (22 + k) % 8 = (11 * 2 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[3]! = b0_3 from rfl, p0_3 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (33 + k) / 8 = (11 * 3 + k) / 8 by omega, show (33 + k) % 8 = (11 * 3 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[4]! = b0_4 from rfl, p0_4 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (44 + k) / 8 = (11 * 4 + k) / 8 by omega, show (44 + k) % 8 = (11 * 4 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[5]! = b0_5 from rfl, p0_5 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (55 + k) / 8 = (11 * 5 + k) / 8 by omega, show (55 + k) % 8 = (11 * 5 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[6]! = b0_6 from rfl, p0_6 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (66 + k) / 8 = (11 * 6 + k) / 8 by omega, show (66 + k) % 8 = (11 * 6 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[7]! = b0_7 from rfl, p0_7 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (77 + k) / 8 = (11 * 7 + k) / 8 by omega, show (77 + k) % 8 = (11 * 7 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[8]! = b1_0 from rfl, p1_0 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 11 + (0 + k) / 8 = (11 * 8 + k) / 8 by omega, show (0 + k) % 8 = (11 * 8 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[9]! = b1_1 from rfl, p1_1 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 11 + (11 + k) / 8 = (11 * 9 + k) / 8 by omega, show (11 + k) % 8 = (11 * 9 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[10]! = b1_2 from rfl, p1_2 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 11 + (22 + k) / 8 = (11 * 10 + k) / 8 by omega, show (22 + k) % 8 = (11 * 10 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[11]! = b1_3 from rfl, p1_3 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 11 + (33 + k) / 8 = (11 * 11 + k) / 8 by omega, show (33 + k) % 8 = (11 * 11 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[12]! = b1_4 from rfl, p1_4 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 11 + (44 + k) / 8 = (11 * 12 + k) / 8 by omega, show (44 + k) % 8 = (11 * 12 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[13]! = b1_5 from rfl, p1_5 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 11 + (55 + k) / 8 = (11 * 13 + k) / 8 by omega, show (55 + k) % 8 = (11 * 13 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[14]! = b1_6 from rfl, p1_6 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 11 + (66 + k) / 8 = (11 * 14 + k) / 8 by omega, show (66 + k) % 8 = (11 * 14 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[15]! = b1_7 from rfl, p1_7 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 11 + (77 + k) / 8 = (11 * 15 + k) / 8 by omega, show (77 + k) % 8 = (11 * 15 + k) % 8 by omega]
    · rfl


set_option maxHeartbeats 2000000 in
theorem deserialize_10_int_spec (b : Slice Std.U8) (hb : 10 ≤ b.length) :
    vector.portable.serialize.deserialize_10_int b ⦃ r =>
      (∀ k < 16, r.1.bv.getLsbD k = if k < 10 then (b.val[(0 + k) / 8]!).bv.getLsbD ((0 + k) % 8) else false) ∧
      (∀ k < 16, r.2.1.bv.getLsbD k = if k < 10 then (b.val[(10 + k) / 8]!).bv.getLsbD ((10 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.1.bv.getLsbD k = if k < 10 then (b.val[(20 + k) / 8]!).bv.getLsbD ((20 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.1.bv.getLsbD k = if k < 10 then (b.val[(30 + k) / 8]!).bv.getLsbD ((30 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.1.bv.getLsbD k = if k < 10 then (b.val[(40 + k) / 8]!).bv.getLsbD ((40 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.1.bv.getLsbD k = if k < 10 then (b.val[(50 + k) / 8]!).bv.getLsbD ((50 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.2.1.bv.getLsbD k = if k < 10 then (b.val[(60 + k) / 8]!).bv.getLsbD ((60 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.2.2.bv.getLsbD k = if k < 10 then (b.val[(70 + k) / 8]!).bv.getLsbD ((70 + k) % 8) else false) ⦄ := by
  unfold vector.portable.serialize.deserialize_10_int
  step*
  have hl : 10 ≤ b.val.length := hb
  have g0 : b.val[0]? = some b.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : b.val[1]? = some b.val[1] := List.getElem?_eq_getElem (by omega)
  have g2 : b.val[2]? = some b.val[2] := List.getElem?_eq_getElem (by omega)
  have g3 : b.val[3]? = some b.val[3] := List.getElem?_eq_getElem (by omega)
  have g4 : b.val[4]? = some b.val[4] := List.getElem?_eq_getElem (by omega)
  have g5 : b.val[5]? = some b.val[5] := List.getElem?_eq_getElem (by omega)
  have g6 : b.val[6]? = some b.val[6] := List.getElem?_eq_getElem (by omega)
  have g7 : b.val[7]? = some b.val[7] := List.getElem?_eq_getElem (by omega)
  have g8 : b.val[8]? = some b.val[8] := List.getElem?_eq_getElem (by omega)
  have g9 : b.val[9]? = some b.val[9] := List.getElem?_eq_getElem (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k hk <;> interval_cases k <;>
    simp [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.getElem_setWidth, BitVec.msb_eq_getLsbD_last, *]


theorem deserialize_10_spec (b : Slice Std.U8) (hb : 20 ≤ b.length) :
    vector.portable.serialize.deserialize_10 b ⦃ r => ∀ l < 16, ∀ k < 16, (r.elements[l]!).bv.getLsbD k =
      if k < 10 then (b.val[(10 * l + k) / 8]!).bv.getLsbD ((10 * l + k) % 8) else false ⦄ := by
  unfold vector.portable.serialize.deserialize_10
  have hL : 20 ≤ b.val.length := hb
  step as ⟨s0, hs0, hl0⟩
  step with deserialize_10_int_spec s0 (by omega) as ⟨r0, p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7⟩
  step as ⟨s1, hs1, hl1⟩
  step with deserialize_10_int_spec s1 (by omega) as ⟨r1, p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7⟩
  obtain ⟨b0_0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6, b0_7⟩ := r0
  obtain ⟨b1_0, b1_1, b1_2, b1_3, b1_4, b1_5, b1_6, b1_7⟩ := r1
  apply (WP.spec_ok _).2
  intro l hl k hk
  rw [Array.getElem!_Nat_eq]
  interval_cases l
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[0]! = b0_0 from rfl, p0_0 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (0 + k) / 8 = (10 * 0 + k) / 8 by omega, show (0 + k) % 8 = (10 * 0 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[1]! = b0_1 from rfl, p0_1 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (10 + k) / 8 = (10 * 1 + k) / 8 by omega, show (10 + k) % 8 = (10 * 1 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[2]! = b0_2 from rfl, p0_2 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (20 + k) / 8 = (10 * 2 + k) / 8 by omega, show (20 + k) % 8 = (10 * 2 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[3]! = b0_3 from rfl, p0_3 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (30 + k) / 8 = (10 * 3 + k) / 8 by omega, show (30 + k) % 8 = (10 * 3 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[4]! = b0_4 from rfl, p0_4 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (40 + k) / 8 = (10 * 4 + k) / 8 by omega, show (40 + k) % 8 = (10 * 4 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[5]! = b0_5 from rfl, p0_5 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (50 + k) / 8 = (10 * 5 + k) / 8 by omega, show (50 + k) % 8 = (10 * 5 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[6]! = b0_6 from rfl, p0_6 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (60 + k) / 8 = (10 * 6 + k) / 8 by omega, show (60 + k) % 8 = (10 * 6 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[7]! = b0_7 from rfl, p0_7 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (70 + k) / 8 = (10 * 7 + k) / 8 by omega, show (70 + k) % 8 = (10 * 7 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[8]! = b1_0 from rfl, p1_0 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 10 + (0 + k) / 8 = (10 * 8 + k) / 8 by omega, show (0 + k) % 8 = (10 * 8 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[9]! = b1_1 from rfl, p1_1 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 10 + (10 + k) / 8 = (10 * 9 + k) / 8 by omega, show (10 + k) % 8 = (10 * 9 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[10]! = b1_2 from rfl, p1_2 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 10 + (20 + k) / 8 = (10 * 10 + k) / 8 by omega, show (20 + k) % 8 = (10 * 10 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[11]! = b1_3 from rfl, p1_3 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 10 + (30 + k) / 8 = (10 * 11 + k) / 8 by omega, show (30 + k) % 8 = (10 * 11 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[12]! = b1_4 from rfl, p1_4 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 10 + (40 + k) / 8 = (10 * 12 + k) / 8 by omega, show (40 + k) % 8 = (10 * 12 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[13]! = b1_5 from rfl, p1_5 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 10 + (50 + k) / 8 = (10 * 13 + k) / 8 by omega, show (50 + k) % 8 = (10 * 13 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[14]! = b1_6 from rfl, p1_6 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 10 + (60 + k) / 8 = (10 * 14 + k) / 8 by omega, show (60 + k) % 8 = (10 * 14 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[15]! = b1_7 from rfl, p1_7 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 10 + (70 + k) / 8 = (10 * 15 + k) / 8 by omega, show (70 + k) % 8 = (10 * 15 + k) % 8 by omega]
    · rfl


set_option maxHeartbeats 2000000 in
theorem deserialize_5_int_spec (b : Slice Std.U8) (hb : 5 ≤ b.length) :
    vector.portable.serialize.deserialize_5_int b ⦃ r =>
      (∀ k < 16, r.1.bv.getLsbD k = if k < 5 then (b.val[(0 + k) / 8]!).bv.getLsbD ((0 + k) % 8) else false) ∧
      (∀ k < 16, r.2.1.bv.getLsbD k = if k < 5 then (b.val[(5 + k) / 8]!).bv.getLsbD ((5 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.1.bv.getLsbD k = if k < 5 then (b.val[(10 + k) / 8]!).bv.getLsbD ((10 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.1.bv.getLsbD k = if k < 5 then (b.val[(15 + k) / 8]!).bv.getLsbD ((15 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.1.bv.getLsbD k = if k < 5 then (b.val[(20 + k) / 8]!).bv.getLsbD ((20 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.1.bv.getLsbD k = if k < 5 then (b.val[(25 + k) / 8]!).bv.getLsbD ((25 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.2.1.bv.getLsbD k = if k < 5 then (b.val[(30 + k) / 8]!).bv.getLsbD ((30 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.2.2.bv.getLsbD k = if k < 5 then (b.val[(35 + k) / 8]!).bv.getLsbD ((35 + k) % 8) else false) ⦄ := by
  unfold vector.portable.serialize.deserialize_5_int
  step*
  have hl : 5 ≤ b.val.length := hb
  have g0 : b.val[0]? = some b.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : b.val[1]? = some b.val[1] := List.getElem?_eq_getElem (by omega)
  have g2 : b.val[2]? = some b.val[2] := List.getElem?_eq_getElem (by omega)
  have g3 : b.val[3]? = some b.val[3] := List.getElem?_eq_getElem (by omega)
  have g4 : b.val[4]? = some b.val[4] := List.getElem?_eq_getElem (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k hk <;> interval_cases k <;>
    simp [BitVec.getElem_shiftLeft, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_setWidth, *]


theorem deserialize_5_spec (b : Slice Std.U8) (hb : 10 ≤ b.length) :
    vector.portable.serialize.deserialize_5 b ⦃ r => ∀ l < 16, ∀ k < 16, (r.elements[l]!).bv.getLsbD k =
      if k < 5 then (b.val[(5 * l + k) / 8]!).bv.getLsbD ((5 * l + k) % 8) else false ⦄ := by
  unfold vector.portable.serialize.deserialize_5
  have hL : 10 ≤ b.val.length := hb
  step as ⟨s0, hs0, hl0⟩
  step with deserialize_5_int_spec s0 (by omega) as ⟨r0, p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7⟩
  step as ⟨s1, hs1, hl1⟩
  step with deserialize_5_int_spec s1 (by omega) as ⟨r1, p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7⟩
  obtain ⟨b0_0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6, b0_7⟩ := r0
  obtain ⟨b1_0, b1_1, b1_2, b1_3, b1_4, b1_5, b1_6, b1_7⟩ := r1
  apply (WP.spec_ok _).2
  intro l hl k hk
  rw [Array.getElem!_Nat_eq]
  interval_cases l
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[0]! = b0_0 from rfl, p0_0 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (0 + k) / 8 = (5 * 0 + k) / 8 by omega, show (0 + k) % 8 = (5 * 0 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[1]! = b0_1 from rfl, p0_1 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (5 + k) / 8 = (5 * 1 + k) / 8 by omega, show (5 + k) % 8 = (5 * 1 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[2]! = b0_2 from rfl, p0_2 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (10 + k) / 8 = (5 * 2 + k) / 8 by omega, show (10 + k) % 8 = (5 * 2 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[3]! = b0_3 from rfl, p0_3 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (15 + k) / 8 = (5 * 3 + k) / 8 by omega, show (15 + k) % 8 = (5 * 3 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[4]! = b0_4 from rfl, p0_4 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (20 + k) / 8 = (5 * 4 + k) / 8 by omega, show (20 + k) % 8 = (5 * 4 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[5]! = b0_5 from rfl, p0_5 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (25 + k) / 8 = (5 * 5 + k) / 8 by omega, show (25 + k) % 8 = (5 * 5 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[6]! = b0_6 from rfl, p0_6 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (30 + k) / 8 = (5 * 6 + k) / 8 by omega, show (30 + k) % 8 = (5 * 6 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[7]! = b0_7 from rfl, p0_7 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (35 + k) / 8 = (5 * 7 + k) / 8 by omega, show (35 + k) % 8 = (5 * 7 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[8]! = b1_0 from rfl, p1_0 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 5 + (0 + k) / 8 = (5 * 8 + k) / 8 by omega, show (0 + k) % 8 = (5 * 8 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[9]! = b1_1 from rfl, p1_1 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 5 + (5 + k) / 8 = (5 * 9 + k) / 8 by omega, show (5 + k) % 8 = (5 * 9 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[10]! = b1_2 from rfl, p1_2 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 5 + (10 + k) / 8 = (5 * 10 + k) / 8 by omega, show (10 + k) % 8 = (5 * 10 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[11]! = b1_3 from rfl, p1_3 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 5 + (15 + k) / 8 = (5 * 11 + k) / 8 by omega, show (15 + k) % 8 = (5 * 11 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[12]! = b1_4 from rfl, p1_4 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 5 + (20 + k) / 8 = (5 * 12 + k) / 8 by omega, show (20 + k) % 8 = (5 * 12 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[13]! = b1_5 from rfl, p1_5 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 5 + (25 + k) / 8 = (5 * 13 + k) / 8 by omega, show (25 + k) % 8 = (5 * 13 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[14]! = b1_6 from rfl, p1_6 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 5 + (30 + k) / 8 = (5 * 14 + k) / 8 by omega, show (30 + k) % 8 = (5 * 14 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[15]! = b1_7 from rfl, p1_7 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 5 + (35 + k) / 8 = (5 * 15 + k) / 8 by omega, show (35 + k) % 8 = (5 * 15 + k) % 8 by omega]
    · rfl


set_option maxHeartbeats 2000000 in
theorem deserialize_4_int_spec (b : Slice Std.U8) (hb : 4 ≤ b.length) :
    vector.portable.serialize.deserialize_4_int b ⦃ r =>
      (∀ k < 16, r.1.bv.getLsbD k = if k < 4 then (b.val[(0 + k) / 8]!).bv.getLsbD ((0 + k) % 8) else false) ∧
      (∀ k < 16, r.2.1.bv.getLsbD k = if k < 4 then (b.val[(4 + k) / 8]!).bv.getLsbD ((4 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.1.bv.getLsbD k = if k < 4 then (b.val[(8 + k) / 8]!).bv.getLsbD ((8 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.1.bv.getLsbD k = if k < 4 then (b.val[(12 + k) / 8]!).bv.getLsbD ((12 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.1.bv.getLsbD k = if k < 4 then (b.val[(16 + k) / 8]!).bv.getLsbD ((16 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.1.bv.getLsbD k = if k < 4 then (b.val[(20 + k) / 8]!).bv.getLsbD ((20 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.2.1.bv.getLsbD k = if k < 4 then (b.val[(24 + k) / 8]!).bv.getLsbD ((24 + k) % 8) else false) ∧
      (∀ k < 16, r.2.2.2.2.2.2.2.bv.getLsbD k = if k < 4 then (b.val[(28 + k) / 8]!).bv.getLsbD ((28 + k) % 8) else false) ⦄ := by
  unfold vector.portable.serialize.deserialize_4_int
  step*
  have hl : 4 ≤ b.val.length := hb
  have g0 : b.val[0]? = some b.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : b.val[1]? = some b.val[1] := List.getElem?_eq_getElem (by omega)
  have g2 : b.val[2]? = some b.val[2] := List.getElem?_eq_getElem (by omega)
  have g3 : b.val[3]? = some b.val[3] := List.getElem?_eq_getElem (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k hk <;> interval_cases k <;>
    simp [BitVec.getElem_and,
    BitVec.getElem_ushiftRight, BitVec.getElem_setWidth, *]


theorem deserialize_4_spec (b : Slice Std.U8) (hb : 8 ≤ b.length) :
    vector.portable.serialize.deserialize_4 b ⦃ r => ∀ l < 16, ∀ k < 16, (r.elements[l]!).bv.getLsbD k =
      if k < 4 then (b.val[(4 * l + k) / 8]!).bv.getLsbD ((4 * l + k) % 8) else false ⦄ := by
  unfold vector.portable.serialize.deserialize_4
  have hL : 8 ≤ b.val.length := hb
  step as ⟨s0, hs0, hl0⟩
  step with deserialize_4_int_spec s0 (by omega) as ⟨r0, p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7⟩
  step as ⟨s1, hs1, hl1⟩
  step with deserialize_4_int_spec s1 (by omega) as ⟨r1, p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7⟩
  obtain ⟨b0_0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6, b0_7⟩ := r0
  obtain ⟨b1_0, b1_1, b1_2, b1_3, b1_4, b1_5, b1_6, b1_7⟩ := r1
  apply (WP.spec_ok _).2
  intro l hl k hk
  rw [Array.getElem!_Nat_eq]
  interval_cases l
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[0]! = b0_0 from rfl, p0_0 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (0 + k) / 8 = (4 * 0 + k) / 8 by omega, show (0 + k) % 8 = (4 * 0 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[1]! = b0_1 from rfl, p0_1 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (4 + k) / 8 = (4 * 1 + k) / 8 by omega, show (4 + k) % 8 = (4 * 1 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[2]! = b0_2 from rfl, p0_2 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (8 + k) / 8 = (4 * 2 + k) / 8 by omega, show (8 + k) % 8 = (4 * 2 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[3]! = b0_3 from rfl, p0_3 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (12 + k) / 8 = (4 * 3 + k) / 8 by omega, show (12 + k) % 8 = (4 * 3 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[4]! = b0_4 from rfl, p0_4 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (16 + k) / 8 = (4 * 4 + k) / 8 by omega, show (16 + k) % 8 = (4 * 4 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[5]! = b0_5 from rfl, p0_5 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (20 + k) / 8 = (4 * 5 + k) / 8 by omega, show (20 + k) % 8 = (4 * 5 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[6]! = b0_6 from rfl, p0_6 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (24 + k) / 8 = (4 * 6 + k) / 8 by omega, show (24 + k) % 8 = (4 * 6 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[7]! = b0_7 from rfl, p0_7 k hk, hs0]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 0 + (28 + k) / 8 = (4 * 7 + k) / 8 by omega, show (28 + k) % 8 = (4 * 7 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[8]! = b1_0 from rfl, p1_0 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 4 + (0 + k) / 8 = (4 * 8 + k) / 8 by omega, show (0 + k) % 8 = (4 * 8 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[9]! = b1_1 from rfl, p1_1 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 4 + (4 + k) / 8 = (4 * 9 + k) / 8 by omega, show (4 + k) % 8 = (4 * 9 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[10]! = b1_2 from rfl, p1_2 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 4 + (8 + k) / 8 = (4 * 10 + k) / 8 by omega, show (8 + k) % 8 = (4 * 10 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[11]! = b1_3 from rfl, p1_3 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 4 + (12 + k) / 8 = (4 * 11 + k) / 8 by omega, show (12 + k) % 8 = (4 * 11 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[12]! = b1_4 from rfl, p1_4 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 4 + (16 + k) / 8 = (4 * 12 + k) / 8 by omega, show (16 + k) % 8 = (4 * 12 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[13]! = b1_5 from rfl, p1_5 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 4 + (20 + k) / 8 = (4 * 13 + k) / 8 by omega, show (20 + k) % 8 = (4 * 13 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[14]! = b1_6 from rfl, p1_6 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 4 + (24 + k) / 8 = (4 * 14 + k) / 8 by omega, show (24 + k) % 8 = (4 * 14 + k) % 8 by omega]
    · rfl
  · rw [show (Array.make 16#usize _ _ : Std.Array Std.I16 16#usize).val[15]! = b1_7 from rfl, p1_7 k hk, hs1]
    split_ifs with hkd
    · rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      rw [show 4 + (28 + k) / 8 = (4 * 15 + k) / 8 by omega, show (28 + k) % 8 = (4 * 15 + k) % 8 by omega]
    · rfl


set_option maxHeartbeats 2000000 in
theorem deserialize_1_spec (b : Slice Std.U8) (hb : 2 ≤ b.length) :
    vector.portable.serialize.deserialize_1 b ⦃ r => ∀ l < 16, ∀ k < 16, (r.elements[l]!).bv.getLsbD k =
      if k < 1 then (b.val[(1 * l + k) / 8]!).bv.getLsbD ((1 * l + k) % 8) else false ⦄ := by
  unfold vector.portable.serialize.deserialize_1
  step*
  have hl : 2 ≤ b.val.length := hb
  have g0 : b.val[0]? = some b.val[0] := List.getElem?_eq_getElem (by omega)
  have g1 : b.val[1]? = some b.val[1] := List.getElem?_eq_getElem (by omega)
  intro l hl k hk
  interval_cases l <;> interval_cases k <;>
    simp [Array.make, BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_setWidth, *]

end Bridge.MlKem
