module

public import Bridge.MlDsa.Serialize
import Mathlib.Tactic.IntervalCases

/-!
# Packing the units of `t0`, `s1`, `s2`, `z` and `w1` in `libcrux-ml-dsa`

Each packer first moves a lane into the range of the number the standard writes (`2^12 - t0`,
`η - s`, `γ₁ - z`, or the lane itself for `w1`) and then writes those numbers' bits. The specs
here state the result as `PackedBits` on those numbers, the form the model's `BitPack` has
(`Bridge.MlDsa.EncodingBits`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa
open libcrux_ml_dsa Bridge.Refine

/-- Bits at and above `w` of a lane in `[0, 2^w)` are zero. -/
theorem i32_bit_zero (x : Std.I32) (w : ℕ) (h0 : 0 ≤ x.val) (h1 : x.val < 2 ^ w) :
    ∀ m (hm : m < 32), w ≤ m → x.bv[m] = false := by
  intro m hm hw
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.testBit_toNat, ← i32_toNat_eq x h0]
  apply Nat.testBit_lt_two_pow
  have : x.val.toNat < 2 ^ w := by rw [Int.toNat_lt h0]; exact_mod_cast h1
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hw)

/-! ## `t0`: 13 bits of `2^12 - t0` -/

/-- `change_t0_interval` is `2^12 - t0`. -/
@[step]
theorem change_t0_interval_spec (x : Std.I32) (h : -2 ^ 30 ≤ x.val ∧ x.val ≤ 2 ^ 30) :
    simd.portable.encoding.t0.change_t0_interval x ⦃ r => r.val = 4096 - x.val ⦄ := by
  unfold simd.portable.encoding.t0.change_t0_interval constants.BITS_IN_LOWER_PART_OF_T
  have e : (1#i32 <<< (12#usize) : Result Std.I32) = ok 4096#i32 := by rfl
  step as ⟨i, hi⟩
  obtain rfl : i = 12#usize := by scalar_tac
  simp only [e, bind_ok]
  step*

set_option maxHeartbeats 1000000 in
/-- **`t0` packing of a unit**: the numbers `2^12 - t0`, bit by bit. -/
theorem t0_serialize_spec (u : SU) (out : Slice Std.U8) (hout : out.length = 13)
    (hu : ∀ n < 8, -2 ^ 12 < (u.values.val[n]!).val ∧ (u.values.val[n]!).val ≤ 2 ^ 12) :
    simd.portable.encoding.t0.serialize u out ⦃ r => r.length = 13 ∧ ∃ cs : List Std.I32,
      cs.length = 8 ∧ (∀ n < 8, (cs[n]!).val = 4096 - (u.values.val[n]!).val) ∧
      ByteBits 13 cs r.val ⦄ := by
  unfold simd.portable.encoding.t0.serialize
  have hl : Slice.len out = 13#usize := by scalar_tac
  simp only [hl, massert, ↓reduceIte, bind_ok, lift]
  have hv : u.values.val.length = 8 := by simp
  have h0 := hu 0 (by omega); have h1 := hu 1 (by omega); have h2 := hu 2 (by omega)
  have h3 := hu 3 (by omega); have h4 := hu 4 (by omega); have h5 := hu 5 (by omega)
  have h6 := hu 6 (by omega); have h7 := hu 7 (by omega)
  rw [getElem!_pos u.values.val 0 (by omega)] at h0
  rw [getElem!_pos u.values.val 1 (by omega)] at h1
  rw [getElem!_pos u.values.val 2 (by omega)] at h2
  rw [getElem!_pos u.values.val 3 (by omega)] at h3
  rw [getElem!_pos u.values.val 4 (by omega)] at h4
  rw [getElem!_pos u.values.val 5 (by omega)] at h5
  rw [getElem!_pos u.values.val 6 (by omega)] at h6
  rw [getElem!_pos u.values.val 7 (by omega)] at h7
  step*
  all_goals try (subst_vars; simp [hout]; done)
  have hr : r.length = 13 := by rw [r_post, serialized12_post, serialized11_post, serialized10_post, serialized9_post, serialized8_post, serialized7_post, serialized6_post, serialized5_post, serialized4_post, serialized3_post, serialized2_post, serialized1_post]; simp only [Slice.set_length]; omega
  refine ⟨hr, [coefficient0, coefficient1, coefficient2, coefficient3, coefficient4, coefficient5,
    coefficient6, coefficient7], rfl, fun n hn => ?_, fun k hk t ht => ?_⟩
  · interval_cases n <;> simp_all [getElem!_pos]
  · have hk' : k < 13 := by rw [← hr]; exact hk
    rw [← Slice.getElem!_Nat_eq]
    rw [r_post, serialized12_post, serialized11_post, serialized10_post, serialized9_post, serialized8_post, serialized7_post, serialized6_post, serialized5_post, serialized4_post, serialized3_post, serialized2_post, serialized1_post]
    have z0 := i32_bit_zero coefficient0 13 (by rw [coefficient0_post, i1_post]; omega)
      (by rw [coefficient0_post, i1_post]; omega)
    have z1 := i32_bit_zero coefficient1 13 (by rw [coefficient1_post, i2_post]; omega)
      (by rw [coefficient1_post, i2_post]; omega)
    have z2 := i32_bit_zero coefficient2 13 (by rw [coefficient2_post, i3_post]; omega)
      (by rw [coefficient2_post, i3_post]; omega)
    have z3 := i32_bit_zero coefficient3 13 (by rw [coefficient3_post, i4_post]; omega)
      (by rw [coefficient3_post, i4_post]; omega)
    have z4 := i32_bit_zero coefficient4 13 (by rw [coefficient4_post, i5_post]; omega)
      (by rw [coefficient4_post, i5_post]; omega)
    have z5 := i32_bit_zero coefficient5 13 (by rw [coefficient5_post, i6_post]; omega)
      (by rw [coefficient5_post, i6_post]; omega)
    have z6 := i32_bit_zero coefficient6 13 (by rw [coefficient6_post, i7_post]; omega)
      (by rw [coefficient6_post, i7_post]; omega)
    interval_cases k <;>
    · repeat (first
        | (rw [Slice.getElem!_Nat_set_ne]; on_goal 2 => (simp; done))
        | (rw [Slice.getElem!_Nat_set_eq]; on_goal 2 => simp [hout]))
      interval_cases t <;> simp [IScalar.hcast_bv_eq, BitVec.getElem_signExtend, BitVec.getElem_sshiftRight,
        BitVec.getElem_shiftLeft, BitVec.getElem_or, i10_post1, i12_post1, i15_post1, i17_post1, i19_post1, i22_post1, i24_post1, i27_post1, i29_post1, i31_post1, i34_post1, i36_post1, i38_post1, i41_post1, i43_post1, i46_post1,
        i48_post1, i50_post1, i53_post1, z0, z1, z2, z3, z4, z5, z6]

/-- `t0` packing of a unit with lanes in `(-2^12, 2^12]`, as numbers. -/
theorem t0_serialize_packed (u : SU) (out : Slice Std.U8) (hout : out.length = 13)
    (hu : ∀ n < 8, -2 ^ 12 < (u.values.val[n]!).val ∧ (u.values.val[n]!).val ≤ 2 ^ 12) :
    simd.portable.encoding.t0.serialize u out ⦃ r => r.length = 13 ∧
      PackedBits 13 (fun n => (4096 - (u.values.val[n]!).val).toNat) (r.val.map toUInt8) ⦄ := by
  apply WP.spec_mono (t0_serialize_spec u out hout hu)
  rintro r ⟨hl, cs, hcs, hv, hb⟩
  refine ⟨hl, PackedBits.congr (N := 8) (by decide) (by simp [hl]) (fun n hn => ?_)
    (packed_of_byteBits 13 cs r.val hb)⟩
  have e := hv n hn
  have h := hu n hn
  rw [← i32_toNat_eq _ (by omega), e]

/-- **`t0` packing of a polynomial** with coefficients in `(-2^12, 2^12]`: 416 bytes holding
`2^12 - t0`, 13 bits each. -/
theorem poly_t0_serialize_spec (re : Poly) (serialized : Slice Std.U8) (hs : serialized.length = 416)
    (hre : ∀ n < 256, -2 ^ 12 < coeffZ re.simd_units n ∧ coeffZ re.simd_units n ≤ 2 ^ 12) :
    encoding.t0.serialize portableOps re serialized ⦃ r => r.length = 416 ∧
      PackedBits 13 (fun n => (4096 - coeffZ re.simd_units n).toNat) (r.val.map toUInt8) ⦄ := by
  unfold encoding.t0.serialize encoding.t0.serialize_loop
  simp only [lift, bind_ok, core.slice.Slice.iter, enumerate_eq]
  have e : (fun n => (4096 - coeffZ re.simd_units n).toNat) =
      fun n => (4096 - ((re.simd_units[n / 8]!).values.val[n % 8]!).val).toNat := by
    funext n; simp [coeffZ, lane, Std.Array.getElem!_Nat_eq]
  rw [e]
  refine ser_poly_spec' encoding.t0.OUTPUT_BYTES_PER_SIMD_UNIT 13
    (by simp [encoding.t0.OUTPUT_BYTES_PER_SIMD_UNIT]) (by decide)
    (fun u s => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.t0_serialize u s)
    (by
      funext x
      unfold encoding.t0.serialize_loop.body serBody
      congr 1
      funext y
      rcases y with ⟨_ | ⟨i, u⟩, it⟩
      · rfl
      · rfl)
    (fun u n => (4096 - (u.values.val[n]!).val).toNat)
    (fun u => ∀ n < 8, -2 ^ 12 < (u.values.val[n]!).val ∧ (u.values.val[n]!).val ≤ 2 ^ 12)
    (fun u s hu hs => ?_) re.simd_units (fun i hi n hn => ?_) serialized hs
  · simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.t0_serialize]
    exact t0_serialize_packed u s hs hu
  · have h := hre (8 * i + n) (by omega)
    simp only [coeffZ, lane, Std.Array.getElem!_Nat_eq,
      show (8 * i + n) / 8 = i by omega, show (8 * i + n) % 8 = n by omega] at h
    simpa only [Std.Array.getElem!_Nat_eq] using h

end Bridge.MlDsa
