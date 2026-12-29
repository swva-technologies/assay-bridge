module

public import Bridge.MlDsa.Serialize
public import Bridge.Refine.Checked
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
  have hr : r.length = 13 := by
    rw [r_post, serialized12_post, serialized11_post, serialized10_post, serialized9_post,
      serialized8_post, serialized7_post, serialized6_post, serialized5_post, serialized4_post, serialized3_post, serialized2_post, serialized1_post]
    simp only [Slice.set_length]; omega
  refine ⟨hr, [coefficient0, coefficient1, coefficient2, coefficient3, coefficient4, coefficient5,
    coefficient6, coefficient7], rfl, fun n hn => ?_, fun k hk t ht => ?_⟩
  · interval_cases n <;> simp_all [getElem!_pos]
  · have hk' : k < 13 := by rw [← hr]; exact hk
    rw [← Slice.getElem!_Nat_eq]
    rw [r_post, serialized12_post, serialized11_post, serialized10_post, serialized9_post,
      serialized8_post, serialized7_post, serialized6_post, serialized5_post, serialized4_post,
      serialized3_post, serialized2_post, serialized1_post]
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
      interval_cases t <;> simp [IScalar.hcast_bv_eq, BitVec.getElem_signExtend,
        BitVec.getElem_sshiftRight,
        BitVec.getElem_shiftLeft, BitVec.getElem_or, i10_post1, i12_post1, i15_post1, i17_post1,
        i19_post1, i22_post1, i24_post1, i27_post1, i29_post1, i31_post1, i34_post1, i36_post1,
        i38_post1, i41_post1, i43_post1, i46_post1,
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

/-! ## `s1`, `s2`: the bits of `η - s` -/

/-- **`η = 2` packing of a unit**: the numbers `2 - s`, three bits each. -/
theorem error_eta2_serialize_spec (u : SU) (out : Slice Std.U8) (hout : out.length = 3)
    (hu : ∀ n < 8, -2 ≤ (u.values.val[n]!).val ∧ (u.values.val[n]!).val ≤ 2) :
    simd.portable.encoding.error.serialize_when_eta_is_2 u out ⦃ r => r.length = 3 ∧ ∃ cs : List Std.I32,
      cs.length = 8 ∧ (∀ n < 8, (cs[n]!).val = 2 - (u.values.val[n]!).val) ∧
      ByteBits 3 cs r.val ⦄ := by
  unfold simd.portable.encoding.error.serialize_when_eta_is_2
  have hl : Slice.len out = 3#usize := by scalar_tac
  simp only [hl, massert, ↓reduceIte, bind_ok, lift,
    simd.portable.encoding.error.serialize_when_eta_is_2.ETA]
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
  have hr : r.length = 3 := by
    rw [r_post, serialized2_post, serialized1_post]; simp only [Slice.set_length]; omega
  refine ⟨hr, [i2, i4, i6, i8, i10, i12, i14, i16], rfl, fun n hn => ?_, fun k hk t ht => ?_⟩
  · interval_cases n <;> simp_all [getElem!_pos]
  have hk' : k < 3 := by rw [← hr]; exact hk
  have z0 := i32_bit_zero i2 3 (by rw [i2_post, i1_post]; omega)
    (by rw [i2_post, i1_post]; omega)
  have z1 := i32_bit_zero i4 3 (by rw [i4_post, i3_post]; omega)
    (by rw [i4_post, i3_post]; omega)
  have z2 := i32_bit_zero i6 3 (by rw [i6_post, i5_post]; omega)
    (by rw [i6_post, i5_post]; omega)
  have z3 := i32_bit_zero i8 3 (by rw [i8_post, i7_post]; omega)
    (by rw [i8_post, i7_post]; omega)
  have z4 := i32_bit_zero i10 3 (by rw [i10_post, i9_post]; omega)
    (by rw [i10_post, i9_post]; omega)
  have z5 := i32_bit_zero i12 3 (by rw [i12_post, i11_post]; omega)
    (by rw [i12_post, i11_post]; omega)
  have z6 := i32_bit_zero i14 3 (by rw [i14_post, i13_post]; omega)
    (by rw [i14_post, i13_post]; omega)
  rw [← Slice.getElem!_Nat_eq, r_post, serialized2_post, serialized1_post]
  interval_cases k <;>
  · repeat (first
      | (rw [Slice.getElem!_Nat_set_ne]; on_goal 2 => (simp; done))
      | (rw [Slice.getElem!_Nat_set_eq]; on_goal 2 => simp [hout]))
    interval_cases t <;> simp [IScalar.hcast_bv_eq, BitVec.getElem_signExtend,
      BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_or, i17_post1,
        i18_post1, i21_post1, i22_post1, i24_post1, i26_post1, i28_post1, i29_post1, i31_post1, z0,
        z1, z2, z3, z4, z5, z6]

/-- One chunk of `η = 4` packing: two lanes into one byte. -/
theorem error_eta4_body (cs : List (Slice Std.I32)) (rem : Slice Std.I32) (j : Usize)
    (hj : j.val < cs.length) (hcs : cs.length ≤ Usize.max) (hcl : (cs[j.val]!).length = 2)
    (hc : ∀ n < 2, -4 ≤ ((cs[j.val]!).val[n]!).val ∧ ((cs[j.val]!).val[n]!).val ≤ 4)
    (ser : Slice Std.U8) (hs : ser.length = 4) (hj4 : j.val < 4) :
    simd.portable.encoding.error.serialize_when_eta_is_4_loop.body (chunkAt cs rem j) ser ⦃ r =>
      ∃ (j' : Usize) (s' : Slice Std.U8), j'.val = j.val + 1 ∧ r = cont (chunkAt cs rem j', s') ∧
      s'.length = 4 ∧ (∀ k < 4, (k < 1 * j.val ∨ 1 * j.val + 1 ≤ k) → s'.val[k]! = ser.val[k]!) ∧
      ∀ b < 1, ∀ t < 8, (s'.val[1 * j.val + b]!).bv.getLsbD t =
        (fun (x : Std.I32) (m : ℕ) => ((4 : ℤ) - x.val).toNat.testBit m) ((cs[j.val]!).val[(8 * b + t) / 4]!) ((8 * b + t) % 4) ⦄ := by
  generalize hc' : cs[j.val]! = c at hcl hc ⊢
  unfold simd.portable.encoding.error.serialize_when_eta_is_4_loop.body
  step with chunk_next_lt cs rem j hj hcs as ⟨o, it, j', hj', ho, hit⟩
  subst ho hit
  rw [hc']
  have hcv : c.val.length = 2 := hcl
  have h0 := hc 0 (by omega); have h1 := hc 1 (by omega)
  rw [getElem!_pos c.val 0 (by omega)] at h0
  rw [getElem!_pos c.val 1 (by omega)] at h1
  simp only [simd.portable.encoding.error.serialize_when_eta_is_4.ETA]
  step*
  have hsl : ser.val.length = 4 := hs
  refine ⟨j', _, hj', rfl, by simp_all, fun k hk hk' => ?_, fun b hb t ht => ?_⟩
  · rw [← Slice.getElem!_Nat_eq, ← Slice.getElem!_Nat_eq, s_post,
      Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]
  · obtain rfl : b = 0 := by omega
    have e0 : ∀ m, ((4 : ℤ) - (c.val[0]!).val).toNat.testBit m = i2.bv.getLsbD m := fun m => by
      rw [getElem!_pos c.val 0 (by omega), ← i1_post, ← i2_post, 
        i32_testBit _ (by rw [i2_post, i1_post]; omega)]
    have e1 : ∀ m, ((4 : ℤ) - (c.val[1]!).val).toNat.testBit m = i4.bv.getLsbD m := fun m => by
      rw [getElem!_pos c.val 1 (by omega), ← i3_post, ← i4_post, 
        i32_testBit _ (by rw [i4_post, i3_post]; omega)]
    have z0 := i32_bit_zero i2 4 (by rw [i2_post, i1_post]; omega) (by rw [i2_post, i1_post]; omega)
    rw [← Slice.getElem!_Nat_eq, s_post, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨by omega, by omega⟩]
    interval_cases t <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod,
      e0, e1] <;>
      simp [IScalar.hcast_bv_eq, BitVec.getElem_signExtend, BitVec.getElem_shiftLeft,
        BitVec.getElem_or, i5_post1, i6_post1,
        coefficient0_post, coefficient1_post, z0]
/-- **`η = 4` packing of a unit**: the numbers `4 - s`, four bits each. -/
theorem error_eta4_serialize_spec (u : SU) (out : Slice Std.U8) (hout : out.length = 4)
    (hu : ∀ n < 8, -4 ≤ (u.values.val[n]!).val ∧ (u.values.val[n]!).val ≤ 4) :
    simd.portable.encoding.error.serialize_when_eta_is_4 u out ⦃ r => r.length = 4 ∧
      ByteBitsF 4 (fun (x : Std.I32) (m : ℕ) => ((4 : ℤ) - x.val).toNat.testBit m) u.values.val r.val ⦄ := by
  unfold simd.portable.encoding.error.serialize_when_eta_is_4
    simd.portable.encoding.error.serialize_when_eta_is_4_loop
  simp only [bind_ok, lift]
  step with unit_chunks u 2#usize (by decide) as ⟨ce, hlen, hce⟩
  rw [enumerate_eq]
  simp only [bind_ok]
  have h4 : ce.chunks.length = 4 := hlen
  have e : u.values.val = (Std.Array.to_slice u.values).val := (Std.Array.val_to_slice _).symm
  rw [e]
  refine ser_chunks_spec _ _ (Std.Array.to_slice u.values) 2 1 4 4 (by decide) ce
    (fun j hj => by rw [hce j hj, e]) (by rw [h4]) ?_ ?_ out hout
  · intro j s hj hs
    have hcl : (ce.chunks[j.val]!).length = 2 := by
      simp only [Slice.length, hce j.val hj, List.length_take, List.length_drop]; simp; omega
    refine error_eta4_body ce.chunks ce.remainder j hj (by scalar_tac) hcl (fun n hn => ?_) s hs (by omega)
    rw [hce j.val hj, List.getElem!_take_of_lt _ _ _ hn, List.getElem!_drop]
    exact hu _ (by omega)
  · intro j s hj
    simp only [simd.portable.encoding.error.serialize_when_eta_is_4_loop.body]
    rw [chunk_next_ge _ _ _ (by omega)]
    simp

/-- **Packing a polynomial** with a unit packer that writes the numbers `g` gives its lanes: the
bytes hold the numbers `g` gives the coefficients. -/
theorem ser_poly_coeffs {body : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter SU) ×
      Slice Std.U8 → Result (ControlFlow (core.iter.adapters.enumerate.Enumerate
        (core.slice.iter.Iter SU) × Slice Std.U8) (Slice Std.U8))}
    (W : Usize) (w : ℕ) (hW : W.val = w) (hw0 : 0 < w) (f : SU → Slice Std.U8 → Result (Slice Std.U8))
    (hbody : body = fun x => serBody W f x.1 x.2) (g : ℤ → ℕ) (P : ℤ → Prop)
    (hf : ∀ u (s : Slice Std.U8), (∀ n < 8, P (u.values.val[n]!).val) → s.length = w →
      f u s ⦃ r => r.length = w ∧ PackedBits w (fun n => g (u.values.val[n]!).val) (r.val.map toUInt8) ⦄)
    (re : Units) (hre : ∀ n < 256, P (coeffZ re n)) (serialized : Slice Std.U8)
    (hs : serialized.length = 32 * w) :
    loop body (⟨⟨Std.Array.to_slice re, 0⟩, 0#usize⟩, serialized) ⦃ r =>
      r.length = 32 * w ∧ PackedBits w (fun n => g (coeffZ re n)) (r.val.map toUInt8) ⦄ := by
  have e : (fun n => g (coeffZ re n)) = fun n => g ((re[n / 8]!).values.val[n % 8]!).val := by
    funext n; simp only [coeffZ, lane, Std.Array.getElem!_Nat_eq]
  rw [e]
  refine ser_poly_spec' W w hW hw0 f hbody (fun u n => g (u.values.val[n]!).val)
    (fun u => ∀ n < 8, P (u.values.val[n]!).val) hf re (fun i hi n hn => ?_) serialized hs
  have h := hre (8 * i + n) (by omega)
  simp only [coeffZ, lane, Std.Array.getElem!_Nat_eq,
    show (8 * i + n) / 8 = i by omega, show (8 * i + n) % 8 = n by omega] at h
  simpa only [Std.Array.getElem!_Nat_eq] using h

/-- `η` as a number. -/
def etaInt : constants.Eta → ℤ
  | .Two => 2
  | .Four => 4

/-- The bits per coefficient of an `η`-packing. -/
def etaWidth : constants.Eta → ℕ
  | .Two => 3
  | .Four => 4

/-- `η` packing of a unit with lanes in `[-η, η]`, as numbers. -/
theorem error_serialize_packed (eta : constants.Eta) (u : SU) (out : Slice Std.U8)
    (hout : out.length = etaWidth eta)
    (hu : ∀ n < 8, -etaInt eta ≤ (u.values.val[n]!).val ∧ (u.values.val[n]!).val ≤ etaInt eta) :
    simd.portable.encoding.error.serialize eta u out ⦃ r => r.length = etaWidth eta ∧
      PackedBits (etaWidth eta) (fun n => (etaInt eta - (u.values.val[n]!).val).toNat)
        (r.val.map toUInt8) ⦄ := by
  cases eta
  · simp only [simd.portable.encoding.error.serialize]
    apply WP.spec_mono (error_eta2_serialize_spec u out hout hu)
    rintro r ⟨hl, cs, hcs, hv, hb⟩
    refine ⟨hl, PackedBits.congr (N := 8) (by decide) (by simp [hl, etaWidth]) (fun n hn => ?_)
      (packed_of_byteBits 3 cs r.val hb)⟩
    have e := hv n hn
    have h := hu n hn
    simp only [etaInt] at h ⊢
    rw [← i32_toNat_eq _ (by omega), e]
  · simp only [simd.portable.encoding.error.serialize]
    apply WP.spec_mono (error_eta4_serialize_spec u out hout hu)
    rintro r ⟨hl, hb⟩
    exact ⟨hl, packed_of_byteBitsF 4 (fun x => ((4 : ℤ) - x.val).toNat) _ _ hb⟩

/-- **`η` packing of a polynomial** with coefficients in `[-η, η]`: the numbers `η - s`. -/
theorem poly_error_serialize_spec (eta : constants.Eta) (re : Poly) (serialized : Slice Std.U8)
    (hs : serialized.length = 32 * etaWidth eta)
    (hre : ∀ n < 256, -etaInt eta ≤ coeffZ re.simd_units n ∧ coeffZ re.simd_units n ≤ etaInt eta) :
    encoding.error.serialize portableOps eta re serialized ⦃ r => r.length = 32 * etaWidth eta ∧
      PackedBits (etaWidth eta) (fun n => (etaInt eta - coeffZ re.simd_units n).toNat)
        (r.val.map toUInt8) ⦄ := by
  unfold encoding.error.serialize encoding.error.serialize_loop
  simp only [lift, bind_ok, core.slice.Slice.iter, enumerate_eq]
  cases eta <;> simp only [encoding.error.chunk_size, bind_ok]
  · refine ser_poly_coeffs 3#usize _ (by simp [etaWidth]) (by decide)
      (fun u s => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.error_serialize constants.Eta.Two u s)
      (by
        funext x
        unfold encoding.error.serialize_loop.body serBody
        congr 1
        funext y
        rcases y with ⟨_ | ⟨i, u⟩, it⟩
        · rfl
        · rfl)
      (fun z => (etaInt constants.Eta.Two - z).toNat) (fun z => -etaInt constants.Eta.Two ≤ z ∧ z ≤ etaInt constants.Eta.Two)
      (fun u s hu hs => error_serialize_packed constants.Eta.Two u s hs hu) re.simd_units hre serialized hs
  · refine ser_poly_coeffs 4#usize _ (by simp [etaWidth]) (by decide)
      (fun u s => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.error_serialize constants.Eta.Four u s)
      (by
        funext x
        unfold encoding.error.serialize_loop.body serBody
        congr 1
        funext y
        rcases y with ⟨_ | ⟨i, u⟩, it⟩
        · rfl
        · rfl)
      (fun z => (etaInt constants.Eta.Four - z).toNat) (fun z => -etaInt constants.Eta.Four ≤ z ∧ z ≤ etaInt constants.Eta.Four)
      (fun u s hu hs => error_serialize_packed constants.Eta.Four u s hs hu) re.simd_units hre serialized hs

/-! ## `z`: the bits of `γ₁ - z` -/

/-- The constant `2^17`. -/
theorem gamma1_17_eq : simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_17.GAMMA1 =
    ok 131072#i32 := by
  unfold simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_17.GAMMA1; rfl

set_option maxHeartbeats 2000000 in
/-- One chunk of `γ₁ = 2^17` packing: four lanes into nine bytes. -/
theorem gamma1_17_body (cs : List (Slice Std.I32)) (rem : Slice Std.I32) (j : Usize)
    (hj : j.val < cs.length) (hcs : cs.length ≤ Usize.max) (hcl : (cs[j.val]!).length = 4)
    (hc : ∀ n < 4, -2 ^ 17 < ((cs[j.val]!).val[n]!).val ∧ ((cs[j.val]!).val[n]!).val ≤ 2 ^ 17)
    (ser : Slice Std.U8) (hs : ser.length = 18) (hj2 : j.val < 2) :
    simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_17_loop.body (chunkAt cs rem j) ser ⦃ r =>
      ∃ (j' : Usize) (s' : Slice Std.U8), j'.val = j.val + 1 ∧ r = cont (chunkAt cs rem j', s') ∧
      s'.length = 18 ∧ (∀ k < 18, (k < 9 * j.val ∨ 9 * j.val + 9 ≤ k) → s'.val[k]! = ser.val[k]!) ∧
      ∀ b < 9, ∀ t < 8, (s'.val[9 * j.val + b]!).bv.getLsbD t =
        (fun (x : Std.I32) (m : ℕ) => ((2 ^ 17 : ℤ) - x.val).toNat.testBit m)
          ((cs[j.val]!).val[(8 * b + t) / 18]!) ((8 * b + t) % 18) ⦄ := by
  generalize hc' : cs[j.val]! = c at hcl hc ⊢
  unfold simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_17_loop.body
  step with chunk_next_lt cs rem j hj hcs as ⟨o, it, j', hj', ho, hit⟩
  subst ho hit
  rw [hc']
  have hcv : c.val.length = 4 := hcl
  have h0 := hc 0 (by omega); have h1 := hc 1 (by omega)
  have h2 := hc 2 (by omega); have h3 := hc 3 (by omega)
  rw [getElem!_pos c.val 0 (by omega)] at h0
  rw [getElem!_pos c.val 1 (by omega)] at h1
  rw [getElem!_pos c.val 2 (by omega)] at h2
  rw [getElem!_pos c.val 3 (by omega)] at h3
  have hsl : ser.val.length = 18 := hs
  simp only [gamma1_17_eq, bind_ok]
  step*
  all_goals try (simp_all only [Slice.set_length]; scalar_tac)
  have r17 : i17 = i13 := by
    rw [i17_post]; simp only [serialized3_post]; simp [Slice.set_val_eq, i12_post, i16_post]
  have r28 : i28 = i24 := by
    rw [i28_post]; simp only [serialized6_post]; simp [Slice.set_val_eq, i23_post, i27_post]
  have r39 : i39 = i35 := by
    rw [i39_post]; simp only [serialized9_post]; simp [Slice.set_val_eq, i34_post, i38_post]
  rw [r17] at i18_post1
  rw [r28] at i29_post1
  rw [r39] at i40_post1
  have hlen : s.length = 18 := by
    rw [s_post, serialized11_post, serialized10_post, serialized9_post, serialized8_post, serialized7_post, serialized6_post, serialized5_post, serialized4_post, serialized3_post, serialized2_post, serialized1_post]; simp only [Slice.set_length]; exact hs
  refine ⟨j', _, hj', rfl, hlen, fun k hk hk' => ?_, fun b hb t ht => ?_⟩
  · rw [← Slice.getElem!_Nat_eq, ← Slice.getElem!_Nat_eq, s_post, serialized11_post, serialized10_post, serialized9_post, serialized8_post, serialized7_post, serialized6_post, serialized5_post, serialized4_post, serialized3_post, serialized2_post, serialized1_post]
    repeat rw [Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]
  · have e0 : ∀ m, ((2 ^ 17 : ℤ) - (c.val[0]!).val).toNat.testBit m = coefficient0.bv.getLsbD m :=
      fun m => by
        rw [getElem!_pos c.val 0 (by omega), ← i1_post, show (2 ^ 17 : ℤ) = 131072 by norm_num,
          ← coefficient0_post,
          i32_testBit _ (by rw [coefficient0_post, i1_post]; omega)]
    have e1 : ∀ m, ((2 ^ 17 : ℤ) - (c.val[1]!).val).toNat.testBit m = coefficient1.bv.getLsbD m :=
      fun m => by
        rw [getElem!_pos c.val 1 (by omega), ← i3_post, show (2 ^ 17 : ℤ) = 131072 by norm_num,
          ← coefficient1_post,
          i32_testBit _ (by rw [coefficient1_post, i3_post]; omega)]
    have e2 : ∀ m, ((2 ^ 17 : ℤ) - (c.val[2]!).val).toNat.testBit m = coefficient2.bv.getLsbD m :=
      fun m => by
        rw [getElem!_pos c.val 2 (by omega), ← i4_post, show (2 ^ 17 : ℤ) = 131072 by norm_num,
          ← coefficient2_post,
          i32_testBit _ (by rw [coefficient2_post, i4_post]; omega)]
    have e3 : ∀ m, ((2 ^ 17 : ℤ) - (c.val[3]!).val).toNat.testBit m = coefficient3.bv.getLsbD m :=
      fun m => by
        rw [getElem!_pos c.val 3 (by omega), ← i5_post, show (2 ^ 17 : ℤ) = 131072 by norm_num,
          ← coefficient3_post,
          i32_testBit _ (by rw [coefficient3_post, i5_post]; omega)]
    have z0 := i32_bit_zero coefficient0 18 (by rw [coefficient0_post, i1_post]; omega)
      (by rw [coefficient0_post, i1_post]; omega)
    have z1 := i32_bit_zero coefficient1 18 (by rw [coefficient1_post, i3_post]; omega)
      (by rw [coefficient1_post, i3_post]; omega)
    have z2 := i32_bit_zero coefficient2 18 (by rw [coefficient2_post, i4_post]; omega)
      (by rw [coefficient2_post, i4_post]; omega)
    rw [← Slice.getElem!_Nat_eq, s_post, serialized11_post, serialized10_post, serialized9_post, serialized8_post, serialized7_post, serialized6_post, serialized5_post, serialized4_post, serialized3_post, serialized2_post, serialized1_post]
    interval_cases b <;>
    · repeat (first
        | rw [Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]
        | rw [Slice.getElem!_Nat_set_eq _ _ _ _
          ⟨by omega, by first | omega | (simp only [Slice.set_length]; omega)⟩])
      interval_cases t <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod,
        e0, e1, e2, e3] <;>
        simp [IScalar.hcast_bv_eq, BitVec.getElem_signExtend, BitVec.getElem_sshiftRight,
          BitVec.getElem_shiftLeft, BitVec.getElem_or, i7_post, i10_post, i13_post, i15_post, i18_post1,
          i21_post, i24_post, i26_post, i29_post1, i32_post, i35_post, i37_post, i40_post1, i43_post,
          i46_post, i8_post1, i11_post1, i14_post1, i19_post1, i22_post1, i25_post1, i30_post1, i33_post1, i36_post1, i41_post1, i44_post1, z0, z1, z2]

/-- The constant `2^19`. -/
theorem gamma1_19_eq : simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_19.GAMMA1 =
    ok 524288#i32 := by
  unfold simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_19.GAMMA1; rfl

set_option maxHeartbeats 2000000 in
/-- One chunk of `γ₁ = 2^19` packing: two lanes into five bytes. -/
theorem gamma1_19_body (cs : List (Slice Std.I32)) (rem : Slice Std.I32) (j : Usize)
    (hj : j.val < cs.length) (hcs : cs.length ≤ Usize.max) (hcl : (cs[j.val]!).length = 2)
    (hc : ∀ n < 2, -2 ^ 19 < ((cs[j.val]!).val[n]!).val ∧ ((cs[j.val]!).val[n]!).val ≤ 2 ^ 19)
    (ser : Slice Std.U8) (hs : ser.length = 20) (hj4 : j.val < 4) :
    simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_19_loop.body (chunkAt cs rem j) ser ⦃ r =>
      ∃ (j' : Usize) (s' : Slice Std.U8), j'.val = j.val + 1 ∧ r = cont (chunkAt cs rem j', s') ∧
      s'.length = 20 ∧ (∀ k < 20, (k < 5 * j.val ∨ 5 * j.val + 5 ≤ k) → s'.val[k]! = ser.val[k]!) ∧
      ∀ b < 5, ∀ t < 8, (s'.val[5 * j.val + b]!).bv.getLsbD t =
        (fun (x : Std.I32) (m : ℕ) => ((2 ^ 19 : ℤ) - x.val).toNat.testBit m)
          ((cs[j.val]!).val[(8 * b + t) / 20]!) ((8 * b + t) % 20) ⦄ := by
  generalize hc' : cs[j.val]! = c at hcl hc ⊢
  unfold simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_19_loop.body
  step with chunk_next_lt cs rem j hj hcs as ⟨o, it, j', hj', ho, hit⟩
  subst ho hit
  rw [hc']
  have hcv : c.val.length = 2 := hcl
  have h0 := hc 0 (by omega); have h1 := hc 1 (by omega)
  rw [getElem!_pos c.val 0 (by omega)] at h0
  rw [getElem!_pos c.val 1 (by omega)] at h1
  have hsl : ser.val.length = 20 := hs
  simp only [gamma1_19_eq, bind_ok]
  step*
  all_goals try (simp_all only [Slice.set_length]; scalar_tac)
  have r15 : i15 = i11 := by
    rw [i15_post]; simp only [serialized3_post]; simp [Slice.set_val_eq, i10_post, i14_post]
  rw [r15] at i16_post1
  have hlen : s.length = 20 := by
    rw [s_post, serialized5_post, serialized4_post, serialized3_post, serialized2_post, serialized1_post]; simp only [Slice.set_length]; exact hs
  refine ⟨j', _, hj', rfl, hlen, fun k hk hk' => ?_, fun b hb t ht => ?_⟩
  · rw [← Slice.getElem!_Nat_eq, ← Slice.getElem!_Nat_eq, s_post, serialized5_post, serialized4_post, serialized3_post, serialized2_post, serialized1_post]
    repeat rw [Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]
  · have e0 : ∀ m, ((2 ^ 19 : ℤ) - (c.val[0]!).val).toNat.testBit m = coefficient0.bv.getLsbD m :=
      fun m => by
        rw [getElem!_pos c.val 0 (by omega), ← i1_post, show (2 ^ 19 : ℤ) = 524288 by norm_num,
          ← coefficient0_post, i32_testBit _ (by rw [coefficient0_post, i1_post]; omega)]
    have e1 : ∀ m, ((2 ^ 19 : ℤ) - (c.val[1]!).val).toNat.testBit m = coefficient1.bv.getLsbD m :=
      fun m => by
        rw [getElem!_pos c.val 1 (by omega), ← i3_post, show (2 ^ 19 : ℤ) = 524288 by norm_num,
          ← coefficient1_post, i32_testBit _ (by rw [coefficient1_post, i3_post]; omega)]
    have z0 := i32_bit_zero coefficient0 20 (by rw [coefficient0_post, i1_post]; omega)
      (by rw [coefficient0_post, i1_post]; omega)
    rw [← Slice.getElem!_Nat_eq, s_post, serialized5_post, serialized4_post, serialized3_post, serialized2_post, serialized1_post]
    interval_cases b <;>
    · repeat (first
        | rw [Slice.getElem!_Nat_set_ne _ _ _ _ (by omega)]
        | rw [Slice.getElem!_Nat_set_eq _ _ _ _
          ⟨by omega, by first | omega | (simp only [Slice.set_length]; omega)⟩])
      interval_cases t <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod,
        e0, e1] <;>
        simp [IScalar.hcast_bv_eq, BitVec.getElem_signExtend, BitVec.getElem_sshiftRight,
          BitVec.getElem_shiftLeft, BitVec.getElem_or, i5_post, i8_post, i11_post, i13_post, i16_post1,
          i19_post, i22_post, i6_post1, i9_post1, i12_post1, i17_post1, i20_post1, z0]
/-- **`γ₁ = 2^17` packing of a unit**: the numbers `2^17 - z`, 18 bits each. -/
theorem gamma1_17_serialize_spec (u : SU) (out : Slice Std.U8) (hout : out.length = 18)
    (hu : ∀ n < 8, -2 ^ 17 < (u.values.val[n]!).val ∧ (u.values.val[n]!).val ≤ 2 ^ 17) :
    simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_17 u out ⦃ r => r.length = 18 ∧
      ByteBitsF 18 (fun (x : Std.I32) (m : ℕ) => ((2 ^ 17 : ℤ) - x.val).toNat.testBit m)
        u.values.val r.val ⦄ := by
  unfold simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_17
    simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_17_loop
  simp only [bind_ok, lift]
  step with unit_chunks u 4#usize (by decide) as ⟨ce, hlen, hce⟩
  rw [enumerate_eq]
  simp only [bind_ok]
  have h2 : ce.chunks.length = 2 := hlen
  have e : u.values.val = (Std.Array.to_slice u.values).val := (Std.Array.val_to_slice _).symm
  rw [e]
  refine ser_chunks_spec _ _ (Std.Array.to_slice u.values) 4 9 18 18 (by decide) ce
    (fun j hj => by rw [hce j hj, e]) (by rw [h2]) ?_ ?_ out hout
  · intro j s hj hs
    have hcl : (ce.chunks[j.val]!).length = 4 := by
      simp only [Slice.length, hce j.val hj, List.length_take, List.length_drop]; simp; omega
    refine gamma1_17_body ce.chunks ce.remainder j hj (by scalar_tac) hcl (fun n hn => ?_) s hs
      (by omega)
    rw [hce j.val hj, List.getElem!_take_of_lt _ _ _ hn, List.getElem!_drop]
    exact hu _ (by omega)
  · intro j s hj
    simp only [simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_17_loop.body]
    rw [chunk_next_ge _ _ _ (by omega)]
    simp

/-- **`γ₁ = 2^19` packing of a unit**: the numbers `2^19 - z`, 20 bits each. -/
theorem gamma1_19_serialize_spec (u : SU) (out : Slice Std.U8) (hout : out.length = 20)
    (hu : ∀ n < 8, -2 ^ 19 < (u.values.val[n]!).val ∧ (u.values.val[n]!).val ≤ 2 ^ 19) :
    simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_19 u out ⦃ r => r.length = 20 ∧
      ByteBitsF 20 (fun (x : Std.I32) (m : ℕ) => ((2 ^ 19 : ℤ) - x.val).toNat.testBit m)
        u.values.val r.val ⦄ := by
  unfold simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_19
    simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_19_loop
  simp only [bind_ok, lift]
  step with unit_chunks u 2#usize (by decide) as ⟨ce, hlen, hce⟩
  rw [enumerate_eq]
  simp only [bind_ok]
  have h4 : ce.chunks.length = 4 := hlen
  have e : u.values.val = (Std.Array.to_slice u.values).val := (Std.Array.val_to_slice _).symm
  rw [e]
  refine ser_chunks_spec _ _ (Std.Array.to_slice u.values) 2 5 20 20 (by decide) ce
    (fun j hj => by rw [hce j hj, e]) (by rw [h4]) ?_ ?_ out hout
  · intro j s hj hs
    have hcl : (ce.chunks[j.val]!).length = 2 := by
      simp only [Slice.length, hce j.val hj, List.length_take, List.length_drop]; simp; omega
    refine gamma1_19_body ce.chunks ce.remainder j hj (by scalar_tac) hcl (fun n hn => ?_) s hs
      (by omega)
    rw [hce j.val hj, List.getElem!_take_of_lt _ _ _ hn, List.getElem!_drop]
    exact hu _ (by omega)
  · intro j s hj
    simp only [simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_19_loop.body]
    rw [chunk_next_ge _ _ _ (by omega)]
    simp

/-- `γ₁` packing of a unit with lanes in `(-γ₁, γ₁]`, as numbers. -/
theorem gamma1_serialize_packed (ge : Usize) (hge : ge.val = 17 ∨ ge.val = 19) (u : SU)
    (out : Slice Std.U8) (hout : out.length = ge.val + 1)
    (hu : ∀ n < 8, -2 ^ ge.val < (u.values.val[n]!).val ∧ (u.values.val[n]!).val ≤ 2 ^ ge.val) :
    simd.portable.encoding.gamma1.serialize u out ge ⦃ r => r.length = ge.val + 1 ∧
      PackedBits (ge.val + 1) (fun n => (2 ^ ge.val - (u.values.val[n]!).val).toNat)
        (r.val.map toUInt8) ⦄ := by
  rcases hge with h | h
  · simp only [simd.portable.encoding.gamma1.serialize, h]
    rw [h] at hout hu
    apply WP.spec_mono (gamma1_17_serialize_spec u out hout hu)
    rintro r ⟨hl, hb⟩
    exact ⟨hl, packed_of_byteBitsF 18 (fun x => ((2 ^ 17 : ℤ) - x.val).toNat) _ _ hb⟩
  · simp only [simd.portable.encoding.gamma1.serialize, h]
    rw [h] at hout hu
    apply WP.spec_mono (gamma1_19_serialize_spec u out hout hu)
    rintro r ⟨hl, hb⟩
    exact ⟨hl, packed_of_byteBitsF 20 (fun x => ((2 ^ 19 : ℤ) - x.val).toNat) _ _ hb⟩

/-- **`γ₁` packing of a polynomial** with coefficients in `(-γ₁, γ₁]`: the numbers `γ₁ - z`. -/
theorem poly_gamma1_serialize_spec (ge : Usize) (hge : ge.val = 17 ∨ ge.val = 19) (re : Poly)
    (serialized : Slice Std.U8) (hs : serialized.length = 32 * (ge.val + 1))
    (hre : ∀ n < 256, -2 ^ ge.val < coeffZ re.simd_units n ∧ coeffZ re.simd_units n ≤ 2 ^ ge.val) :
    encoding.gamma1.serialize portableOps re serialized ge ⦃ r => r.length = 32 * (ge.val + 1) ∧
      PackedBits (ge.val + 1) (fun n => (2 ^ ge.val - coeffZ re.simd_units n).toNat)
        (r.val.map toUInt8) ⦄ := by
  unfold encoding.gamma1.serialize encoding.gamma1.serialize_loop
  simp only [lift, bind_ok, core.slice.Slice.iter, enumerate_eq]
  have hge' : ge.val < 20 := by omega
  have hW : ge + 1#usize = ok (usz (ge.val + 1)) := by
    have e := usz_add_ok (a := ge.val) (b := 1) (by omega)
    rwa [usz_of_val, ← eq_usz (x := 1#usize) (by simp)] at e
  refine ser_poly_coeffs (usz (ge.val + 1)) _ (usz_val (by omega)) (by omega)
    (fun u s => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.gamma1_serialize
      u s ge)
    (by
      funext x
      unfold encoding.gamma1.serialize_loop.body serBody
      simp only [hW, bind_ok]
      congr 1
      funext y
      rcases y with ⟨_ | ⟨i, u⟩, it⟩
      · rfl
      · rfl)
    (fun z => (2 ^ ge.val - z).toNat) (fun z => -2 ^ ge.val < z ∧ z ≤ 2 ^ ge.val)
    (fun u s hu hs => gamma1_serialize_packed ge hge u s hs hu) re.simd_units hre serialized hs

/-! ## `w1`: the lanes' bits -/

/-- **Four-bit `w1` packing of a unit** (`γ₂ = (q - 1)/32`). -/
theorem commitment_serialize_4_spec (u : SU) (out : Slice Std.U8) (hout : out.length = 4)
    (hu : ∀ n < 8, 0 ≤ (u.values.val[n]!).val ∧ (u.values.val[n]!).val < 2 ^ 4) :
    simd.portable.encoding.commitment.serialize_4 u out ⦃ r => r.length = 4 ∧
      ByteBits 4 u.values.val r.val ⦄ := by
  unfold simd.portable.encoding.commitment.serialize_4
  simp only [bind_ok, lift]
  have hv : u.values.val.length = 8 := by simp
  step*
  all_goals try (simp_all only [Slice.set_length]; scalar_tac)
  have hr : r.length = 4 := by
    rw [r_post, serialized3_post, serialized2_post, serialized1_post]; simp only [Slice.set_length]; omega
  refine ⟨hr, fun k hk t ht => ?_⟩
  have hk' : k < 4 := by rw [← hr]; exact hk
  have g0 : u.values.val[0]! = i := by rw [getElem!_pos u.values.val 0 (by omega)]; exact i_post.symm
  have g1 : u.values.val[1]! = i1 := by rw [getElem!_pos u.values.val 1 (by omega)]; exact i1_post.symm
  have g2 : u.values.val[2]! = i2 := by rw [getElem!_pos u.values.val 2 (by omega)]; exact i2_post.symm
  have g3 : u.values.val[3]! = i3 := by rw [getElem!_pos u.values.val 3 (by omega)]; exact i3_post.symm
  have g4 : u.values.val[4]! = i4 := by rw [getElem!_pos u.values.val 4 (by omega)]; exact i4_post.symm
  have g5 : u.values.val[5]! = i5 := by rw [getElem!_pos u.values.val 5 (by omega)]; exact i5_post.symm
  have g6 : u.values.val[6]! = i6 := by rw [getElem!_pos u.values.val 6 (by omega)]; exact i6_post.symm
  have g7 : u.values.val[7]! = i7 := by rw [getElem!_pos u.values.val 7 (by omega)]; exact i7_post.symm
  have z0 := i32_bit_zero i 4 (by rw [← g0]; exact (hu 0 (by omega)).1) (by rw [← g0]; exact (hu 0 (by omega)).2)
  have z2 := i32_bit_zero i2 4 (by rw [← g2]; exact (hu 2 (by omega)).1) (by rw [← g2]; exact (hu 2 (by omega)).2)
  have z4 := i32_bit_zero i4 4 (by rw [← g4]; exact (hu 4 (by omega)).1) (by rw [← g4]; exact (hu 4 (by omega)).2)
  have z6 := i32_bit_zero i6 4 (by rw [← g6]; exact (hu 6 (by omega)).1) (by rw [← g6]; exact (hu 6 (by omega)).2)
  rw [← Slice.getElem!_Nat_eq, r_post, serialized3_post, serialized2_post, serialized1_post]
  interval_cases k <;>
  · repeat (first
      | (rw [Slice.getElem!_Nat_set_ne]; on_goal 2 => (simp; done))
      | (rw [Slice.getElem!_Nat_set_eq]; on_goal 2 => simp [hout]))
    interval_cases t <;> simp [IScalar.hcast_bv_eq, BitVec.getElem_signExtend,
      BitVec.getElem_shiftLeft, BitVec.getElem_or, ← i_post, ← i1_post, ← i2_post, ← i3_post,
      ← i4_post, ← i5_post, ← i6_post, ← i7_post, i8_post1, i9_post1, i10_post1, i11_post1,
      z0, z2, z4, z6]

set_option maxHeartbeats 1000000 in
/-- **Six-bit `w1` packing of a unit** (`γ₂ = (q - 1)/88`). -/
theorem commitment_serialize_6_spec (u : SU) (out : Slice Std.U8) (hout : out.length = 6)
    (hu : ∀ n < 8, 0 ≤ (u.values.val[n]!).val ∧ (u.values.val[n]!).val < 2 ^ 6) :
    simd.portable.encoding.commitment.serialize_6 u out ⦃ r => r.length = 6 ∧
      ByteBits 6 u.values.val r.val ⦄ := by
  unfold simd.portable.encoding.commitment.serialize_6
  simp only [bind_ok, lift]
  have hv : u.values.val.length = 8 := by simp
  step*
  all_goals try (simp_all only [Slice.set_length]; scalar_tac)
  have hr : r.length = 6 := by
    rw [r_post, serialized5_post, serialized4_post, serialized3_post, serialized2_post,
      serialized1_post]; simp only [Slice.set_length]; omega
  refine ⟨hr, fun k hk t ht => ?_⟩
  have hk' : k < 6 := by rw [← hr]; exact hk
  have z0 := i32_bit_zero i 6 (by rw [i_post]; rw [← getElem!_pos u.values.val 0 (by omega)]; exact (hu 0 (by omega)).1)
    (by rw [i_post]; rw [← getElem!_pos u.values.val 0 (by omega)]; exact (hu 0 (by omega)).2)
  have z1 := i32_bit_zero i1 6 (by rw [i1_post]; rw [← getElem!_pos u.values.val 1 (by omega)]; exact (hu 1 (by omega)).1)
    (by rw [i1_post]; rw [← getElem!_pos u.values.val 1 (by omega)]; exact (hu 1 (by omega)).2)
  have z2 := i32_bit_zero i2 6 (by rw [i2_post]; rw [← getElem!_pos u.values.val 2 (by omega)]; exact (hu 2 (by omega)).1)
    (by rw [i2_post]; rw [← getElem!_pos u.values.val 2 (by omega)]; exact (hu 2 (by omega)).2)
  have z4 := i32_bit_zero i4 6 (by rw [i4_post]; rw [← getElem!_pos u.values.val 4 (by omega)]; exact (hu 4 (by omega)).1)
    (by rw [i4_post]; rw [← getElem!_pos u.values.val 4 (by omega)]; exact (hu 4 (by omega)).2)
  have z5 := i32_bit_zero i5 6 (by rw [i5_post]; rw [← getElem!_pos u.values.val 5 (by omega)]; exact (hu 5 (by omega)).1)
    (by rw [i5_post]; rw [← getElem!_pos u.values.val 5 (by omega)]; exact (hu 5 (by omega)).2)
  have z6 := i32_bit_zero i6 6 (by rw [i6_post]; rw [← getElem!_pos u.values.val 6 (by omega)]; exact (hu 6 (by omega)).1)
    (by rw [i6_post]; rw [← getElem!_pos u.values.val 6 (by omega)]; exact (hu 6 (by omega)).2)
  rw [← Slice.getElem!_Nat_eq, r_post, serialized5_post, serialized4_post, serialized3_post,
    serialized2_post, serialized1_post]
  interval_cases k <;>
  · repeat (first
      | (rw [Slice.getElem!_Nat_set_ne]; on_goal 2 => (simp; done))
      | (rw [Slice.getElem!_Nat_set_eq]; on_goal 2 => simp [hout]))
    interval_cases t <;> simp [IScalar.hcast_bv_eq, BitVec.getElem_signExtend,
      BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight, BitVec.getElem_or, ← i_post, ← i1_post,
      ← i2_post, ← i3_post, ← i4_post, ← i5_post, ← i6_post, ← i7_post, i8_post1, i9_post1, i10_post1,
      i11_post1, i12_post1, i13_post1, i14_post1, i15_post1, i16_post1, i17_post1,
      z0, z1, z2, z4, z5, z6]

/-- `w1` packing of a unit with lanes in `[0, 2^w)`, as numbers. -/
theorem commitment_serialize_packed (w : ℕ) (hw : w = 4 ∨ w = 6) (u : SU) (out : Slice Std.U8)
    (hout : out.length = w) (hu : ∀ n < 8, 0 ≤ (u.values.val[n]!).val ∧ (u.values.val[n]!).val < 2 ^ w) :
    simd.portable.encoding.commitment.serialize u out ⦃ r => r.length = w ∧
      PackedBits w (fun n => (u.values.val[n]!).val.toNat) (r.val.map toUInt8) ⦄ := by
  have conv : ∀ r : Slice Std.U8, ByteBits w u.values.val r.val → r.length = w →
      PackedBits w (fun n => (u.values.val[n]!).val.toNat) (r.val.map toUInt8) := by
    intro r hb hl
    refine PackedBits.congr (N := 8) (by omega) (by simp [hl]) (fun n hn => ?_)
      (packed_of_byteBits w _ _ hb)
    rw [i32_toNat_eq _ (hu n hn).1]
  rcases hw with rfl | rfl
  · have hl : Slice.len out = 4#usize := by scalar_tac
    simp only [simd.portable.encoding.commitment.serialize, hl, lift]
    have hc : UScalar.cast .U8 (4#usize) = 4#u8 := by
      apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
    simp only [hc, bind_ok]
    split
    case h_2 _ h => exact absurd h (by decide)
    case h_3 _ h _ => exact absurd (by decide) h
    apply WP.spec_mono (commitment_serialize_4_spec u out hout hu)
    rintro r ⟨hl, hb⟩
    exact ⟨hl, conv r hb hl⟩
  · have hl : Slice.len out = 6#usize := by scalar_tac
    simp only [simd.portable.encoding.commitment.serialize, hl, lift]
    have hc : UScalar.cast .U8 (6#usize) = 6#u8 := by
      apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
    simp only [hc, bind_ok]
    split
    case h_1 _ h => exact absurd h (by decide)
    case h_3 _ _ h => exact absurd (by decide) h
    apply WP.spec_mono (commitment_serialize_6_spec u out hout hu)
    rintro r ⟨hl, hb⟩
    exact ⟨hl, conv r hb hl⟩

/-- **`w1` packing of a polynomial** with coefficients in `[0, 2^w)`, `w` bits each. -/
theorem poly_commitment_serialize_spec (w : ℕ) (hw : w = 4 ∨ w = 6) (re : Poly)
    (serialized : Slice Std.U8) (hs : serialized.length = 32 * w)
    (hre : ∀ n < 256, 0 ≤ coeffZ re.simd_units n ∧ coeffZ re.simd_units n < 2 ^ w) :
    encoding.commitment.serialize portableOps re serialized ⦃ r => r.length = 32 * w ∧
      PackedBits w (fun n => (coeffZ re.simd_units n).toNat) (r.val.map toUInt8) ⦄ := by
  unfold encoding.commitment.serialize encoding.commitment.serialize_loop
  simp only [lift, bind_ok, core.slice.Slice.iter, enumerate_eq]
  step as ⟨i1, hi1⟩
  step as ⟨W, hW⟩
  have hW' : W.val = w := by
    rw [hW, hi1]; simp only [Slice.len_val, hs]; omega
  exact ser_poly_coeffs W w hW' (by omega)
    (fun u s => simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.commitment_serialize
      u s)
    (by
      funext x
      unfold encoding.commitment.serialize_loop.body serBody
      congr 1
      funext y
      rcases y with ⟨_ | ⟨i, u⟩, it⟩
      · rfl
      · rfl)
    (fun z => z.toNat) (fun z => 0 ≤ z ∧ z < 2 ^ w)
    (fun u s hu hs => commitment_serialize_packed w hw u s hs hu) re.simd_units hre serialized hs

end Bridge.MlDsa
