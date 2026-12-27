module

public import Bridge.MlKem.Compress
public import Bridge.MlKem.Matrix
public import Bridge.Refine.Loop

/-!
# Serialization of polynomials in `libcrux-ml-kem`

The 16 vectors of a polynomial serialized one after the other, with or without compression, and
deserialized back, stated bit by bit: bit `j` of output byte `k` is bit `(8k + j) mod d` of
coefficient `⌊(8k + j) / d⌋`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlKem
open libcrux_ml_kem

/-- The bits of a nonnegative `i16` are those of its value. -/
theorem getLsbD_of_nonneg (x : Std.I16) (h : 0 ≤ x.val) (m : ℕ) :
    x.bv.getLsbD m = x.val.toNat.testBit m := by
  have e : x.val = x.bv.toInt := rfl
  have h' := h
  rw [e, BitVec.toInt_eq_toNat_cond] at h'
  rw [e, BitVec.toInt_eq_toNat_cond]
  by_cases hc : 2 * x.bv.toNat < 2 ^ 16
  · simp only [hc, ↓reduceIte, Int.toNat_natCast, BitVec.testBit_toNat]
  · simp only [hc, ↓reduceIte] at h'
    have := x.bv.isLt; omega

/-- An `i16` in `[0, 2^d)` has no bits from `d` on. -/
theorem lowBits_of_lt (x : Std.I16) (d : ℕ) (h0 : 0 ≤ x.val) (h : x.val < 2 ^ d) : LowBits x d := by
  intro k hk hdk
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_of_nonneg x h0]
  apply Nat.testBit_lt_two_pow
  have : x.val.toNat < 2 ^ d := by
    have e : ((2 : ℤ) ^ d) = ((2 ^ d : ℕ) : ℤ) := by push_cast; rfl
    omega
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (n := 2) (by decide) hdk)

/-- Reading back a list with a run of entries replaced. -/
theorem setSlice!_getElem! {α : Type} [Inhabited α] (l s : List α) (a k : ℕ)
    (hk : k < l.length) :
    (l.setSlice! a s)[k]! = if a ≤ k ∧ k < a + s.length then s[k - a]! else l[k]! := by
  simp only [List.getElem!_eq_getElem?_getD]
  split
  · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, hk⟩]
  · by_cases hka : k < a
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ hka]
    · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega)]

/-- Writing `B` bytes with the right bits after `B i` bytes with the right bits. -/
theorem write_bits (l bytes : List Std.U8) (B i : ℕ) (hlen : bytes.length = B)
    (hN : B * (i + 1) ≤ l.length) (bit : ℕ → ℕ → Bool)
    (hs : ∀ k < B * i, ∀ j < 8, l[k]!.bv.getLsbD j = bit k j)
    (hb : ∀ k < B, ∀ j < 8, bytes[k]!.bv.getLsbD j = bit (B * i + k) j) :
    ∀ k < B * (i + 1), ∀ j < 8, (l.setSlice! (B * i) bytes)[k]!.bv.getLsbD j = bit k j := by
  intro k hk j hj
  have hBi : B * (i + 1) = B * i + B := by ring
  rw [setSlice!_getElem! _ _ _ _ (by omega)]
  split
  · have := hb (k - B * i) (by omega) j hj
    rwa [show B * i + (k - B * i) = k by omega] at this
  · exact hs k (by omega) j hj

/-- Coefficient `n` of a polynomial as its representative in `[0, q)`. -/
def unsignedZ (re : Poly) (n : ℕ) : ℕ := (coeffZ re n % 3329).toNat

theorem unsignedZ_lt (re : Poly) (n : ℕ) : unsignedZ re n < 3329 := by
  unfold unsignedZ; omega

/-- The representatives of a vector, as `to_unsigned_representative` computes them, have the
values and bits of `unsignedZ`. -/
theorem unsigned_lane (re : Poly) (r : ℕ) (hr : r < 16) (hre : VBound re 3328) (c : PV)
    (hc : ∀ j < 16, (c.elements[j]!).val = if (re.coefficients[r]!.elements[j]!).val < 0 then
      (re.coefficients[r]!.elements[j]!).val + 3329 else (re.coefficients[r]!.elements[j]!).val)
    (l : ℕ) (hl : l < 16) :
    0 ≤ (c.elements[l]!).val ∧ (c.elements[l]!).val < 3329 ∧
      (c.elements[l]!).val.toNat = unsignedZ re (16 * r + l) := by
  have hb := hre r hr l hl
  have e1 : (16 * r + l) / 16 = r := by omega
  have e2 : (16 * r + l) % 16 = l := by omega
  simp only [vecZ, laneZ] at hb
  rw [hc l hl]
  simp only [unsignedZ, coeffZ, laneZ, e1, e2]
  split <;> omega

/-- **`serialize_uncompressed_ring_element`** writes the 12 bits of each coefficient's
representative in `[0, q)`, the bits of coefficient `n` from bit `12n` on. -/
theorem serialize_uncompressed_ring_element_spec (re : Poly) (hre : VBound re 3328) :
    serialize.serialize_uncompressed_ring_element portableOps re ⦃ r => ∀ k < 384, ∀ j < 8,
      r.val[k]!.bv.getLsbD j = (unsignedZ re ((8 * k + j) / 12)).testBit ((8 * k + j) % 12) ⦄ := by
  unfold serialize.serialize_uncompressed_ring_element serialize.serialize_uncompressed_ring_element_loop
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  apply range_loop_spec _ 16#usize (fun i s => ∀ k < 24 * i, ∀ j < 8,
    s.val[k]!.bv.getLsbD j = (unsignedZ re ((8 * k + j) / 12)).testBit ((8 * k + j) % 12))
  · intro i s hi hinv
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [serialize.serialize_uncompressed_ring_element_loop.body, hn,
      serialize.to_unsigned_field_modulus,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.to_unsigned_representative,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.serialize_12,
      vector.portable.serialize_12, Array.Insts.Libcrux_secretsTraitsDeclassifyArray.declassify,
      bind_ok]
    have hi16 : i.val < 16 := by simpa using hi
    step as ⟨t, ht⟩
    have e0 : t = re.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi16)]
    step with to_unsigned_representative_spec as ⟨c, hc⟩
    rw [e0] at hc
    have hu := unsigned_lane re i.val hi16 hre c hc
    step with serialize_12_spec c (fun l hl => lowBits_of_lt _ _ (hu l hl).1
      (lt_of_lt_of_le (hu l hl).2.1 (by norm_num))) as ⟨b, hb⟩
    step*
    refine ⟨i', index_mut_back s2, hi', ?_, rfl⟩
    rw [s_post2, s2_post, s1_post, i1_post]
    apply write_bits _ _ 24 i.val (by simp) (by simp; omega) _ hinv
    intro k hk j hj
    have hl : (8 * k + j) / 12 < 16 := by omega
    rw [Array.val_to_slice, ← Array.getElem!_Nat_eq, hb k hk j hj,
      getLsbD_of_nonneg _ (hu _ hl).1, (hu _ hl).2.2,
      show (8 * (24 * i.val + k) + j) / 12 = 16 * i.val + (8 * k + j) / 12 by omega,
      show (8 * (24 * i.val + k) + j) % 12 = (8 * k + j) % 12 by omega]
  · intro i s hi hinv
    have hb : serialize.serialize_uncompressed_ring_element_loop.body portableOps re
        ⟨i, 16#usize⟩ s = ok (done s) := by
      simp [serialize.serialize_uncompressed_ring_element_loop.body,
        Bridge.Refine.next_of_not_lt i 16#usize (by simp at hi ⊢; omega)]
    rw [hb, WP.spec_ok]
    exact ⟨s, rfl, fun k hk j hj => hinv k (by have : (16#usize).val = 16 := rfl; omega) j hj⟩
  · scalar_tac
  · intro k hk; simp at hk

theorem compressNat_lt (d x : ℕ) : compressNat d x < 2 ^ d :=
  Nat.mod_lt _ (by positivity)

/-- The compressed representatives of a vector. -/
theorem compressed_lane (re : Poly) (r : ℕ) (hr : r < 16) (hre : VBound re 3328) (c y : PV)
    (hc : ∀ j < 16, (c.elements[j]!).val = if (re.coefficients[r]!.elements[j]!).val < 0 then
      (re.coefficients[r]!.elements[j]!).val + 3329 else (re.coefficients[r]!.elements[j]!).val)
    (d : ℕ) (hy : ∀ j < 16, (y.elements[j]!).val = (compressNat d (c.elements[j]!).val.toNat : ℤ))
    (l : ℕ) (hl : l < 16) :
    0 ≤ (y.elements[l]!).val ∧ (y.elements[l]!).val < 2 ^ d ∧
      (y.elements[l]!).val.toNat = compressNat d (unsignedZ re (16 * r + l)) := by
  have hu := unsigned_lane re r hr hre c hc l hl
  rw [hy l hl, hu.2.2]
  have := compressNat_lt d (unsignedZ re (16 * r + l))
  refine ⟨by positivity, by exact_mod_cast this, by simp⟩

/-- The compressed coefficient `n`, `Compress_d` of its representative in `[0, q)`. -/
def compressedZ (d : ℕ) (re : Poly) (n : ℕ) : ℕ := compressNat d (unsignedZ re n)

/-- **`compress_then_serialize_10`** writes the 10 bits of each compressed coefficient. -/
theorem compress_then_serialize_10_spec (OUT_LEN : Usize) (hOUT : OUT_LEN.val = 320) (re : Poly)
    (hre : VBound re 3328) :
    serialize.compress_then_serialize_10 OUT_LEN portableOps re ⦃ r => ∀ k < 320, ∀ j < 8,
      r.val[k]!.bv.getLsbD j = (compressedZ 10 re ((8 * k + j) / 10)).testBit ((8 * k + j) % 10) ⦄ := by
  unfold serialize.compress_then_serialize_10 serialize.compress_then_serialize_10_loop
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  apply range_loop_spec _ 16#usize (fun i s => ∀ k < 20 * i, ∀ j < 8,
    s.val[k]!.bv.getLsbD j = (compressedZ 10 re ((8 * k + j) / 10)).testBit ((8 * k + j) % 10))
  · intro i s hi hinv
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [serialize.compress_then_serialize_10_loop.body, hn,
      serialize.to_unsigned_field_modulus,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.to_unsigned_representative,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.compress,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.serialize_10,
      vector.portable.serialize_10, Array.Insts.Libcrux_secretsTraitsDeclassifyArray.declassify,
      bind_ok]
    have hi16 : i.val < 16 := by simpa using hi
    step as ⟨t, ht⟩
    have e0 : t = re.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi16)]
    step with to_unsigned_representative_spec as ⟨c, hc⟩
    rw [e0] at hc
    have hu := unsigned_lane re i.val hi16 hre c hc
    step with compress_vec_spec 10#i32 (by decide) (by decide) c
      (fun l hl => ⟨(hu l hl).1, (hu l hl).2.1⟩) as ⟨y, hy⟩
    have hw := compressed_lane re i.val hi16 hre c y hc 10 hy
    step with serialize_10_spec y (fun l hl => lowBits_of_lt _ _ (hw l hl).1 (hw l hl).2.1)
      as ⟨b, hb⟩
    step*
    refine ⟨i', index_mut_back s2, hi', ?_, rfl⟩
    rw [s_post2, s2_post, s1_post, i1_post]
    apply write_bits _ _ 20 i.val (by simp) (by simp; omega) _ hinv
    intro k hk j hj
    have hl : (8 * k + j) / 10 < 16 := by omega
    rw [Array.val_to_slice, ← Array.getElem!_Nat_eq, hb k hk j hj,
      getLsbD_of_nonneg _ (hw _ hl).1, (hw _ hl).2.2,
      show (8 * (20 * i.val + k) + j) / 10 = 16 * i.val + (8 * k + j) / 10 by omega,
      show (8 * (20 * i.val + k) + j) % 10 = (8 * k + j) % 10 by omega]
    rfl
  · intro i s hi hinv
    have hb : serialize.compress_then_serialize_10_loop.body portableOps re
        ⟨i, 16#usize⟩ s = ok (done s) := by
      simp [serialize.compress_then_serialize_10_loop.body,
        Bridge.Refine.next_of_not_lt i 16#usize (by simp at hi ⊢; omega)]
    rw [hb, WP.spec_ok]
    exact ⟨s, rfl, fun k hk j hj => hinv k (by have : (16#usize).val = 16 := rfl; omega) j hj⟩
  · scalar_tac
  · intro k hk; simp at hk

/-- **`compress_then_serialize_11`** writes the 11 bits of each compressed coefficient. -/
theorem compress_then_serialize_11_spec (OUT_LEN : Usize) (hOUT : OUT_LEN.val = 352) (re : Poly)
    (hre : VBound re 3328) :
    serialize.compress_then_serialize_11 OUT_LEN portableOps re ⦃ r => ∀ k < 352, ∀ j < 8,
      r.val[k]!.bv.getLsbD j = (compressedZ 11 re ((8 * k + j) / 11)).testBit ((8 * k + j) % 11) ⦄ := by
  unfold serialize.compress_then_serialize_11 serialize.compress_then_serialize_11_loop
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  apply range_loop_spec _ 16#usize (fun i s => ∀ k < 22 * i, ∀ j < 8,
    s.val[k]!.bv.getLsbD j = (compressedZ 11 re ((8 * k + j) / 11)).testBit ((8 * k + j) % 11))
  · intro i s hi hinv
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [serialize.compress_then_serialize_11_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.to_unsigned_representative,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.compress,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.serialize_11,
      vector.portable.serialize_11, Array.Insts.Libcrux_secretsTraitsDeclassifyArray.declassify,
      bind_ok]
    have hi16 : i.val < 16 := by simpa using hi
    step as ⟨t, ht⟩
    have e0 : t = re.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi16)]
    step with to_unsigned_representative_spec as ⟨c, hc⟩
    rw [e0] at hc
    have hu := unsigned_lane re i.val hi16 hre c hc
    step with compress_vec_spec 11#i32 (by decide) (by decide) c
      (fun l hl => ⟨(hu l hl).1, (hu l hl).2.1⟩) as ⟨y, hy⟩
    have hw := compressed_lane re i.val hi16 hre c y hc 11 hy
    step with serialize_11_spec y (fun l hl => lowBits_of_lt _ _ (hw l hl).1 (hw l hl).2.1)
      as ⟨b, hb⟩
    step*
    refine ⟨i', index_mut_back s2, hi', ?_, rfl⟩
    rw [s_post2, s2_post, s1_post, i1_post]
    apply write_bits _ _ 22 i.val (by simp) (by simp; omega) _ hinv
    intro k hk j hj
    have hl : (8 * k + j) / 11 < 16 := by omega
    rw [Array.val_to_slice, ← Array.getElem!_Nat_eq, hb k hk j hj,
      getLsbD_of_nonneg _ (hw _ hl).1, (hw _ hl).2.2,
      show (8 * (22 * i.val + k) + j) / 11 = 16 * i.val + (8 * k + j) / 11 by omega,
      show (8 * (22 * i.val + k) + j) % 11 = (8 * k + j) % 11 by omega]
    rfl
  · intro i s hi hinv
    have hb : serialize.compress_then_serialize_11_loop.body portableOps re
        ⟨i, 16#usize⟩ s = ok (done s) := by
      simp [serialize.compress_then_serialize_11_loop.body,
        Bridge.Refine.next_of_not_lt i 16#usize (by simp at hi ⊢; omega)]
    rw [hb, WP.spec_ok]
    exact ⟨s, rfl, fun k hk j hj => hinv k (by have : (16#usize).val = 16 := rfl; omega) j hj⟩
  · scalar_tac
  · intro k hk; simp at hk

/-- **`compress_then_serialize_4`** writes the 4 bits of each compressed coefficient. -/
theorem compress_then_serialize_4_spec (re : Poly) (hre : VBound re 3328) (out : Slice Std.U8)
    (hout : out.length = 128) :
    serialize.compress_then_serialize_4 portableOps re out ⦃ r => r.length = 128 ∧ ∀ k < 128, ∀ j < 8,
      r.val[k]!.bv.getLsbD j = (compressedZ 4 re ((8 * k + j) / 4)).testBit ((8 * k + j) % 4) ⦄ := by
  unfold serialize.compress_then_serialize_4 serialize.compress_then_serialize_4_loop
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  apply range_loop_spec _ 16#usize (fun i s => s.length = 128 ∧ ∀ k < 8 * i, ∀ j < 8,
    s.val[k]!.bv.getLsbD j = (compressedZ 4 re ((8 * k + j) / 4)).testBit ((8 * k + j) % 4))
  · rintro i s hi ⟨hlen, hinv⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [serialize.compress_then_serialize_4_loop.body, hn,
      serialize.to_unsigned_field_modulus,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.to_unsigned_representative,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.compress,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.serialize_4,
      vector.portable.serialize_4, Array.Insts.Libcrux_secretsTraitsDeclassifyArray.declassify,
      bind_ok]
    have hi16 : i.val < 16 := by simpa using hi
    step as ⟨t, ht⟩
    have e0 : t = re.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi16)]
    step with to_unsigned_representative_spec as ⟨c, hc⟩
    rw [e0] at hc
    have hu := unsigned_lane re i.val hi16 hre c hc
    step with compress_vec_spec 4#i32 (by decide) (by decide) c
      (fun l hl => ⟨(hu l hl).1, (hu l hl).2.1⟩) as ⟨y, hy⟩
    have hw := compressed_lane re i.val hi16 hre c y hc 4 hy
    step with serialize_4_spec y (fun l hl => lowBits_of_lt _ _ (hw l hl).1 (hw l hl).2.1)
      as ⟨b, hb⟩
    step*
    refine ⟨i', index_mut_back s2, hi', ?_, ?_, rfl⟩
    · rw [← hlen, s_post2]; exact Slice.setSlice!_length ..
    rw [s_post2, Slice.setSlice!_val, s2_post, s1_post, i1_post]
    apply write_bits _ _ 8 i.val (by simp) (by simp only [Slice.length] at hlen; omega) _ hinv
    intro k hk j hj
    have hl : (8 * k + j) / 4 < 16 := by omega
    rw [Array.val_to_slice, ← Array.getElem!_Nat_eq, hb k hk j hj,
      getLsbD_of_nonneg _ (hw _ hl).1, (hw _ hl).2.2,
      show (8 * (8 * i.val + k) + j) / 4 = 16 * i.val + (8 * k + j) / 4 by omega,
      show (8 * (8 * i.val + k) + j) % 4 = (8 * k + j) % 4 by omega]
    rfl
  · rintro i s hi ⟨hlen, hinv⟩
    have hb : serialize.compress_then_serialize_4_loop.body portableOps re
        ⟨i, 16#usize⟩ s = ok (done s) := by
      simp [serialize.compress_then_serialize_4_loop.body,
        Bridge.Refine.next_of_not_lt i 16#usize (by simp at hi ⊢; omega)]
    rw [hb, WP.spec_ok]
    exact ⟨s, rfl, hlen, fun k hk j hj => hinv k (by have : (16#usize).val = 16 := rfl; omega) j hj⟩
  · scalar_tac
  · exact ⟨hout, fun k hk => by simp at hk⟩

/-- **`compress_then_serialize_5`** writes the 5 bits of each compressed coefficient. -/
theorem compress_then_serialize_5_spec (re : Poly) (hre : VBound re 3328) (out : Slice Std.U8)
    (hout : out.length = 160) :
    serialize.compress_then_serialize_5 portableOps re out ⦃ r => r.length = 160 ∧ ∀ k < 160, ∀ j < 8,
      r.val[k]!.bv.getLsbD j = (compressedZ 5 re ((8 * k + j) / 5)).testBit ((8 * k + j) % 5) ⦄ := by
  unfold serialize.compress_then_serialize_5 serialize.compress_then_serialize_5_loop
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  apply range_loop_spec _ 16#usize (fun i s => s.length = 160 ∧ ∀ k < 10 * i, ∀ j < 8,
    s.val[k]!.bv.getLsbD j = (compressedZ 5 re ((8 * k + j) / 5)).testBit ((8 * k + j) % 5))
  · rintro i s hi ⟨hlen, hinv⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [serialize.compress_then_serialize_5_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.to_unsigned_representative,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.compress,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.serialize_5,
      vector.portable.serialize_5, Array.Insts.Libcrux_secretsTraitsDeclassifyArray.declassify,
      bind_ok]
    have hi16 : i.val < 16 := by simpa using hi
    step as ⟨t, ht⟩
    have e0 : t = re.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi16)]
    step with to_unsigned_representative_spec as ⟨c, hc⟩
    rw [e0] at hc
    have hu := unsigned_lane re i.val hi16 hre c hc
    step with compress_vec_spec 5#i32 (by decide) (by decide) c
      (fun l hl => ⟨(hu l hl).1, (hu l hl).2.1⟩) as ⟨y, hy⟩
    have hw := compressed_lane re i.val hi16 hre c y hc 5 hy
    step with serialize_5_spec y (fun l hl => lowBits_of_lt _ _ (hw l hl).1 (hw l hl).2.1)
      as ⟨b, hb⟩
    step*
    refine ⟨i', index_mut_back s2, hi', ?_, ?_, rfl⟩
    · rw [← hlen, s_post2]; exact Slice.setSlice!_length ..
    rw [s_post2, Slice.setSlice!_val, s2_post, s1_post, i1_post]
    apply write_bits _ _ 10 i.val (by simp) (by simp only [Slice.length] at hlen; omega) _ hinv
    intro k hk j hj
    have hl : (8 * k + j) / 5 < 16 := by omega
    rw [Array.val_to_slice, ← Array.getElem!_Nat_eq, hb k hk j hj,
      getLsbD_of_nonneg _ (hw _ hl).1, (hw _ hl).2.2,
      show (8 * (10 * i.val + k) + j) / 5 = 16 * i.val + (8 * k + j) / 5 by omega,
      show (8 * (10 * i.val + k) + j) % 5 = (8 * k + j) % 5 by omega]
    rfl
  · rintro i s hi ⟨hlen, hinv⟩
    have hb : serialize.compress_then_serialize_5_loop.body portableOps re
        ⟨i, 16#usize⟩ s = ok (done s) := by
      simp [serialize.compress_then_serialize_5_loop.body,
        Bridge.Refine.next_of_not_lt i 16#usize (by simp at hi ⊢; omega)]
    rw [hb, WP.spec_ok]
    exact ⟨s, rfl, hlen, fun k hk j hj => hinv k (by have : (16#usize).val = 16 := rfl; omega) j hj⟩
  · scalar_tac
  · exact ⟨hout, fun k hk => by simp at hk⟩

/-- **`compress_then_serialize_message`** writes the bit of each coefficient compressed to one
bit. -/
theorem compress_then_serialize_message_spec (re : Poly) (hre : VBound re 3328) :
    serialize.compress_then_serialize_message portableOps re ⦃ r => ∀ k < 32, ∀ j < 8,
      r.val[k]!.bv.getLsbD j = (compressedZ 1 re ((8 * k + j) / 1)).testBit ((8 * k + j) % 1) ⦄ := by
  unfold serialize.compress_then_serialize_message serialize.compress_then_serialize_message_loop
  apply range_loop_spec _ 16#usize (fun i s => ∀ k < 2 * i, ∀ j < 8,
    s.val[k]!.bv.getLsbD j = (compressedZ 1 re ((8 * k + j) / 1)).testBit ((8 * k + j) % 1))
  · intro i s hi hinv
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [serialize.compress_then_serialize_message_loop.body, hn,
      serialize.to_unsigned_field_modulus,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.to_unsigned_representative,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.compress_1,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.serialize_1,
      vector.portable.serialize_1, Array.Insts.Libcrux_secretsTraitsDeclassifyArray.declassify,
      bind_ok]
    have hi16 : i.val < 16 := by simpa using hi
    step as ⟨t, ht⟩
    have e0 : t = re.coefficients[i.val]! := by rw [ht, getElem!_eq_list _ _ (by simpa using hi16)]
    step with to_unsigned_representative_spec as ⟨c, hc⟩
    rw [e0] at hc
    have hu := unsigned_lane re i.val hi16 hre c hc
    step with compress_1_spec c (fun l hl => ⟨(hu l hl).1, (hu l hl).2.1⟩) as ⟨y, hy⟩
    have hw := compressed_lane re i.val hi16 hre c y hc 1 hy
    step with serialize_1_spec y (fun l hl => lowBits_of_lt _ _ (hw l hl).1 (hw l hl).2.1)
      as ⟨b, hb⟩
    step*
    refine ⟨i', index_mut_back s2, hi', ?_, rfl⟩
    rw [s_post2, s2_post, s1_post, i1_post]
    apply write_bits _ _ 2 i.val (by simp) (by simp; omega) _ hinv
    intro k hk j hj
    have hl : (8 * k + j) / 1 < 16 := by omega
    rw [Array.val_to_slice, ← Array.getElem!_Nat_eq, hb k hk j hj,
      getLsbD_of_nonneg _ (hw _ hl).1, (hw _ hl).2.2,
      show (8 * (2 * i.val + k) + j) / 1 = 16 * i.val + (8 * k + j) / 1 by omega,
      show (8 * (2 * i.val + k) + j) % 1 = (8 * k + j) % 1 by omega]
    rfl
  · intro i s hi hinv
    have hb : serialize.compress_then_serialize_message_loop.body portableOps re
        ⟨i, 16#usize⟩ s = ok (done s) := by
      simp [serialize.compress_then_serialize_message_loop.body,
        Bridge.Refine.next_of_not_lt i 16#usize (by simp at hi ⊢; omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨s, rfl, fun k hk j hj => hinv k (by have : (16#usize).val = 16 := rfl; omega) j hj⟩
  · scalar_tac
  · intro k hk; simp at hk

/-! ## Chunks of a slice -/

/-- The chunks of `List.toChunksExact`. -/
theorem toChunksExact_fst {α : Type} (n : ℕ) (hn : 0 < n) (l : List α) :
    (List.toChunksExact n hn l).1 = (List.range (l.length / n)).map fun j => (l.drop (n * j)).take n := by
  induction l using List.toChunksExact.induct n hn with
  | case1 l h =>
    rw [List.toChunksExact]; simp [h, Nat.div_eq_of_lt h]
  | case2 l h _ _ _ ih =>
    rw [List.toChunksExact]
    simp only [h, ↓reduceDIte]
    rw [ih]
    have hlen : l.length / n = (l.drop n).length / n + 1 := by
      rw [List.length_drop]
      have : l.length - n + n = l.length := by omega
      conv_lhs => rw [← this]
      rw [Nat.add_div_right _ hn]
    rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    simp only [List.drop_drop, List.map_inj_left, List.mem_range, Function.comp]
    intro a _
    rw [show n * (a + 1) = n + n * a by ring]

/-- The empty slice, as the default slice. -/
instance instInhabitedSlice {T : Type} : Inhabited (Slice T) := ⟨Slice.from [] (by simp)⟩

/-- `chunks_exact`: chunk `j` is the `B` entries from `Bj` on. -/
theorem chunks_exact_spec {T : Type} [Inhabited T] (s : Slice T) (B : Usize) (hB : 0 < B.val) :
    core.slice.Slice.chunks_exact s B ⦃ ce => ce.chunks.length = s.length / B.val ∧
      ∀ j < ce.chunks.length, (ce.chunks[j]!).val = (s.val.drop (B.val * j)).take B.val ⦄ := by
  simp only [core.slice.Slice.chunks_exact, hB, ↓reduceDIte, WP.spec_ok]
  have e := toChunksExact_fst B.val hB s.val
  refine ⟨by simp [e, Slice.length], fun j hj => ?_⟩
  have hj' : j < s.length / B.val := by simpa [e, Slice.length] using hj
  rw [getElem!_pos _ j hj]
  simp [e]

/-- The enumeration of the chunks `cs` at position `j`. -/
abbrev chunkAt {T : Type} (cs : List (Slice T)) (rem : Slice T) (j : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact T) := ⟨⟨cs.drop j.val, rem⟩, j⟩

theorem chunk_next_lt {T : Type} [Inhabited T] (cs : List (Slice T)) (rem : Slice T) (j : Usize)
    (hj : j.val < cs.length) (hcs : cs.length ≤ Usize.max) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorChunksExact T) (chunkAt cs rem j) ⦃ o it =>
      ∃ j' : Usize, j'.val = j.val + 1 ∧ o = some (j, cs[j.val]!) ∧ it = chunkAt cs rem j' ⦄ := by
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorChunksExact.next, chunkAt, List.drop_eq_getElem_cons hj, bind_ok]
  step*
  refine ⟨count', count'_post, ?_, ?_⟩
  · rw [getElem!_pos cs j.val hj]
  · simp [count'_post]

theorem chunk_next_ge {T : Type} (cs : List (Slice T)) (rem : Slice T) (j : Usize)
    (hj : cs.length ≤ j.val) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorChunksExact T) (chunkAt cs rem j) = ok (none, chunkAt cs rem j) := by
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorChunksExact.next, chunkAt, List.drop_eq_nil_of_le hj]

/-- **Loop rule for the enumeration of chunks, with an invariant.** -/
theorem chunk_loop_spec {T σ β : Type} [Inhabited T] (body : core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.ChunksExact T) × σ →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact T) × σ) β))
    (cs : List (Slice T)) (rem : Slice T) (Inv : ℕ → σ → Prop) (Post : β → Prop)
    (hstep : ∀ (j : Usize) (st : σ), j.val < cs.length → Inv j.val st →
      body (chunkAt cs rem j, st) ⦃ r => ∃ (j' : Usize) (st' : σ), j'.val = j.val + 1 ∧
        Inv (j.val + 1) st' ∧ r = ControlFlow.cont (chunkAt cs rem j', st') ⦄)
    (hdone : ∀ (j : Usize) (st : σ), j.val = cs.length → Inv cs.length st →
      body (chunkAt cs rem j, st) ⦃ r => ∃ b, r = ControlFlow.done b ∧ Post b ⦄)
    (st0 : σ) (h0 : Inv 0 st0) :
    loop body (⟨⟨cs, rem⟩, 0#usize⟩, st0) ⦃ Post ⦄ := by
  apply loop.spec_decr_nat (fun x => cs.length - x.1.count.val)
    (fun x => x.1 = chunkAt cs rem x.1.count ∧ x.1.count.val ≤ cs.length ∧ Inv x.1.count.val x.2)
  · rintro ⟨it, st⟩ ⟨hit, hj, hinv⟩
    dsimp only at hit hj hinv ⊢
    rw [hit]
    by_cases h : it.count.val < cs.length
    · apply WP.spec_mono (hstep it.count st h hinv)
      rintro r ⟨j', st', hj', hs', rfl⟩
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩ <;> simp only [hj'] <;> omega
    · have he : it.count.val = cs.length := by omega
      rw [he] at hinv
      apply WP.spec_mono (hdone it.count st he hinv)
      rintro r ⟨b, rfl, hb⟩
      exact hb
  · exact ⟨by simp [chunkAt], by simp, by simpa using h0⟩

/-! ## Deserialization -/

/-- `x` is the number in `[0, 2^d)` whose bits are bits `dn`, …, `dn + d - 1` of `b`. -/
def DecodedAt (d : ℕ) (b : List Std.U8) (n : ℕ) (x : ℤ) : Prop :=
  0 ≤ x ∧ x < 2 ^ d ∧ ∀ t < d, x.toNat.testBit t = b[(d * n + t) / 8]!.bv.getLsbD ((d * n + t) % 8)

/-- An `i16` with no bits from `d ≤ 15` on is the number of its low bits. -/
theorem lane_of_bits (x : Std.I16) (d : ℕ) (hd : d ≤ 15) (B : ℕ → Bool)
    (h : ∀ k < 16, x.bv.getLsbD k = if k < d then B k else false) :
    0 ≤ x.val ∧ x.val < 2 ^ d ∧ ∀ t < d, x.val.toNat.testBit t = B t := by
  have hmsb : x.bv.msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, h 15 (by omega)]; simp; omega
  have e : x.val = (x.bv.toNat : ℤ) := by
    show x.bv.toInt = _
    exact BitVec.toInt_eq_toNat_of_msb hmsb
  have hlt : x.bv.toNat < 2 ^ d := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    by_cases hk16 : k < 16
    · rw [BitVec.testBit_toNat, h k hk16]; simp; omega
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.bv.isLt
        (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
  refine ⟨by omega, by rw [e]; exact_mod_cast hlt, fun t ht => ?_⟩
  rw [e, Int.toNat_natCast, BitVec.testBit_toNat, h t (by omega)]
  simp [ht]

/-- **`deserialize_to_uncompressed_ring_element`** reads coefficient `n` from bits `12n`, …,
`12n + 11`. -/
theorem deserialize_to_uncompressed_ring_element_spec (b : Slice Std.U8) (hb : b.length = 384) :
    serialize.deserialize_to_uncompressed_ring_element portableOps b ⦃ re =>
      ∀ n < 256, DecodedAt 12 b.val n (coeffZ re n) ⦄ := by
  unfold serialize.deserialize_to_uncompressed_ring_element
    serialize.deserialize_to_uncompressed_ring_element_loop
  step with poly_zero_spec as ⟨re0, hre0⟩
  step with chunks_exact_spec b 24#usize (by decide) as ⟨ce, hlen, hce⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have h16 : ce.chunks.length = 16 := by rw [hlen, hb]
  refine chunk_loop_spec _ ce.chunks ce.remainder
    (fun j re => ∀ r < j, ∀ l < 16, DecodedAt 12 b.val (16 * r + l) (vecZ re r l)) _ ?_ ?_ re0
    (fun _ h => absurd h (Nat.not_lt_zero _))
  · intro j re hj hinv
    rw [h16] at hj
    simp only [serialize.deserialize_to_uncompressed_ring_element_loop.body]
    step with chunk_next_lt as ⟨o, it, j', hj', ho, hit⟩
    subst ho hit
    simp only [vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.deserialize_12,
      vector.portable.deserialize_12,
      SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
    have hc := hce j.val (by omega)
    step with deserialize_12_spec (ce.chunks[j.val]!) (by
      simp only [Slice.length, hc, List.length_take, List.length_drop]; simp [Slice.length] at hb; omega)
      as ⟨v, hv⟩
    step as ⟨a, ha⟩
    refine ⟨j', ⟨a⟩, hj', ?_, rfl⟩
    intro r hr l hl
    have hbl : b.val.length = 384 := hb
    have hc' : (ce.chunks[j.val]!).val = b.val.slice (24 * j.val) (24 * j.val + 24) := by
      rw [hc, List.slice, show 24 * j.val + 24 - 24 * j.val = 24 by omega]
    by_cases hrj : r = j.val
    · subst hrj
      have hj16 : j.val < 16 := hj
      obtain ⟨h1, h2, h3⟩ := lane_of_bits (v.elements[l]!) 12 (by norm_num) _ (hv l hl)
      have e : vecZ { coefficients := a } j.val l = (v.elements[l]!).val := by
        simp only [vecZ, laneZ, ha]
        rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj16⟩]
      rw [e]
      refine ⟨h1, h2, fun t ht => ?_⟩
      rw [h3 t ht, hc', List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
        show 24 * j.val + (12 * l + t) / 8 = (12 * (16 * j.val + l) + t) / 8 by omega,
        show (12 * l + t) % 8 = (12 * (16 * j.val + l) + t) % 8 by omega]
    · have e : vecZ { coefficients := a } r l = vecZ re r l := by
        simp only [vecZ, ha]
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj)]
      rw [e]
      exact hinv r (by omega) l hl
  · intro j re hj hinv
    have hb : serialize.deserialize_to_uncompressed_ring_element_loop.body portableOps
        (chunkAt ce.chunks ce.remainder j) re = ok (done re) := by
      simp only [serialize.deserialize_to_uncompressed_ring_element_loop.body]
      rw [chunk_next_ge _ _ _ (by omega)]
      simp
    rw [hb, WP.spec_ok]
    refine ⟨re, rfl, fun n hn => ?_⟩
    have := hinv (n / 16) (by rw [h16]; omega) (n % 16) (Nat.mod_lt _ (by decide))
    rwa [show 16 * (n / 16) + n % 16 = n by omega] at this

/-- **`deserialize_to_reduced_ring_element`** reads coefficient `n` from bits `12n`, …,
`12n + 11`, and subtracts `q` once if it is at least `q`. -/
theorem deserialize_to_reduced_ring_element_spec (b : Slice Std.U8) (hb : b.length = 384) :
    serialize.deserialize_to_reduced_ring_element portableOps b ⦃ re =>
      ∀ n < 256, ∃ N, DecodedAt 12 b.val n N ∧ coeffZ re n = if 3329 ≤ N then N - 3329 else N ⦄ := by
  unfold serialize.deserialize_to_reduced_ring_element serialize.deserialize_to_reduced_ring_element_loop
  step with poly_zero_spec as ⟨re0, hre0⟩
  step with chunks_exact_spec b 24#usize (by decide) as ⟨ce, hlen, hce⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have h16 : ce.chunks.length = 16 := by rw [hlen, hb]
  refine chunk_loop_spec _ ce.chunks ce.remainder
    (fun j re => ∀ r < j, ∀ l < 16, ∃ N, DecodedAt 12 b.val (16 * r + l) N ∧ vecZ re r l = if 3329 ≤ N then N - 3329 else N) _ ?_ ?_ re0
    (fun _ h => absurd h (Nat.not_lt_zero _))
  · intro j re hj hinv
    rw [h16] at hj
    simp only [serialize.deserialize_to_reduced_ring_element_loop.body]
    step with chunk_next_lt as ⟨o, it, j', hj', ho, hit⟩
    subst ho hit
    simp only [vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.deserialize_12,
      vector.portable.deserialize_12,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.cond_subtract_3329,
      SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
    have hc := hce j.val (by omega)
    step with deserialize_12_spec (ce.chunks[j.val]!) (by
      simp only [Slice.length, hc, List.length_take, List.length_drop]; simp [Slice.length] at hb; omega)
      as ⟨v, hv⟩
    have hbits := fun l (hl : l < 16) => lane_of_bits (v.elements[l]!) 12 (by norm_num) _ (hv l hl)
    step with cond_subtract_3329_spec as ⟨w, hw⟩
    step as ⟨a, ha⟩
    refine ⟨j', ⟨a⟩, hj', ?_, rfl⟩
    intro r hr l hl
    have hbl : b.val.length = 384 := hb
    have hc' : (ce.chunks[j.val]!).val = b.val.slice (24 * j.val) (24 * j.val + 24) := by
      rw [hc, List.slice, show 24 * j.val + 24 - 24 * j.val = 24 by omega]
    by_cases hrj : r = j.val
    · subst hrj
      have hj16 : j.val < 16 := hj
      obtain ⟨h1, h2, h3⟩ := hbits l hl
      have e : vecZ { coefficients := a } j.val l = (w.elements[l]!).val := by
        simp only [vecZ, laneZ, ha]
        rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj16⟩]
      rw [e, hw l hl]
      refine ⟨_, ⟨h1, h2, fun t ht => ?_⟩, rfl⟩
      rw [h3 t ht, hc', List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
        show 24 * j.val + (12 * l + t) / 8 = (12 * (16 * j.val + l) + t) / 8 by omega,
        show (12 * l + t) % 8 = (12 * (16 * j.val + l) + t) % 8 by omega]
    · have e : vecZ { coefficients := a } r l = vecZ re r l := by
        simp only [vecZ, ha]
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj)]
      rw [e]
      exact hinv r (by omega) l hl
  · intro j re hj hinv
    have hb : serialize.deserialize_to_reduced_ring_element_loop.body portableOps
        (chunkAt ce.chunks ce.remainder j) re = ok (done re) := by
      simp only [serialize.deserialize_to_reduced_ring_element_loop.body]
      rw [chunk_next_ge _ _ _ (by omega)]
      simp
    rw [hb, WP.spec_ok]
    refine ⟨re, rfl, fun n hn => ?_⟩
    have := hinv (n / 16) (by rw [h16]; omega) (n % 16) (Nat.mod_lt _ (by decide))
    rwa [show 16 * (n / 16) + n % 16 = n by omega] at this

/-- **`deserialize_then_decompress_10`** reads the 10 bits of each coefficient and
decompresses them. -/
theorem deserialize_then_decompress_10_spec (b : Slice Std.U8) (hb : b.length = 320) :
    serialize.deserialize_then_decompress_10 portableOps b ⦃ re =>
      ∀ n < 256, ∃ N, DecodedAt 10 b.val n N ∧ coeffZ re n = (decompressNat 10 N.toNat : ℤ) ⦄ := by
  unfold serialize.deserialize_then_decompress_10 serialize.deserialize_then_decompress_10_loop
  step with poly_zero_spec as ⟨re0, hre0⟩
  step with chunks_exact_spec b 20#usize (by decide) as ⟨ce, hlen, hce⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have h16 : ce.chunks.length = 16 := by rw [hlen, hb]
  refine chunk_loop_spec _ ce.chunks ce.remainder
    (fun j re => ∀ r < j, ∀ l < 16, ∃ N, DecodedAt 10 b.val (16 * r + l) N ∧ vecZ re r l = (decompressNat 10 N.toNat : ℤ)) _ ?_ ?_ re0
    (fun _ h => absurd h (Nat.not_lt_zero _))
  · intro j re hj hinv
    rw [h16] at hj
    simp only [serialize.deserialize_then_decompress_10_loop.body]
    step with chunk_next_lt as ⟨o, it, j', hj', ho, hit⟩
    subst ho hit
    simp only [vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.deserialize_10,
      vector.portable.deserialize_10,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.decompress_ciphertext_coefficient,
      SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
    have hc := hce j.val (by omega)
    step with deserialize_10_spec (ce.chunks[j.val]!) (by
      simp only [Slice.length, hc, List.length_take, List.length_drop]; simp [Slice.length] at hb; omega)
      as ⟨v, hv⟩
    have hbits := fun l (hl : l < 16) => lane_of_bits (v.elements[l]!) 10 (by norm_num) _ (hv l hl)
    step with decompress_vec_spec 10#i32 (by decide) (by decide) v (fun l hl => ⟨(hbits l hl).1, by simpa using (hbits l hl).2.1⟩) as ⟨w, hw⟩
    step as ⟨a, ha⟩
    refine ⟨j', ⟨a⟩, hj', ?_, rfl⟩
    intro r hr l hl
    have hbl : b.val.length = 320 := hb
    have hc' : (ce.chunks[j.val]!).val = b.val.slice (20 * j.val) (20 * j.val + 20) := by
      rw [hc, List.slice, show 20 * j.val + 20 - 20 * j.val = 20 by omega]
    by_cases hrj : r = j.val
    · subst hrj
      have hj16 : j.val < 16 := hj
      obtain ⟨h1, h2, h3⟩ := hbits l hl
      have e : vecZ { coefficients := a } j.val l = (w.elements[l]!).val := by
        simp only [vecZ, laneZ, ha]
        rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj16⟩]
      rw [e, hw l hl]
      refine ⟨_, ⟨h1, h2, fun t ht => ?_⟩, rfl⟩
      rw [h3 t ht, hc', List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
        show 20 * j.val + (10 * l + t) / 8 = (10 * (16 * j.val + l) + t) / 8 by omega,
        show (10 * l + t) % 8 = (10 * (16 * j.val + l) + t) % 8 by omega]
    · have e : vecZ { coefficients := a } r l = vecZ re r l := by
        simp only [vecZ, ha]
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj)]
      rw [e]
      exact hinv r (by omega) l hl
  · intro j re hj hinv
    have hb : serialize.deserialize_then_decompress_10_loop.body portableOps
        (chunkAt ce.chunks ce.remainder j) re = ok (done re) := by
      simp only [serialize.deserialize_then_decompress_10_loop.body]
      rw [chunk_next_ge _ _ _ (by omega)]
      simp
    rw [hb, WP.spec_ok]
    refine ⟨re, rfl, fun n hn => ?_⟩
    have := hinv (n / 16) (by rw [h16]; omega) (n % 16) (Nat.mod_lt _ (by decide))
    rwa [show 16 * (n / 16) + n % 16 = n by omega] at this

/-- **`deserialize_then_decompress_11`** reads the 11 bits of each coefficient and
decompresses them. -/
theorem deserialize_then_decompress_11_spec (b : Slice Std.U8) (hb : b.length = 352) :
    serialize.deserialize_then_decompress_11 portableOps b ⦃ re =>
      ∀ n < 256, ∃ N, DecodedAt 11 b.val n N ∧ coeffZ re n = (decompressNat 11 N.toNat : ℤ) ⦄ := by
  unfold serialize.deserialize_then_decompress_11 serialize.deserialize_then_decompress_11_loop
  step with poly_zero_spec as ⟨re0, hre0⟩
  step with chunks_exact_spec b 22#usize (by decide) as ⟨ce, hlen, hce⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have h16 : ce.chunks.length = 16 := by rw [hlen, hb]
  refine chunk_loop_spec _ ce.chunks ce.remainder
    (fun j re => ∀ r < j, ∀ l < 16, ∃ N, DecodedAt 11 b.val (16 * r + l) N ∧ vecZ re r l = (decompressNat 11 N.toNat : ℤ)) _ ?_ ?_ re0
    (fun _ h => absurd h (Nat.not_lt_zero _))
  · intro j re hj hinv
    rw [h16] at hj
    simp only [serialize.deserialize_then_decompress_11_loop.body]
    step with chunk_next_lt as ⟨o, it, j', hj', ho, hit⟩
    subst ho hit
    simp only [vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.deserialize_11,
      vector.portable.deserialize_11,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.decompress_ciphertext_coefficient,
      SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
    have hc := hce j.val (by omega)
    step with deserialize_11_spec (ce.chunks[j.val]!) (by
      simp only [Slice.length, hc, List.length_take, List.length_drop]; simp [Slice.length] at hb; omega)
      as ⟨v, hv⟩
    have hbits := fun l (hl : l < 16) => lane_of_bits (v.elements[l]!) 11 (by norm_num) _ (hv l hl)
    step with decompress_vec_spec 11#i32 (by decide) (by decide) v (fun l hl => ⟨(hbits l hl).1, by simpa using (hbits l hl).2.1⟩) as ⟨w, hw⟩
    step as ⟨a, ha⟩
    refine ⟨j', ⟨a⟩, hj', ?_, rfl⟩
    intro r hr l hl
    have hbl : b.val.length = 352 := hb
    have hc' : (ce.chunks[j.val]!).val = b.val.slice (22 * j.val) (22 * j.val + 22) := by
      rw [hc, List.slice, show 22 * j.val + 22 - 22 * j.val = 22 by omega]
    by_cases hrj : r = j.val
    · subst hrj
      have hj16 : j.val < 16 := hj
      obtain ⟨h1, h2, h3⟩ := hbits l hl
      have e : vecZ { coefficients := a } j.val l = (w.elements[l]!).val := by
        simp only [vecZ, laneZ, ha]
        rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj16⟩]
      rw [e, hw l hl]
      refine ⟨_, ⟨h1, h2, fun t ht => ?_⟩, rfl⟩
      rw [h3 t ht, hc', List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
        show 22 * j.val + (11 * l + t) / 8 = (11 * (16 * j.val + l) + t) / 8 by omega,
        show (11 * l + t) % 8 = (11 * (16 * j.val + l) + t) % 8 by omega]
    · have e : vecZ { coefficients := a } r l = vecZ re r l := by
        simp only [vecZ, ha]
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj)]
      rw [e]
      exact hinv r (by omega) l hl
  · intro j re hj hinv
    have hb : serialize.deserialize_then_decompress_11_loop.body portableOps
        (chunkAt ce.chunks ce.remainder j) re = ok (done re) := by
      simp only [serialize.deserialize_then_decompress_11_loop.body]
      rw [chunk_next_ge _ _ _ (by omega)]
      simp
    rw [hb, WP.spec_ok]
    refine ⟨re, rfl, fun n hn => ?_⟩
    have := hinv (n / 16) (by rw [h16]; omega) (n % 16) (Nat.mod_lt _ (by decide))
    rwa [show 16 * (n / 16) + n % 16 = n by omega] at this

/-- **`deserialize_then_decompress_4`** reads the 4 bits of each coefficient and
decompresses them. -/
theorem deserialize_then_decompress_4_spec (b : Slice Std.U8) (hb : b.length = 128) :
    serialize.deserialize_then_decompress_4 portableOps b ⦃ re =>
      ∀ n < 256, ∃ N, DecodedAt 4 b.val n N ∧ coeffZ re n = (decompressNat 4 N.toNat : ℤ) ⦄ := by
  unfold serialize.deserialize_then_decompress_4 serialize.deserialize_then_decompress_4_loop
  step with poly_zero_spec as ⟨re0, hre0⟩
  step with chunks_exact_spec b 8#usize (by decide) as ⟨ce, hlen, hce⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have h16 : ce.chunks.length = 16 := by rw [hlen, hb]
  refine chunk_loop_spec _ ce.chunks ce.remainder
    (fun j re => ∀ r < j, ∀ l < 16, ∃ N, DecodedAt 4 b.val (16 * r + l) N ∧ vecZ re r l = (decompressNat 4 N.toNat : ℤ)) _ ?_ ?_ re0
    (fun _ h => absurd h (Nat.not_lt_zero _))
  · intro j re hj hinv
    rw [h16] at hj
    simp only [serialize.deserialize_then_decompress_4_loop.body]
    step with chunk_next_lt as ⟨o, it, j', hj', ho, hit⟩
    subst ho hit
    simp only [vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.deserialize_4,
      vector.portable.deserialize_4,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.decompress_ciphertext_coefficient,
      SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
    have hc := hce j.val (by omega)
    step with deserialize_4_spec (ce.chunks[j.val]!) (by
      simp only [Slice.length, hc, List.length_take, List.length_drop]; simp [Slice.length] at hb; omega)
      as ⟨v, hv⟩
    have hbits := fun l (hl : l < 16) => lane_of_bits (v.elements[l]!) 4 (by norm_num) _ (hv l hl)
    step with decompress_vec_spec 4#i32 (by decide) (by decide) v (fun l hl => ⟨(hbits l hl).1, by simpa using (hbits l hl).2.1⟩) as ⟨w, hw⟩
    step as ⟨a, ha⟩
    refine ⟨j', ⟨a⟩, hj', ?_, rfl⟩
    intro r hr l hl
    have hbl : b.val.length = 128 := hb
    have hc' : (ce.chunks[j.val]!).val = b.val.slice (8 * j.val) (8 * j.val + 8) := by
      rw [hc, List.slice, show 8 * j.val + 8 - 8 * j.val = 8 by omega]
    by_cases hrj : r = j.val
    · subst hrj
      have hj16 : j.val < 16 := hj
      obtain ⟨h1, h2, h3⟩ := hbits l hl
      have e : vecZ { coefficients := a } j.val l = (w.elements[l]!).val := by
        simp only [vecZ, laneZ, ha]
        rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj16⟩]
      rw [e, hw l hl]
      refine ⟨_, ⟨h1, h2, fun t ht => ?_⟩, rfl⟩
      rw [h3 t ht, hc', List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
        show 8 * j.val + (4 * l + t) / 8 = (4 * (16 * j.val + l) + t) / 8 by omega,
        show (4 * l + t) % 8 = (4 * (16 * j.val + l) + t) % 8 by omega]
    · have e : vecZ { coefficients := a } r l = vecZ re r l := by
        simp only [vecZ, ha]
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj)]
      rw [e]
      exact hinv r (by omega) l hl
  · intro j re hj hinv
    have hb : serialize.deserialize_then_decompress_4_loop.body portableOps
        (chunkAt ce.chunks ce.remainder j) re = ok (done re) := by
      simp only [serialize.deserialize_then_decompress_4_loop.body]
      rw [chunk_next_ge _ _ _ (by omega)]
      simp
    rw [hb, WP.spec_ok]
    refine ⟨re, rfl, fun n hn => ?_⟩
    have := hinv (n / 16) (by rw [h16]; omega) (n % 16) (Nat.mod_lt _ (by decide))
    rwa [show 16 * (n / 16) + n % 16 = n by omega] at this

/-- **`deserialize_then_decompress_5`** reads the 5 bits of each coefficient and
decompresses them. -/
theorem deserialize_then_decompress_5_spec (b : Slice Std.U8) (hb : b.length = 160) :
    serialize.deserialize_then_decompress_5 portableOps b ⦃ re =>
      ∀ n < 256, ∃ N, DecodedAt 5 b.val n N ∧ coeffZ re n = (decompressNat 5 N.toNat : ℤ) ⦄ := by
  unfold serialize.deserialize_then_decompress_5 serialize.deserialize_then_decompress_5_loop
  step with poly_zero_spec as ⟨re0, hre0⟩
  step with chunks_exact_spec b 10#usize (by decide) as ⟨ce, hlen, hce⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have h16 : ce.chunks.length = 16 := by rw [hlen, hb]
  refine chunk_loop_spec _ ce.chunks ce.remainder
    (fun j re => ∀ r < j, ∀ l < 16, ∃ N, DecodedAt 5 b.val (16 * r + l) N ∧ vecZ re r l = (decompressNat 5 N.toNat : ℤ)) _ ?_ ?_ re0
    (fun _ h => absurd h (Nat.not_lt_zero _))
  · intro j re hj hinv
    rw [h16] at hj
    simp only [serialize.deserialize_then_decompress_5_loop.body]
    step with chunk_next_lt as ⟨o, it, j', hj', ho, hit⟩
    subst ho hit
    simp only [vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.deserialize_5,
      vector.portable.deserialize_5,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.decompress_ciphertext_coefficient,
      SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
    have hc := hce j.val (by omega)
    step with deserialize_5_spec (ce.chunks[j.val]!) (by
      simp only [Slice.length, hc, List.length_take, List.length_drop]; simp [Slice.length] at hb; omega)
      as ⟨v, hv⟩
    have hbits := fun l (hl : l < 16) => lane_of_bits (v.elements[l]!) 5 (by norm_num) _ (hv l hl)
    step as ⟨a0, ha0⟩
    step as ⟨t1, ht1⟩
    have et : t1 = v := by
      rw [ht1, ← getElem!_eq_list a0 j.val (by simpa using hj), ha0,
        Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj⟩]
    rw [et]
    step with decompress_vec_spec 5#i32 (by decide) (by decide) v (fun l hl => ⟨(hbits l hl).1, by simpa using (hbits l hl).2.1⟩) as ⟨w, hw⟩
    step as ⟨a, ha⟩
    refine ⟨j', ⟨a⟩, hj', ?_, rfl⟩
    intro r hr l hl
    have hbl : b.val.length = 160 := hb
    have hc' : (ce.chunks[j.val]!).val = b.val.slice (10 * j.val) (10 * j.val + 10) := by
      rw [hc, List.slice, show 10 * j.val + 10 - 10 * j.val = 10 by omega]
    by_cases hrj : r = j.val
    · subst hrj
      have hj16 : j.val < 16 := hj
      obtain ⟨h1, h2, h3⟩ := hbits l hl
      have e : vecZ { coefficients := a } j.val l = (w.elements[l]!).val := by
        simp only [vecZ, laneZ, ha]
        rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj16⟩]
      rw [e, hw l hl]
      refine ⟨_, ⟨h1, h2, fun t ht => ?_⟩, rfl⟩
      rw [h3 t ht, hc', List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
        show 10 * j.val + (5 * l + t) / 8 = (5 * (16 * j.val + l) + t) / 8 by omega,
        show (5 * l + t) % 8 = (5 * (16 * j.val + l) + t) % 8 by omega]
    · have e : vecZ { coefficients := a } r l = vecZ re r l := by
        simp only [vecZ, ha]
        rw [ha0, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj),
          Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj)]
      rw [e]
      exact hinv r (by omega) l hl
  · intro j re hj hinv
    have hb : serialize.deserialize_then_decompress_5_loop.body portableOps
        (chunkAt ce.chunks ce.remainder j) re = ok (done re) := by
      simp only [serialize.deserialize_then_decompress_5_loop.body]
      rw [chunk_next_ge _ _ _ (by omega)]
      simp
    rw [hb, WP.spec_ok]
    refine ⟨re, rfl, fun n hn => ?_⟩
    have := hinv (n / 16) (by rw [h16]; omega) (n % 16) (Nat.mod_lt _ (by decide))
    rwa [show 16 * (n / 16) + n % 16 = n by omega] at this


/-- **`deserialize_then_decompress_message`** decompresses each bit of the message. -/
theorem deserialize_then_decompress_message_spec (b : Std.Array Std.U8 32#usize) :
    serialize.deserialize_then_decompress_message portableOps b ⦃ re =>
      ∀ n < 256, ∃ N, DecodedAt 1 b.val n N ∧ coeffZ re n = (decompressNat 1 N.toNat : ℤ) ⦄ := by
  unfold serialize.deserialize_then_decompress_message serialize.deserialize_then_decompress_message_loop
  step with poly_zero_spec as ⟨re0, hre0⟩
  apply range_loop_spec _ 16#usize (fun j re => ∀ r < j, ∀ l < 16, ∃ N,
    DecodedAt 1 b.val (16 * r + l) N ∧ vecZ re r l = (decompressNat 1 N.toNat : ℤ))
  · intro j re hj hinv
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hj)
    have hj16 : j.val < 16 := by simpa using hj
    simp only [serialize.deserialize_then_decompress_message_loop.body, hn,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.deserialize_1,
      vector.portable.deserialize_1,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.decompress_1,
      SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
    step*
    step with deserialize_1_spec s (by omega) as ⟨v, hv⟩
    have hbits := fun l (hl : l < 16) => lane_of_bits (v.elements[l]!) 1 (by norm_num) _ (hv l hl)
    step with decompress_1_spec v (fun l hl => ⟨(hbits l hl).1, by simpa using (hbits l hl).2.1⟩)
      as ⟨w, hw⟩
    step as ⟨a, ha⟩
    refine ⟨j', ⟨a⟩, hj', ?_, rfl⟩
    intro r hr l hl
    have hbl : b.val.length = 32 := by simp
    rw [Array.val_to_slice, i2_post, i1_post] at s_post
    by_cases hrj : r = j.val
    · subst hrj
      obtain ⟨h1, h2, h3⟩ := hbits l hl
      have e : vecZ { coefficients := a } j.val l = (w.elements[l]!).val := by
        simp only [vecZ, laneZ, ha]
        rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj16⟩]
      rw [e, hw l hl]
      refine ⟨_, ⟨h1, h2, fun t ht => ?_⟩, rfl⟩
      rw [h3 t ht, s_post, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
        show 2 * j.val + (1 * l + t) / 8 = (1 * (16 * j.val + l) + t) / 8 by omega,
        show (1 * l + t) % 8 = (1 * (16 * j.val + l) + t) % 8 by omega]
    · have e : vecZ { coefficients := a } r l = vecZ re r l := by
        simp only [vecZ, ha]
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj)]
      rw [e]
      exact hinv r (by omega) l hl
  · intro j re hj hinv
    have hb : serialize.deserialize_then_decompress_message_loop.body portableOps b
        ⟨j, 16#usize⟩ re = ok (done re) := by
      simp [serialize.deserialize_then_decompress_message_loop.body,
        Bridge.Refine.next_of_not_lt j 16#usize (by simp at hj ⊢; omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    refine ⟨re, rfl, fun n hn => ?_⟩
    have := hinv (n / 16) (by have : (16#usize).val = 16 := rfl; omega) (n % 16)
      (Nat.mod_lt _ (by decide))
    rwa [show 16 * (n / 16) + n % 16 = n by omega] at this
  · scalar_tac
  · intro r hr; simp at hr

end Bridge.MlKem
