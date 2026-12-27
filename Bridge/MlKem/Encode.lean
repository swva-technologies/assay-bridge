module

public import Bridge.MlKem.Compress
public import Bridge.MlKem.Forward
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

end Bridge.MlKem
