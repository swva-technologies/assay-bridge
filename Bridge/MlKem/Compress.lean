module

public import Bridge.MlKem.Serialize
import Mathlib.Tactic.IntervalCases

/-!
# Compression of the portable vectors of `libcrux-ml-kem`

Lane by lane, `compress` computes FIPS 203's `Compress_d` and `decompress_ciphertext_coefficient`
its `Decompress_d`, on lanes in `[0, q)` and `[0, 2^d)`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlKem
open libcrux_ml_kem

/-- The division by `q` of `compress`, by a multiplication and a shift. -/
theorem div_q_eq (x : ℕ) (hx : x < 3329 * 2049) : x * 10321340 / 2 ^ 35 = x / 3329 := by
  omega

@[step]
theorem u16_as_u64_spec (x : Std.U16) :
    U16.Insts.Libcrux_secretsIntCastOps.as_u64 x ⦃ y => y.val = x.val ⦄ := by
  have := UScalar.cast_inBounds_spec .U64 x (by scalar_tac)
  simp [U16.Insts.Libcrux_secretsIntCastOps.as_u64, lift] at this ⊢

@[step]
theorem u64_as_u32_spec (x : Std.U64) (h : x.val ≤ U32.max) :
    U64.Insts.Libcrux_secretsIntCastOps.as_u32 x ⦃ y => y.val = x.val ⦄ := by
  have := UScalar.cast_inBounds_spec .U32 x (by simpa using h)
  simpa [U64.Insts.Libcrux_secretsIntCastOps.as_u32, lift] using this

@[step]
theorem u32_as_i16_spec (x : Std.U32) (h : x.val ≤ I16.max) :
    U32.Insts.Libcrux_secretsIntCastOps.as_i16 x ⦃ y => y.val = x.val ⦄ := by
  have := UScalar.hcast_inBounds_spec .I16 x (by simpa using h)
  simpa [U32.Insts.Libcrux_secretsIntCastOps.as_i16, lift] using this

@[step]
theorem i16_as_u16_spec (x : Std.I16) (h : 0 ≤ x.val) :
    I16.Insts.Libcrux_secretsIntCastOps.as_u16 x ⦃ y => (y.val : ℤ) = x.val ⦄ := by
  have := IScalar.hcast_inBounds_spec .U16 x ⟨h, by scalar_tac⟩
  simpa [I16.Insts.Libcrux_secretsIntCastOps.as_u16, lift] using this

theorem compress_ciphertext_coefficient_spec (d : Std.U8) (fe : Std.U16) (hd : d.val ≤ 11)
    (hfe : fe.val < 3329) :
    vector.portable.compress.compress_ciphertext_coefficient d fe ⦃ r =>
      r.val = ((fe.val * 2 ^ d.val + 1664) / 3329 % 2 ^ d.val : ℕ) ⦄ := by
  unfold vector.portable.compress.compress_ciphertext_coefficient
    vector.portable.arithmetic.get_n_least_significant_bits
  have h2d : 2 ^ d.val ≤ 2048 := by
    calc 2 ^ d.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hd
      _ = 2048 := by norm_num
  have h2d1 : 1 ≤ 2 ^ d.val := Nat.one_le_two_pow
  step as ⟨f, hf⟩
  step as ⟨c, hc, _⟩
  have hc' : c.val = fe.val * 2 ^ d.val := by
    rw [hc, hf, Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt
    have : fe.val * 2 ^ d.val ≤ 3328 * 2048 := Nat.mul_le_mul (by omega) h2d
    have : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    omega
  clear hc
  step as ⟨c1, hc1⟩
  step as ⟨c2, hc2⟩
  step as ⟨c3, hc3, _⟩
  have hfd : fe.val * 2 ^ d.val ≤ 3328 * 2048 := Nat.mul_le_mul (by omega) h2d
  have hc3' : c3.val = (fe.val * 2 ^ d.val + 1664) / 3329 := by
    rw [hc3, hc2, hc1, hc', Nat.shiftRight_eq_div_pow]
    exact div_q_eq _ (by omega)
  clear hc3
  step as ⟨w, hw⟩
  step as ⟨x, hx, _⟩
  have hx' : x.val = 2 ^ d.val := by
    rw [hx]; simp only [Nat.one_shiftLeft]
    apply Nat.mod_eq_of_lt
    have : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    omega
  clear hx
  step as ⟨y, hy⟩
  have hand : (w &&& y).val = (fe.val * 2 ^ d.val + 1664) / 3329 % 2 ^ d.val := by
    rw [UScalar.val_and, hy, hx', hw, hc3', ← Nat.and_two_pow_sub_one_eq_mod]
  step with u32_as_i16_spec as ⟨r, hr⟩
  rw [hr, hand]

/-- `Compress_d` on the value of a lane, as natural numbers. -/
def compressNat (d x : ℕ) : ℕ := (x * 2 ^ d + 1664) / 3329 % 2 ^ d

theorem compress_vec_spec (d : Std.I32) (hd0 : 0 ≤ d.val) (hd : d.val ≤ 11) (a : PV)
    (ha : ∀ j < 16, 0 ≤ (a.elements[j]!).val ∧ (a.elements[j]!).val < 3329) :
    vector.portable.compress.compress d a ⦃ r => ∀ j < 16,
      (r.elements[j]!).val = (compressNat d.toNat (a.elements[j]!).val.toNat : ℤ) ⦄ := by
  unfold vector.portable.compress.compress vector.portable.compress.compress_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec
    (fun x => vector.portable.compress.compress_loop.body d x.1 x.2)
    (fun _ x y => y.val = (compressNat d.toNat x.val.toNat : ℤ)) a ?_ ?_) (fun _ h => h)
  · intro i v hi
    simp [vector.portable.compress.compress_loop.body, next_done i hi]
  · intro i v hi hv
    have := ha i.val hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [vector.portable.compress.compress_loop.body, hn]
    step with IScalar.hcast_inBounds_spec .U8 d ⟨hd0, by scalar_tac⟩ as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e2 : i2 = a.elements[i.val]! := by
      rw [hi2, ← hv, getElem!_eq_list _ _ (by simpa using hi)]
    step with i16_as_u16_spec as ⟨i3, hi3⟩
    step with compress_ciphertext_coefficient_spec i1 i3 (by omega) (by rw [e2] at hi3; omega) as ⟨c, hc⟩
    step as ⟨c5, hc5⟩
    step as ⟨a1, ha1⟩
    refine ⟨i', c5, hi', ?_, ?_⟩
    · have hv5 : c5.val = c.val := by simp only [IScalar.val, hc5]
      have h1 : i1.val = d.toNat := by show i1.val = d.val.toNat; omega
      have h3 : i3.val = i2.val.toNat := by omega
      rw [hv5, hc, hv, ← e2, h1, h3]
      rfl
    · rw [ha1]

/-- Exclusive or with `0` or `-1`: the value, or its one's complement. -/
theorem i16_xor_sign (m x : Std.I16) (hm : m.val = 0 ∨ m.val = -1) :
    (m ^^^ x).val = if m.val = 0 then x.val else -x.val - 1 := by
  have hv : ∀ y : Std.I16, y.val = y.bv.toInt := fun _ => rfl
  rcases hm with hm | hm
  · have h0 : m.bv = 0 := by
      apply BitVec.eq_of_toInt_eq; rw [← hv]; simpa using hm
    simp only [hm, ↓reduceIte, hv, IScalar.bv_xor, h0]
    simp
  · have h1 : m.bv = BitVec.allOnes 16 := by
      apply BitVec.eq_of_toInt_eq; rw [← hv, hm]; decide
    simp only [hm, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, hv, IScalar.bv_xor, h1,
      BitVec.allOnes_xor, BitVec.toInt_not]
    have hlt := x.bv.isLt
    rw [BitVec.toInt_eq_toNat_bmod]
    generalize x.bv.toNat = n at *
    simp only [Int.bmod_def]
    norm_num at *
    split_ifs <;> omega

/-- And with `1` of `0` or `-1`. -/
theorem i16_and_one_sign (m : Std.I16) (hm : m.val = 0 ∨ m.val = -1) :
    (m &&& 1#i16).val = if m.val = 0 then 0 else 1 := by
  have hv : ∀ y : Std.I16, y.val = y.bv.toInt := fun _ => rfl
  rcases hm with hm | hm
  · have h0 : m.bv = 0 := by
      apply BitVec.eq_of_toInt_eq; rw [← hv]; simpa using hm
    simp only [hm, ↓reduceIte, hv, IScalar.bv_and, h0]
    decide
  · have h1 : m.bv = BitVec.allOnes 16 := by
      apply BitVec.eq_of_toInt_eq; rw [← hv, hm]; decide
    simp only [hm, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, hv, IScalar.bv_and, h1,
      BitVec.allOnes_and]
    decide

theorem compress_message_coefficient_spec (fe : Std.U16) (hfe : fe.val < 3329) :
    vector.portable.compress.compress_message_coefficient fe ⦃ r => r.val = compressNat 1 fe.val ⦄ := by
  unfold vector.portable.compress.compress_message_coefficient
  simp only [libcrux_secrets.traits.Classify.Blanket.classify, U16.Insts.Libcrux_secretsIntCastOps.as_i16,
    bind_ok]
  have hF : (UScalar.hcast .I16 fe).val = fe.val := by
    have := UScalar.hcast_inBounds_spec .I16 fe (by scalar_tac)
    simpa [lift] using this
  step as ⟨sh, hsh⟩
  step as ⟨mask, hm, _⟩
  have hm' : mask.val = if sh.val < 0 then -1 else 0 := by
    rw [hm, Int.shiftRight_eq_div_pow]; split_ifs <;> omega
  step as ⟨sp, hsp, _⟩
  have hsp' : sp.val = if sh.val < 0 then -sh.val - 1 else sh.val := by
    rw [hsp, i16_xor_sign mask sh (by rw [hm']; split_ifs <;> simp)]
    rw [hm']; split_ifs <;> simp_all
  have hsp0 : 0 ≤ sp.val ∧ sp.val ≤ 3328 := by rw [hsp']; split_ifs <;> omega
  step as ⟨s2, hs2⟩
  step as ⟨r0, hr0, _⟩
  have hr0' : r0.val = if s2.val < 0 then -1 else 0 := by
    rw [hr0, Int.shiftRight_eq_div_pow]; split_ifs <;> omega
  step as ⟨r1, hr1, _⟩
  have hr1' : r1.val = if s2.val < 0 then 1 else 0 := by
    rw [hr1, i16_and_one_sign r0 (by rw [hr0']; split_ifs <;> simp), hr0']
    split_ifs <;> simp_all
  step as ⟨r, hr⟩
  have hc : compressNat 1 fe.val = if s2.val < 0 then 1 else 0 := by
    unfold compressNat
    rw [hs2, hsp', hsh, hF]
    split_ifs <;> omega
  have hv : ∀ y : Std.I16, y.val = y.bv.toInt := fun _ => rfl
  rw [hc]
  split_ifs with hneg
  · simp only [hneg, ↓reduceIte] at hr1'
    have : r1.bv = 1#16 := by apply BitVec.eq_of_toInt_eq; rw [← hv, hr1']; decide
    rw [show r.val = r.bv.toNat from rfl, hr, this]; decide
  · simp only [hneg, ↓reduceIte] at hr1'
    have : r1.bv = 0#16 := by apply BitVec.eq_of_toInt_eq; rw [← hv, hr1']; decide
    rw [show r.val = r.bv.toNat from rfl, hr, this]; decide

/-- A byte widened to an `i16` keeps its value. -/
theorem u8_widen_val {x : Std.U8} {y : Std.I16} (h : y.bv = x.bv.setWidth 16) : y.val = x.val := by
  have hv : y.val = y.bv.toInt := rfl
  have hx := x.bv.isLt
  rw [hv, h, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth]
  show ((x.bv.toNat % 2 ^ 16 : ℕ) : ℤ).bmod (2 ^ 16) = (x.bv.toNat : ℤ)
  generalize x.bv.toNat = n at *
  simp only [Int.bmod_def]
  norm_num at *
  split_ifs <;> omega

theorem compress_1_spec (a : PV)
    (ha : ∀ j < 16, 0 ≤ (a.elements[j]!).val ∧ (a.elements[j]!).val < 3329) :
    vector.portable.compress.compress_1 a ⦃ r => ∀ j < 16,
      (r.elements[j]!).val = (compressNat 1 (a.elements[j]!).val.toNat : ℤ) ⦄ := by
  unfold vector.portable.compress.compress_1 vector.portable.compress.compress_1_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec
    (fun x => vector.portable.compress.compress_1_loop.body x.1 x.2)
    (fun _ x y => y.val = (compressNat 1 x.val.toNat : ℤ)) a ?_ ?_) (fun _ h => h)
  · intro i v hi
    simp [vector.portable.compress.compress_1_loop.body, next_done i hi]
  · intro i v hi hv
    have := ha i.val hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [vector.portable.compress.compress_1_loop.body, hn]
    step as ⟨i2, hi2⟩
    have e2 : i2 = a.elements[i.val]! := by
      rw [hi2, ← hv, getElem!_eq_list _ _ (by simpa using hi)]
    step with i16_as_u16_spec as ⟨i3, hi3⟩
    step with compress_message_coefficient_spec i3 (by rw [e2] at hi3; omega) as ⟨c, hc⟩
    step as ⟨c5, hc5⟩
    step as ⟨a1, ha1⟩
    refine ⟨i', c5, hi', ?_, ?_⟩
    · have h3 : i3.val = i2.val.toNat := by omega
      rw [u8_widen_val hc5, hc, hv, ← e2, h3]
    · rw [ha1]

theorem i32_as_i16_spec (x : Std.I32) (h1 : -32768 ≤ x.val) (h2 : x.val ≤ 32767) :
    I32.Insts.Libcrux_secretsIntCastOps.as_i16 x ⦃ y => y.val = x.val ⦄ := by
  have := IScalar.cast_inBounds_spec .I16 x ⟨by simp [I16.min_eq]; omega, by simp [I16.max_eq]; omega⟩
  simpa [I32.Insts.Libcrux_secretsIntCastOps.as_i16, lift] using this

/-- `Decompress_d` on the value of a lane, as natural numbers. -/
def decompressNat (d y : ℕ) : ℕ := (y * 3329 + 2 ^ (d - 1)) / 2 ^ d

theorem decompress_eq (x D : ℕ) (hD : 1 ≤ D) :
    ((x : ℤ) * 6658 + 2 ^ D) / 2 ^ (D + 1) = (decompressNat D x : ℤ) := by
  unfold decompressNat
  obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : ((x : ℤ) * 6658 + 2 ^ (E + 1)) = 2 * ((x * 3329 + 2 ^ E : ℕ) : ℤ) := by push_cast; ring
  have h2 : (2 : ℤ) ^ (E + 1 + 1) = 2 * ((2 ^ (E + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, Int.mul_ediv_mul_of_pos _ _ (by norm_num), ← Int.natCast_ediv]

theorem decompressNat_le (x D : ℕ) (hD : 1 ≤ D) (hx : x < 2 ^ D) : decompressNat D x < 3330 := by
  unfold decompressNat
  obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply Nat.div_lt_of_lt_mul
  rw [pow_succ] at hx ⊢
  nlinarith [Nat.one_le_two_pow (n := E)]

theorem decompress_vec_spec (d : Std.I32) (hd0 : 1 ≤ d.val) (hd : d.val ≤ 11) (a : PV)
    (ha : ∀ j < 16, 0 ≤ (a.elements[j]!).val ∧ (a.elements[j]!).val < 2 ^ d.toNat) :
    vector.portable.compress.decompress_ciphertext_coefficient d a ⦃ r => ∀ j < 16,
      (r.elements[j]!).val = (decompressNat d.toNat (a.elements[j]!).val.toNat : ℤ) ⦄ := by
  unfold vector.portable.compress.decompress_ciphertext_coefficient
    vector.portable.compress.decompress_ciphertext_coefficient_loop
  simp only [vector.traits.FIELD_ELEMENTS_IN_VECTOR]
  refine WP.spec_mono (lanes_spec
    (fun x => vector.portable.compress.decompress_ciphertext_coefficient_loop.body d x.1 x.2)
    (fun _ x y => y.val = (decompressNat d.toNat x.val.toNat : ℤ)) a ?_ ?_) (fun _ h => h)
  · intro i v hi
    simp [vector.portable.compress.decompress_ciphertext_coefficient_loop.body, next_done i hi]
  · intro i v hi hv
    have := ha i.val hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [vector.portable.compress.decompress_ciphertext_coefficient_loop.body, hn,
      libcrux_secrets.traits.Classify.Blanket.classify, vector.traits.FIELD_MODULUS]
    step as ⟨i2, hi2⟩
    have e2 : i2 = a.elements[i.val]! := by
      rw [hi2, ← hv, getElem!_eq_list _ _ (by simpa using hi)]
    have hdn : (d.toNat : ℤ) = d.val := by show (d.val.toNat : ℤ) = d.val; omega
    have hp : (2 : ℤ) ^ d.toNat ≤ 2048 := by
      calc (2 : ℤ) ^ d.toNat ≤ 2 ^ 11 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2048 := by norm_num
    simp only [I16.Insts.Libcrux_secretsIntCastOps.as_i32, bind_ok]
    have hdd : d.toNat = d.val.toNat := rfl
    rw [hdd] at hp ⊢
    have hx := this
    rw [hdd] at hx
    rw [← e2] at hx
    step as ⟨m, hm⟩
    have hm' : m.val = i2.val * 3329 := by simpa using hm
    clear hm
    have hsz : I32.size = 2 ^ 32 := by simp [I32.size, I32.numBits]
    have bm : ∀ x : ℤ, -2 ^ 31 ≤ x → x < 2 ^ 31 → x.bmod I32.size = x := by
      intro x h1 h2; rw [hsz, Int.bmod_def]; norm_num; split_ifs <;> omega
    step as ⟨i5, hi5, _⟩
    have hi5' : i5.val = i2.val * 6658 := by
      rw [hi5, Int.shiftLeft_eq, bm _ (by norm_num; omega) (by norm_num; omega)]; norm_num; rw [hm']; ring
    clear hi5
    step as ⟨i6, hi6, _⟩
    have hi6' : i6.val = 2 ^ d.val.toNat := by
      rw [hi6, Int.shiftLeft_eq, bm _ (by norm_num; omega) (by norm_num; omega)]; norm_num
    clear hi6
    step as ⟨s1, hs1⟩
    step as ⟨i7, hi7⟩
    step as ⟨s2, hs2, _⟩
    have hi7' : i7.val.toNat = d.val.toNat + 1 := by omega
    have hxn : (i2.val.toNat : ℤ) = i2.val := by omega
    have hs2' : s2.val = (decompressNat d.val.toNat i2.val.toNat : ℤ) := by
      rw [hs2, hs1, hi5', hi6', Int.shiftRight_eq_div_pow, hi7', ← hxn]
      exact_mod_cast decompress_eq _ _ (by omega)
    have hle := decompressNat_le i2.val.toNat d.val.toNat (by omega) (by
      have : (i2.val.toNat : ℤ) < 2 ^ d.val.toNat := by omega
      exact_mod_cast this)
    step with i32_as_i16_spec s2 (by rw [hs2']; omega) (by rw [hs2']; omega) as ⟨y, hy⟩
    step as ⟨a1, ha1⟩
    refine ⟨i', y, hi', ?_, by rw [ha1]⟩
    rw [hy, hs2', hv, ← e2]

theorem decompress_1_spec (a : PV)
    (ha : ∀ j < 16, 0 ≤ (a.elements[j]!).val ∧ (a.elements[j]!).val < 2) :
    vector.portable.compress.decompress_1 a ⦃ r => ∀ j < 16,
      (r.elements[j]!).val = (decompressNat 1 (a.elements[j]!).val.toNat : ℤ) ⦄ := by
  unfold vector.portable.compress.decompress_1 vector.portable.vector_type.zero
  simp only [Array.Insts.Libcrux_secretsTraitsClassifyArray.classify, bind_ok]
  have hz : ∀ j < 16, ((Array.repeat 16#usize 0#i16 : Std.Array Std.I16 16#usize)[j]!).val = 0 := by
    intro j hj
    simp only [Array.getElem!_Nat_eq]
    interval_cases j <;> rfl
  step with sub_spec as ⟨s, hs⟩
  apply WP.spec_mono (bitwise_and_with_constant_spec s 1665#i16)
  intro r hr j hj
  have := ha j hj
  rw [hr j hj, and_sign _ _ (by rw [hs j hj, hz j hj]; omega), hs j hj, hz j hj]
  unfold decompressNat
  generalize (a.elements[j]!).val = x at *
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl <;> decide

end Bridge.MlKem
