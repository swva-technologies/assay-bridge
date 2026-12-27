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

end Bridge.MlKem
