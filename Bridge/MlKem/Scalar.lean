module

public import Translated.LibcruxMlKem.Funs

/-!
# The scalar arithmetic of `libcrux-ml-kem`

The portable code keeps every coefficient in an `i16`, reduced lazily. Two reductions keep the
numbers small:

* `montgomery_reduce_element` takes an `i32` value `v` and returns `r` with `r · 2^16 = v - k · q`
  for some `|k| ≤ 2^15`, so `r ≡ v · 2^-16 (mod q)` and `|r| ≤ |v| / 2^16 + 1665`;
* `barrett_reduce_element` takes an `i16` value `v` with `|v| ≤ 31625` and returns `r ≡ v (mod q)`
  with `|r| ≤ 1664`.

`montgomery_multiply_fe_by_fer` is the product of two `i16` values followed by the first. The build
with overflow checks panics if an intermediate value does not fit in its type; the bounds in the
hypotheses are what rule that out.

Lean's `omega` is complete only for small problems: the proofs name the intermediate numbers and
bound them one at a time.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Bridge.MlKem
open libcrux_ml_kem

/-- The modulus `q = 3329`. -/
abbrev q : ℤ := 3329

/-- `Int.bmod x 2^16`, the value of the low 16 bits of `x` as an `i16`, is `x - 2^16 t` for some `t`,
and in the range of an `i16`. -/
theorem bmod16_eq (x : ℤ) : ∃ t, Int.bmod x 65536 = x - 65536 * t ∧
    -32768 ≤ x - 65536 * t ∧ x - 65536 * t ≤ 32767 := by
  have h1 := Int.le_bmod (x := x) (m := 65536) (by norm_num)
  have h2 := Int.bmod_lt (x := x) (m := 65536) (by norm_num)
  refine ⟨x / 65536 + (if x % 65536 < (65536 + 1) / 2 then 0 else 1), ?_⟩
  have : Int.bmod x 65536 =
      x - 65536 * (x / 65536 + (if x % 65536 < (65536 + 1) / 2 then 0 else 1)) := by
    rw [Int.bmod]; split <;> omega
  exact ⟨this, by omega, by omega⟩

/-- A value in the range of an `i16` is its own `Int.bmod`. -/
theorem bmod16_of_le {x : ℤ} (h1 : -32768 ≤ x) (h2 : x ≤ 32767) : Int.bmod x 65536 = x := by
  obtain ⟨t, ht, h3, h4⟩ := bmod16_eq x
  have : t = 0 := by omega
  rw [ht, this]; ring

/-- The bounds of the signed types, as numbers. -/
theorem i16_min : I16.min = -32768 := by simp [I16.min, I16.numBits]
theorem i16_max : I16.max = 32767 := by simp [I16.max, I16.numBits]
theorem i32_min : I32.min = -2147483648 := by simp [I32.min, I32.numBits]
theorem i32_max : I32.max = 2147483647 := by simp [I32.max, I32.numBits]

/-! ## Montgomery reduction -/

/-- The arithmetic of `montgomery_reduce_element`: with `K` the low 16 bits of `62209 · v`, where
`62209 = q⁻¹ mod 2^16`, the high halves of `v` and `K · q` differ by `(v - K · q) / 2^16`. -/
theorem montgomery_arith (v : ℤ) (h1 : -(2 ^ 30) ≤ v) (h2 : v ≤ 2 ^ 30) :
    let K := Int.bmod (v * 62209) 65536
    (-32768 : ℤ) ≤ (v / 65536).bmod 65536 - (K * 3329 / 65536).bmod 65536 ∧
    (v / 65536).bmod 65536 - (K * 3329 / 65536).bmod 65536 ≤ 32767 ∧
    ((v / 65536).bmod 65536 - (K * 3329 / 65536).bmod 65536) * 65536 = v - K * 3329 ∧
    -32768 ≤ K ∧ K ≤ 32767 := by
  intro K
  obtain ⟨c, hc, hc1, hc2⟩ := bmod16_eq (v * 62209)
  obtain ⟨e, he, he1, he2⟩ := bmod16_eq (K * 3329 / 65536)
  obtain ⟨g, hg, hg1, hg2⟩ := bmod16_eq (v / 65536)
  have hK : K = v * 62209 - 65536 * c := hc
  have hm : v - K * 3329 = 65536 * (-3160 * v + 3329 * c) := by rw [hK]; ring
  have hKb1 : -32768 ≤ K := by omega
  have hKb2 : K ≤ 32767 := by omega
  have hd1 : 0 ≤ K * 3329 - 65536 * (K * 3329 / 65536) := by omega
  have hd2 : K * 3329 - 65536 * (K * 3329 / 65536) < 65536 := by omega
  have hv1 : 0 ≤ v - 65536 * (v / 65536) := by omega
  have hv2 : v - 65536 * (v / 65536) < 65536 := by omega
  obtain ⟨m, hm'⟩ : ∃ m, v - K * 3329 = 65536 * m := ⟨_, hm⟩
  clear_value K
  clear hc hK hc1 hc2 hm
  rw [he, hg]
  generalize K * 3329 / 65536 = d at *
  generalize v / 65536 = h at *
  have hf1 : -1665 ≤ d := by omega
  have hf2 : d ≤ 1664 := by omega
  have hh1 : -16384 ≤ h := by omega
  have hh2 : h ≤ 16384 := by omega
  have he0 : e = 0 := by omega
  have hg0 : g = 0 := by omega
  subst he0 hg0
  omega

/-- **Montgomery reduction.** For `|v| ≤ 2^30`, `montgomery_reduce_element v` returns `r` with
`r · 2^16 = v - k · q` for some `|k| ≤ 2^15`. -/
theorem montgomery_reduce_spec (v : Std.I32) (h1 : -(2 ^ 30) ≤ v.val) (h2 : v.val ≤ 2 ^ 30) :
    vector.portable.arithmetic.montgomery_reduce_element v ⦃ r =>
      ∃ k : ℤ, r.val * 65536 = v.val - k * 3329 ∧ -32768 ≤ k ∧ k ≤ 32767 ⦄ := by
  unfold vector.portable.arithmetic.montgomery_reduce_element
  simp only [I32.Insts.Libcrux_secretsIntCastOps.as_i16, I16.Insts.Libcrux_secretsIntCastOps.as_i32,
    U32.Insts.Libcrux_secretsIntCastOps.as_i32, libcrux_secrets.traits.Classify.Blanket.classify,
    vector.traits.INVERSE_OF_MODULUS_MOD_MONTGOMERY_R, vector.traits.FIELD_MODULUS,
    vector.portable.arithmetic.MONTGOMERY_SHIFT]
  obtain ⟨a1, a2, a3, a4, a5⟩ := montgomery_arith v.val h1 h2
  have b1 := Int.le_bmod (x := v.val) (m := 65536) (by norm_num)
  have b2 := Int.bmod_lt (x := v.val) (m := 65536) (by norm_num)
  step* <;> simp_all [IScalar.cast_val_eq, Int.shiftRight_eq_div_pow, UScalar.hcast_val_eq] <;>
    simp only [i32_min, i32_max, i16_min, i16_max] <;> omega

/-- The bound that follows: `|r| ≤ |v| / 2^16 + 1665`, written without absolute values. -/
theorem montgomery_bound {r v k : ℤ} (h : r * 65536 = v - k * 3329) (hk1 : -32768 ≤ k)
    (hk2 : k ≤ 32767) {B : ℤ} (hv1 : -B ≤ v) (hv2 : v ≤ B) :
    -(B / 65536 + 1665) ≤ r ∧ r ≤ B / 65536 + 1665 := by
  constructor <;> omega

/-- The value modulo `q`: `r ≡ v · 2^-16`, written as `r · 2^16 ≡ v`. -/
theorem montgomery_zmod {r v k : ℤ} (h : r * 65536 = v - k * 3329) :
    ((r : ZMod 3329) * 65536 = (v : ZMod 3329)) := by
  have h' : ((r * 65536 : ℤ) : ZMod 3329) = ((v - k * 3329 : ℤ) : ZMod 3329) := by rw [h]
  have hq : ((3329 : ℤ) : ZMod 3329) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3329 3329).2 (by norm_num)
  simp only [Int.cast_mul, Int.cast_sub, hq, mul_zero, sub_zero] at h'
  exact h'

/-! ## Barrett reduction -/

/-- The arithmetic of `barrett_reduce_element`: the quotient `Q = ⌊(20159 v + 2^25) / 2^26⌋` is a
rounding of `v / q`. -/
theorem barrett_arith (v : ℤ) (h1 : -31625 ≤ v) (h2 : v ≤ 31625) :
    let Q := (v * 20159 + 33554432) / 67108864
    (-10 : ℤ) ≤ Q ∧ Q ≤ 10 ∧ -1664 ≤ v - Q * 3329 ∧ v - Q * 3329 ≤ 1664 := by
  intro Q
  have hq1 : 0 ≤ v * 20159 + 33554432 - 67108864 * Q := by omega
  have hq2 : v * 20159 + 33554432 - 67108864 * Q < 67108864 := by omega
  clear_value Q
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Barrett reduction.** For `|v| ≤ 31625`, `barrett_reduce_element v` returns `v - Q · q` for
the rounding `Q` of `v / q`, which lies in `[-1664, 1664]`. -/
theorem barrett_reduce_spec (v : Std.I16) (h1 : -31625 ≤ v.val) (h2 : v.val ≤ 31625) :
    vector.portable.arithmetic.barrett_reduce_element v ⦃ r =>
      ∃ Q : ℤ, r.val = v.val - Q * 3329 ∧ -1664 ≤ r.val ∧ r.val ≤ 1664 ⦄ := by
  unfold vector.portable.arithmetic.barrett_reduce_element vector.traits.BARRETT_R
  simp only [I32.Insts.Libcrux_secretsIntCastOps.as_i16, I16.Insts.Libcrux_secretsIntCastOps.as_i32,
    vector.traits.FIELD_MODULUS, vector.traits.BARRETT_SHIFT,
    vector.portable.arithmetic.BARRETT_MULTIPLIER]
  obtain ⟨a1, a2, a3, a4⟩ := barrett_arith v.val h1 h2
  have hc : ((1 : ℤ) <<< 26).bmod I32.size / 2 = 33554432 := by
    simp [I32.size, I32.numBits, Int.shiftLeft_eq, Int.bmod]
  have hQ := bmod16_of_le (x := (v.val * 20159 + 33554432) / 67108864) (by omega) (by omega)
  step* <;> simp_all [IScalar.cast_val_eq, Int.shiftRight_eq_div_pow, i16_min,
    i16_max] <;> omega

/-! ## Montgomery multiplication -/

/-- The product of two `i16` values fits the hypothesis of `montgomery_reduce_spec`. -/
theorem i16_mul_bound (a b : Std.I16) :
    -(2 ^ 30) ≤ a.val * b.val ∧ a.val * b.val ≤ 2 ^ 30 := by
  have ha : -32768 ≤ a.val ∧ a.val ≤ 32767 := by scalar_tac
  have hb : -32768 ≤ b.val ∧ b.val ≤ 32767 := by scalar_tac
  constructor <;> nlinarith

/-- **Montgomery multiplication** of two `i16` values: `r · 2^16 = a · b - k · q`. -/
theorem montgomery_multiply_spec (a b : Std.I16) :
    vector.portable.arithmetic.montgomery_multiply_fe_by_fer a b ⦃ r =>
      ∃ k : ℤ, r.val * 65536 = a.val * b.val - k * 3329 ∧ -32768 ≤ k ∧ k ≤ 32767 ⦄ := by
  unfold vector.portable.arithmetic.montgomery_multiply_fe_by_fer
  simp only [I16.Insts.Libcrux_secretsIntCastOps.as_i32]
  obtain ⟨h1, h2⟩ := i16_mul_bound a b
  step*
  have hp : product.val = a.val * b.val := by simpa using product_post
  rw [← hp]
  exact montgomery_reduce_spec product (by omega) (by omega)

/-! ## The reductions as functions

Both reductions return a value that their input determines. Naming these values turns the
specifications into equations, which compose through chains of array updates. -/

/-- The value of `montgomery_reduce_element v`: `(v - K · q) / 2^16`, with `K` the low 16 bits of
`62209 · v`. -/
def montRed (v : ℤ) : ℤ := (v - Int.bmod (v * 62209) 65536 * 3329) / 65536

/-- A Montgomery reduction is unique: two values `r` with `r · 2^16 = v - k · q` and `k` in the range
of an `i16` are equal. -/
theorem montgomery_unique {r r' v k k' : ℤ} (h : r * 65536 = v - k * 3329)
    (h' : r' * 65536 = v - k' * 3329) (hk1 : -32768 ≤ k) (hk2 : k ≤ 32767)
    (hk1' : -32768 ≤ k') (hk2' : k' ≤ 32767) : r = r' := by
  have hd : (r - r') * 65536 = (k' - k) * 3329 := by linarith
  have h65 : (65536 : ℤ) ∣ (k' - k) * 3329 := ⟨r - r', by linarith⟩
  have hc : IsCoprime (65536 : ℤ) 3329 := by
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  have h1 : (65536 : ℤ) ∣ k' - k := hc.dvd_of_dvd_mul_right h65
  obtain ⟨c, hc'⟩ := h1
  have : c = 0 := by omega
  subst this
  have : r - r' = 0 := by
    have : (r - r') * 65536 = 0 := by rw [hd]; simp [show k' - k = 0 by omega]
    simpa using this
  linarith

/-- `montRed v` is a Montgomery reduction of `v`. -/
theorem montRed_spec (v : ℤ) (h1 : -(2 ^ 30) ≤ v) (h2 : v ≤ 2 ^ 30) :
    montRed v * 65536 = v - Int.bmod (v * 62209) 65536 * 3329 ∧
      -32768 ≤ Int.bmod (v * 62209) 65536 ∧ Int.bmod (v * 62209) 65536 ≤ 32767 := by
  obtain ⟨-, -, a3, a4, a5⟩ := montgomery_arith v h1 h2
  refine ⟨?_, a4, a5⟩
  unfold montRed
  rw [← a3, Int.mul_ediv_cancel _ (by norm_num), a3]

/-- Any Montgomery reduction of `v` is `montRed v`. -/
theorem eq_montRed {r v k : ℤ} (h : r * 65536 = v - k * 3329) (hk1 : -32768 ≤ k)
    (hk2 : k ≤ 32767) (h1 : -(2 ^ 30) ≤ v) (h2 : v ≤ 2 ^ 30) : r = montRed v := by
  obtain ⟨a, b, c⟩ := montRed_spec v h1 h2
  exact montgomery_unique h a hk1 hk2 b c

/-- **Montgomery multiplication**, as an equation: `montgomery_multiply_fe_by_fer a b` returns
`montRed (a · b)`. -/
theorem montgomery_multiply_eq (a b : Std.I16) :
    vector.portable.arithmetic.montgomery_multiply_fe_by_fer a b ⦃ r =>
      r.val = montRed (a.val * b.val) ⦄ := by
  refine WP.spec_mono (montgomery_multiply_spec a b) ?_
  rintro r ⟨k, hk, hk1, hk2⟩
  obtain ⟨h1, h2⟩ := i16_mul_bound a b
  exact eq_montRed hk hk1 hk2 h1 h2

/-- The bound of `montRed (b · z)` for a lane `|b| ≤ 2^15` and a twiddle
`|z| ≤ 1664`. -/
theorem montRed_mul_bound {b z : ℤ} (hb1 : -32768 ≤ b) (hb2 : b ≤ 32768) (hz1 : -1664 ≤ z)
    (hz2 : z ≤ 1664) : -2497 ≤ montRed (b * z) ∧ montRed (b * z) ≤ 2497 := by
  have h1 : b * z ≤ 54525952 := by nlinarith
  have h2 : -54525952 ≤ b * z := by nlinarith
  obtain ⟨a, c, d⟩ := montRed_spec (b * z) (by omega) (by omega)
  generalize Int.bmod (b * z * 62209) 65536 = K at *
  generalize montRed (b * z) = r at *
  generalize b * z = p at *
  constructor <;> omega

/-- `montRed v ≡ v · 2^-16 (mod q)`, with `2^-16 ≡ 169`. -/
theorem montRed_zmod (v : ℤ) (h1 : -(2 ^ 30) ≤ v) (h2 : v ≤ 2 ^ 30) :
    (montRed v : ZMod 3329) = (v : ZMod 3329) * 169 := by
  have h := montgomery_zmod (montRed_spec v h1 h2).1
  have : (montRed v : ZMod 3329) = (montRed v : ZMod 3329) * 65536 * 169 := by
    rw [mul_assoc, show (65536 * 169 : ZMod 3329) = 1 by decide, mul_one]
  rw [this, h]

/-- The value of `barrett_reduce_element v`: `v - Q · q` with `Q = ⌊(20159 v + 2^25) / 2^26⌋`. -/
def barRed (v : ℤ) : ℤ := v - (v * 20159 + 33554432) / 67108864 * 3329

/-- **Barrett reduction**, as an equation, with its bound and residue. -/
theorem barrett_reduce_eq (v : Std.I16) (h1 : -31625 ≤ v.val) (h2 : v.val ≤ 31625) :
    vector.portable.arithmetic.barrett_reduce_element v ⦃ r => r.val = barRed v.val ⦄ := by
  refine WP.spec_mono (barrett_reduce_spec v h1 h2) ?_
  rintro r ⟨Q, hQ, hr1, hr2⟩
  obtain ⟨-, -, a3, a4⟩ := barrett_arith v.val h1 h2
  unfold barRed
  generalize (v.val * 20159 + 33554432) / 67108864 = Q' at *
  have : Q = Q' := by omega
  subst this; exact hQ

/-- A value `v - Q · q` in `[-1664, 1664]` is `barRed v`. -/
theorem eq_barRed {v y Q : ℤ} (h1 : -31625 ≤ v) (h2 : v ≤ 31625) (hy : y = v - Q * 3329)
    (hy1 : -1664 ≤ y) (hy2 : y ≤ 1664) : y = barRed v := by
  obtain ⟨-, -, a3, a4⟩ := barrett_arith v h1 h2
  unfold barRed at *
  generalize (v * 20159 + 33554432) / 67108864 = Q' at *
  have : Q = Q' := by omega
  subst this; exact hy

/-- The bound of `barRed`. -/
theorem barRed_bound {v : ℤ} (h1 : -31625 ≤ v) (h2 : v ≤ 31625) :
    -1664 ≤ barRed v ∧ barRed v ≤ 1664 := by
  obtain ⟨-, -, a3, a4⟩ := barrett_arith v h1 h2
  exact ⟨a3, a4⟩

/-- `barRed v ≡ v (mod q)`. -/
theorem barRed_zmod (v : ℤ) : (barRed v : ZMod 3329) = v := by
  have hq : ((3329 : ℤ) : ZMod 3329) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3329 3329).2 (by norm_num)
  simp only [barRed, Int.cast_sub, Int.cast_mul, hq, mul_zero, sub_zero]

/-- **Montgomery reduction**, as an equation. -/
theorem montgomery_reduce_eq (v : Std.I32) (h1 : -(2 ^ 30) ≤ v.val) (h2 : v.val ≤ 2 ^ 30) :
    vector.portable.arithmetic.montgomery_reduce_element v ⦃ r => r.val = montRed v.val ⦄ := by
  refine WP.spec_mono (montgomery_reduce_spec v h1 h2) ?_
  rintro r ⟨k, hk, hk1, hk2⟩
  exact eq_montRed hk hk1 hk2 h1 h2

/-- The bound of `montRed v` for `|v| ≤ V ≤ 2^30`. -/
theorem montRed_bound {v V : ℤ} (h1 : -V ≤ v) (h2 : v ≤ V) (hV : V ≤ 2 ^ 30) :
    -(V / 65536 + 1665) ≤ montRed v ∧ montRed v ≤ V / 65536 + 1665 := by
  obtain ⟨a, b, c⟩ := montRed_spec v (by omega) (by omega)
  exact montgomery_bound a b c h1 h2
