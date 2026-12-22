module

public import Aeneas
public import Mathlib.Data.UInt

/-!
# Machine words

Aeneas models Rust's `u64` as `Aeneas.Std.U64`, a wrapper around `BitVec 64`; the models use
Lean's `UInt64`, another such wrapper. `ofUInt64` and `toUInt64` are inverse to each other, and
`ofUInt64` turns each `UInt64` operation into the Rust one.
-/

@[expose] public section

open Aeneas

namespace Bridge.Refine

/-- A `UInt64` as Aeneas's `u64`. -/
def ofUInt64 (x : UInt64) : Std.U64 := ⟨x.toBitVec⟩

/-- Aeneas's `u64` as a `UInt64`. -/
def toUInt64 (x : Std.U64) : UInt64 := ⟨x.bv⟩

/-- `ofUInt64` inverts `toUInt64`. -/
@[simp] theorem ofUInt64_toUInt64 (x : Std.U64) : ofUInt64 (toUInt64 x) = x := rfl

/-- `toUInt64` inverts `ofUInt64`. -/
@[simp] theorem toUInt64_ofUInt64 (x : UInt64) : toUInt64 (ofUInt64 x) = x := rfl

/-- Different `u64` values are different `UInt64` values. -/
theorem toUInt64_injective : Function.Injective toUInt64 := fun x y h => by
  rw [← ofUInt64_toUInt64 x, h, ofUInt64_toUInt64]

/-- XOR of `u64` is XOR of `UInt64`. -/
theorem ofUInt64_xor (x y : UInt64) : ofUInt64 x ^^^ ofUInt64 y = ofUInt64 (x ^^^ y) := rfl

/-- AND of `u64` is AND of `UInt64`. -/
theorem ofUInt64_and (x y : UInt64) : ofUInt64 x &&& ofUInt64 y = ofUInt64 (x &&& y) := rfl

/-- Complement of `u64` is complement of `UInt64`. -/
theorem ofUInt64_not (x : UInt64) : ~~~ofUInt64 x = ofUInt64 (~~~x) := rfl

/-- Rust's `rotate_left` by `n < 64` is the usual pair of shifts. For `n = 0` the right shift is
by 64, which `UInt64` reduces to 0. -/
theorem rotate_left_ofUInt64 (x : UInt64) (n : Std.U32) (hn : n.val < 64) :
    Std.core.num.U64.rotate_left (ofUInt64 x) n =
      ofUInt64 ((x <<< UInt64.ofNat n.val) ||| (x >>> (64 - UInt64.ofNat n.val))) := by
  obtain ⟨b⟩ := x
  refine congrArg Std.UScalar.mk ?_
  change BitVec.rotateLeft b n.val = _
  rcases Nat.eq_zero_or_pos n.val with h0 | hpos
  · rw [h0]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.rotateLeft_def, Nat.shiftRight_eq_zero _ _ b.isLt]
  · have hsub : (18446744073709551616 - n.val % 18446744073709551616) % 64 = 64 - n.val := by
      omega
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.rotateLeft_def, Nat.mod_eq_of_lt hn, hsub]

/-- `wrapping_add` on `usize` does not wrap when the sum fits. -/
theorem val_wrapping_add (a b : Std.Usize) (h : a.val + b.val ≤ Std.Usize.max) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have hsize : Std.Usize.max < Std.Usize.size := by scalar_tac
  rw [Std.Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by simp; omega)

/-- `wrapping_mul` on `usize` does not wrap when the product fits. -/
theorem val_wrapping_mul (a b : Std.Usize) (h : a.val * b.val ≤ Std.Usize.max) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  have hsize : Std.Usize.max < Std.Usize.size := by scalar_tac
  rw [Std.Usize.wrapping_mul_val_eq]
  exact Nat.mod_eq_of_lt (by simp; omega)

/-- `wrapping_sub` on `usize` does not wrap when the difference is not negative. -/
theorem val_wrapping_sub (a b : Std.Usize) (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  change (a.bv - b.bv).toNat = _
  exact BitVec.toNat_sub_of_le h

/-- Rust's `a / m` on `usize`. -/
theorem div_eq (a m : Std.Usize) (hm : m.val ≠ 0) :
    ∃ c : Std.Usize, c.val = a.val / m.val ∧ (a / m : Std.Result Std.Usize) = .ok c := by
  have hbv : m.bv ≠ 0 := fun h0 => hm (by simp [Std.UScalar.val, h0])
  refine ⟨⟨BitVec.udiv a.bv m.bv⟩, BitVec.toNat_udiv, ?_⟩
  change Std.UScalar.div a m = _
  simp only [Std.UScalar.div, bne_iff_ne, ne_eq, hbv, not_false_eq_true, ite_true]

/-- Rust's `a % m` on `usize`. -/
theorem mod_eq (a m : Std.Usize) (hm : m.val ≠ 0) :
    ∃ c : Std.Usize, c.val = a.val % m.val ∧ (a % m : Std.Result Std.Usize) = .ok c := by
  refine ⟨⟨BitVec.umod a.bv m.bv⟩, BitVec.toNat_umod, ?_⟩
  change Std.UScalar.rem a m = _
  simp only [Std.UScalar.rem, bne_iff_ne, ne_eq, hm, not_false_eq_true, ite_true]

/-- Rust's `(i + c) % m` on `usize`, for a sum that cannot overflow on any supported target. -/
theorem wrapping_add_mod (i c m : Std.Usize) (h : i.val + c.val < 2 ^ 32) (hm : m.val ≠ 0) :
    (Std.Usize.wrapping_add i c % m : Std.Result Std.Usize) =
      .ok (Std.UScalar.ofNatCore ((i.val + c.val) % m.val)
        ((Nat.mod_lt _ (Nat.pos_of_ne_zero hm)).trans m.hBounds)) := by
  have hsize : 2 ^ 32 ≤ Std.Usize.size := by scalar_tac
  have hval : (Std.Usize.wrapping_add i c).val = i.val + c.val := by
    rw [Std.Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (by simp; omega)
  change Std.UScalar.rem _ m = _
  simp only [Std.UScalar.rem, bne_iff_ne, ne_eq, hm, not_false_eq_true, ite_true]
  refine congrArg Std.Result.ok (Std.UScalar.eq_of_val_eq ?_)
  rw [Std.UScalar.ofNatCore_val_eq, ← hval]
  exact BitVec.toNat_umod

end Bridge.Refine
