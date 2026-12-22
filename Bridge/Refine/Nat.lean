module

public import Bridge.Refine.Word
import Mathlib.Tactic.IntervalCases

/-!
# Machine integers named by natural numbers

The models compute with natural numbers, the translated code with `u32`, `u64` and `usize`. `u32 n`
is the `u32` of value `n mod 2^32`, and likewise `u64` and `usz`. The lemmas push these through
Rust's arithmetic, which wraps around: `u32 a + u32 b = u32 (a + b)`. A bound is needed only where
the natural number is read back or divided.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Bridge.Refine

/-- The `u32` of value `n mod 2^32`. -/
def u32 (n : ℕ) : Std.U32 := ⟨BitVec.ofNat 32 n⟩

/-- The `u64` of value `n mod 2^64`. -/
def u64 (n : ℕ) : Std.U64 := ⟨BitVec.ofNat 64 n⟩

/-- The `usize` of value `n`, modulo the size of `usize`. -/
def usz (n : ℕ) : Std.Usize := ⟨BitVec.ofNat _ n⟩

/-- A `usize` holds every number below `2^32`, on every supported target. -/
theorem lt_usize {n : ℕ} (h : n < 2 ^ 32) : n < 2 ^ UScalarTy.Usize.numBits := by
  have hsize : 2 ^ 32 ≤ Std.Usize.size := by scalar_tac
  have hdef : Std.Usize.size = 2 ^ UScalarTy.Usize.numBits := by
    simp [Std.Usize.size, Std.Usize.numBits]
  exact h.trans_le (hdef ▸ hsize)

/-- The value of `u32 n`. -/
theorem u32_val_mod (n : ℕ) : (u32 n).val = n % 2 ^ 32 := BitVec.toNat_ofNat _ _

/-- The value of `u64 n`. -/
theorem u64_val_mod (n : ℕ) : (u64 n).val = n % 2 ^ 64 := BitVec.toNat_ofNat _ _

/-- The value of `u32 n` for `n < 2^32`. -/
theorem u32_val {n : ℕ} (h : n < 2 ^ 32) : (u32 n).val = n := by
  rw [u32_val_mod, Nat.mod_eq_of_lt h]

/-- The value of `u64 n` for `n < 2^64`. -/
theorem u64_val {n : ℕ} (h : n < 2 ^ 64) : (u64 n).val = n := by
  rw [u64_val_mod, Nat.mod_eq_of_lt h]

/-- The value of `usz n` for `n < 2^32`. -/
theorem usz_val {n : ℕ} (h : n < 2 ^ 32) : (usz n).val = n := by
  change (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_usize h)]

/-- A bit vector is named by its value. -/
theorem ofNat_toNat {w : ℕ} (x : BitVec w) : BitVec.ofNat w x.toNat = x :=
  BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt x.isLt))

/-- Every `u32` is named by its value. -/
@[simp] theorem u32_of_val (x : Std.U32) : u32 x.val = x :=
  congrArg UScalar.mk (ofNat_toNat x.bv)

/-- Every `u64` is named by its value. -/
@[simp] theorem u64_of_val (x : Std.U64) : u64 x.val = x :=
  congrArg UScalar.mk (ofNat_toNat x.bv)

/-- Every `usize` is named by its value. -/
@[simp] theorem usz_of_val (x : Std.Usize) : usz x.val = x :=
  congrArg UScalar.mk (ofNat_toNat x.bv)

/-- A `u32` of value `n` is `u32 n`. -/
theorem eq_u32 {x : Std.U32} {n : ℕ} (h : x.val = n) : x = u32 n := by rw [← h, u32_of_val]

/-- A `usize` of value `n` is `usz n`. -/
theorem eq_usz {x : Std.Usize} {n : ℕ} (h : x.val = n) : x = usz n := by rw [← h, usz_of_val]

/-- `u32` numbers below `2^32` are equal only if the values are. -/
theorem u32_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : u32 a = u32 b ↔ a = b :=
  ⟨fun h => by rw [← u32_val ha, h, u32_val hb], fun h => by rw [h]⟩

/-! ## Arithmetic -/

/-- Addition of `u32`. -/
theorem u32_add (a b : ℕ) : Std.U32.wrapping_add (u32 a) (u32 b) = u32 (a + b) :=
  congrArg UScalar.mk (BitVec.ofNat_add a b).symm

/-- Addition of `u64`. -/
theorem u64_add (a b : ℕ) : Std.U64.wrapping_add (u64 a) (u64 b) = u64 (a + b) :=
  congrArg UScalar.mk (BitVec.ofNat_add a b).symm

/-- Addition of `usize`. -/
theorem usz_add (a b : ℕ) : Std.Usize.wrapping_add (usz a) (usz b) = usz (a + b) :=
  congrArg UScalar.mk (BitVec.ofNat_add a b).symm

/-- Multiplication of `u32`. -/
theorem u32_mul (a b : ℕ) : Std.U32.wrapping_mul (u32 a) (u32 b) = u32 (a * b) :=
  congrArg UScalar.mk (BitVec.ofNat_mul a b).symm

/-- Multiplication of `usize`. -/
theorem usz_mul (a b : ℕ) : Std.Usize.wrapping_mul (usz a) (usz b) = usz (a * b) :=
  congrArg UScalar.mk (BitVec.ofNat_mul a b).symm

/-- Subtraction in `BitVec`, without a borrow. -/
theorem ofNat_sub {w a b : ℕ} (h : b ≤ a) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  rw [sub_eq_iff_eq_add, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

/-- Subtraction of `u32`. -/
theorem u32_sub {a b : ℕ} (h : b ≤ a) : Std.U32.wrapping_sub (u32 a) (u32 b) = u32 (a - b) :=
  congrArg UScalar.mk (ofNat_sub h)

/-- Subtraction of `u64`. -/
theorem u64_sub {a b : ℕ} (h : b ≤ a) : Std.U64.wrapping_sub (u64 a) (u64 b) = u64 (a - b) :=
  congrArg UScalar.mk (ofNat_sub h)

/-- Subtraction of `usize`. -/
theorem usz_sub {a b : ℕ} (h : b ≤ a) : Std.Usize.wrapping_sub (usz a) (usz b) = usz (a - b) :=
  congrArg UScalar.mk (ofNat_sub h)

/-- A left shift in `BitVec` multiplies. -/
theorem ofNat_shiftLeft (w a s : ℕ) :
    (BitVec.ofNat w a).shiftLeft s = BitVec.ofNat w (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat w a) <<< s).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod]

/-- A right shift in `BitVec` divides. -/
theorem ofNat_shiftRight {w a : ℕ} (s : ℕ) (h : a < 2 ^ w) :
    (BitVec.ofNat w a).ushiftRight s = BitVec.ofNat w (a / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat w a) >>> s).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt h)]

/-- `x << s` on `u32`, for `s < 32`. -/
theorem u32_shl (a : ℕ) {s : ℕ} (hs : s < 32) :
    Std.U32.wrapping_shl (u32 a) (u32 s) = u32 (a * 2 ^ s) := by
  apply UScalar.eq_of_val_eq
  change (Std.U32.wrapping_shl (u32 a) (u32 s)).bv.toNat = _
  rw [Std.U32.wrapping_shl_bv_eq, u32_val (by omega), Nat.mod_eq_of_lt hs]
  exact congrArg BitVec.toNat (ofNat_shiftLeft 32 a s)

/-- `x << s` on `u64`, for `s < 64`. -/
theorem u64_shl (a : ℕ) {s : ℕ} (hs : s < 64) :
    Std.U64.wrapping_shl (u64 a) (u32 s) = u64 (a * 2 ^ s) := by
  apply UScalar.eq_of_val_eq
  change (Std.U64.wrapping_shl (u64 a) (u32 s)).bv.toNat = _
  rw [Std.U64.wrapping_shl_bv_eq, u32_val (by omega), Nat.mod_eq_of_lt hs]
  exact congrArg BitVec.toNat (ofNat_shiftLeft 64 a s)

/-- `x >> s` on `u32`, for `s < 32`. -/
theorem u32_shr {a : ℕ} (ha : a < 2 ^ 32) {s : ℕ} (hs : s < 32) :
    Std.U32.wrapping_shr (u32 a) (u32 s) = u32 (a / 2 ^ s) := by
  apply UScalar.eq_of_val_eq
  change (Std.U32.wrapping_shr (u32 a) (u32 s)).bv.toNat = _
  rw [Std.U32.wrapping_shr_bv_eq, u32_val (by omega), Nat.mod_eq_of_lt hs]
  exact congrArg BitVec.toNat (ofNat_shiftRight s ha)

/-- `x >> s` on `u64`, for `s < 64`. -/
theorem u64_shr {a : ℕ} (ha : a < 2 ^ 64) {s : ℕ} (hs : s < 64) :
    Std.U64.wrapping_shr (u64 a) (u32 s) = u64 (a / 2 ^ s) := by
  apply UScalar.eq_of_val_eq
  change (Std.U64.wrapping_shr (u64 a) (u32 s)).bv.toNat = _
  rw [Std.U64.wrapping_shr_bv_eq, u32_val (by omega), Nat.mod_eq_of_lt hs]
  exact congrArg BitVec.toNat (ofNat_shiftRight s ha)

/-- A mask of `k` ones in `BitVec` reduces modulo `2^k`. -/
theorem ofNat_and_mask (w a : ℕ) {k : ℕ} (hk : k ≤ w) :
    BitVec.ofNat w a &&& BitVec.ofNat w (2 ^ k - 1) = BitVec.ofNat w (a % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hle : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hk
  have hpos : 0 < 2 ^ k := by positivity
  have hlt : a % 2 ^ k < 2 ^ w := (Nat.mod_lt _ hpos).trans_le hle
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ w by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hlt]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hk)

/-- `x & (2^k - 1)` on `u32`. -/
theorem u32_and_mask (a : ℕ) {k : ℕ} (hk : k ≤ 32) :
    u32 a &&& u32 (2 ^ k - 1) = u32 (a % 2 ^ k) :=
  congrArg UScalar.mk (ofNat_and_mask 32 a hk)

/-- `x & (2^k - 1)` on `u64`. -/
theorem u64_and_mask (a : ℕ) {k : ℕ} (hk : k ≤ 64) :
    u64 a &&& u64 (2 ^ k - 1) = u64 (a % 2 ^ k) :=
  congrArg UScalar.mk (ofNat_and_mask 64 a hk)

/-- The lowest bit of a `u32`. -/
theorem u32_and_one (a : ℕ) : u32 a &&& 1#u32 = u32 (a % 2) := by
  have h : (1#u32 : Std.U32) = u32 (2 ^ 1 - 1) := eq_u32 rfl
  rw [h, u32_and_mask _ (by norm_num), pow_one]

/-- `x ^ 1` on `u32`. -/
theorem u32_xor_one (a : ℕ) : u32 a ^^^ 1#u32 = u32 (Nat.xor a 1) := by
  have h : (1#u32 : Std.U32) = u32 1 := eq_u32 rfl
  rw [h]
  refine congrArg UScalar.mk (BitVec.eq_of_toNat_eq ?_)
  change (BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 1).toNat = (BitVec.ofNat 32 (a ^^^ 1)).toNat
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.xor_mod_two_pow]

/-- A `u32` below `2^32` is zero only if its value is. -/
theorem u32_eq_zero {a : ℕ} (h : a < 2 ^ 32) : u32 a = 0#u32 ↔ a = 0 := by
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  rw [h0, u32_inj h (by norm_num)]

/-- `u32::MAX >> (32 - k)` is the mask of `k` ones, for `0 < k ≤ 32`. -/
theorem u32_max_shr {k : ℕ} (h0 : 0 < k) (hk : k ≤ 32) :
    Std.U32.wrapping_shr core.num.U32.MAX (u32 (32 - k)) = u32 (2 ^ k - 1) := by
  have hmax : core.num.U32.MAX = u32 (2 ^ 32 - 1) := eq_u32 rfl
  rw [hmax, u32_shr (by omega) (by omega)]
  congr 1
  interval_cases k <;> rfl

/-- `u64::MAX >> (64 - k)` is the mask of `k` ones, for `0 < k ≤ 64`. -/
theorem u64_max_shr {k : ℕ} (h0 : 0 < k) (hk : k ≤ 64) :
    Std.U64.wrapping_shr core.num.U64.MAX (u32 (64 - k)) = u64 (2 ^ k - 1) := by
  have hmax : core.num.U64.MAX = u64 (2 ^ 64 - 1) := by
    rw [← u64_of_val core.num.U64.MAX]
    congr 1
  rw [hmax, u64_shr (by omega) (by omega)]
  congr 1
  interval_cases k <;> rfl

/-- `a / b` on `u32`. -/
theorem u32_div {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h0 : b ≠ 0) :
    (u32 a / u32 b : Result Std.U32) = ok (u32 (a / b)) := by
  have hbv : (u32 b).bv ≠ 0 := fun h => h0 (by
    rw [← u32_val hb]
    simp [UScalar.val, h])
  change UScalar.div (u32 a) (u32 b) = _
  simp only [UScalar.div, bne_iff_ne, ne_eq, hbv, not_false_eq_true, ite_true]
  refine congrArg ok (eq_u32 ?_)
  change (BitVec.udiv (u32 a).bv (u32 b).bv).toNat = _
  exact BitVec.toNat_udiv.trans (congrArg₂ _ (u32_val ha) (u32_val hb))

/-- `a / b` on `usize`. -/
theorem usz_div {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h0 : b ≠ 0) :
    (usz a / usz b : Result Std.Usize) = ok (usz (a / b)) := by
  obtain ⟨c, hc, h⟩ := div_eq (usz a) (usz b) ((usz_val hb).symm ▸ h0)
  rw [h, eq_usz hc, usz_val ha, usz_val hb]

/-- `a.div_ceil(b)` on `u32`. -/
theorem u32_div_ceil {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h0 : b ≠ 0) :
    core.num.U32.div_ceil (u32 a) (u32 b) = ok (u32 ((a + b - 1) / b)) := by
  have hb' : (u32 b).val ≠ 0 := by rwa [u32_val hb]
  simp only [core.num.U32.div_ceil, UScalar.div_ceil, hb', ↓reduceDIte]
  refine congrArg ok (eq_u32 ?_)
  rw [UScalar.ofNatCore_val_eq, u32_val ha, u32_val hb, Nat.ceilDiv_eq_add_pred_div]

/-- `a.div_ceil(b)` on `usize`. -/
theorem usz_div_ceil {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h0 : b ≠ 0) :
    core.num.Usize.div_ceil (usz a) (usz b) = ok (usz ((a + b - 1) / b)) := by
  have hb' : (usz b).val ≠ 0 := by rwa [usz_val hb]
  simp only [core.num.Usize.div_ceil, UScalar.div_ceil, hb', ↓reduceDIte]
  refine congrArg ok (eq_usz ?_)
  rw [UScalar.ofNatCore_val_eq, usz_val ha, usz_val hb, Nat.ceilDiv_eq_add_pred_div]

/-! ## Conversions -/

/-- `n as usize` for a `u32`. -/
theorem cast_u32 {n : ℕ} (h : n < 2 ^ 32) : UScalar.cast .Usize (u32 n) = usz n := by
  refine eq_usz ?_
  change (BitVec.setWidth _ (u32 n).bv).toNat = n
  rw [BitVec.toNat_setWidth]
  change (u32 n).val % _ = n
  rw [u32_val h, Nat.mod_eq_of_lt (lt_usize h)]

/-- `n as u32` for a `usize`. -/
theorem cast_usz {n : ℕ} (h : n < 2 ^ 32) : UScalar.cast .U32 (usz n) = u32 n := by
  refine eq_u32 ?_
  change (BitVec.setWidth 32 (usz n).bv).toNat = n
  rw [BitVec.toNat_setWidth]
  change (usz n).val % _ = n
  rw [usz_val h, Nat.mod_eq_of_lt h]

/-- `n as u32` for a `u64`. -/
theorem cast_u64 {n : ℕ} (h : n < 2 ^ 32) : UScalar.cast .U32 (u64 n) = u32 n := by
  refine eq_u32 ?_
  change (BitVec.setWidth 32 (u64 n).bv).toNat = n
  rw [BitVec.toNat_setWidth]
  change (u64 n).val % _ = n
  rw [u64_val (by omega), Nat.mod_eq_of_lt h]

/-- `u32::try_from(x).unwrap()` for a `usize` that fits. -/
theorem try_from_usize {x : Std.Usize} {n : ℕ} (hx : x.val = n) (h : n < 2 ^ 32) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from x = ok (.Ok (u32 n)) := by
  have hle : x.val ≤ UScalar.max .U32 := by
    scalar_tac
  rw [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from, core.num.tryFromUScalar,
    ite_eq_left hle, eq_usz hx, cast_usz h]

end Bridge.Refine
