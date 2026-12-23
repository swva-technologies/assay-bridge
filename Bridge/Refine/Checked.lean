module

public import Bridge.Refine.Nat

/-!
# Arithmetic with overflow checks

In a build with overflow checks, `a + b` on Rust's integers panics if the sum does not fit; in one
without them it wraps around. Aeneas writes the first as `a + b`, which returns a `Result`, and
the second as `wrapping_add`. The two agree as soon as the first returns: `add_eq_ok` and its
siblings, stated for every unsigned type, say what a checked operation can return; `usize_add`,
`u32_add_ok` and so on say when it does. A checked shift panics if the distance is at least the
width.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Bridge.Refine

/-! ## What a checked operation returns -/

/-- A checked sum is the wrapping one, and fits. -/
theorem add_eq_ok {ty : UScalarTy} {a b c : UScalar ty} (h : a + b = ok c) :
    c = UScalar.wrapping_add a b ∧ a.val + b.val < 2 ^ ty.numBits := by
  have e := UScalar.add_equiv a b
  rw [h] at e
  simp only [match.ok] at e
  exact ⟨(congrArg UScalar.mk e.2.2 : UScalar.mk c.bv = _), e.1⟩

/-- A checked difference is the wrapping one, and not negative. -/
theorem sub_eq_ok {ty : UScalarTy} {a b c : UScalar ty} (h : a - b = ok c) :
    c = UScalar.wrapping_sub a b ∧ b.val ≤ a.val := by
  have e := UScalar.sub_equiv a b
  rw [h] at e
  simp only [match.ok] at e
  exact ⟨(congrArg UScalar.mk e.2.2 : UScalar.mk c.bv = _), e.1⟩

/-- A checked product is the wrapping one, and fits. -/
theorem mul_eq_ok {ty : UScalarTy} {a b c : UScalar ty} (h : a * b = ok c) :
    c = UScalar.wrapping_mul a b ∧ a.val * b.val < 2 ^ ty.numBits := by
  have e := UScalar.mul_equiv a b
  change match (a * b).match with
    | .ok z => _ ∧ _ ∧ _
    | .vis (.fail _) _ => _
    | _ => _ at e
  rw [h] at e
  simp only [match.ok] at e
  exact ⟨(congrArg UScalar.mk e.2.2 : UScalar.mk c.bv = _), by
    have hpos : 0 < 2 ^ ty.numBits := by positivity
    have := e.1
    rw [UScalar.max] at this
    omega⟩

/-! ## When a checked operation returns -/

/-- A checked sum returns if it fits. -/
theorem add_of_lt {ty : UScalarTy} {a b : UScalar ty} (h : a.val + b.val < 2 ^ ty.numBits) :
    a + b = ok (UScalar.wrapping_add a b) := by
  have e := UScalar.add_equiv a b
  cases hr : a + b with
  | ret c => rw [(add_eq_ok hr).1]
  | vis i k => rw [hr] at e; cases i; simp_all [UScalar.inBounds]
  | div => rw [hr] at e; simp at e

/-- A checked difference returns if it is not negative. -/
theorem sub_of_le {ty : UScalarTy} {a b : UScalar ty} (h : b.val ≤ a.val) :
    a - b = ok (UScalar.wrapping_sub a b) := by
  have e := UScalar.sub_equiv a b
  cases hr : a - b with
  | ret c => rw [(sub_eq_ok hr).1]
  | vis i k => rw [hr] at e; cases i; simp at e; omega
  | div => rw [hr] at e; simp at e

/-- A checked product returns if it fits. -/
theorem mul_of_lt {ty : UScalarTy} {a b : UScalar ty} (h : a.val * b.val < 2 ^ ty.numBits) :
    a * b = ok (UScalar.wrapping_mul a b) := by
  have e := UScalar.mul_equiv a b
  change match (a * b).match with
    | .ok z => _ ∧ _ ∧ _
    | .vis (.fail _) _ => _
    | _ => _ at e
  cases hr : a * b with
  | ret c => rw [(mul_eq_ok hr).1]
  | vis i k =>
    rw [hr] at e
    cases i
    simp only [match.vis, UScalar.max] at e
    omega
  | div => rw [hr] at e; simp at e

/-- A checked left shift of `u32` returns if the distance is less than 32. -/
theorem u32_shl_of_lt {a : Std.U32} {s : Std.U32} (h : s.val < 32) :
    a <<< s = ok (Std.U32.wrapping_shl a s) := by
  change UScalar.shiftLeft a s.val = _
  rw [UScalar.shiftLeft, ite_eq_left (show s.val < UScalarTy.U32.numBits from h)]
  refine congrArg ok (congrArg UScalar.mk (Eq.symm ?_) : UScalar.mk _ = UScalar.mk _)
  exact (Std.U32.wrapping_shl_bv_eq a s).trans
    (congrArg (a.bv.shiftLeft ·) (Nat.mod_eq_of_lt h))

/-- A checked left shift of `u32` is the wrapping one. -/
theorem u32_shl_eq_ok {a c : Std.U32} {s : Std.U32} (h : a <<< s = ok c) :
    c = Std.U32.wrapping_shl a s := by
  by_cases hs : s.val < 32
  · exact (Result.ok_injective ((u32_shl_of_lt hs).symm.trans h)).symm
  · change UScalar.shiftLeft a s.val = _ at h
    rw [UScalar.shiftLeft, ite_eq_right (show ¬ s.val < UScalarTy.U32.numBits from hs)] at h
    simp at h

/-- A checked right shift of `u32` returns if the distance is less than 32. -/
theorem u32_shr_of_lt {a : Std.U32} {s : Std.U32} (h : s.val < 32) :
    a >>> s = ok (Std.U32.wrapping_shr a s) := by
  change UScalar.shiftRight a s.val = _
  rw [UScalar.shiftRight, ite_eq_left (show s.val < UScalarTy.U32.numBits from h)]
  refine congrArg ok (congrArg UScalar.mk (Eq.symm ?_) : UScalar.mk _ = UScalar.mk _)
  exact (Std.U32.wrapping_shr_bv_eq a s).trans
    (congrArg (a.bv.ushiftRight ·) (Nat.mod_eq_of_lt h))

/-- A checked right shift of `u32` is the wrapping one. -/
theorem u32_shr_eq_ok {a c : Std.U32} {s : Std.U32} (h : a >>> s = ok c) :
    c = Std.U32.wrapping_shr a s := by
  by_cases hs : s.val < 32
  · exact (Result.ok_injective ((u32_shr_of_lt hs).symm.trans h)).symm
  · change UScalar.shiftRight a s.val = _ at h
    rw [UScalar.shiftRight, ite_eq_right (show ¬ s.val < UScalarTy.U32.numBits from hs)] at h
    simp at h

/-- A checked left shift of `u64` returns if the distance is less than 64. -/
theorem u64_shl_of_lt {a : Std.U64} {s : Std.U32} (h : s.val < 64) :
    a <<< s = ok (Std.U64.wrapping_shl a s) := by
  change UScalar.shiftLeft a s.val = _
  rw [UScalar.shiftLeft, ite_eq_left (show s.val < UScalarTy.U64.numBits from h)]
  refine congrArg ok (congrArg UScalar.mk (Eq.symm ?_) : UScalar.mk _ = UScalar.mk _)
  exact (Std.U64.wrapping_shl_bv_eq a s).trans
    (congrArg (a.bv.shiftLeft ·) (Nat.mod_eq_of_lt h))

/-- A checked left shift of `u64` is the wrapping one. -/
theorem u64_shl_eq_ok {a c : Std.U64} {s : Std.U32} (h : a <<< s = ok c) :
    c = Std.U64.wrapping_shl a s := by
  by_cases hs : s.val < 64
  · exact (Result.ok_injective ((u64_shl_of_lt hs).symm.trans h)).symm
  · change UScalar.shiftLeft a s.val = _ at h
    rw [UScalar.shiftLeft, ite_eq_right (show ¬ s.val < UScalarTy.U64.numBits from hs)] at h
    simp at h

/-- A checked right shift of `u64` returns if the distance is less than 64. -/
theorem u64_shr_of_lt {a : Std.U64} {s : Std.U32} (h : s.val < 64) :
    a >>> s = ok (Std.U64.wrapping_shr a s) := by
  change UScalar.shiftRight a s.val = _
  rw [UScalar.shiftRight, ite_eq_left (show s.val < UScalarTy.U64.numBits from h)]
  refine congrArg ok (congrArg UScalar.mk (Eq.symm ?_) : UScalar.mk _ = UScalar.mk _)
  exact (Std.U64.wrapping_shr_bv_eq a s).trans
    (congrArg (a.bv.ushiftRight ·) (Nat.mod_eq_of_lt h))

/-- A checked right shift of `u64` is the wrapping one. -/
theorem u64_shr_eq_ok {a c : Std.U64} {s : Std.U32} (h : a >>> s = ok c) :
    c = Std.U64.wrapping_shr a s := by
  by_cases hs : s.val < 64
  · exact (Result.ok_injective ((u64_shr_of_lt hs).symm.trans h)).symm
  · change UScalar.shiftRight a s.val = _ at h
    rw [UScalar.shiftRight, ite_eq_right (show ¬ s.val < UScalarTy.U64.numBits from hs)] at h
    simp at h

/-! ## On `usize` -/

/-- A checked sum of `usize` that fits. -/
theorem usize_add {a b : Std.Usize} (h : a.val + b.val ≤ Std.Usize.max) :
    a + b = ok (Std.Usize.wrapping_add a b) := add_of_lt (by have := h; scalar_tac)

/-- A checked sum of `usize` that fits on every supported target. -/
theorem usize_add_of_lt {a b : Std.Usize} (h : a.val + b.val < 2 ^ 32) :
    a + b = ok (Std.Usize.wrapping_add a b) := usize_add (by have := h; scalar_tac)

/-- A checked product of `usize` that fits. -/
theorem usize_mul {a b : Std.Usize} (h : a.val * b.val ≤ Std.Usize.max) :
    a * b = ok (Std.Usize.wrapping_mul a b) := mul_of_lt (by
  have : Std.Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  omega)

/-- A checked difference of `usize` that is not negative. -/
theorem usize_sub {a b : Std.Usize} (h : b.val ≤ a.val) :
    a - b = ok (Std.Usize.wrapping_sub a b) := sub_of_le h

/-! ## On integers named by natural numbers -/

/-- A checked sum of `u32`. -/
theorem u32_add_ok {a b : ℕ} (h : a + b < 2 ^ 32) : u32 a + u32 b = ok (u32 (a + b)) := by
  rw [← u32_add]
  exact add_of_lt (by
    rw [u32_val (by omega), u32_val (by omega)]
    exact h)

/-- A checked sum of a byte and a `u32` shifted by a byte: it fits also when the shift lost
bits. -/
theorem u32_shl_add_ok (a : ℕ) {b : ℕ} (hb : b < 2 ^ 8) :
    u32 (a * 2 ^ 8) + u32 b = ok (u32 (a * 2 ^ 8 + b)) := by
  rw [← u32_add]
  exact add_of_lt (by
    rw [u32_val_mod, u32_val (by omega)]
    change _ < 2 ^ 32
    omega)

/-- A checked product of `u32`. -/
theorem u32_mul_ok {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a * b < 2 ^ 32) :
    u32 a * u32 b = ok (u32 (a * b)) := by
  rw [← u32_mul]
  exact mul_of_lt (by
    rw [u32_val ha, u32_val hb]
    exact h)

/-- A checked difference of `u32`. -/
theorem u32_sub_ok {a b : ℕ} (ha : a < 2 ^ 32) (h : b ≤ a) : u32 a - u32 b = ok (u32 (a - b)) := by
  rw [← u32_sub h]
  exact sub_of_le (by rwa [u32_val ha, u32_val (by omega)])

/-- A checked sum of `u64`. -/
theorem u64_add_ok {a b : ℕ} (h : a + b < 2 ^ 64) : u64 a + u64 b = ok (u64 (a + b)) := by
  rw [← u64_add]
  exact add_of_lt (by
    rw [u64_val (by omega), u64_val (by omega)]
    exact h)

/-- A checked difference of `u64`. -/
theorem u64_sub_ok {a b : ℕ} (ha : a < 2 ^ 64) (h : b ≤ a) : u64 a - u64 b = ok (u64 (a - b)) := by
  rw [← u64_sub h]
  exact sub_of_le (by rwa [u64_val ha, u64_val (by omega)])

/-- A checked sum of `usize`. -/
theorem usz_add_ok {a b : ℕ} (h : a + b < 2 ^ 32) : usz a + usz b = ok (usz (a + b)) := by
  rw [← usz_add]
  exact add_of_lt (by
    rw [usz_val (by omega), usz_val (by omega)]
    exact lt_usize h)

/-- A checked product of `usize`. -/
theorem usz_mul_ok {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a * b < 2 ^ 32) :
    usz a * usz b = ok (usz (a * b)) := by
  rw [← usz_mul]
  exact mul_of_lt (by
    rw [usz_val ha, usz_val hb]
    exact lt_usize h)

/-- A checked difference of `usize`. -/
theorem usz_sub_ok {a b : ℕ} (ha : a < 2 ^ 32) (h : b ≤ a) : usz a - usz b = ok (usz (a - b)) := by
  rw [← usz_sub h]
  exact sub_of_le (by rwa [usz_val ha, usz_val (by omega)])

/-- A checked left shift of `u32`. -/
theorem u32_shl_ok (a : ℕ) {s : ℕ} (hs : s < 32) : u32 a <<< u32 s = ok (u32 (a * 2 ^ s)) := by
  rw [← u32_shl a hs]
  exact u32_shl_of_lt ((u32_val (by omega)).trans_lt hs)

/-- A checked right shift of `u32`. -/
theorem u32_shr_ok {a : ℕ} (ha : a < 2 ^ 32) {s : ℕ} (hs : s < 32) :
    u32 a >>> u32 s = ok (u32 (a / 2 ^ s)) := by
  rw [← u32_shr ha hs]
  exact u32_shr_of_lt ((u32_val (by omega)).trans_lt hs)

/-- A checked left shift of `u64`. -/
theorem u64_shl_ok (a : ℕ) {s : ℕ} (hs : s < 64) : u64 a <<< u32 s = ok (u64 (a * 2 ^ s)) := by
  rw [← u64_shl a hs]
  exact u64_shl_of_lt ((u32_val (by omega)).trans_lt hs)

/-- A checked right shift of `u64`. -/
theorem u64_shr_ok {a : ℕ} (ha : a < 2 ^ 64) {s : ℕ} (hs : s < 64) :
    u64 a >>> u32 s = ok (u64 (a / 2 ^ s)) := by
  rw [← u64_shr ha hs]
  exact u64_shr_of_lt ((u32_val (by omega)).trans_lt hs)

/-- The checked mask of the low `k` bits. -/
theorem u32_max_shr_ok {k : ℕ} (h0 : 0 < k) (hk : k ≤ 32) :
    core.num.U32.MAX >>> u32 (32 - k) = ok (u32 (2 ^ k - 1)) := by
  rw [← u32_max_shr h0 hk]
  exact u32_shr_of_lt ((u32_val (by omega)).trans_lt (by omega))

/-- The checked mask of the low `k` bits of a `u64`. -/
theorem u64_max_shr_ok {k : ℕ} (h0 : 0 < k) (hk : k ≤ 64) :
    core.num.U64.MAX >>> u32 (64 - k) = ok (u64 (2 ^ k - 1)) := by
  rw [← u64_max_shr h0 hk]
  exact u64_shr_of_lt ((u32_val (by omega)).trans_lt (by omega))

/-! ## On `i32` -/

/-- A checked sum of `i32`, given its value. -/
theorem i32_add_ok {a b c : Std.I32} (h : a.val + b.val = c.val) : a + b = ok c := by
  have e := IScalar.add_equiv a b
  have hc := c.hBounds
  cases hr : a + b with
  | ret d =>
    rw [hr] at e
    simp only [match.ok] at e
    exact congrArg ok (IScalar.eq_of_val_eq (e.2.1.trans h))
  | vis i k =>
    rw [hr] at e
    cases i
    simp only [match.vis] at e
    exact absurd (h ▸ hc) e
  | div => rw [hr] at e; simp at e

/-! ## Assertions -/

/-- An assertion that holds does nothing. -/
theorem massert_of {p : Prop} [Decidable p] (h : p) : massert p = ok () := (massert_ok p).2 h

end Bridge.Refine
