module

public import Bridge.Refine.Checked
import all Init.Internal.Order.Basic
import all Aeneas.Std.Array.Core

/-!
# Two builds of the same code

Rust's `a + b` panics on overflow in a build with overflow checks and wraps around in one without
them. `Agrees x y` says that whenever `x` returns, `y` returns the same value. It is what holds
between a function of the build with checks and the same function of the build without them, since
a check can only stop the program. The rules below prove it by walking through the two bodies side
by side: a checked operation that returns gives the wrapped value, and an assertion that returns
does nothing. `Bridge.Refine.AgreeTactic` applies them to translated code.

A loop, and a recursive function, is a least fixed point. `admissible_agrees` is what the
induction principle that Lean generates for them (`fixpoint_induct`) asks for.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Aeneas.Data.Coinductive
open Lean.Order

universe u v w w' w''

namespace Bridge.Refine

/-- Whenever `x` returns, `y` returns the same value. -/
def Agrees {α : Type u} (x y : Result α) : Prop := ∀ v, x = ok v → y = ok v

namespace Agrees

variable {α : Type u} {β : Type v}

/-- A program agrees with itself. -/
theorem refl (x : Result α) : Agrees x x := fun _ h => h

/-- Agreement chains. -/
theorem trans {x y z : Result α} (h : Agrees x y) (h' : Agrees y z) : Agrees x z :=
  fun v e => h' v (h v e)

/-! ## Sequences of steps -/

/-- What a sequence of two steps that returns did. -/
theorem of_bind_eq_ok {x : Result α} {f : α → Result β} {v : β} (h : Std.bind x f = ok v) :
    ∃ a, x = ok a ∧ f a = ok v := by
  cases x using Result.cases with
  | ret a => exact ⟨a, rfl, (Std.bind_ok a f).symm.trans h⟩
  | vis i k =>
    cases i with
    | fail e =>
      have e' : Result.vis (.fail e) k = (fail e : Result α) := by
        rw [Result.fail_eq_vis]
        exact congrArg _ (funext fun a => a.elim)
      rw [e'] at h
      simp at h
  | div => simp at h

/-- Sequences agree if their steps do. -/
theorem bind {x y : Result α} {f g : α → Result β} (h : Agrees x y)
    (hf : ∀ a, Agrees (f a) (g a)) : Agrees (Std.bind x f) (Std.bind y g) := by
  intro v e
  obtain ⟨a, ha, hv⟩ := of_bind_eq_ok e
  rw [h a ha, Std.bind_ok]
  exact hf a v hv

/-- A step that the other side does not have, such as an assertion, can be left out if the rest
agrees whatever that step returns. -/
theorem drop {x : Result α} {f : α → Result β} {y : Result β} (h : ∀ a, Agrees (f a) y) :
    Agrees (Std.bind x f) y := by
  intro v e
  obtain ⟨a, -, hv⟩ := of_bind_eq_ok e
  exact h a v hv

/-- Sequences associate. -/
theorem assoc {γ : Type w} {x : Result α} {f : α → Result γ} {g : γ → Result β} {y : Result β}
    (h : Agrees (Std.bind x fun a => Std.bind (f a) g) y) :
    Agrees (Std.bind (Std.bind x f) g) y := by
  rw [Std.bind_assoc]
  exact h

/-- A step on the left that can only return `a`. -/
theorem step {x : Result α} {a : α} (hx : ∀ {b}, x = ok b → b = a) {f : α → Result β}
    {y : Result β} (h : Agrees (f a) y) : Agrees (Std.bind x f) y := by
  intro v e
  obtain ⟨b, hb, hv⟩ := of_bind_eq_ok e
  exact h v (hx hb ▸ hv)

/-- A step on the left that returns `a`. -/
theorem pure_left {a : α} {f : α → Result β} {y : Result β} (h : Agrees (f a) y) :
    Agrees (Std.bind (ok a) f) y := by
  rw [Std.bind_ok]
  exact h

/-- A step on the right that returns `a`. -/
theorem pure_right {a : α} {f : α → Result β} {x : Result β} (h : Agrees x (f a)) :
    Agrees x (Std.bind (ok a) f) := by
  rw [Std.bind_ok]
  exact h

/-- A last step on the left, against a sequence. -/
theorem of_bind_left {x y : Result α} (h : Agrees (Std.bind x ok) y) : Agrees x y :=
  fun v e => h v (by rw [e, Std.bind_ok])

/-- A last step on the right, against a sequence. -/
theorem of_bind_right {x y : Result α} (h : Agrees x (Std.bind y ok)) : Agrees x y := by
  intro v e
  obtain ⟨a, ha, hv⟩ := of_bind_eq_ok (h v e)
  rw [ha, ok_injective hv]

/-- Branches on the same condition. -/
theorem ite {p : Prop} {d d' : Decidable p} {x x' y y' : Result α} (h : Agrees x y)
    (h' : Agrees x' y') : Agrees (@_root_.ite _ p d x x') (@_root_.ite _ p d' y y') := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact h
  · rw [ite_eq_right hp, ite_eq_right hp]
    exact h'

/-! ## Checked operations -/

section

variable {f : Std.Usize → Result β} {g : Std.U32 → Result β} {k : Std.U64 → Result β}
  {y : Result β}

/-- A checked sum on `usize` on the left is the wrapping one. -/
theorem usize_add {a b : Std.Usize} (h : Agrees (f (Std.Usize.wrapping_add a b)) y) :
    Agrees (Std.bind (a + b) f) y := step (fun e => (add_eq_ok e).1) h

/-- A checked difference on `usize` on the left is the wrapping one. -/
theorem usize_sub {a b : Std.Usize} (h : Agrees (f (Std.Usize.wrapping_sub a b)) y) :
    Agrees (Std.bind (a - b) f) y := step (fun e => (sub_eq_ok e).1) h

/-- A checked product on `usize` on the left is the wrapping one. -/
theorem usize_mul {a b : Std.Usize} (h : Agrees (f (Std.Usize.wrapping_mul a b)) y) :
    Agrees (Std.bind (a * b) f) y := step (fun e => (mul_eq_ok e).1) h

/-- A checked sum on `u32` on the left is the wrapping one. -/
theorem u32_add {a b : Std.U32} (h : Agrees (g (Std.U32.wrapping_add a b)) y) :
    Agrees (Std.bind (a + b) g) y := step (fun e => (add_eq_ok e).1) h

/-- A checked difference on `u32` on the left is the wrapping one. -/
theorem u32_sub {a b : Std.U32} (h : Agrees (g (Std.U32.wrapping_sub a b)) y) :
    Agrees (Std.bind (a - b) g) y := step (fun e => (sub_eq_ok e).1) h

/-- A checked product on `u32` on the left is the wrapping one. -/
theorem u32_mul {a b : Std.U32} (h : Agrees (g (Std.U32.wrapping_mul a b)) y) :
    Agrees (Std.bind (a * b) g) y := step (fun e => (mul_eq_ok e).1) h

/-- A checked left shift on `u32` on the left is the wrapping one. -/
theorem u32_shl {a s : Std.U32} (h : Agrees (g (Std.U32.wrapping_shl a s)) y) :
    Agrees (Std.bind (a <<< s) g) y := step u32_shl_eq_ok h

/-- A checked right shift on `u32` on the left is the wrapping one. -/
theorem u32_shr {a s : Std.U32} (h : Agrees (g (Std.U32.wrapping_shr a s)) y) :
    Agrees (Std.bind (a >>> s) g) y := step u32_shr_eq_ok h

/-- A checked sum on `u64` on the left is the wrapping one. -/
theorem u64_add {a b : Std.U64} (h : Agrees (k (Std.U64.wrapping_add a b)) y) :
    Agrees (Std.bind (a + b) k) y := step (fun e => (add_eq_ok e).1) h

/-- A checked difference on `u64` on the left is the wrapping one. -/
theorem u64_sub {a b : Std.U64} (h : Agrees (k (Std.U64.wrapping_sub a b)) y) :
    Agrees (Std.bind (a - b) k) y := step (fun e => (sub_eq_ok e).1) h

/-- A checked product on `u64` on the left is the wrapping one. -/
theorem u64_mul {a b : Std.U64} (h : Agrees (k (Std.U64.wrapping_mul a b)) y) :
    Agrees (Std.bind (a * b) k) y := step (fun e => (mul_eq_ok e).1) h

/-- A checked left shift on `u64` on the left is the wrapping one. -/
theorem u64_shl {a : Std.U64} {s : Std.U32} (h : Agrees (k (Std.U64.wrapping_shl a s)) y) :
    Agrees (Std.bind (a <<< s) k) y := step u64_shl_eq_ok h

/-- A checked right shift on `u64` on the left is the wrapping one. -/
theorem u64_shr {a : Std.U64} {s : Std.U32} (h : Agrees (k (Std.U64.wrapping_shr a s)) y) :
    Agrees (Std.bind (a >>> s) k) y := step u64_shr_eq_ok h

end

/-! ## Signed integers and shifts by a signed distance -/

section

/-- A checked add on `i16` on the left is the wrapping one. -/
theorem i16_add {y : Result β} {f : Std.I16 → Result β} {a b : Std.I16}
    (h : Agrees (f (Std.I16.wrapping_add a b)) y) : Agrees (Std.bind (a + b) f) y :=
  step i16_add_eq_ok h

/-- A checked sub on `i16` on the left is the wrapping one. -/
theorem i16_sub {y : Result β} {f : Std.I16 → Result β} {a b : Std.I16}
    (h : Agrees (f (Std.I16.wrapping_sub a b)) y) : Agrees (Std.bind (a - b) f) y :=
  step i16_sub_eq_ok h

/-- A checked mul on `i16` on the left is the wrapping one. -/
theorem i16_mul {y : Result β} {f : Std.I16 → Result β} {a b : Std.I16}
    (h : Agrees (f (Std.I16.wrapping_mul a b)) y) : Agrees (Std.bind (a * b) f) y :=
  step i16_mul_eq_ok h

/-- A checked add on `i32` on the left is the wrapping one. -/
theorem i32_add {y : Result β} {f : Std.I32 → Result β} {a b : Std.I32}
    (h : Agrees (f (Std.I32.wrapping_add a b)) y) : Agrees (Std.bind (a + b) f) y :=
  step i32_add_eq_ok h

/-- A checked sub on `i32` on the left is the wrapping one. -/
theorem i32_sub {y : Result β} {f : Std.I32 → Result β} {a b : Std.I32}
    (h : Agrees (f (Std.I32.wrapping_sub a b)) y) : Agrees (Std.bind (a - b) f) y :=
  step i32_sub_eq_ok h

/-- A checked mul on `i32` on the left is the wrapping one. -/
theorem i32_mul {y : Result β} {f : Std.I32 → Result β} {a b : Std.I32}
    (h : Agrees (f (Std.I32.wrapping_mul a b)) y) : Agrees (Std.bind (a * b) f) y :=
  step i32_mul_eq_ok h

/-- A checked add on `i64` on the left is the wrapping one. -/
theorem i64_add {y : Result β} {f : Std.I64 → Result β} {a b : Std.I64}
    (h : Agrees (f (Std.I64.wrapping_add a b)) y) : Agrees (Std.bind (a + b) f) y :=
  step i64_add_eq_ok h

/-- A checked sub on `i64` on the left is the wrapping one. -/
theorem i64_sub {y : Result β} {f : Std.I64 → Result β} {a b : Std.I64}
    (h : Agrees (f (Std.I64.wrapping_sub a b)) y) : Agrees (Std.bind (a - b) f) y :=
  step i64_sub_eq_ok h

/-- A checked mul on `i64` on the left is the wrapping one. -/
theorem i64_mul {y : Result β} {f : Std.I64 → Result β} {a b : Std.I64}
    (h : Agrees (f (Std.I64.wrapping_mul a b)) y) : Agrees (Std.bind (a * b) f) y :=
  step i64_mul_eq_ok h

/-- A checked left shift on `u8` by a signed distance on the left is the wrapping one. -/
theorem u8_shl_i {y : Result β} {f : Std.U8 → Result β} {a : Std.U8} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.U8.wrapping_shl a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step u8_shl_i_eq_ok h

/-- A checked right shift on `u8` by a signed distance on the left is the wrapping one. -/
theorem u8_shr_i {y : Result β} {f : Std.U8 → Result β} {a : Std.U8} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.U8.wrapping_shr a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step u8_shr_i_eq_ok h

/-- A checked left shift on `u16` by a signed distance on the left is the wrapping one. -/
theorem u16_shl_i {y : Result β} {f : Std.U16 → Result β} {a : Std.U16} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.U16.wrapping_shl a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step u16_shl_i_eq_ok h

/-- A checked right shift on `u16` by a signed distance on the left is the wrapping one. -/
theorem u16_shr_i {y : Result β} {f : Std.U16 → Result β} {a : Std.U16} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.U16.wrapping_shr a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step u16_shr_i_eq_ok h

/-- A checked left shift on `u32` by a signed distance on the left is the wrapping one. -/
theorem u32_shl_i {y : Result β} {f : Std.U32 → Result β} {a : Std.U32} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.U32.wrapping_shl a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step u32_shl_i_eq_ok h

/-- A checked right shift on `u32` by a signed distance on the left is the wrapping one. -/
theorem u32_shr_i {y : Result β} {f : Std.U32 → Result β} {a : Std.U32} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.U32.wrapping_shr a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step u32_shr_i_eq_ok h

/-- A checked left shift on `u64` by a signed distance on the left is the wrapping one. -/
theorem u64_shl_i {y : Result β} {f : Std.U64 → Result β} {a : Std.U64} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.U64.wrapping_shl a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step u64_shl_i_eq_ok h

/-- A checked right shift on `u64` by a signed distance on the left is the wrapping one. -/
theorem u64_shr_i {y : Result β} {f : Std.U64 → Result β} {a : Std.U64} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.U64.wrapping_shr a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step u64_shr_i_eq_ok h

/-- A checked left shift on `usize` by a signed distance on the left is the wrapping one. -/
theorem usize_shl_i {y : Result β} {f : Std.Usize → Result β} {a : Std.Usize} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.Usize.wrapping_shl a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step usize_shl_i_eq_ok h

/-- A checked right shift on `usize` by a signed distance on the left is the wrapping one. -/
theorem usize_shr_i {y : Result β} {f : Std.Usize → Result β} {a : Std.Usize} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.Usize.wrapping_shr a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step usize_shr_i_eq_ok h

/-- A checked left shift on `i16` by a signed distance on the left is the wrapping one. -/
theorem i16_shl_i {y : Result β} {f : Std.I16 → Result β} {a : Std.I16} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.I16.wrapping_shl a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step i16_shl_i_eq_ok h

/-- A checked right shift on `i16` by a signed distance on the left is the wrapping one. -/
theorem i16_shr_i {y : Result β} {f : Std.I16 → Result β} {a : Std.I16} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.I16.wrapping_shr a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step i16_shr_i_eq_ok h

/-- A checked left shift on `i32` by a signed distance on the left is the wrapping one. -/
theorem i32_shl_i {y : Result β} {f : Std.I32 → Result β} {a : Std.I32} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.I32.wrapping_shl a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step i32_shl_i_eq_ok h

/-- A checked right shift on `i32` by a signed distance on the left is the wrapping one. -/
theorem i32_shr_i {y : Result β} {f : Std.I32 → Result β} {a : Std.I32} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.I32.wrapping_shr a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step i32_shr_i_eq_ok h

/-- A checked left shift on `i64` by a signed distance on the left is the wrapping one. -/
theorem i64_shl_i {y : Result β} {f : Std.I64 → Result β} {a : Std.I64} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.I64.wrapping_shl a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step i64_shl_i_eq_ok h

/-- A checked right shift on `i64` by a signed distance on the left is the wrapping one. -/
theorem i64_shr_i {y : Result β} {f : Std.I64 → Result β} {a : Std.I64} {tys : IScalarTy}
    {s : IScalar tys} (h : Agrees (f (Std.I64.wrapping_shr a (IScalar.hcast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step i64_shr_i_eq_ok h

/-- A checked add on `u8` on the left is the wrapping one. -/
theorem u8_add {y : Result β} {f : Std.U8 → Result β} {a b : Std.U8}
    (h : Agrees (f (Std.U8.wrapping_add a b)) y) : Agrees (Std.bind (a + b) f) y :=
  step u8_add_eq_ok h

/-- A checked sub on `u8` on the left is the wrapping one. -/
theorem u8_sub {y : Result β} {f : Std.U8 → Result β} {a b : Std.U8}
    (h : Agrees (f (Std.U8.wrapping_sub a b)) y) : Agrees (Std.bind (a - b) f) y :=
  step u8_sub_eq_ok h

/-- A checked mul on `u8` on the left is the wrapping one. -/
theorem u8_mul {y : Result β} {f : Std.U8 → Result β} {a b : Std.U8}
    (h : Agrees (f (Std.U8.wrapping_mul a b)) y) : Agrees (Std.bind (a * b) f) y :=
  step u8_mul_eq_ok h

/-- A checked add on `u16` on the left is the wrapping one. -/
theorem u16_add {y : Result β} {f : Std.U16 → Result β} {a b : Std.U16}
    (h : Agrees (f (Std.U16.wrapping_add a b)) y) : Agrees (Std.bind (a + b) f) y :=
  step u16_add_eq_ok h

/-- A checked sub on `u16` on the left is the wrapping one. -/
theorem u16_sub {y : Result β} {f : Std.U16 → Result β} {a b : Std.U16}
    (h : Agrees (f (Std.U16.wrapping_sub a b)) y) : Agrees (Std.bind (a - b) f) y :=
  step u16_sub_eq_ok h

/-- A checked mul on `u16` on the left is the wrapping one. -/
theorem u16_mul {y : Result β} {f : Std.U16 → Result β} {a b : Std.U16}
    (h : Agrees (f (Std.U16.wrapping_mul a b)) y) : Agrees (Std.bind (a * b) f) y :=
  step u16_mul_eq_ok h

/-- A checked left shift on `u8` by an unsigned distance on the left is the wrapping one. -/
theorem u8_shl_u {y : Result β} {f : Std.U8 → Result β} {a : Std.U8} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.U8.wrapping_shl a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step u8_shl_u_eq_ok h

/-- A checked right shift on `u8` by an unsigned distance on the left is the wrapping one. -/
theorem u8_shr_u {y : Result β} {f : Std.U8 → Result β} {a : Std.U8} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.U8.wrapping_shr a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step u8_shr_u_eq_ok h

/-- A checked left shift on `u16` by an unsigned distance on the left is the wrapping one. -/
theorem u16_shl_u {y : Result β} {f : Std.U16 → Result β} {a : Std.U16} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.U16.wrapping_shl a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step u16_shl_u_eq_ok h

/-- A checked right shift on `u16` by an unsigned distance on the left is the wrapping one. -/
theorem u16_shr_u {y : Result β} {f : Std.U16 → Result β} {a : Std.U16} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.U16.wrapping_shr a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step u16_shr_u_eq_ok h

/-- A checked left shift on `u32` by an unsigned distance on the left is the wrapping one. -/
theorem u32_shl_u {y : Result β} {f : Std.U32 → Result β} {a : Std.U32} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.U32.wrapping_shl a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step u32_shl_u_eq_ok h

/-- A checked right shift on `u32` by an unsigned distance on the left is the wrapping one. -/
theorem u32_shr_u {y : Result β} {f : Std.U32 → Result β} {a : Std.U32} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.U32.wrapping_shr a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step u32_shr_u_eq_ok h

/-- A checked left shift on `u64` by an unsigned distance on the left is the wrapping one. -/
theorem u64_shl_u {y : Result β} {f : Std.U64 → Result β} {a : Std.U64} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.U64.wrapping_shl a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step u64_shl_u_eq_ok h

/-- A checked right shift on `u64` by an unsigned distance on the left is the wrapping one. -/
theorem u64_shr_u {y : Result β} {f : Std.U64 → Result β} {a : Std.U64} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.U64.wrapping_shr a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step u64_shr_u_eq_ok h

/-- A checked left shift on `usize` by an unsigned distance on the left is the wrapping one. -/
theorem usize_shl_u {y : Result β} {f : Std.Usize → Result β} {a : Std.Usize} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.Usize.wrapping_shl a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step usize_shl_u_eq_ok h

/-- A checked right shift on `usize` by an unsigned distance on the left is the wrapping one. -/
theorem usize_shr_u {y : Result β} {f : Std.Usize → Result β} {a : Std.Usize} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.Usize.wrapping_shr a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step usize_shr_u_eq_ok h

/-- A checked left shift on `i16` by an unsigned distance on the left is the wrapping one. -/
theorem i16_shl_u {y : Result β} {f : Std.I16 → Result β} {a : Std.I16} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.I16.wrapping_shl a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step i16_shl_u_eq_ok h

/-- A checked right shift on `i16` by an unsigned distance on the left is the wrapping one. -/
theorem i16_shr_u {y : Result β} {f : Std.I16 → Result β} {a : Std.I16} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.I16.wrapping_shr a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step i16_shr_u_eq_ok h

/-- A checked left shift on `i32` by an unsigned distance on the left is the wrapping one. -/
theorem i32_shl_u {y : Result β} {f : Std.I32 → Result β} {a : Std.I32} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.I32.wrapping_shl a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step i32_shl_u_eq_ok h

/-- A checked right shift on `i32` by an unsigned distance on the left is the wrapping one. -/
theorem i32_shr_u {y : Result β} {f : Std.I32 → Result β} {a : Std.I32} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.I32.wrapping_shr a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step i32_shr_u_eq_ok h

/-- A checked left shift on `i64` by an unsigned distance on the left is the wrapping one. -/
theorem i64_shl_u {y : Result β} {f : Std.I64 → Result β} {a : Std.I64} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.I64.wrapping_shl a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a <<< s) f) y :=
  step i64_shl_u_eq_ok h

/-- A checked right shift on `i64` by an unsigned distance on the left is the wrapping one. -/
theorem i64_shr_u {y : Result β} {f : Std.I64 → Result β} {a : Std.I64} {tys : UScalarTy}
    {s : UScalar tys} (h : Agrees (f (Std.I64.wrapping_shr a (UScalar.cast .U32 s))) y) :
    Agrees (Std.bind (a >>> s) f) y :=
  step i64_shr_u_eq_ok h

end

/-! ## Recursion and loops -/

/-- The weakest-precondition semantics in which a failing program meets every condition. -/
@[reducible]
def failingEffect : EffectWP RustEffect where
  State := Unit
  wp _ _ _ := True

instance : EffectWP.Monotonic failingEffect where
  wp_monotonic := by intros; trivial

instance : EffectWP.Conjunctive failingEffect where
  wp_conj := by intros; trivial

section

unseal Result

/-- `DWLP` for `failingEffect` is a condition on the returned value alone. -/
theorem dwlp_iff (x : Result α) (P : α → Prop) :
    DWLP failingEffect x (fun v _ => P v) () ↔ ∀ v, x = ok v → P v := by
  constructor
  · rintro h v rfl
    exact DWLP.ret_iff.1 h
  · intro h
    cases x using Result.cases with
    | ret r => exact DWLP.ret_iff.2 (h r rfl)
    | vis i k => exact DWLP.vis trivial
    | div => exact DWLP.div

end

end Agrees

section

unseal Result

/-- A condition on the value that a program returns, if it does, passes to least upper bounds. -/
theorem admissible_of_ok {α : Type u} (P : α → Prop) :
    admissible (fun x : Result α => ∀ v, x = ok v → P v) := by
  intro c hc h
  exact (Agrees.dwlp_iff _ P).1 (DWLP.admissible Agrees.failingEffect (fun v _ => P v) () c hc
    fun x hx => (Agrees.dwlp_iff x P).2 (h x hx))

end

/-- Agreement with a fixed program passes to least upper bounds. -/
theorem admissible_agrees {α : Type u} (y : Result α) :
    admissible (fun x : Result α => Agrees x y) := admissible_of_ok (fun v => y = ok v)

/-- Agreement of a function with a fixed one passes to least upper bounds. -/
theorem admissible_agrees_fun {A : Sort w} {α : Type u} (g : A → Result α) :
    admissible (fun f : A → Result α => ∀ a, Agrees (f a) (g a)) :=
  admissible_pi _ fun a => admissible_apply (fun _ x => Agrees x (g a)) a (admissible_agrees _)

/-- Agreement of a function of two arguments with a fixed one passes to least upper bounds. -/
theorem admissible_agrees_fun₂ {A : Sort w} {B : Sort w'} {α : Type u} (g : A → B → Result α) :
    admissible (fun f : A → B → Result α => ∀ a b, Agrees (f a b) (g a b)) :=
  admissible_pi _ fun a => admissible_apply (fun _ (f : B → Result α) => ∀ b, Agrees (f b) (g a b))
    a (admissible_agrees_fun _)

/-- Agreement of a function of three arguments with a fixed one passes to least upper bounds. -/
theorem admissible_agrees_fun₃ {A : Sort w} {B : Sort w'} {C : Sort w''} {α : Type u}
    (g : A → B → C → Result α) :
    admissible (fun f : A → B → C → Result α => ∀ a b c, Agrees (f a b c) (g a b c)) :=
  admissible_pi _ fun a => admissible_apply
    (fun _ (f : B → C → Result α) => ∀ b c, Agrees (f b c) (g a b c)) a (admissible_agrees_fun₂ _)

/-- **Loops whose results differ in shape.** If each iteration of `body` that returns continues
with the state with which `body'` continues, or leaves the loop with a result whose image under
`φ` is that of `body'`, then so do the loops. -/
theorem loop_map {σ : Type u} {α : Type v} {β : Type w} (φ : α → β)
    {body : σ → Result (ControlFlow σ α)} {body' : σ → Result (ControlFlow σ β)}
    (h : ∀ s r, body s = ok r →
      body' s = ok (match r with | cont t => cont t | done a => done (φ a)))
    (s : σ) (a : α) (e : loop body s = ok a) : loop body' s = ok (φ a) := by
  revert a s
  refine loop.fixpoint_induct body (fun l => ∀ s a, l s = ok a → loop body' s = ok (φ a)) ?_ ?_
  · exact admissible_pi _ fun s =>
      admissible_apply (fun _ x => ∀ a, x = ok a → loop body' s = ok (φ a)) s
        (admissible_of_ok fun a => loop body' s = ok (φ a))
  · intro l ih s a e
    obtain ⟨r, hr, hv⟩ := Agrees.of_bind_eq_ok e
    rw [loop, h s r hr, Std.bind_ok]
    cases r with
    | cont t => exact ih t a hv
    | done b =>
      have : b = a := ok_injective hv
      exact this ▸ rfl

/-- Loops agree if their bodies do. -/
theorem Agrees.loop {σ : Type u} {α : Type v} {body body' : σ → Result (ControlFlow σ α)}
    (s : σ) (h : ∀ s, Agrees (body s) (body' s)) :
    Agrees (Std.loop body s) (Std.loop body' s) :=
  loop_map id (fun s r e => (h s r e).trans (by cases r <;> rfl)) s

/-- Mapping a list with two functions that agree. -/
theorem mapM_with_length_agrees {T : Type u} {U : Type v} {f f' : T → Result U}
    (h : ∀ a, Agrees (f a) (f' a)) :
    ∀ l : List T, Agrees (List.mapM_with_length f l) (List.mapM_with_length f' l)
  | [] => Agrees.refl _
  | a :: l => by
    simp only [List.mapM_with_length]
    exact Agrees.bind (mapM_with_length_agrees h l) fun _ => Agrees.bind (h a) fun _ =>
      Agrees.refl _

end Bridge.Refine
