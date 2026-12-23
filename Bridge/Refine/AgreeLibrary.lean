module

public import Bridge.Refine.AgreeTactic

/-!
# Two builds of the standard library's higher-order functions

The functions of Aeneas's model of Rust's standard library are the same for both builds, but some
call a closure of the crate, which differs. The theorems here say that they agree if the closures
do.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

universe u v w

namespace Bridge.Refine

attribute [agrees] Agrees.loop

/-- The two versions of a closure that is called once agree. -/
@[agrees_relation]
structure FnOnceAgrees {S : Type u} {A : Type v} {O : Type w}
    (I I' : core.ops.function.FnOnce S A O) : Prop where
  call_once : ∀ f a, Agrees (I.call_once f a) (I'.call_once f a)

/-- Every closure agrees with itself. -/
theorem FnOnceAgrees.refl {S : Type u} {A : Type v} {O : Type w}
    (I : core.ops.function.FnOnce S A O) : FnOnceAgrees I I := ⟨fun _ _ => Agrees.refl _⟩

attribute [agrees] FnOnceAgrees.call_once

/-- The two versions of a closure that is called several times agree. -/
@[agrees_relation]
structure FnMutAgrees {S : Type u} {A : Type v} {O : Type w}
    (I I' : core.ops.function.FnMut S A O) : Prop where
  FnOnceInst : FnOnceAgrees I.FnOnceInst I'.FnOnceInst
  call_mut : ∀ f a, Agrees (I.call_mut f a) (I'.call_mut f a)

/-- Every closure agrees with itself. -/
theorem FnMutAgrees.refl {S : Type u} {A : Type v} {O : Type w}
    (I : core.ops.function.FnMut S A O) : FnMutAgrees I I :=
  ⟨FnOnceAgrees.refl _, fun _ _ => Agrees.refl _⟩

attribute [agrees] FnMutAgrees.FnOnceInst FnMutAgrees.call_mut

/-- `Result::map`. -/
@[agrees]
theorem map_agrees {T E U F : Type u} {I I' : core.ops.function.FnOnce F T U}
    (h : FnOnceAgrees I I') (x : core.result.Result T E) (f : F) :
    Agrees (core.result.Result.map I x f) (core.result.Result.map I' x f) := by
  cases x with
  | Ok a => exact Agrees.bind (h.call_once f a) fun _ => Agrees.refl _
  | Err e => exact Agrees.refl _

/-- `Result::map_err`. -/
@[agrees]
theorem map_err_agrees {T E F O : Type u} {I I' : core.ops.function.FnOnce O E F}
    (h : FnOnceAgrees I I') (x : core.result.Result T E) (f : O) :
    Agrees (core.result.Result.map_err I x f) (core.result.Result.map_err I' x f) := by
  cases x with
  | Ok a => exact Agrees.refl _
  | Err e => exact Agrees.bind (h.call_once f e) fun _ => Agrees.refl _

/-- Building a vector entry by entry, for two step functions that agree. -/
theorem ofFnM_agrees {T F : Type u} : ∀ {n : ℕ} {f f' : Fin n → StateT F Result T}
    (_ : ∀ i s, Agrees (f i s) (f' i s)) (s : F),
    Agrees ((Vector.ofFnM f).run s) ((Vector.ofFnM f').run s) := by
  intro n
  induction n with
  | zero => intro f f' h s; simp only [Vector.ofFnM_zero]; exact Agrees.refl _
  | succ n ih =>
    intro f f' h s
    simp only [Vector.ofFnM_succ, StateT.run_bind, StateT.run_pure]
    exact Agrees.bind (ih (fun i s => h i.castSucc s) s) fun p =>
      Agrees.bind (h (Fin.last n) p.2) fun q => Agrees.refl _

/-- `core::array::from_fn`. -/
@[agrees]
theorem from_fn_agrees {T F : Type u} (N : Usize) {I I' : core.ops.function.FnMut F Usize T}
    (h : FnMutAgrees I I') (f : F) :
    Agrees (core.array.from_fn N I f) (core.array.from_fn N I' f) :=
  Agrees.bind (ofFnM_agrees (fun _ s => h.call_mut s _) f) fun _ => Agrees.refl _

end Bridge.Refine
