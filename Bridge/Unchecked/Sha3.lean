module

public import Bridge.Keccak.Hash
public import Bridge.Keccak.Xof
public import Bridge.Refine.AgreeLibrary
public import Translated.LibcruxSha3.Unchecked

/-!
# `libcrux-sha3` without overflow checks

For every function `f` of the crate, `f.agrees` says that whenever `f` returns on the build with
overflow checks and debug assertions, which `Bridge.Keccak` is about, the release build returns the
same. The crate is generic in the type of a lane and in how blocks are loaded and stored; the
relations between the two versions of those traits come first.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open libcrux_sha3 Bridge.Refine

universe u v

namespace Bridge.Unchecked

/-! ## Traits -/

/-- The two versions of overwriting a value with zeros are the same. -/
@[agrees_relation]
structure ZeroizeAgrees {T : Type u} (I I' : libcrux_secrets.zeroization.Zeroize T) : Prop where
  eq : I = I'

/-- Every instance agrees with itself. -/
theorem ZeroizeAgrees.refl {T : Type u} (I : libcrux_secrets.zeroization.Zeroize T) :
    ZeroizeAgrees I I := ⟨rfl⟩

/-- Overwriting an array with zeros. -/
@[agrees]
theorem zeroize_array_agrees {T : Type u} {N : Usize}
    {I I' : libcrux_secrets.zeroization.Zeroize T} (h : ZeroizeAgrees I I') (a : Array T N) :
    Agrees (Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize I a)
      (Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize I' a) :=
  h.eq ▸ Agrees.refl _

/-- The instance that overwrites an array with zeros. -/
@[agrees]
theorem zeroize_array_instance_agrees {T : Type u} (N : Usize)
    {I I' : libcrux_secrets.zeroization.Zeroize T} (h : ZeroizeAgrees I I') :
    ZeroizeAgrees (Array.Insts.Libcrux_secretsZeroizationZeroize N I)
      (unchecked.Array.Insts.Libcrux_secretsZeroizationZeroize N I') :=
  ⟨h.eq ▸ rfl⟩

/-- The two versions of the operations on a lane agree. -/
@[agrees_relation]
structure KeccakItemAgrees {T : Type u} {N : Usize} (I I' : traits.KeccakItem T N) : Prop where
  libcrux_secretszeroizationZeroizeInst : ZeroizeAgrees I.libcrux_secretszeroizationZeroizeInst
    I'.libcrux_secretszeroizationZeroizeInst
  zero : Agrees I.zero I'.zero
  xor5 : ∀ a b c d e, Agrees (I.xor5 a b c d e) (I'.xor5 a b c d e)
  rotate_left1_and_xor : ∀ a b, Agrees (I.rotate_left1_and_xor a b) (I'.rotate_left1_and_xor a b)
  xor_and_rotate : ∀ l r a b, Agrees (I.xor_and_rotate l r a b) (I'.xor_and_rotate l r a b)
  and_not_xor : ∀ a b c, Agrees (I.and_not_xor a b c) (I'.and_not_xor a b c)
  xor_constant : ∀ a c, Agrees (I.xor_constant a c) (I'.xor_constant a c)
  xor : ∀ a b, Agrees (I.xor a b) (I'.xor a b)

/-- Every instance agrees with itself. -/
theorem KeccakItemAgrees.refl {T : Type u} {N : Usize} (I : traits.KeccakItem T N) :
    KeccakItemAgrees I I := by
  constructor <;> intros <;> first | exact Agrees.refl _ | exact ZeroizeAgrees.refl _

attribute [agrees] KeccakItemAgrees.libcrux_secretszeroizationZeroizeInst KeccakItemAgrees.zero
  KeccakItemAgrees.xor5
  KeccakItemAgrees.rotate_left1_and_xor KeccakItemAgrees.xor_and_rotate
  KeccakItemAgrees.and_not_xor KeccakItemAgrees.xor_constant KeccakItemAgrees.xor

/-- The two versions of absorbing a block agree. -/
@[agrees_relation]
structure AbsorbAgrees {S : Type u} {N : Usize} (I I' : traits.Absorb S N) : Prop where
  load_block : ∀ r s b i, Agrees (I.load_block r s b i) (I'.load_block r s b i)
  load_last : ∀ r d s b i l, Agrees (I.load_last r d s b i l) (I'.load_last r d s b i l)

/-- Every instance agrees with itself. -/
theorem AbsorbAgrees.refl {S : Type u} {N : Usize} (I : traits.Absorb S N) : AbsorbAgrees I I := by
  constructor <;> intros <;> exact Agrees.refl _

attribute [agrees] AbsorbAgrees.load_block AbsorbAgrees.load_last

/-- The two versions of squeezing a block agree. -/
@[agrees_relation]
structure SqueezeAgrees {S : Type u} {T : Type v} (I I' : traits.Squeeze S T) : Prop where
  KeccakItemT1Inst : KeccakItemAgrees I.KeccakItemT1Inst I'.KeccakItemT1Inst
  squeeze : ∀ r s o i l, Agrees (I.squeeze r s o i l) (I'.squeeze r s o i l)

/-- Every instance agrees with itself. -/
theorem SqueezeAgrees.refl {S : Type u} {T : Type v} (I : traits.Squeeze S T) : SqueezeAgrees I I :=
  ⟨KeccakItemAgrees.refl _, fun _ _ _ _ _ => Agrees.refl _⟩

attribute [agrees] SqueezeAgrees.KeccakItemT1Inst SqueezeAgrees.squeeze

end Bridge.Unchecked

derive_agrees_all libcrux_sha3
