module

public import Translated.LibcruxMlKem.Types
public import Translated.LibcruxSha3.Funs

/-!
# External functions of `libcrux-ml-kem`

The functions the translated code calls and Aeneas does not translate, written by hand from
their Rust source. They are part of the trusted base (`docs/PLAN.md`, § 8). The names and types
are those of `translation/libcrux-ml-kem/FunsExternal_Template.txt`, which `scripts/translate.sh`
regenerates.

* The hash functions are not here: the translation of `libcrux-sha3` defines them, under the names
  the template asks for.
* The iterator over an array and `black_box` are in `Translated/CoreExternal.lean`, and
  `<u8 as Zeroize>::zeroize` in `Translated/LibcruxSha3/FunsExternal.lean`.
* `libcrux-secrets` marks values as secret (`classify`) or public (`declassify`). Without its
  feature `check-secret-independence` the secret types are the plain integers, these functions are
  the identity, and the casts of `CastOps` are Rust's `as`.
* `black_box` and `classify_mut_slice` are also called on a mutable reference. The translation of
  such a call returns the new referent's writer too, which the type of the template does not say.
  The versions for a mutable reference have names ending in `_mut` here, and `output.patch` calls
  them.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

/-! ## Rust's `core` -/

/-- `<[T; N] as PartialEq<&[U]>>::eq`: the lengths are equal, and so are the elements. -/
@[rust_fun
  "core::array::equality::{core::cmp::PartialEq<[@T; @N], &'0 [@U]>}::eq"]
def Array.Insts.CoreCmpPartialEqShared0Slice.eq {T : Type _} {U : Type _} {N : Std.Usize}
    (cmpPartialEqInst : core.cmp.PartialEq T U) : Array T N → Slice U → Result Bool :=
  fun a s =>
    if a.length = s.length then
      List.allM (fun (x, y) => cmpPartialEqInst.eq x y) (List.zip a.val s.val)
    else ok false

/-- Apply a stateful function to the elements of a list, in order. -/
def List.mapState_with_length {T : Type _} {F : Type _} {U : Type _}
    (f : F → T → Result (U × F)) :
    (l : List T) → F → Result { r : List U // r.length = l.length }
  | [], _ => ok ⟨[], rfl⟩
  | x :: l, s => do
    let (y, s') ← f s x
    let r ← List.mapState_with_length f l s'
    ok ⟨y :: r.val, congrArg (· + 1) r.property⟩

/-- `<[T; N]>::map`: the closure is called on the elements in order. -/
@[rust_fun "core::array::{[@T; @N]}::map"]
def core.array.Array.map {T : Type _} {F : Type _} {U : Type _} {N : Std.Usize}
    (opsfunctionFnMutFTupleTUInst : core.ops.function.FnMut F T U) :
    Array T N → F → Result (Array U N) :=
  fun a f => do
    let l ← List.mapState_with_length opsfunctionFnMutFTupleTUInst.call_mut a.val f
    ok (Array.from l.val (l.property.trans a.property))

/-- `core::hint::black_box` on a mutable reference: the referent, and how to put a new one back. -/
def core.hint.black_box_mut {T : Type _} : T → Result (T × (T → T)) :=
  fun x => ok (x, fun x' => x')

/-! ## `libcrux-secrets` -/

-- The generated types have this name inside `libcrux_ml_kem`.
open libcrux_ml_kem

/-- `<T as Classify>::classify` for a scalar `T`: the identity. -/
@[rust_fun
  "libcrux_secrets::int::classify_public::{libcrux_secrets::traits::Classify<@T, @T>}::classify"]
def libcrux_secrets.traits.Classify.Blanket.classify {T : Type _}
    (_traitsScalarInst : libcrux_secrets.traits.Scalar T) : T → Result T :=
  fun x => ok x

/-- `<T as Declassify>::declassify` for a scalar `T`: the identity. -/
@[rust_fun
  "libcrux_secrets::int::classify_public::{libcrux_secrets::traits::Declassify<@T, @T>}::declassify"]
def libcrux_secrets.traits.Declassify.Blanket.declassify {T : Type _}
    (_traitsScalarInst : libcrux_secrets.traits.Scalar T) : T → Result T :=
  fun x => ok x

/-- `<[T; N] as Classify>::classify`: the identity. -/
@[rust_fun
  "libcrux_secrets::int::classify_public::{libcrux_secrets::traits::Classify<[@T; @N], [@T; @N]>}::classify"]
def Array.Insts.Libcrux_secretsTraitsClassifyArray.classify {T : Type _} {N : Std.Usize}
    (_traitsScalarInst : libcrux_secrets.traits.Scalar T) : Array T N → Result (Array T N) :=
  fun a => ok a

/-- `<[T; N] as Declassify>::declassify`: the identity. -/
@[rust_fun
  "libcrux_secrets::int::classify_public::{libcrux_secrets::traits::Declassify<[@T; @N], [@T; @N]>}::declassify"]
def Array.Insts.Libcrux_secretsTraitsDeclassifyArray.declassify {T : Type _} {N : Std.Usize}
    (_traitsScalarInst : libcrux_secrets.traits.Scalar T) : Array T N → Result (Array T N) :=
  fun a => ok a

/-- `<&[T] as ClassifyRef>::classify_ref`: the identity. -/
@[rust_fun
  "libcrux_secrets::int::classify_public::{libcrux_secrets::traits::ClassifyRef<&'a [@T], &'a [@T]>}::classify_ref"]
def SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref {T : Type _}
    (_traitsScalarInst : libcrux_secrets.traits.Scalar T) : Slice T → Result (Slice T) :=
  fun s => ok s

/-- `classify_mut_slice` on a mutable reference: the referent, and how to put a new one back. -/
def libcrux_secrets.int.classify_public.classify_mut_slice_mut {T : Type _} :
    T → Result (T × (T → T)) :=
  fun x => ok (x, fun x' => x')

/-- `I16`: the identity. -/
@[rust_fun "libcrux_secrets::int::I16"]
def libcrux_secrets.int.I16 : Std.I16 → Result Std.I16 :=
  fun x => ok x

/-- `<u8 as CastOps>::as_i16`: the same value. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<u8>}::as_i16"]
def U8.Insts.Libcrux_secretsIntCastOps.as_i16 : Std.U8 → Result Std.I16 :=
  fun x => ok (UScalar.hcast .I16 x)

/-- `<u16 as CastOps>::as_i16`: the same bits. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<u16>}::as_i16"]
def U16.Insts.Libcrux_secretsIntCastOps.as_i16 : Std.U16 → Result Std.I16 :=
  fun x => ok (UScalar.hcast .I16 x)

/-- `<u16 as CastOps>::as_u64`: the same value. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<u16>}::as_u64"]
def U16.Insts.Libcrux_secretsIntCastOps.as_u64 : Std.U16 → Result Std.U64 :=
  fun x => ok (UScalar.cast .U64 x)

/-- `<u32 as CastOps>::as_i16`: the low 16 bits. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<u32>}::as_i16"]
def U32.Insts.Libcrux_secretsIntCastOps.as_i16 : Std.U32 → Result Std.I16 :=
  fun x => ok (UScalar.hcast .I16 x)

/-- `<u32 as CastOps>::as_i32`: the same bits. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<u32>}::as_i32"]
def U32.Insts.Libcrux_secretsIntCastOps.as_i32 : Std.U32 → Result Std.I32 :=
  fun x => ok (UScalar.hcast .I32 x)

/-- `<u64 as CastOps>::as_u32`: the low 32 bits. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<u64>}::as_u32"]
def U64.Insts.Libcrux_secretsIntCastOps.as_u32 : Std.U64 → Result Std.U32 :=
  fun x => ok (UScalar.cast .U32 x)

/-- `<i16 as CastOps>::as_u8`: the low 8 bits. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<i16>}::as_u8"]
def I16.Insts.Libcrux_secretsIntCastOps.as_u8 : Std.I16 → Result Std.U8 :=
  fun x => ok (IScalar.hcast .U8 x)

/-- `<i16 as CastOps>::as_u16`: the same bits. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<i16>}::as_u16"]
def I16.Insts.Libcrux_secretsIntCastOps.as_u16 : Std.I16 → Result Std.U16 :=
  fun x => ok (IScalar.hcast .U16 x)

/-- `<i16 as CastOps>::as_i16`: the identity. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<i16>}::as_i16"]
def I16.Insts.Libcrux_secretsIntCastOps.as_i16 : Std.I16 → Result Std.I16 :=
  fun x => ok (IScalar.cast .I16 x)

/-- `<i16 as CastOps>::as_i32`: the same value. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<i16>}::as_i32"]
def I16.Insts.Libcrux_secretsIntCastOps.as_i32 : Std.I16 → Result Std.I32 :=
  fun x => ok (IScalar.cast .I32 x)

/-- `<i32 as CastOps>::as_i16`: the low 16 bits. -/
@[rust_fun
  "libcrux_secrets::int::{libcrux_secrets::int::CastOps<i32>}::as_i16"]
def I32.Insts.Libcrux_secretsIntCastOps.as_i16 : Std.I32 → Result Std.I16 :=
  fun x => ok (IScalar.cast .I16 x)

/-- `<i16 as Zeroize>::zeroize`: the value becomes `0`. As for `libcrux-sha3`, only the value left
behind is modelled. -/
@[rust_fun "libcrux_secrets::zeroization::{libcrux_secrets::zeroization::Zeroize<i16>}::zeroize"]
def I16.Insts.Libcrux_secretsZeroizationZeroize.zeroize : Std.I16 → Result Std.I16 :=
  fun _ => ok 0#i16

/-- `<[T; N] as Zeroize>::zeroize`: every element is zeroized, in order. It has a namespace of its
own because the translation of each crate has its own copy of the trait `Zeroize`. -/
def libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize {T : Type _}
    {N : Std.Usize} (ZeroizeInst : libcrux_ml_kem.libcrux_secrets.zeroization.Zeroize T) :
    Std.Array T N → Result (Std.Array T N) :=
  fun a => do
    let l ← List.mapM_with_length ZeroizeInst.zeroize a.val
    ok (Array.from l.val (l.property.trans a.property))
