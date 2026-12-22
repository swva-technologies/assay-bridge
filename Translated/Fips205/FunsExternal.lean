module

public import Bridge.Refine.Compile
public import Translated.Fips205.Types
public import VCVio.Algorithms.Keccak
public import VCVio.Algorithms.Sha2

/-!
# External functions of `fips205`

The functions the translated code calls and Aeneas does not translate, written by hand from
their Rust source. They are part of the trusted base (`docs/PLAN.md`, § 8). The names and types
are those of `translation/fips205/FunsExternal_Template.txt`, which `scripts/translate.sh`
regenerates. `CryptoRngCore::as_rngcore` is in the template and not here: no translated function
calls it, and `output.patch` removes it from the trait.

* `hashers::shake::shake256` is the crate's only call into RustCrypto's `sha3`. Its definition
  here is the assumption that `sha3` 0.10 computes SHAKE256.
* `hashers::sha2_cat_1::sha2_256`, `hashers::sha2_cat_3_5::sha2_256` and `sha2_512` are the crate's
  only calls into RustCrypto's `sha2`. Their definitions here are the assumption that `sha2` 0.10
  computes SHA-256 and SHA-512.
* `zeroize` overwrites a value with zeros. As for `libcrux-sha3`, only the value left behind is
  modelled.
* The others are from Rust's `core`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

/-! ## The hash function -/

namespace fips205

/-- The bytes of a slice of the translated code. -/
def sliceBytes (s : Slice U8) : ByteArray := ⟨(s.val.map fun x => ⟨x.bv⟩).toArray⟩

/-- `fips205::hashers::shake::shake256`: fill `out` with SHAKE256 of the parts of `head` and then
those of `tail`, concatenated. -/
def hashers.shake.shake256 {T : Type _} (AsRefInst : core.convert.AsRef T (Slice U8))
    (head : Slice (Slice U8)) (tail : Slice T) (out : Slice U8) : Result (Slice U8) := do
  let tail ← tail.val.mapM AsRefInst.as_ref
  let input := (head.val ++ tail).foldl (fun b s => b ++ sliceBytes s) ByteArray.empty
  let digest := VCVio.Algorithms.Keccak.shake256 input out.val.length
  ok (Slice.from (digest.data.toList.map fun x => ⟨x.toBitVec⟩) (by
    have h : digest.size = out.val.length := VCVio.Algorithms.Keccak.shake256_size _ _
    have h' : digest.data.toList.length = out.val.length := h
    rw [List.length_map, h']
    exact out.property))

/-- The first `out.len()` bytes of `hash` of the parts of `head` and then those of `tail`,
concatenated; a panic if `out` is longer than the digest, as `copy_from_slice` panics. -/
def sha2Truncated (hash : ByteArray → ByteArray) {T : Type _}
    (AsRefInst : core.convert.AsRef T (Slice U8)) (head : Slice (Slice U8)) (tail : Slice T)
    (out : Slice U8) : Result (Slice U8) := do
  let tail ← tail.val.mapM AsRefInst.as_ref
  let input := (head.val ++ tail).foldl (fun b s => b ++ sliceBytes s) ByteArray.empty
  let digest := (hash input).data.toList
  if h : out.val.length ≤ digest.length then
    ok (Slice.from ((digest.take out.val.length).map fun x => ⟨x.toBitVec⟩) (by
      rw [List.length_map, List.length_take, Nat.min_eq_left h]
      exact out.property))
  else fail .panic

/-- `fips205::hashers::sha2_cat_1::sha2_256`: fill `out` with the first bytes of SHA-256 of the
parts of `head` and then those of `tail`, concatenated. -/
def hashers.sha2_cat_1.sha2_256 {T : Type _} (AsRefInst : core.convert.AsRef T (Slice U8)) :
    Slice (Slice U8) → Slice T → Slice U8 → Result (Slice U8) :=
  sha2Truncated VCVio.Algorithms.Sha2.sha256 AsRefInst

/-- `fips205::hashers::sha2_cat_3_5::sha2_256`: as `hashers.sha2_cat_1.sha2_256`. -/
def hashers.sha2_cat_3_5.sha2_256 {T : Type _} (AsRefInst : core.convert.AsRef T (Slice U8)) :
    Slice (Slice U8) → Slice T → Slice U8 → Result (Slice U8) :=
  sha2Truncated VCVio.Algorithms.Sha2.sha256 AsRefInst

/-- `fips205::hashers::sha2_cat_3_5::sha2_512`: fill `out` with the first bytes of SHA-512 of the
parts of `head` and then those of `tail`, concatenated. -/
def hashers.sha2_cat_3_5.sha2_512 {T : Type _} (AsRefInst : core.convert.AsRef T (Slice U8)) :
    Slice (Slice U8) → Slice T → Slice U8 → Result (Slice U8) :=
  sha2Truncated VCVio.Algorithms.Sha2.sha512 AsRefInst

end fips205

/-! ## `zeroize` -/

open fips205

-- The translator chose this name; the linter would have it changed.
set_option linter.dupNamespace false in
/-- `Zeroize::zeroize` for the plain data types: the value becomes the default one. -/
@[rust_fun "zeroize::{zeroize::Zeroize<@Z>}::zeroize"]
def zeroize.Zeroize.Blanket.zeroize {Z : Type _} (DefaultIsZeroesInst : zeroize.DefaultIsZeroes Z) :
    Z → Result Z :=
  fun _ => DefaultIsZeroesInst.coredefaultDefaultInst.default

/-- `<[Z; N] as Zeroize>::zeroize`: every element is zeroized, in order. -/
@[rust_fun "zeroize::{zeroize::Zeroize<[@Z; @N]>}::zeroize"]
def Array.Insts.ZeroizeZeroize.zeroize {Z : Type _} {N : Std.Usize}
    (ZeroizeInst : zeroize.Zeroize Z) : Array Z N → Result (Array Z N) :=
  fun a => do
    let l ← List.mapM_with_length ZeroizeInst.zeroize a.val
    ok (Array.from l.val (l.property.trans a.property))

/-- `Zeroizing::new`: wrap a value. -/
@[rust_fun "zeroize::{zeroize::Zeroizing<@Z>}::new"]
def zeroize.Zeroizing.new {Z : Type _} (_ZeroizeInst : zeroize.Zeroize Z) :
    Z → Result (zeroize.Zeroizing Z) :=
  fun z => ok z

/-- `<Zeroizing<Z> as Deref>::deref`: the wrapped value. -/
@[rust_fun "zeroize::{core::ops::deref::Deref<zeroize::Zeroizing<@Z>, @Z>}::deref"]
def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref {Z : Type _}
    (_ZeroizeInst : zeroize.Zeroize Z) : zeroize.Zeroizing Z → Result Z :=
  fun z => ok z

/-- `<Zeroizing<Z> as DerefMut>::deref_mut`: the wrapped value, and how to put a new one back. -/
@[rust_fun "zeroize::{core::ops::deref::DerefMut<zeroize::Zeroizing<@Z>, @Z>}::deref_mut"]
def zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut {Z : Type _}
    (_ZeroizeInst : zeroize.Zeroize Z) :
    zeroize.Zeroizing Z → Result (Z × (Z → zeroize.Zeroizing Z)) :=
  fun z => ok (z, fun z' => z')

-- The name is that of the Rust item, a hidden module of `zeroize`.
set_option linter.style.nameCheck false in
/-- `AssertZeroize::zeroize_or_on_drop`, which derived code calls: `Zeroize::zeroize`. -/
@[rust_fun
  "zeroize::__internal::{zeroize::__internal::AssertZeroize<@T>}::zeroize_or_on_drop"]
def zeroize.__internal.AssertZeroize.Blanket.zeroize_or_on_drop {T : Type _}
    (ZeroizeInst : zeroize.Zeroize T) : T → Result T :=
  ZeroizeInst.zeroize

/-! ## Rust's `core` -/

/-- `<[T; N] as IntoIterator>::into_iter`: all elements are still to be yielded. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type _}
    {N : Std.Usize} : Array T N → Result (core.array.iter.IntoIter T N) :=
  fun a => ok a.val

/-- `<array::IntoIter<T, N> as Iterator>::next`: the first element left, if there is one. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type _}
    {N : Std.Usize} :
    core.array.iter.IntoIter T N → Result (Option T × core.array.iter.IntoIter T N)
  | [] => ok (none, [])
  | x :: l => ok (some x, l)

/-- `<&T as AsRef<U>>::as_ref`: that of `T`. -/
@[rust_fun "core::convert::{core::convert::AsRef<&'0 @T, @U>}::as_ref"]
def Shared0T.Insts.CoreConvertAsRef.as_ref {T : Type _} {U : Type _}
    (AsRefInst : core.convert.AsRef T U) : T → Result U :=
  AsRefInst.as_ref

/-- `<[T] as AsRef<[T]>>::as_ref`: the slice itself. -/
@[rust_fun "core::convert::{core::convert::AsRef<[@T], [@T]>}::as_ref"]
def Slice.Insts.CoreConvertAsRefSlice.as_ref {T : Type _} : Slice T → Result (Slice T) :=
  fun s => ok s

/-- `<u32 as TryFrom<u64>>::try_from`: the value if it fits. -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u32, u64, core::num::error::TryFromIntError>}::try_from"]
def U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from :
    Std.U64 → Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U32

/-- `<str as Debug>::fmt`. Only the message of a panic uses it, which is not modelled. -/
@[rust_fun "core::fmt::{core::fmt::Debug<str>}::fmt"]
def Str.Insts.CoreFmtDebug.fmt : Str → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  fun _ f => ok (.Ok (), f)

/-- `<TryFromIntError as Debug>::fmt`. Only the message of a panic uses it. -/
@[rust_fun "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt : core.num.error.TryFromIntError →
    core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  fun _ f => ok (.Ok (), f)

/-- `core::hint::black_box`: the value itself. -/
@[rust_fun "core::hint::black_box"]
def core.hint.black_box {T : Type _} : T → Result T :=
  fun x => ok x

/-- `<u32 as Sub<&u32>>::sub`: subtraction. It wraps around, as `-` on `u32` does in a release
build and in the translation. -/
@[rust_fun "core::ops::arith::{core::ops::arith::Sub<u32, &'0 u32, u32>}::sub"]
def U32.Insts.CoreOpsArithSubShared0U32U32.sub : Std.U32 → Std.U32 → Result Std.U32 :=
  fun x y => ok (Std.U32.wrapping_sub x y)

/-- `core::panicking::panic_bounds_check`: the panic of an index out of bounds. -/
@[rust_fun "core::panicking::panic_bounds_check"]
def core.panicking.panic_bounds_check : Std.Usize → Std.Usize → Result Never :=
  fun _ _ => fail .panic

/-- `Result::is_err`. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_err"]
def core.result.Result.is_err {T : Type _} {E : Type _} : core.result.Result T E → Result Bool
  | .Ok _ => ok false
  | .Err _ => ok true

/-- `usize::to_le_bytes`: the eight bytes of the value, the least significant one first. The
crate is translated for x86-64, where `usize` has 64 bits. -/
@[rust_fun "core::num::{usize}::to_le_bytes"]
def core.num.Usize.to_le_bytes (x : Std.Usize) : Array Std.U8 8#usize :=
  core.num.U64.to_le_bytes (UScalar.cast .U64 x)
