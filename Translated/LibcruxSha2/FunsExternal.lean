module

public import Aeneas
public import Bridge.Refine.Compile
public import Translated.LibcruxSha2.Types

/-!
# External functions of `libcrux-sha2`

The functions the translated code calls and Aeneas does not translate, written by hand from
their Rust source. They are part of the trusted base (`docs/PLAN.md`, § 8). The names and types
are those of `translation/libcrux-sha2/FunsExternal_Template.txt`, which `scripts/translate.sh`
regenerates. They are in the namespace `libcrux_sha2`, as the generated code is, so that the
other crates can define the same Rust functions.

* `Zeroize::zeroize` of `libcrux-secrets` 0.0.9 overwrites a value with zeros through
  `ptr::write_volatile`. As for `libcrux-sha3`, only the value left behind is modelled.
* `u32::wrapping_div` and `wrapping_rem` panic on a zero divisor, and otherwise divide.
* `<TryFromIntError as Debug>::fmt` only formats the message of a panic.

The helpers of `libcrux-hacl-rs` that the code calls (big-endian loads and stores, 128-bit
integers) are translated with it, not written here.

Importing `Bridge.Refine.Compile` makes the compiled code use its linear-time array functions;
the definitions are unchanged.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace libcrux_sha2

/-- `<TryFromIntError as Debug>::fmt`. Only the message of a panic uses it. -/
@[rust_fun "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt : core.num.error.TryFromIntError →
    core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  fun _ f => ok (.Ok (), f)

/-- `u32::wrapping_div`: the quotient; a panic if the divisor is zero. -/
@[rust_fun "core::num::{u32}::wrapping_div"]
def core.num.U32.wrapping_div : Std.U32 → Std.U32 → Result Std.U32 :=
  fun x y => x / y

/-- `u32::wrapping_rem`: the remainder; a panic if the divisor is zero. -/
@[rust_fun "core::num::{u32}::wrapping_rem"]
def core.num.U32.wrapping_rem : Std.U32 → Std.U32 → Result Std.U32 :=
  fun x y => x % y

/-- `u64::wrapping_rem`: the remainder; a panic if the divisor is zero. -/
@[rust_fun "core::num::{u64}::wrapping_rem"]
def core.num.U64.wrapping_rem : Std.U64 → Std.U64 → Result Std.U64 :=
  fun x y => x % y

/-- `<u8 as Zeroize>::zeroize`: the value becomes `0`. -/
@[rust_fun "libcrux_secrets::zeroization::{libcrux_secrets::zeroization::Zeroize<u8>}::zeroize"]
def U8.Insts.Libcrux_secretsZeroizationZeroize.zeroize : Std.U8 → Result Std.U8 :=
  fun _ => ok 0#u8

/-- `<u32 as Zeroize>::zeroize`: the value becomes `0`. -/
@[rust_fun "libcrux_secrets::zeroization::{libcrux_secrets::zeroization::Zeroize<u32>}::zeroize"]
def U32.Insts.Libcrux_secretsZeroizationZeroize.zeroize : Std.U32 → Result Std.U32 :=
  fun _ => ok 0#u32

/-- `<u64 as Zeroize>::zeroize`: the value becomes `0`. -/
@[rust_fun "libcrux_secrets::zeroization::{libcrux_secrets::zeroization::Zeroize<u64>}::zeroize"]
def U64.Insts.Libcrux_secretsZeroizationZeroize.zeroize : Std.U64 → Result Std.U64 :=
  fun _ => ok 0#u64

/-- `<[T; N] as Zeroize>::zeroize`: every element is zeroized, in order. -/
@[rust_fun "libcrux_secrets::zeroization::{libcrux_secrets::zeroization::Zeroize<[@T; @N]>}::zeroize"]
def Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize {T : Type _} {N : Std.Usize}
    (ZeroizeInst : libcrux_secrets.zeroization.Zeroize T) : Array T N → Result (Array T N) :=
  fun a => do
    let l ← List.mapM_with_length ZeroizeInst.zeroize a.val
    ok (Array.from l.val (l.property.trans a.property))

end libcrux_sha2
