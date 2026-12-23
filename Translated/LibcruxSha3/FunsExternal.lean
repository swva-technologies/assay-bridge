module

public import Aeneas
public import Bridge.Refine.Compile
public import Translated.LibcruxSha3.Types

/-!
# External functions of `libcrux-sha3`

The functions the translated code calls and Aeneas does not translate, written by hand from
their Rust source. They are part of the trusted base (`docs/PLAN.md`, § 8). The names and types
are those of `translation/libcrux-sha3/FunsExternal_Template.txt`, which `scripts/translate.sh`
regenerates.

All three are `Zeroize::zeroize` of `libcrux-secrets` 0.0.9, which overwrites a value with zeros
through `ptr::write_volatile`. Only the value left behind is modelled: that the write is really
performed, which is its purpose, is outside any statement about results.

Importing `Bridge.Refine.Compile` makes the compiled code use its linear-time array functions;
the definitions are unchanged.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

open libcrux_sha3

/-- `<u8 as Zeroize>::zeroize`: the value becomes `0`. -/
@[rust_fun "libcrux_secrets::zeroization::{libcrux_secrets::zeroization::Zeroize<u8>}::zeroize"]
def U8.Insts.Libcrux_secretsZeroizationZeroize.zeroize : Std.U8 → Result Std.U8 :=
  fun _ => ok 0#u8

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
