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
* The x86 intrinsics of the SHA-NI compression are the functions of `Bridge.X86.Intrinsics`,
  which transcribe Intel's pseudocode; an immediate (a const generic `IMM8: i32` in Rust) is its
  low byte, as the instruction encodes it.
* `shani::available`, which reads `CPUID`, is not translated. Its answer is the opaque constant
  `shani.cpuHasShaNi`: no proof can know it, so every theorem holds whichever branch the processor
  takes. Compiled Lean code evaluates the constant's default, `false`, and so runs the portable
  branch; the tests run the SHA-NI functions directly.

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

/-- Whether the processor has the SHA extensions, SSSE3 and SSE4.1. Opaque: proofs cannot depend
on it. -/
opaque shani.cpuHasShaNi : Bool

/-- `shani::available`: whether the processor has the SHA extensions; see `shani.cpuHasShaNi`. -/
@[rust_fun "libcrux_sha2::shani::available"]
def shani.available : Result Bool := ok shani.cpuHasShaNi

/-- `_mm_set_epi32(e3, e2, e1, e0)`: `Bridge.X86.setEpi32`. -/
@[rust_fun "core::core_arch::x86::sse2::_mm_set_epi32"]
def core.core_arch.x86.sse2._mm_set_epi32 :
    Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result core.core_arch.x86.__m128i :=
  fun e3 e2 e1 e0 => ok (Bridge.X86.setEpi32 e3.bv e2.bv e1.bv e0.bv)

/-- `_mm_extract_epi32::<IMM8>(a)`: `Bridge.X86.extractEpi32`. -/
@[rust_fun "core::core_arch::x86::sse41::_mm_extract_epi32"]
def core.core_arch.x86.sse41._mm_extract_epi32 (IMM8 : Std.I32) :
    core.core_arch.x86.__m128i → Result Std.I32 :=
  fun a => ok ⟨Bridge.X86.extractEpi32 a (IMM8.bv.setWidth 8)⟩

/-- `_mm_add_epi32(a, b)`: `Bridge.X86.addEpi32`. -/
@[rust_fun "core::core_arch::x86::sse2::_mm_add_epi32"]
def core.core_arch.x86.sse2._mm_add_epi32 :
    core.core_arch.x86.__m128i → core.core_arch.x86.__m128i →
      Result core.core_arch.x86.__m128i :=
  fun a b => ok (Bridge.X86.addEpi32 a b)

/-- `_mm_shuffle_epi32::<IMM8>(a)`: `Bridge.X86.shuffleEpi32`. -/
@[rust_fun "core::core_arch::x86::sse2::_mm_shuffle_epi32"]
def core.core_arch.x86.sse2._mm_shuffle_epi32 (IMM8 : Std.I32) :
    core.core_arch.x86.__m128i → Result core.core_arch.x86.__m128i :=
  fun a => ok (Bridge.X86.shuffleEpi32 a (IMM8.bv.setWidth 8))

/-- `_mm_alignr_epi8::<IMM8>(a, b)`: `Bridge.X86.alignrEpi8`. -/
@[rust_fun "core::core_arch::x86::ssse3::_mm_alignr_epi8"]
def core.core_arch.x86.ssse3._mm_alignr_epi8 (IMM8 : Std.I32) :
    core.core_arch.x86.__m128i → core.core_arch.x86.__m128i →
      Result core.core_arch.x86.__m128i :=
  fun a b => ok (Bridge.X86.alignrEpi8 a b (IMM8.bv.setWidth 8))

/-- `_mm_sha256msg1_epu32(a, b)`: `Bridge.X86.sha256msg1`. -/
@[rust_fun "core::core_arch::x86::sha::_mm_sha256msg1_epu32"]
def core.core_arch.x86.sha._mm_sha256msg1_epu32 :
    core.core_arch.x86.__m128i → core.core_arch.x86.__m128i →
      Result core.core_arch.x86.__m128i :=
  fun a b => ok (Bridge.X86.sha256msg1 a b)

/-- `_mm_sha256msg2_epu32(a, b)`: `Bridge.X86.sha256msg2`. -/
@[rust_fun "core::core_arch::x86::sha::_mm_sha256msg2_epu32"]
def core.core_arch.x86.sha._mm_sha256msg2_epu32 :
    core.core_arch.x86.__m128i → core.core_arch.x86.__m128i →
      Result core.core_arch.x86.__m128i :=
  fun a b => ok (Bridge.X86.sha256msg2 a b)

/-- `_mm_sha256rnds2_epu32(a, b, k)`: `Bridge.X86.sha256rnds2`. -/
@[rust_fun "core::core_arch::x86::sha::_mm_sha256rnds2_epu32"]
def core.core_arch.x86.sha._mm_sha256rnds2_epu32 :
    core.core_arch.x86.__m128i → core.core_arch.x86.__m128i → core.core_arch.x86.__m128i →
      Result core.core_arch.x86.__m128i :=
  fun a b k => ok (Bridge.X86.sha256rnds2 a b k)

end libcrux_sha2
