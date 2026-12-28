module

public import Translated.LibcruxMlDsa.Types
public import Translated.LibcruxSha3.Funs

/-!
# External functions of `libcrux-ml-dsa`

The functions the translated code calls and Aeneas does not translate, written by hand from
their Rust source. They are part of the trusted base (`docs/PLAN.md`, § 8). The names and types
are those of `translation/libcrux-ml-dsa/FunsExternal_Template.txt`, which `scripts/translate.sh`
regenerates.

* The hash functions are not here: the translation of `libcrux-sha3` defines them, under the names
  the template asks for.
* `black_box` is in `Translated/CoreExternal.lean`.
* `libcrux-secrets` marks memory for a constant-time test under Valgrind (`ct_classify`,
  `ct_declassify`). Without the configuration `valgrind_ct_test` both do nothing.
* The two operators on a `&u8` are those on the `u8` it points to. A shift panics, in a build with
  overflow checks, when the amount is not below the number of bits; `UncheckedExternal.lean` has
  the shift of a build without them.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

/-! ## Rust's `core` -/

/-- `<&u8 as BitAnd<u8>>::bitand`: the bitwise and of the referent and the operand. -/
@[rust_fun "core::ops::bit::{core::ops::bit::BitAnd<&'0 u8, u8, u8>}::bitand"]
def Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand : Std.U8 → Std.U8 → Result Std.U8 :=
  fun x y => ok (x &&& y)

/-- `<&u8 as Shr<i32>>::shr` with overflow checks: the referent shifted right, and a panic if the
amount is negative or at least 8. -/
@[rust_fun "core::ops::bit::{core::ops::bit::Shr<&'0 u8, i32, u8>}::shr"]
def Shared0U8.Insts.CoreOpsBitShrI32U8.shr : Std.U8 → Std.I32 → Result Std.U8 :=
  fun x s => x >>> s

/-! ## `libcrux-secrets` -/

/-- `ct_classify`: nothing, without the configuration `valgrind_ct_test`. -/
@[rust_fun "libcrux_secrets::mem_requests::ct_classify"]
def libcrux_secrets.mem_requests.ct_classify {T : Type _} : T → Result Unit :=
  fun _ => ok ()

/-- `ct_declassify`: nothing, without the configuration `valgrind_ct_test`. -/
@[rust_fun "libcrux_secrets::mem_requests::ct_declassify"]
def libcrux_secrets.mem_requests.ct_declassify {T : Type _} : T → Result Unit :=
  fun _ => ok ()
