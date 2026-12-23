module

public import Aeneas
public import Bridge.X86.Intrinsics

/-!
# External types of `libcrux-sha2`

The types the translated code uses and Aeneas does not translate, written by hand. They are part
of the trusted base (`docs/PLAN.md`, § 8). The names are those of
`translation/libcrux-sha2/TypesExternal_Template.txt`, which `scripts/translate.sh` regenerates.

* `core::arch::x86_64::__m128i`, the 128-bit register of the SHA-NI compression, is
  `Bridge.X86.M128`, a `BitVec 128`.
-/

@[expose] public section

-- The name is that of the Rust type, which the generated code uses.
set_option linter.style.nameCheck false in
/-- `core::arch::x86_64::__m128i`: a 128-bit register. -/
@[rust_type "core::core_arch::x86::__m128i"]
abbrev core.core_arch.x86.__m128i : Type := Bridge.X86.M128
