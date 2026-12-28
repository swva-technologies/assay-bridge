module

public import Translated.LibcruxMlDsa.FunsExternal
public import Translated.LibcruxSha3.Unchecked

/-!
# External functions of `libcrux-ml-dsa`, built without overflow checks

`FunsExternal.lean` defines the functions that the translated code calls and Aeneas does not
translate. What differs in a build without overflow checks is here, in the namespace
`libcrux_ml_dsa.unchecked`, so that the code of `Unchecked.lean`, which is in that namespace, uses
it instead of what has the same name outside.

* The hash functions of `libcrux-sha3` are those of its unchecked translation: Cargo builds that
  crate with the same profile as `libcrux-ml-dsa`.
* `<&u8 as Shr<i32>>::shr` takes the amount modulo 8, as Rust does without overflow checks.
* Without overflow checks, Aeneas translates a shift `x << s` to `wrapping_shl x s`, whose amount
  is a `u32`, but leaves an amount of another type as it is. The three coercions insert the cast.
  Rust takes the amount modulo the number of bits of `x`, at most 64, so the low 32 bits of `s`
  decide it. In well-typed Rust only a shift takes an integer of another type, so the coercions
  apply nowhere else. They are part of the trusted base (`docs/PLAN.md`, § 8).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace libcrux_ml_dsa.unchecked

/-- The amount of a shift by an `i32`: its bits. -/
scoped instance : Coe Std.I32 Std.U32 := ⟨IScalar.hcast .U32⟩

/-- The amount of a shift by a `u8`: its value. -/
scoped instance : Coe Std.U8 Std.U32 := ⟨UScalar.cast .U32⟩

/-- The amount of a shift by a `usize`: its low 32 bits. -/
scoped instance : Coe Std.Usize Std.U32 := ⟨UScalar.cast .U32⟩

/-- `<&u8 as Shr<i32>>::shr` without overflow checks: the referent shifted right by the amount
modulo 8. -/
def Shared0U8.Insts.CoreOpsBitShrI32U8.shr : Std.U8 → Std.I32 → Result Std.U8 :=
  fun x s => ok (x.wrapping_shr (IScalar.hcast .U32 s))

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.new]
abbrev libcrux_sha3.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.new :=
  _root_.libcrux_sha3.unchecked.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.new

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb]
abbrev libcrux_sha3.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb :=
  _root_.libcrux_sha3.unchecked.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb_final]
abbrev libcrux_sha3.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb_final :=
  _root_.libcrux_sha3.unchecked.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb_final

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.squeeze]
abbrev libcrux_sha3.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.squeeze :=
  _root_.libcrux_sha3.unchecked.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.squeeze

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake128_init]
abbrev libcrux_sha3.portable.incremental.shake128_init :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake128_init

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake128_absorb_final]
abbrev libcrux_sha3.portable.incremental.shake128_absorb_final :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake128_absorb_final

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake128_squeeze_first_five_blocks]
abbrev libcrux_sha3.portable.incremental.shake128_squeeze_first_five_blocks :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake128_squeeze_first_five_blocks

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake128_squeeze_next_block]
abbrev libcrux_sha3.portable.incremental.shake128_squeeze_next_block :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake128_squeeze_next_block

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake256_init]
abbrev libcrux_sha3.portable.incremental.shake256_init :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake256_init

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake256_absorb_final]
abbrev libcrux_sha3.portable.incremental.shake256_absorb_final :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake256_absorb_final

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake256_squeeze_first_block]
abbrev libcrux_sha3.portable.incremental.shake256_squeeze_first_block :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake256_squeeze_first_block

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake256_squeeze_next_block]
abbrev libcrux_sha3.portable.incremental.shake256_squeeze_next_block :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake256_squeeze_next_block

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.shake128]
abbrev libcrux_sha3.portable.shake128 :=
  _root_.libcrux_sha3.unchecked.portable.shake128

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.shake256]
abbrev libcrux_sha3.portable.shake256 :=
  _root_.libcrux_sha3.unchecked.portable.shake256

end libcrux_ml_dsa.unchecked
