module

public import Translated.LibcruxMlKem.FunsExternal
public import Translated.LibcruxSha3.Unchecked

/-!
# External functions of `libcrux-ml-kem`, built without overflow checks

`FunsExternal.lean` defines the functions that the translated code calls and Aeneas does not
translate. What differs in a build without overflow checks is here, in the namespace
`libcrux_ml_kem.unchecked`, so that the code of `Unchecked.lean`, which is in that namespace, uses
it instead of what has the same name outside.

* The hash functions of `libcrux-sha3` are those of its unchecked translation: Cargo builds that
  crate with the same profile as `libcrux-ml-kem`.
* Without overflow checks, Aeneas translates a shift `x << s` to `wrapping_shl x s`, whose amount
  is a `u32`, but leaves an amount of another type as it is. The three coercions insert the cast.
  Rust takes the amount modulo the number of bits of `x`, at most 64, so the low 32 bits of `s`
  decide it. In well-typed Rust only a shift takes an integer of another type, so the coercions
  apply nowhere else. They are part of the trusted base (`docs/PLAN.md`, § 8).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace libcrux_ml_kem.unchecked

/-- The amount of a shift by an `i32`: its bits. -/
scoped instance : Coe Std.I32 Std.U32 := ⟨IScalar.hcast .U32⟩

/-- The amount of a shift by a `u8`: its value. -/
scoped instance : Coe Std.U8 Std.U32 := ⟨UScalar.cast .U32⟩

/-- The amount of a shift by a `usize`: its low 32 bits. -/
scoped instance : Coe Std.Usize Std.U32 := ⟨UScalar.cast .U32⟩

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake128_init]
abbrev libcrux_sha3.portable.incremental.shake128_init :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake128_init

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake128_absorb_final]
abbrev libcrux_sha3.portable.incremental.shake128_absorb_final :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake128_absorb_final

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake128_squeeze_first_three_blocks]
abbrev libcrux_sha3.portable.incremental.shake128_squeeze_first_three_blocks :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake128_squeeze_first_three_blocks

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.incremental.shake128_squeeze_next_block]
abbrev libcrux_sha3.portable.incremental.shake128_squeeze_next_block :=
  _root_.libcrux_sha3.unchecked.portable.incremental.shake128_squeeze_next_block

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.KeccakState.Insts.CoreCloneClone.clone]
abbrev libcrux_sha3.portable.KeccakState.Insts.CoreCloneClone.clone :=
  _root_.libcrux_sha3.unchecked.portable.KeccakState.Insts.CoreCloneClone.clone

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.sha256]
abbrev libcrux_sha3.portable.sha256 :=
  _root_.libcrux_sha3.unchecked.portable.sha256

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.sha512]
abbrev libcrux_sha3.portable.sha512 :=
  _root_.libcrux_sha3.unchecked.portable.sha512

@[inherit_doc _root_.libcrux_sha3.unchecked.portable.shake256]
abbrev libcrux_sha3.portable.shake256 :=
  _root_.libcrux_sha3.unchecked.portable.shake256

end libcrux_ml_kem.unchecked
