module

public import Translated.Fips205.FunsExternal
public import Translated.LibcruxSha2.Unchecked
public import Translated.LibcruxSha3.Unchecked

/-!
# External functions of `fips205`, built without overflow checks

`FunsExternal.lean` defines the functions that the translated code calls and Aeneas does not
translate. The ones here behave differently in a build without overflow checks. They stand in the
namespace `fips205.unchecked`, so that the code of `Unchecked.lean`, which is in that namespace,
calls them instead of those of the same name outside it.

* The hash functions of `libcrux-sha2` and `libcrux-sha3` are those of the unchecked translations:
  Cargo builds the two crates with the same profile as `fips205`.
* `<u32 as Sub<&u32>>::sub` wraps around. It is part of the trusted base (`docs/PLAN.md`, § 8).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace fips205.unchecked

/-- `<u32 as Sub<&u32>>::sub`: subtraction, which wraps around. -/
def U32.Insts.CoreOpsArithSubShared0U32U32.sub : Std.U32 → Std.U32 → Result Std.U32 :=
  fun x y => ok (Std.U32.wrapping_sub x y)

@[inherit_doc _root_.libcrux_sha2.unchecked.impl_hacl.Sha256.new]
abbrev libcrux_sha2.impl_hacl.Sha256.new := _root_.libcrux_sha2.unchecked.impl_hacl.Sha256.new

@[inherit_doc _root_.libcrux_sha2.unchecked.impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.update]
abbrev libcrux_sha2.impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.update :=
  _root_.libcrux_sha2.unchecked.impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.update

@[inherit_doc _root_.libcrux_sha2.unchecked.impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.finish]
abbrev libcrux_sha2.impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.finish :=
  _root_.libcrux_sha2.unchecked.impl_hacl.Sha256.Insts.Libcrux_traitsDigest32.finish

@[inherit_doc _root_.libcrux_sha2.unchecked.impl_hacl.Sha512.new]
abbrev libcrux_sha2.impl_hacl.Sha512.new :=
  _root_.libcrux_sha2.unchecked.impl_hacl.Sha512.new

@[inherit_doc _root_.libcrux_sha2.unchecked.impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.update]
abbrev libcrux_sha2.impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.update :=
  _root_.libcrux_sha2.unchecked.impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.update

@[inherit_doc _root_.libcrux_sha2.unchecked.impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.finish]
abbrev libcrux_sha2.impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.finish :=
  _root_.libcrux_sha2.unchecked.impl_hacl.Sha512.Insts.Libcrux_traitsDigest64.finish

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

end fips205.unchecked
