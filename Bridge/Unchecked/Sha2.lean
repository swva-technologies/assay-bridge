module

public import Bridge.Sha2.Sha256
public import Bridge.Sha2.Sha512
public import Bridge.Refine.AgreeLibrary
public import Translated.LibcruxSha2.Unchecked

/-!
# `libcrux-sha2` without overflow checks

Cargo's release profile leaves out the overflow checks and the debug assertions that the proofs in
`Bridge.Sha2` are about. For every function `f` of the crate, the command below states and proves
`f.agrees`: whenever `f` returns on the build with checks, the release build returns the same.
-/

@[expose] public section

derive_agrees_all libcrux_sha2
