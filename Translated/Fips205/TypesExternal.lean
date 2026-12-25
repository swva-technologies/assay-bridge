module

public import Aeneas
public import Translated.CoreExternal
public import Translated.LibcruxSha2.Types
public import Translated.LibcruxSha3.Types

/-!
# External types of `fips205`

The types the translated code uses and Aeneas does not translate, written by hand from their Rust
source. They are part of the trusted base (`docs/PLAN.md`, § 8). The names and parameters are
those of `translation/fips205/TypesExternal_Template.txt`, which `scripts/translate.sh`
regenerates. The types of `libcrux-sha2` and `libcrux-sha3` are not here: their translations
define them under the names the template asks for. `core::array::iter::IntoIter` is in
`Translated/CoreExternal.lean`.
-/

@[expose] public section

open Aeneas Aeneas.Std

/-- `rand_core::Error`, of rand_core 0.6, which the translator calls `rand_core#1` because libcrux
depends on another version. The code replaces every error of the random number generator by a message
of its own, so what an error contains does not matter. -/
@[rust_type "rand_core#1::error::Error"]
def rand_core_1.error.Error : Type := Unit

/-- `zeroize::Zeroizing<Z>`: a value that is overwritten when it is dropped. Only the value is
modelled: that the memory is really wiped is outside any statement about results. -/
@[rust_type "zeroize::Zeroizing"]
def zeroize.Zeroizing (Z : Type _) : Type _ := Z
