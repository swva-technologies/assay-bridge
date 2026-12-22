module

/-!
# Implementations under verification

The implementations translated in this repository, as data: each entry pins one published crate.
`scripts/translate.sh` reads its pins from `translation/` and checks that this list has the same
archive hash. An entry says that the crate is translated, not that anything is proved about it:
the status table in `README.md` says what is.
-/

@[expose] public section

namespace Bridge

/-- A pinned implementation: the crate a translation is generated from. -/
structure Implementation where
  /-- The crate's name on crates.io. -/
  crate : String
  /-- The crate's version. -/
  version : String
  /-- The SHA-256 hash of the archive published on crates.io. -/
  sha256 : String
  /-- The repository the archive was published from. -/
  repository : String
  /-- The full commit hash of that repository, as recorded in the archive. -/
  commit : String
  /-- The directory of `Translated/` with the generated Lean. -/
  module : String

/-- Every implementation with a translation in this repository. -/
def implementations : List Implementation := [
  { crate := "libcrux-sha3"
    version := "0.0.13"
    sha256 := "820f37a6e9c7ced5eeb3e8b48217ec0a23a950ca0ffadecfa0e55c837af36734"
    repository := "https://github.com/celabshq/libcrux"
    commit := "764247886d3fdd0868e9f3af5fc8120c2debfd94"
    module := "LibcruxSha3" },
  { crate := "fips205"
    version := "0.5.0"
    sha256 := "4a5a5dcc490a93ad15deabf0534af8b2b6e9d20e01e8066f6fcba4da7e316100"
    repository := "https://github.com/integritychain/fips205"
    commit := "9199add82e2b647c908e416c4c7ece2c92112ae2"
    module := "Fips205" }]

end Bridge
