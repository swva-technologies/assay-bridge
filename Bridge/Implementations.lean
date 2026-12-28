module

/-!
# Implementations under verification

The implementations translated in this repository, as data: each entry pins one crate.
`scripts/translate.sh` reads its pins from `translation/` and checks that this list has the same
hashes. An entry says that the crate is translated, not that anything is proved about it:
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
  /-- The repository with the translated source: the one the archive was published from, or a
  fork of it. -/
  repository : String
  /-- The full hash of the translated commit. If the source is the archive, the commit it records. -/
  commit : String
  /-- For a fork, the commit of the published version, which the translated commit builds on. -/
  base : Option String := none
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
  { crate := "libcrux-sha2"
    version := "0.0.11"
    sha256 := "4e64b97997dc1ce9a094ae81abbfa6c32372a34c3c0cc55528100a618bd801fa"
    repository := "https://github.com/celabshq/libcrux"
    commit := "764247886d3fdd0868e9f3af5fc8120c2debfd94"
    module := "LibcruxSha2" },
  { crate := "fips205"
    version := "0.5.0"
    sha256 := "4a5a5dcc490a93ad15deabf0534af8b2b6e9d20e01e8066f6fcba4da7e316100"
    repository := "https://github.com/swva-technologies/fips205"
    commit := "a1fa403a9ac0b11e5ffa44352d159612c5f15a85"
    base := "9199add82e2b647c908e416c4c7ece2c92112ae2"
    module := "Fips205" },
  { crate := "libcrux-ml-kem"
    version := "0.0.13"
    sha256 := "39c44bacc9330cc97492ab535ac35edcb65085509e6643a9d17366eaf91f2949"
    repository := "https://github.com/celabshq/libcrux"
    commit := "764247886d3fdd0868e9f3af5fc8120c2debfd94"
    module := "LibcruxMlKem" },
  { crate := "libcrux-ml-dsa"
    version := "0.0.13"
    sha256 := "2b00332309ea847bf528a0676c6115b506711fa755a9546949d72291d849b1c5"
    repository := "https://github.com/celabshq/libcrux"
    commit := "764247886d3fdd0868e9f3af5fc8120c2debfd94"
    module := "LibcruxMlDsa" }]

end Bridge
