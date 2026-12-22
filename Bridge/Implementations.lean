module

/-!
# Implementations under verification

The implementations the bridge covers, as data: each entry pins one crate at one commit. The
list is empty until the first translation lands (`docs/PLAN.md`, § 6).
-/

@[expose] public section

namespace Bridge

/-- A pinned implementation: the crate a translation is generated from. -/
structure Implementation where
  /-- The crate's name on crates.io. -/
  crate : String
  /-- The crate's version. -/
  version : String
  /-- The repository the source is fetched from. -/
  repository : String
  /-- The full commit hash of the source. -/
  commit : String

/-- Every implementation with a translation in this repository. -/
def implementations : List Implementation := []

end Bridge
