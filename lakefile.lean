/-
  assay-bridge: implementation code proved equal to the Assay models
-/

import Lake
open Lake DSL

package assayBridge where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`weak.linter.docPrime, true⟩
  ]

-- The Assay framework at a pinned commit; Mathlib and VCVio come through it at its pins.
-- The translator's Lean library (Aeneas) joins with the first translation; docs/PLAN.md § 5.
-- Keep `lean-toolchain` equal to Assay's, and pin `.github/workflows/lean4-build.yml` to the
-- same commit.
require assay from git "https://github.com/swva-technologies/assay" @ "f9fe6955b4490a194e4d5e3af6c8db4a33d5d031"

@[default_target]
lean_lib Bridge where
  srcDir := "."
  globs := #[.andSubmodules `Bridge]
