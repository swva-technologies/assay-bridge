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
-- Keep `lean-toolchain` equal to Assay's, and pin `.github/workflows/lean4-build.yml` to the
-- same commit.
require assay from git "https://github.com/swva-technologies/assay" @ "63d7225e596df8618cc91e4fc645935d7e41335a"

-- The Lean library of the Aeneas translator, at the commit of the release that
-- `translation/tools.sh` downloads. Its Lean and Mathlib pins must equal Assay's (docs/PLAN.md § 5).
require aeneas from git "https://github.com/AeneasVerif/aeneas" @ "6aaefc2be07fd1dc53a4074c383c29b33ff369fb" / "backends/lean"

/-- Hand-written Lean: the refinement layer and the proofs. -/
@[default_target]
lean_lib Bridge where
  srcDir := "."
  globs := #[.andSubmodules `Bridge]

/-- Generated Lean, written by `scripts/translate.sh`, and the definitions of the external
functions it calls. -/
@[default_target]
lean_lib Translated where
  srcDir := "."
  globs := #[.andSubmodules `Translated]

/-- Code shared by the test programs: the translated SLH-DSA and ML-KEM functions on byte
strings. -/
lean_lib TestSupport where
  srcDir := "tests"
  roots := #[`Fips205Sets, `MlKemSets]

/-- Tests of the translated code: NIST's vectors, and comparison with the models. -/
lean_exe translation_tests where
  root := `TranslationTests
  srcDir := "tests"

/-- The models of the x86 intrinsics against the processor's results (`tests/intrinsics`). -/
lean_exe intrinsic_tests where
  root := `IntrinsicTests
  srcDir := "tests"

/-- NIST's ACVP vectors for SLH-DSA on the translated code. -/
lean_exe acvp_tests where
  root := `AcvpTests
  srcDir := "tests"

/-- NIST's ACVP vectors for ML-KEM on the translated code and on the model. -/
lean_exe mlkem_tests where
  root := `MlKemTests
  srcDir := "tests"

/-- NIST's ACVP vectors for ML-DSA on the translated code and on the model. -/
lean_exe mldsa_tests where
  root := `MlDsaTests
  srcDir := "tests"

/-- The translated code against the compiled Rust on random and modified inputs
(`tests/differential`, run by `scripts/check_differential.sh`). -/
lean_exe differential_tests where
  root := `DifferentialTests
  srcDir := "tests"

/-- The translated ML-KEM against the compiled crate on random and modified inputs
(`tests/differential-mlkem`, run by `scripts/check_differential.sh`). -/
lean_exe mlkem_differential_tests where
  root := `MlKemDifferentialTests
  srcDir := "tests"
