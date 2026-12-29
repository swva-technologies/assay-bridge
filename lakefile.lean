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

-- The Lean library of the Aeneas translator, at the commit of the release that
-- `translation/tools.sh` downloads. Its Lean and Mathlib pins must equal Assay's (docs/PLAN.md § 5).
require aeneas from git "https://github.com/AeneasVerif/aeneas" @ "6aaefc2be07fd1dc53a4074c383c29b33ff369fb" / "backends/lean"

-- The SHA-256 that Odo and lean-boot link, whose specification `Bridge/Sha2/Lean256.lean` proves
-- equal to the model. It imports only Lean's library, and builds with this repository's Lean.
require LeanSha256 from git "https://github.com/swva-technologies/lean-sha256" @ "b7459e13b821a43fe927ce53b643c164b7ef1b73"

-- lean-boot's specification of SLH-DSA-SHA2-128s, for the proof that it is VCVio's. Only that file is used.
require LeanBoot from git "https://github.com/swva-technologies/lean-boot" @ "9cdfe45ed482f397a827318a62a97d1b1f424535"

-- The public model of SLH-DSA on byte strings, for the proof that the crate computes it
-- (`Bridge/SlhDsa/AssayModel.lean`).
require assaySlhdsa from git "https://github.com/swva-technologies/assay-slhdsa" @ "bce4511cf16ecb04de5b6d33271400114f18fbc9"

-- The Assay framework at a pinned commit; Mathlib and VCVio come through it at its pins.
-- Keep `lean-toolchain` equal to Assay's, and pin `.github/workflows/lean4-build.yml` to the
-- same commit. It comes last because a later requirement wins: `assay-slhdsa` pins an older
-- commit.
require assay from git "https://github.com/swva-technologies/assay" @ "363a416b42ae7669f1e08332fc3cbe9135e230e7"

/-- Hand-written Lean: the refinement layer and the proofs. -/
@[default_target]
lean_lib Bridge where
  srcDir := "."
  globs := #[.andSubmodules `Bridge]

/-- The plain files of `Bridge` that import packages which are not modules (`CrossCheck.lean`). -/
@[default_target]
lean_lib CrossCheck where
  srcDir := "."
  roots := #[`CrossCheck]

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
