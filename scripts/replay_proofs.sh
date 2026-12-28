#!/usr/bin/env bash
#
# Check every proof again, outside the build.
#
# Usage: scripts/replay_proofs.sh [kernel|nanoda]...   (default: both)
#
#   kernel   Lean's kernel replays every declaration that Bridge and Translated rest on, Mathlib's,
#            VCVio's and Aeneas's included, into a fresh environment from the built .olean files
#            (`leanchecker --fresh`). A declaration that the build added without checking, or a
#            prebuilt .olean that does not hold what its source proves, fails here.
#   nanoda   nanoda, a type checker for Lean written independently in Rust, checks the same
#            declarations from an export (scripts/ExportDeclarations.lean), allowing only the
#            axioms propext, Classical.choice and Quot.sound. A bug of Lean's kernel that accepts
#            a false proof would have to be shared by nanoda to pass here.
# Both come with the Lean toolchain. Builds Bridge and Translated first.
#
# `Bridge` imports every module of the library but the plain files that import packages which are
# not modules (Lean-sha256 and lean-boot); `CrossCheck` imports those.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"
[ "$#" -gt 0 ] || set -- kernel nanoda

lake build Bridge CrossCheck Translated

for check in "$@"; do
  case "$check" in
    kernel)
      for module in Bridge CrossCheck Translated; do
        echo "replaying $module and everything it imports with Lean's kernel"
        start=$SECONDS
        lake env leanchecker --fresh "$module"
        echo "$module: replayed in $((SECONDS - start)) s"
      done
      ;;
    nanoda)
      work="$(mktemp -d)"
      trap 'rm -rf "$work"' EXIT
      start=$SECONDS
      lake env lean --run scripts/ExportDeclarations.lean Bridge CrossCheck Translated >"$work/export.ndjson"
      echo "exported $(du -m "$work/export.ndjson" | cut -f1) MB in $((SECONDS - start)) s"
      cat >"$work/nanoda.json" <<CONFIG
{
  "export_file_path": "$work/export.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
CONFIG
      start=$SECONDS
      lake env nanoda_bin "$work/nanoda.json"
      echo "nanoda: checked in $((SECONDS - start)) s"
      rm -rf "$work"
      trap - EXIT
      ;;
    *)
      echo "usage: scripts/replay_proofs.sh [kernel|nanoda]..." >&2
      exit 2
      ;;
  esac
done
