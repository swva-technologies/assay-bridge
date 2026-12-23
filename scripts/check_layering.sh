#!/usr/bin/env bash
#
# The refinement layer (Bridge/Refine/) is about machine words, arrays and loops in general, and
# is shared by every primitive. It imports only Lean, Mathlib, Aeneas's library and itself: no
# translated crate, no model, and no proof about a primitive. Direct imports are checked, which
# makes the check transitive.
#
# The intrinsic models are checked below.
#
# Usage (from the repository root): scripts/check_layering.sh
set -euo pipefail

files="$(find Bridge/Refine -name '*.lean')"
if [ -z "$files" ]; then
  echo "ERROR: no Lean files under Bridge/Refine"
  exit 1
fi
bad="$(grep -nE '^(public )?(meta )?import ' $files |
  grep -vE 'import (all )?(Init(\.|$)|Lean(\.|$)|Mathlib(\.|$)|Aeneas(\.|$)|Bridge\.Refine\.)' || true)"
if [ -n "$bad" ]; then
  echo "ERROR: the refinement layer imports something outside its layer:"
  printf '%s\n' "$bad"
  exit 1
fi
echo "OK: the refinement layer"

# The intrinsic models (Bridge/X86/) are a transcription of Intel's pseudocode and part of the
# trusted base. They import nothing beyond Lean's core, so that nothing else is trusted with them.
x86="$(find Bridge/X86 -name '*.lean')"
if [ -z "$x86" ]; then
  echo "ERROR: no Lean files under Bridge/X86"
  exit 1
fi
bad="$(grep -nE '^(public )?(meta )?import ' $x86 || true)"
if [ -n "$bad" ]; then
  echo "ERROR: the intrinsic models import something:"
  printf '%s\n' "$bad"
  exit 1
fi
echo "OK: the intrinsic models"
