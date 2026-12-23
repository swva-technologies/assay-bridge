#!/usr/bin/env bash
# Runs the x86 intrinsics of the SHA-NI compression on this processor (tests/intrinsics) and checks
# the Lean model of each (Bridge/X86/Intrinsics.lean) against the results. Fails if the processor
# lacks the SHA extensions, SSSE3 or SSE4.1.
#
# Usage: scripts/check_intrinsics.sh [SEED] [CASES]
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
calls="$(mktemp)"
trap 'rm -f "$calls"' EXIT

cargo run --release --quiet --locked --manifest-path "$root/tests/intrinsics/Cargo.toml" -- "$@" \
  >"$calls"
lake exe intrinsic_tests "$calls"
