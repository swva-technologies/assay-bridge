#!/usr/bin/env bash
#
# Run the translated code against the compiled Rust (tests/DifferentialTests.lean).
#
# Usage: scripts/check_differential.sh   (selected by the DIFF_* variables that
#        tests/DifferentialTests.lean lists; by default all twelve parameter sets with VCVio's
#        hash functions, 10 cases each)
#
# Builds the reference, tests/differential, with the stable Rust compiler as `cargo build
# --release` does, after checking that it requires the fips205 fork at the commit that
# translation/fips205/crate.sh translates, and runs `lake exe differential_tests` against it.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=scripts/common.sh
source "$root/scripts/common.sh"

commit="$(
  # shellcheck source=/dev/null
  source "$root/translation/fips205/crate.sh"
  echo "$CRATE_COMMIT"
)"
manifest="$root/tests/differential/Cargo.toml"
revs="$(grep -o 'rev = "[0-9a-f]*"' "$manifest" | sort -u)"
[ "$revs" = "rev = \"$commit\"" ] \
  || die "tests/differential/Cargo.toml does not require the fork at $commit"
locked="$(grep -o 'swva-technologies/fips205?rev=[0-9a-f]*#[0-9a-f]*' \
  "$root/tests/differential/Cargo.lock" | sort -u)"
[ "$locked" = "swva-technologies/fips205?rev=$commit#$commit" ] \
  || die "tests/differential/Cargo.lock does not lock the fork at $commit"

cargo build --release --quiet --locked --manifest-path "$manifest"
lake exe differential_tests "$root/tests/differential/target/release/differential"
