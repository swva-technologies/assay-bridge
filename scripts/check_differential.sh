#!/usr/bin/env bash
#
# Run the translated code against the compiled Rust (tests/DifferentialTests.lean and
# tests/MlKemDifferentialTests.lean).
#
# Usage: scripts/check_differential.sh   (selected by the DIFF_* variables that the two files
#        list; by default the hash functions, the twelve SLH-DSA parameter sets with VCVio's hash
#        functions, 10 cases each, and the three ML-KEM parameter sets, 5 cases each)
#
# Builds the two references with the stable Rust compiler as `cargo build --release` does, after
# checking that they compile the sources that the bridge translates:
#   - tests/differential requires the fips205 fork at the commit in translation/fips205/crate.sh;
#   - tests/differential-mlkem locks the archives of libcrux-ml-kem and libcrux-sha3 whose
#     SHA-256 is in their translation/<crate>/crate.sh.
# Then runs `lake exe differential_tests` and `lake exe mlkem_differential_tests` against them.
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

mlkem="$root/tests/differential-mlkem"
for crate in libcrux-ml-kem libcrux-sha3; do
  (
    # shellcheck source=/dev/null
    source "$root/translation/$crate/crate.sh"
    # The entries of the crate in Cargo.lock, each a name, a version, a source and a checksum.
    locked="$(grep -A 3 "^name = \"$CRATE_NAME\"\$" "$mlkem/Cargo.lock")" || true
    [ "$locked" = "name = \"$CRATE_NAME\"
version = \"$CRATE_VERSION\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"$CRATE_SHA256\"" ] \
      || die "tests/differential-mlkem/Cargo.lock does not lock $CRATE_NAME $CRATE_VERSION as translated"
  )
done

cargo build --release --quiet --locked --manifest-path "$manifest"
cargo build --release --quiet --locked --manifest-path "$mlkem/Cargo.toml"
lake exe differential_tests "$root/tests/differential/target/release/differential"
lake exe mlkem_differential_tests "$mlkem/target/release/differential-mlkem"
