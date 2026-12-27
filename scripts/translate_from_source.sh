#!/usr/bin/env bash
#
# Regenerate Translated/ with a translator built from source, and fail on any difference.
#
# Usage: scripts/translate_from_source.sh
#
# scripts/translate.sh runs the Aeneas and Charon binaries of a release archive, pinned by its
# SHA-256 hash: that checks that the archive is the one we reviewed, not that it was built from the
# source it names. This script builds both from the source of AENEAS_COMMIT (translation/tools.sh)
# with the Nix flake of that commit, attribute `aeneas-static-release`, the one Aeneas's release
# workflow builds the archive from; Charon comes from the commit that the flake's lock file pins.
# It then runs scripts/translate.sh with the result and fails if a committed file changes, so the
# committed translation is what the source makes of the pinned crates.
#
# Needs Nix, plus everything scripts/translate.sh needs. The first build takes about an hour.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=translation/tools.sh
source "$root/translation/tools.sh"
# shellcheck source=scripts/common.sh
source "$root/scripts/common.sh"

command -v nix >/dev/null || die "nix is required"
[ -z "$(git -C "$root" status --porcelain)" ] || die "the working tree has uncommitted changes"

echo "building Aeneas and Charon from source at $AENEAS_COMMIT"
tools="$(nix --extra-experimental-features 'nix-command flakes' build --no-link --print-out-paths \
  -L "github:AeneasVerif/aeneas/$AENEAS_COMMIT#aeneas-static-release")"
[ -n "$tools" ] || die "nix build returned no output path"
"$tools/aeneas" -version

AENEAS_TOOLS="$tools" "$root/scripts/translate.sh"

changes="$(git -C "$root" status --porcelain)"
if [ -n "$changes" ]; then
  echo "$changes"
  git -C "$root" diff
  die "the translator built from source changes the committed translation"
fi
echo "the translator built from source makes the committed translation"
