# shellcheck shell=bash
# Functions shared by the scripts that download pinned sources. Sourced, not run.

die() { echo "error: $*" >&2; exit 1; }

# fetch URL FILE SHA256: download FILE unless a copy with that hash is there.
fetch() {
  if ! echo "$3  $2" | sha256sum --check --status 2>/dev/null; then
    curl -fsSL --retry 3 -A "assay-bridge" -o "$2" "$1" || die "cannot download $1"
    echo "$3  $2" | sha256sum --check --status || die "$2 does not have SHA-256 $3"
  fi
}
