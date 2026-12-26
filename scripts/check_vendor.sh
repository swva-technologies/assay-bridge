#!/usr/bin/env bash
#
# Check that the crates vendored in the fips205 fork are the crates the bridge translates.
#
# Usage: scripts/check_vendor.sh
#
# The fork at the commit that translation/fips205/crate.sh pins compiles the hash crates in its
# vendor/ directory, while scripts/translate.sh translates the archives published on crates.io
# with translation/<crate>/source.patch applied. The proofs cover the compiled code only if the
# two are the same source. For each directory vendor/<crate> of the fork, this script
#   - requires translation/<crate>/crate.sh, and downloads the archive it pins (SHA-256 checked);
#   - applies translation/<crate>/source.patch and compares the result with vendor/<crate>
#     file by file. The only differences allowed are the archive's Cargo.lock, which the fork
#     does not keep (its own Cargo.lock pins the dependencies), and vendor/<crate>/LICENSE,
#     which the archive lacks and which must equal translation/<crate>/LICENSE;
#   - requires the fork's vendor/<crate>.patch to equal translation/<crate>/source.patch, and
#     the fork's Cargo.toml to require exactly the version translated.
# It fails on any other file in vendor/ than README.md and these.
#
# Needs curl, git, tar, patch, diff and sha256sum. Downloads are kept in .translate/.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cache="$root/.translate"
# shellcheck source=scripts/common.sh
source "$root/scripts/common.sh"

for tool in curl git tar patch diff sha256sum; do
  command -v "$tool" >/dev/null || die "$tool is required"
done

mkdir -p "$cache"
work="$(mktemp -d "$cache/vendor.XXXXXX")"
trap 'rm -rf "$work"' EXIT

# The fork, at the pinned commit.
(
  # shellcheck source=/dev/null
  source "$root/translation/fips205/crate.sh"
  git init --quiet "$work/fork"
  git -C "$work/fork" fetch --quiet --depth 1 "$CRATE_REPOSITORY" "$CRATE_COMMIT" \
    || die "cannot fetch $CRATE_COMMIT from $CRATE_REPOSITORY"
  git -C "$work/fork" -c advice.detachedHead=false checkout --quiet "$CRATE_COMMIT"
  echo "fips205 fork at $CRATE_COMMIT"
)
fork="$work/fork"
[ -d "$fork/vendor" ] || die "the fork has no vendor/ directory"

checked=0
for entry in "$fork/vendor/"*; do
  name="$(basename "$entry")"
  case "$name" in
    README.md) continue ;;
    *.patch) [ -d "$fork/vendor/${name%.patch}" ] || die "vendor/$name patches no vendored crate"
             continue ;;
  esac
  [ -d "$entry" ] || die "unexpected file vendor/$name"
  dir="$root/translation/$name"
  [ -f "$dir/crate.sh" ] || die "vendor/$name is not a crate the bridge translates"
  (
    CRATE_NAME="" CRATE_VERSION="" CRATE_SHA256="" CRATE_REPOSITORY=""
    # shellcheck source=/dev/null
    source "$dir/crate.sh"
    [ "$CRATE_NAME" = "$name" ] || die "translation/$name/crate.sh translates $CRATE_NAME"
    [ -z "$CRATE_REPOSITORY" ] || die "translation/$name/crate.sh translates a fork"
    echo "checking vendor/$name against $CRATE_NAME $CRATE_VERSION"

    fetch "https://static.crates.io/crates/$CRATE_NAME/$CRATE_NAME-$CRATE_VERSION.crate" \
      "$cache/$CRATE_SHA256.crate" "$CRATE_SHA256"
    mkdir "$work/$name"
    tar -xzf "$cache/$CRATE_SHA256.crate" -C "$work/$name"
    published="$work/$name/$CRATE_NAME-$CRATE_VERSION"
    if [ -f "$dir/source.patch" ]; then
      patch -d "$published" -p1 --fuzz=0 --silent --no-backup-if-mismatch <"$dir/source.patch" \
        || die "translation/$name/source.patch does not apply"
      cmp -s "$dir/source.patch" "$fork/vendor/$name.patch" \
        || die "vendor/$name.patch differs from translation/$name/source.patch"
    else
      [ ! -e "$fork/vendor/$name.patch" ] || die "vendor/$name.patch patches an unpatched crate"
    fi

    rm -f "$published/Cargo.lock"
    [ -f "$dir/LICENSE" ] || die "translation/$name/LICENSE is missing"
    [ ! -e "$published/LICENSE" ] || die "the archive of $CRATE_NAME has a LICENSE of its own"
    cp "$dir/LICENSE" "$published/LICENSE"
    diff -r "$published" "$fork/vendor/$name" >&2 \
      || die "vendor/$name is not $CRATE_NAME $CRATE_VERSION with translation/$name/source.patch"

    grep -qE "^$CRATE_NAME = \\{ path = \"vendor/$name\", version = \"=$CRATE_VERSION\"" \
      "$fork/Cargo.toml" || die "the fork's Cargo.toml does not require $CRATE_NAME =$CRATE_VERSION"
  )
  checked=$((checked + 1))
done
[ "$checked" -gt 0 ] || die "the fork vendors no crate"
echo "all $checked vendored crates equal the published crates with the bridge's patches"
