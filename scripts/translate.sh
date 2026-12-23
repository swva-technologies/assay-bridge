#!/usr/bin/env bash
#
# Regenerate Translated/ from the pinned crates with the pinned translator.
#
# Usage: scripts/translate.sh [CRATE...]   (directories of translation/; default: all)
#
# For each crate this downloads the published archive and applies translation/<crate>/source.patch,
# or takes the pinned commit of a fork and checks that it builds on the published source. It then
# runs Charon and Aeneas, applies translation/<crate>/output.patch, and writes
#   Translated/<Module>/{Types,Funs}.lean             the generated Lean
#   translation/<crate>/FunsExternal_Template.txt     the external functions Aeneas asks for
#   translation/<crate>/TypesExternal_Template.txt    the external types, if there are any
# Every download is checked against a SHA-256 hash or is a Git commit named by its hash. Any error of the translator is fatal.
# CI runs this script and fails if it changes a committed file.
#
# Needs Linux on x86-64, rustup, curl, git, tar and patch. Downloads are kept in .translate/.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cache="$root/.translate"
# shellcheck source=translation/tools.sh
source "$root/translation/tools.sh"

die() { echo "error: $*" >&2; exit 1; }

if [ "$(uname -s)-$(uname -m)" != "Linux-x86_64" ]; then
  die "the pinned translator runs on Linux x86-64 only"
fi
for tool in rustup curl git tar patch sha256sum; do
  command -v "$tool" >/dev/null || die "$tool is required"
done
grep -qF "\"$AENEAS_COMMIT\"" "$root/lakefile.lean" \
  || die "translation/tools.sh and lakefile.lean pin different Aeneas commits"

# fetch URL FILE SHA256: download FILE unless a copy with that hash is there.
fetch() {
  if ! echo "$3  $2" | sha256sum --check --status 2>/dev/null; then
    curl -fsSL --retry 3 -A "assay-bridge" -o "$2" "$1" || die "cannot download $1"
    echo "$3  $2" | sha256sum --check --status || die "$2 does not have SHA-256 $3"
  fi
}

# fetch_fork URL COMMIT BASE PUBLISHED_SRC DIRECTORY: check out COMMIT in DIRECTORY, after checking
# that it descends from BASE and that BASE has exactly the published source files.
fetch_fork() {
  git init --quiet "$5"
  git -C "$5" fetch --quiet --depth 20 "$1" "$2" || die "cannot fetch $2 from $1"
  git -C "$5" merge-base --is-ancestor "$3" "$2" || die "$2 does not build on $3"
  git -C "$5" -c advice.detachedHead=false checkout --quiet "$3"
  diff -r "$4" "$5/src" >&2 || die "$3 differs from the published crate"
  git -C "$5" -c advice.detachedHead=false checkout --quiet "$2"
}

mkdir -p "$cache"
work="$(mktemp -d "$cache/work.XXXXXX")"
trap 'rm -rf "$work"' EXIT

fetch "https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_RELEASE/$AENEAS_ARCHIVE" \
  "$cache/$AENEAS_SHA256.tar.gz" "$AENEAS_SHA256"
mkdir "$work/tools"
tar -xzf "$cache/$AENEAS_SHA256.tar.gz" -C "$work/tools"

# Charon needs exactly the nightly it was built with, including the compiler's own libraries.
RUSTUP_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$work/tools/rust-toolchain")"
[ -n "$RUSTUP_TOOLCHAIN" ] || die "no Rust channel in the release's rust-toolchain file"
export RUSTUP_TOOLCHAIN
rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal --no-self-update \
  --component rustc-dev,llvm-tools,rust-src --target "$RUST_TARGET" >/dev/null 2>&1 \
  || die "cannot install Rust $RUSTUP_TOOLCHAIN"

translate() {
  local crate="$1" dir="$root/translation/$1"
  local CRATE_NAME CRATE_VERSION CRATE_SHA256 LEAN_MODULE LEAN_NAMESPACE
  local CRATE_REPOSITORY="" CRATE_COMMIT="" CRATE_BASE=""
  local -a CARGO_FEATURES START_FROM OPAQUE=() INCLUDE=() EXCLUDE=()
  # shellcheck source=/dev/null
  source "$dir/crate.sh"
  grep -qF "\"$CRATE_SHA256\"" "$root/Bridge/Implementations.lean" \
    || die "Bridge/Implementations.lean does not list $CRATE_NAME with SHA-256 $CRATE_SHA256"
  echo "translating $CRATE_NAME $CRATE_VERSION"

  fetch "https://static.crates.io/crates/$CRATE_NAME/$CRATE_NAME-$CRATE_VERSION.crate" \
    "$cache/$CRATE_SHA256.crate" "$CRATE_SHA256"
  mkdir "$work/$crate"
  tar -xzf "$cache/$CRATE_SHA256.crate" -C "$work/$crate"
  local src="$work/$crate/$CRATE_NAME-$CRATE_VERSION"
  if [ -n "$CRATE_REPOSITORY" ]; then
    grep -qF "\"$CRATE_COMMIT\"" "$root/Bridge/Implementations.lean" \
      || die "Bridge/Implementations.lean does not list commit $CRATE_COMMIT"
    local published="$src"
    src="$work/$crate/fork"
    fetch_fork "$CRATE_REPOSITORY" "$CRATE_COMMIT" "$CRATE_BASE" "$published/src" "$src"
  fi
  if [ -f "$dir/source.patch" ]; then
    patch -d "$src" -p1 --fuzz=0 --silent <"$dir/source.patch" || die "source.patch does not apply"
  fi

  local -a items=()
  local item
  for item in "${START_FROM[@]}"; do items+=(--start-from "$item"); done
  for item in "${OPAQUE[@]}"; do items+=(--opaque "$item"); done
  for item in "${INCLUDE[@]}"; do items+=(--include "$item"); done
  for item in "${EXCLUDE[@]}"; do items+=(--exclude "$item"); done
  (
    cd "$src"
    export CARGO_TARGET_DIR="$work/$crate/target"
    "$work/tools/charon" cargo --preset aeneas --error-on-warnings "${items[@]}" \
      --dest-file "$work/$crate/crate.llbc" -- \
      --release --locked --lib --target "$RUST_TARGET" "${CARGO_FEATURES[@]}"
  ) >"$work/$crate/charon.log" 2>&1 || { cat "$work/$crate/charon.log" >&2; die "Charon failed"; }

  "$work/tools/aeneas" -backend lean -split-files -all-computable -no-progress-bar \
    -dest "$work/$crate/lean" -subdir "Translated/$LEAN_MODULE" -namespace "$LEAN_NAMESPACE" \
    "$work/$crate/crate.llbc" >"$work/$crate/aeneas.log" 2>&1 \
    || { cat "$work/$crate/aeneas.log" >&2; die "Aeneas failed"; }

  local out="$work/$crate/lean"
  if [ -f "$dir/output.patch" ]; then
    patch -d "$out" -p1 --fuzz=0 --silent <"$dir/output.patch" || die "output.patch does not apply"
  fi
  # Any other file would need a decision on whether it is generated or hand-written.
  local file
  mkdir -p "$root/Translated/$LEAN_MODULE"
  rm -f "$dir/"*_Template.txt
  for file in "$out/Translated/$LEAN_MODULE/"*; do
    case "$(basename "$file")" in
      Types.lean | Funs.lean) cp "$file" "$root/Translated/$LEAN_MODULE/" ;;
      TypesExternal_Template.lean | FunsExternal_Template.lean)
        cp "$file" "$dir/$(basename "$file" .lean).txt" ;;
      *) die "unexpected generated file: $file" ;;
    esac
  done
}

if [ "$#" -eq 0 ]; then
  for dir in "$root"/translation/*/; do set -- "$@" "$(basename "$dir")"; done
fi
for crate in "$@"; do
  [ -f "$root/translation/$crate/crate.sh" ] || die "no translation/$crate/crate.sh"
  translate "$crate"
done
