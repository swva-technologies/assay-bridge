#!/usr/bin/env bash
#
# Regenerate Translated/ from the pinned crates with the pinned translator.
#
# Usage: scripts/translate.sh [CRATE...]   (directories of translation/; default: all)
#
# For each crate this downloads the published archive and applies translation/<crate>/source.patch,
# or takes the pinned commit of a fork and checks that it builds on the published source. It then
# runs Charon and Aeneas twice, on the crate as two kinds of build compile it:
#   checked     with overflow checks and debug assertions, as `cargo build` does
#   unchecked   without them, as `cargo build --release` does
# It applies translation/<crate>/output.patch or output-unchecked.patch, and writes
#   Translated/<Module>/{Types,Funs}.lean             the generated Lean of the checked build
#   Translated/<Module>/Unchecked.lean                the functions of the unchecked build, in the
#                                                     namespace <crate>.unchecked; its types must
#                                                     be those of the checked build
#   translation/<crate>/FunsExternal_Template.txt     the external functions Aeneas asks for
#   translation/<crate>/TypesExternal_Template.txt    the external types, if there are any
# Every download is checked against a SHA-256 hash or is a Git commit named by its hash. Any error
# of the translator is fatal.
# CI runs this script and fails if it changes a committed file.
#
# With AENEAS_TOOLS set to a directory in the layout of the release archive, such as one that
# scripts/translate_from_source.sh builds, the script uses the translator there instead.
#
# Needs Linux on x86-64, rustup, curl, git, tar and patch. Downloads are kept in .translate/.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cache="$root/.translate"
# shellcheck source=translation/tools.sh
source "$root/translation/tools.sh"
# shellcheck source=scripts/common.sh
source "$root/scripts/common.sh"

if [ "$(uname -s)-$(uname -m)" != "Linux-x86_64" ]; then
  die "the pinned translator runs on Linux x86-64 only"
fi
for tool in rustup curl git tar patch sha256sum; do
  command -v "$tool" >/dev/null || die "$tool is required"
done
grep -qF "\"$AENEAS_COMMIT\"" "$root/lakefile.lean" \
  || die "translation/tools.sh and lakefile.lean pin different Aeneas commits"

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

mkdir "$work/tools"
if [ -n "${AENEAS_TOOLS:-}" ]; then
  # Built from source (scripts/translate_from_source.sh), in the layout of the release archive.
  for file in aeneas charon charon-driver rust-toolchain; do
    [ -e "$AENEAS_TOOLS/$file" ] || die "AENEAS_TOOLS has no $file"
  done
  cp -R "$AENEAS_TOOLS/." "$work/tools"
  chmod -R u+w "$work/tools"
  echo "using the translator in $AENEAS_TOOLS"
else
  fetch "https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_RELEASE/$AENEAS_ARCHIVE" \
    "$cache/$AENEAS_SHA256.tar.gz" "$AENEAS_SHA256"
  tar -xzf "$cache/$AENEAS_SHA256.tar.gz" -C "$work/tools"
fi

# Charon needs exactly the nightly it was built with, including the compiler's own libraries.
RUSTUP_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$work/tools/rust-toolchain")"
[ -n "$RUSTUP_TOOLCHAIN" ] || die "no Rust channel in the release's rust-toolchain file"
export RUSTUP_TOOLCHAIN
rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal --no-self-update \
  --component rustc-dev,llvm-tools,rust-src --target "$RUST_TARGET" >/dev/null 2>&1 \
  || die "cannot install Rust $RUSTUP_TOOLCHAIN"

# generate BUILD CHECKS NAMESPACE PATCH: run Charon and Aeneas on $src, with overflow checks and
# debug assertions if CHECKS is true, and apply PATCH to the result in $work/$crate/BUILD. Uses
# the variables of translate.
generate() {
  local log="$work/$crate/$1" out="$work/$crate/$1"
  (
    cd "$src"
    export CARGO_TARGET_DIR="$work/$crate/target-$1"
    export CARGO_PROFILE_DEV_OVERFLOW_CHECKS="$2" CARGO_PROFILE_DEV_DEBUG_ASSERTIONS="$2"
    "$work/tools/charon" cargo --preset aeneas --error-on-warnings "${items[@]}" \
      --dest-file "$work/$crate/$1.llbc" -- \
      --locked --lib --target "$RUST_TARGET" "${CARGO_FEATURES[@]}"
  ) >"$log.charon.log" 2>&1 || { cat "$log.charon.log" >&2; die "Charon failed"; }

  "$work/tools/aeneas" -backend lean -split-files -all-computable -no-progress-bar \
    -dest "$out" -subdir "Translated/$LEAN_MODULE" -namespace "$3" \
    "$work/$crate/$1.llbc" >"$log.aeneas.log" 2>&1 \
    || { cat "$log.aeneas.log" >&2; die "Aeneas failed"; }

  if [ -f "$4" ]; then
    patch -d "$out" -p1 --fuzz=0 --silent --no-backup-if-mismatch <"$4" \
      || die "$(basename "$4") does not apply"
  fi
}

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
  # One after the other: Aeneas uses every core, and two at once take many times longer.
  local build checked unchecked
  generate checked true "$LEAN_NAMESPACE" "$dir/output.patch"
  generate unchecked false "$LEAN_NAMESPACE.unchecked" "$dir/output-unchecked.patch"

  # Any other file would need a decision on whether it is generated or hand-written.
  local file
  for build in checked unchecked; do
    for file in "$work/$crate/$build/Translated/$LEAN_MODULE/"*; do
      case "$(basename "$file")" in
        Types.lean | Funs.lean | TypesExternal_Template.lean | FunsExternal_Template.lean) ;;
        *) die "unexpected generated file: $file" ;;
      esac
    done
  done

  # Both builds must have the same types and ask for the same external functions.
  checked="$work/$crate/checked/Translated/$LEAN_MODULE"
  unchecked="$work/$crate/unchecked/Translated/$LEAN_MODULE"
  sed -i "s/\b$LEAN_NAMESPACE\.unchecked\b/$LEAN_NAMESPACE/g" "$unchecked/Types.lean" \
    "$unchecked/"*_Template.lean
  for file in "$checked/"*; do
    if [ "$(basename "$file")" != Funs.lean ]; then
      diff "$file" "$unchecked/$(basename "$file")" >&2 \
        || die "the two builds of $CRATE_NAME differ in $(basename "$file")"
    fi
  done

  mkdir -p "$root/Translated/$LEAN_MODULE"
  rm -f "$dir/"*_Template.txt
  cp "$checked/Types.lean" "$checked/Funs.lean" "$root/Translated/$LEAN_MODULE/"
  # A crate whose external functions depend on the build defines those of the unchecked build in
  # UncheckedExternal.lean.
  local external=FunsExternal
  if [ -f "$root/Translated/$LEAN_MODULE/UncheckedExternal.lean" ]; then external=UncheckedExternal; fi
  sed "s/^public import Translated\.$LEAN_MODULE\.FunsExternal$/public import Translated.$LEAN_MODULE.$external/" \
    "$unchecked/Funs.lean" >"$root/Translated/$LEAN_MODULE/Unchecked.lean"
  for file in "$checked/"*_Template.lean; do
    if [ -f "$file" ]; then cp "$file" "$dir/$(basename "$file" .lean).txt"; fi
  done
}

if [ "$#" -eq 0 ]; then
  for dir in "$root"/translation/*/; do set -- "$@" "$(basename "$dir")"; done
fi
for crate in "$@"; do
  [ -f "$root/translation/$crate/crate.sh" ] || die "no translation/$crate/crate.sh"
  translate "$crate"
done
