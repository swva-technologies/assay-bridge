#!/usr/bin/env bash
#
# Fetch NIST's published test vectors into kat/ (data only), pinned by SHA-256.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cavp="https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents"

# fetch_zip URL SHA256 DIRECTORY
fetch_zip() {
  local dest="$root/kat/$3"
  if [ "$(cat "$dest/.sha256" 2>/dev/null)" = "$2" ]; then return 0; fi
  local work
  work="$(mktemp -d)"
  curl -fsSL --retry 3 -o "$work/vectors.zip" "$1"
  if ! echo "$2  $work/vectors.zip" | sha256sum --check --status; then
    echo "error: $1 does not have SHA-256 $2" >&2
    rm -r "$work"
    return 1
  fi
  mkdir -p "$dest"
  unzip -qo "$work/vectors.zip" -d "$dest"
  echo "$2" >"$dest/.sha256"
  rm -r "$work"
}

fetch_zip "$cavp/sha3/sha-3bytetestvectors.zip" \
  cd07701af2e47f5cc889d642528b4bf11f8b6eb55797c7307a96828ed8d8fc8c cavp/sha3
fetch_zip "$cavp/sha3/shakebytetestvectors.zip" \
  debfebc3157b3ceea002b84ca38476420389a3bf7e97dc5f53ea4689a16de4c7 cavp/shake
