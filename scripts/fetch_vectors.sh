#!/usr/bin/env bash
#
# Fetch NIST's published test vectors into kat/ (data only), pinned by SHA-256.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cavp="https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents"
# ACVP-Server v1.1.0.43
acvp="https://raw.githubusercontent.com/usnistgov/ACVP-Server/975de31eb83d87039ec88934fdc47d8c312b892d/gen-val/json-files"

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

# fetch_acvp VECTOR_SET SHA256
fetch_acvp() {
  local dest="$root/kat/acvp/$1/internalProjection.json"
  if echo "$2  $dest" | sha256sum --check --status 2>/dev/null; then return 0; fi
  mkdir -p "$(dirname "$dest")"
  curl -fsSL --retry 3 -o "$dest.part" "$acvp/$1/internalProjection.json"
  if ! echo "$2  $dest.part" | sha256sum --check --status; then
    echo "error: $acvp/$1/internalProjection.json does not have SHA-256 $2" >&2
    rm "$dest.part"
    return 1
  fi
  mv "$dest.part" "$dest"
}

fetch_zip "$cavp/sha3/sha-3bytetestvectors.zip" \
  cd07701af2e47f5cc889d642528b4bf11f8b6eb55797c7307a96828ed8d8fc8c cavp/sha3
fetch_zip "$cavp/sha3/shakebytetestvectors.zip" \
  debfebc3157b3ceea002b84ca38476420389a3bf7e97dc5f53ea4689a16de4c7 cavp/shake
fetch_zip "$cavp/shs/shabytetestvectors.zip" \
  929ef80b7b3418aca026643f6f248815913b60e01741a44bba9e118067f4c9b8 cavp/sha2
fetch_acvp SLH-DSA-keyGen-FIPS205 \
  d7c53a1b6450087047b57aae83a5a51a0ac89ecdb23ebe071e83fbb69ae9d920
fetch_acvp SLH-DSA-sigGen-FIPS205 \
  62b42e7c27fda5de8a94aba2943ae413b59b6ea08141f3bc035b1eceae235dba
fetch_acvp SLH-DSA-sigVer-FIPS205 \
  a013fc2104f4ed4799d96d51141f65b965969b2cf10646626a021b6d456ce792
