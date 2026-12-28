#!/usr/bin/env bash
#
# Fetch NIST's published test vectors into kat/ (data only), pinned by SHA-256.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cavp="https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents"
# ACVP-Server v1.1.0.44
acvp="https://raw.githubusercontent.com/usnistgov/ACVP-Server/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files"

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
  37e3005b8c9592ea602157e46eb7d9cd17d95455b9c5fc0c1a1a4726609c8592
fetch_acvp SLH-DSA-sigGen-FIPS205 \
  88ebee9d9aa95a38cd4ecf6c0bb63668782c3af9a931acbcd6364f86e6693347
fetch_acvp SLH-DSA-sigVer-FIPS205 \
  fc63f0985992bad1e68d24a74b3eec2b82199b4a94b06ba7195b61c44ec092d0
fetch_acvp ML-KEM-keyGen-FIPS203 \
  1708c2d54d17a53577cd56694c002ef7a6687baaf05d567a077fee770a56d713
fetch_acvp ML-KEM-encapDecap-FIPS203 \
  42d4cf0816c9998fd43259ffd28773944be096a94dff2140346fa3f6de75f055
fetch_acvp ML-DSA-keyGen-FIPS204 \
  d4f2771fcb883f8cb77503b6e10416b0e2d4f7c20f5cd4998fa387a3b8ac9c8c
fetch_acvp ML-DSA-sigGen-FIPS204 \
  ba88872cab864233a00a440bd8702fc6592ab28c46f556d608c82e36a6b0d3b6
fetch_acvp ML-DSA-sigVer-FIPS204 \
  4854f7925098fab1a5d934ad9d18c7173588257fded326749977630d5fe9173a
