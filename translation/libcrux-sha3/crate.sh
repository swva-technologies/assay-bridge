# The crate translated into Translated/LibcruxSha3, as published on crates.io. Sourced by
# scripts/translate.sh. The archive's own Cargo.lock pins its dependencies.
CRATE_NAME="libcrux-sha3"
CRATE_VERSION="0.0.13"
CRATE_SHA256="820f37a6e9c7ced5eeb3e8b48217ec0a23a950ca0ffadecfa0e55c837af36734"

LEAN_MODULE="LibcruxSha3"
LEAN_NAMESPACE="libcrux_sha3"

# Default features: no SIMD. The functions below never dispatch to another backend.
CARGO_FEATURES=()

# The one-shot portable hash functions and the incremental API, and everything they call.
START_FROM=(
  "crate::portable::sha224"
  "crate::portable::sha256"
  "crate::portable::sha384"
  "crate::portable::sha512"
  "crate::portable::shake128"
  "crate::portable::shake256"
  "crate::portable::incremental"
  "{impl core::clone::Clone for crate::portable::KeccakState}"
)

# Of the incremental API, only SHAKE256's Xof impl, for fips205, and the SHAKE128 functions that
# libcrux-ml-kem calls: its other items are not needed.
incremental="crate::portable::incremental"
EXCLUDE=(
  "$incremental::cshake"
  "$incremental::CShake"
  "$incremental::CShakeIncremental"
  "$incremental::Shake128Xof"
  "{impl $incremental::CShake<_> for _}"
  "{impl $incremental::private::CShakeInv for _}"
  "{impl $incremental::private::Sealed for $incremental::CShakeIncremental<_>}"
  "{impl $incremental::Xof<_> for $incremental::CShakeIncremental<_>}"
  "{impl $incremental::private::Sealed for $incremental::Shake128Xof}"
  "{impl $incremental::Xof<_> for $incremental::Shake128Xof}"
)
for incremental_function in shake128_squeeze_first_five_blocks shake256_init \
  shake256_absorb_final shake256_squeeze_first_block shake256_squeeze_next_block; do
  EXCLUDE+=("$incremental::$incremental_function")
done
