# The crate translated into Translated/LibcruxSha2, as published on crates.io. Sourced by
# scripts/translate.sh. The archive's own Cargo.lock pins its dependencies.
CRATE_NAME="libcrux-sha2"
CRATE_VERSION="0.0.11"
CRATE_SHA256="4e64b97997dc1ce9a094ae81abbfa6c32372a34c3c0cc55528100a618bd801fa"

LEAN_MODULE="LibcruxSha2"
LEAN_NAMESPACE="libcrux_sha2"

# Default features. The portable code is HACL*'s C code compiled to Rust; on x86_64 the patch adds
# SHA-256 with the SHA extensions.
CARGO_FEATURES=()

# The one-shot hash functions, and everything they call.
START_FROM=(
  "crate::impl_hacl::sha224"
  "crate::impl_hacl::sha256"
  "crate::impl_hacl::sha384"
  "crate::impl_hacl::sha512"
  "crate::impl_hacl"
)

# Translate the helpers of HACL*'s runtime crate that the code calls, instead of writing them by
# hand: big-endian loads and stores, and the 128-bit integers of the message length.
INCLUDE=(
  "libcrux_hacl_rs::lowstar::endianness::_"
  "libcrux_hacl_rs::fstar::uint128::_"
)

# The check for the x86 SHA extensions reads `CPUID` and caches the answer in an atomic. It is not
# translated: `Translated/LibcruxSha2/FunsExternal.lean` leaves its answer unknown, and the proofs
# hold for either answer.
OPAQUE=(
  "crate::shani::available"
)
