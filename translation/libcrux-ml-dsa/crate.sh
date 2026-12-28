# The crate translated into Translated/LibcruxMlDsa, as published on crates.io. Sourced by
# scripts/translate.sh. The archive's own Cargo.lock pins its dependencies.
CRATE_NAME="libcrux-ml-dsa"
CRATE_VERSION="0.0.13"
CRATE_SHA256="2b00332309ea847bf528a0676c6115b506711fa755a9546949d72291d849b1c5"

LEAN_MODULE="LibcruxMlDsa"
LEAN_NAMESPACE="libcrux_ml_dsa"

# The three parameter sets of FIPS 204, with the internal functions NIST's vectors test (feature
# `acvp`), without the operating system's random numbers.
CARGO_FEATURES=(--no-default-features --features "mldsa44,mldsa65,mldsa87,acvp")

# The portable functions of each parameter set, and everything they call. The functions one level
# up choose at run time between these and the AVX2 or Neon ones, which are not translated.
START_FROM=()
for ml_dsa_set in 44 65 87; do
  for ml_dsa_function in generate_key_pair sign sign_internal sign_pre_hashed_shake128 verify \
    verify_internal verify_pre_hashed_shake128; do
    START_FROM+=("crate::ml_dsa_$ml_dsa_set::portable::$ml_dsa_function")
  done
done
