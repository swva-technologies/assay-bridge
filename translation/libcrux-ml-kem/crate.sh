# The crate translated into Translated/LibcruxMlKem, as published on crates.io. Sourced by
# scripts/translate.sh. The archive's own Cargo.lock pins its dependencies.
CRATE_NAME="libcrux-ml-kem"
CRATE_VERSION="0.0.13"
CRATE_SHA256="39c44bacc9330cc97492ab535ac35edcb65085509e6643a9d17366eaf91f2949"

LEAN_MODULE="LibcruxMlKem"
LEAN_NAMESPACE="libcrux_ml_kem"

# The three parameter sets of FIPS 203, without Kyber and the operating system's random numbers.
CARGO_FEATURES=(--no-default-features --features "mlkem512,mlkem768,mlkem1024")

# The portable functions of each parameter set, and everything they call. The functions one level
# up choose at run time between these and the AVX2 or Neon ones, which are not translated.
START_FROM=()
for ml_kem_set in 512 768 1024; do
  for ml_kem_function in generate_key_pair encapsulate decapsulate validate_public_key \
    validate_private_key; do
    START_FROM+=("crate::mlkem$ml_kem_set::portable::$ml_kem_function")
  done
done
