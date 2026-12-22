# The crate translated into Translated/Fips205. Sourced by scripts/translate.sh.
CRATE_NAME="fips205"
CRATE_VERSION="0.5.0"
CRATE_SHA256="4a5a5dcc490a93ad15deabf0534af8b2b6e9d20e01e8066f6fcba4da7e316100"

# The source is a branch of a fork: version 0.5.0 with the changes that Aeneas needs, and a
# Cargo.lock. The script checks that the branch starts from the published source.
CRATE_REPOSITORY="https://github.com/swva-technologies/fips205"
CRATE_COMMIT="171a5bf1a536793b74294400f4d8b70a8e4fce8c"
CRATE_BASE="9199add82e2b647c908e416c4c7ece2c92112ae2"

LEAN_MODULE="Fips205"
LEAN_NAMESPACE="fips205"

# The twelve parameter sets, without the operating system's random number generator.
fips205_sets=()
for fips205_family in shake sha2; do
  for fips205_size in 128s 128f 192s 192f 256s 256f; do
    fips205_sets+=("${fips205_family}_$fips205_size")
  done
done
CARGO_FEATURES=(
  --no-default-features --features "$(printf 'slh-dsa-%s,' "${fips205_sets[@]//_/-}")"
)

# The public functions of each parameter set, and everything they call. The variants that take
# randomness from the operating system are left out: each only passes that generator on.
START_FROM=()
for fips205_set in "${fips205_sets[@]}"; do
  fips205_module="crate::slh_dsa_$fips205_set"
  START_FROM+=(
    "{impl crate::traits::KeyGen for $fips205_module::KG}::try_keygen_with_rng"
    "{impl crate::traits::KeyGen for $fips205_module::KG}::keygen_from_seed"
    "{impl crate::traits::Signer for $fips205_module::PrivateKey}::try_sign_with_rng"
    "{impl crate::traits::Signer for $fips205_module::PrivateKey}::try_hash_sign_with_rng"
    "{impl crate::traits::Signer for $fips205_module::PrivateKey}::get_public_key"
    "{impl crate::traits::Verifier for $fips205_module::PublicKey}::verify"
    "{impl crate::traits::Verifier for $fips205_module::PublicKey}::hash_verify"
    "{impl crate::traits::SerDes for $fips205_module::PublicKey}::into_bytes"
    "{impl crate::traits::SerDes for $fips205_module::PublicKey}::try_from_bytes"
    "{impl crate::traits::SerDes for $fips205_module::PrivateKey}::into_bytes"
    "{impl crate::traits::SerDes for $fips205_module::PrivateKey}::try_from_bytes"
  )
done

# The only calls into RustCrypto's `sha3` and `sha2`, whose traits Aeneas cannot translate.
# Translated/Fips205/FunsExternal.lean says what they compute.
OPAQUE=(
  "crate::hashers::shake::shake256"
  "crate::hashers::sha2_cat_1::sha2_256"
  "crate::hashers::sha2_cat_3_5::sha2_256"
  "crate::hashers::sha2_cat_3_5::sha2_512"
)
