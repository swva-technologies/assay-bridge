# The crate translated into Translated/Fips205, as published on crates.io. Sourced by
# scripts/translate.sh. The archive's own Cargo.lock pins its dependencies.
CRATE_NAME="fips205"
CRATE_VERSION="0.5.0"
CRATE_SHA256="4a5a5dcc490a93ad15deabf0534af8b2b6e9d20e01e8066f6fcba4da7e316100"

LEAN_MODULE="Fips205"
LEAN_NAMESPACE="fips205"

# The six SHAKE parameter sets, without the operating system's random number generator.
fips205_sets=(128s 128f 192s 192f 256s 256f)
CARGO_FEATURES=(
  --no-default-features --features "$(printf 'slh-dsa-shake-%s,' "${fips205_sets[@]}")"
)

# The public functions of each parameter set, and everything they call. The variants that take
# randomness from the operating system are left out: each only passes that generator on.
START_FROM=()
for fips205_set in "${fips205_sets[@]}"; do
  fips205_module="crate::slh_dsa_shake_$fips205_set"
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

# The only call into RustCrypto's `sha3`, whose traits Aeneas cannot translate.
# Translated/Fips205/FunsExternal.lean says what it computes.
OPAQUE=("crate::hashers::shake::shake256")
