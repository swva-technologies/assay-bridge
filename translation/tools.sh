# The translator, pinned. Sourced by scripts/translate.sh.
#
# The release archive holds Aeneas, the Charon it was built with, and the Rust toolchain file
# Charon needs. AENEAS_COMMIT must equal the commit of the aeneas requirement in lakefile.lean:
# generated Lean only makes sense against the library of the same commit.
AENEAS_COMMIT="6aaefc2be07fd1dc53a4074c383c29b33ff369fb"
AENEAS_RELEASE="nightly-2026.12.21-6aaefc2"
AENEAS_ARCHIVE="aeneas-linux-x86_64.tar.gz"
AENEAS_SHA256="95f26748677273e24d451bc9e2e02367343121b0a6011b6f842f9f166b40ee97"

# The target every crate is translated for, whatever machine runs the script.
RUST_TARGET="x86_64-unknown-linux-gnu"
