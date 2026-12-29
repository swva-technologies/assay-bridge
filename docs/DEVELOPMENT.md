# Development

How this repository is organised and the rules for changing it. The reasons for the route,
and the order of work, are in [`PLAN.md`](PLAN.md).

## 1. Pins

```
Mathlib, VCVio  →  assay  →  assay-bridge
Mathlib         →  aeneas  ↗
assay           →  assay-slhdsa  ↗
```

- Assay is pinned at a commit in `lakefile.lean`. Lean, Mathlib and VCVio come through it.
- `lean-toolchain` equals Assay's, and `.github/workflows/lean4-build.yml` calls Assay's
  reusable workflow at the same commit as the lakefile.
- assay-slhdsa is pinned at a commit in `lakefile.lean`, before Assay: a later requirement wins, so its
  own, older pin of Assay is not used.
- Aeneas's Lean library is pinned in `lakefile.lean` at an upstream commit whose Lean and
  Mathlib pins equal Assay's. `translation/tools.sh` pins the release built from the same commit,
  which contains Aeneas, Charon and the name of the Rust nightly that Charon needs.

To move a pin, change Assay first, then this repository's lakefile, manifest, toolchain and
workflow in one pull request. If Aeneas has no commit on Assay's toolchain, the bridge stays
on its current pins ([`PLAN.md` § 5](PLAN.md#5-toolchain-strategy)).

## 2. Layout

| Path | Content |
|---|---|
| `Bridge.lean`, `Bridge/` | Hand-written Lean. `Bridge/Implementations.lean` lists the pinned implementations as data |
| `Bridge/Refine/` | The refinement layer: machine words, arrays, byte order, integers named by natural numbers (`Nat.lean`), slices and loops in general, and faster compiled code for Aeneas's arrays (`Compile.lean`). Arithmetic with overflow checks: `Checked.lean` (when a checked operation returns, and what), `Agree.lean` (`Agrees`: whenever one program returns, the other returns the same), `AgreeLibrary.lean` (the same for the standard library's functions that take closures) and `AgreeTactic.lean` (the tactic `agree` and the commands `derive_agrees` and `derive_agrees_all`). Imports only Lean, Mathlib, Aeneas and itself (`scripts/check_layering.sh`) |
| `Bridge/Keccak/` | Keccak, SHA-3 and SHAKE. `Shake128.lean`: the incremental SHAKE128 that ML-KEM samples its matrix with. The permutation: `State.lean` (the two forms of the state), `Round.lean` (a round lane by lane, equal to VCVio's), `Steps.lean` (each step of the code), `Permutation.lean` (the theorem). The sponge: `Sponge.lean` (the model's sponge block by block, without translated code), `Absorb.lean` and `Squeeze.lean` (the two phases of the code), `Hash.lean` (the theorems for the six functions), `Xof.lean` (the incremental API: `Shake256Xof` absorbs any sequence of slices and squeezes SHAKE256), `Shake256.lean` (the incremental SHAKE256 that ML-DSA hashes with: init, absorb, absorb final, squeeze block after block) |
| `Bridge/Sha2/` | SHA-256 and SHA-512 of `libcrux-sha2`. `Blocks256.lean` and `Blocks512.lean` (the model's padding and blocks, without translated code), `Compress256.lean` and `Compress512.lean` (one block of the compression function), `Sha256.lean` and `Sha512.lean` (the whole hash), `Stream256.lean` and `Stream512.lean` (HACL\*'s streaming API: an invariant `Streamed256` or `Streamed512` on the state, kept by `update` and turned into the digest by `finish`). The SHA-NI compression: `ShaNiRounds.lean` (what the instructions compute, on their models, without translated code) and `ShaNi.lean` (the translated loop, and `sha256_update` on both branches). `Lean256.lean`: Lean-sha256's specification is the model's SHA-256; a plain file, not a module, since Lean-sha256 is not one |
| `Bridge/X86/` | `Intrinsics.lean`: the models of the x86 intrinsics that the translated code calls, transcribed from Intel's pseudocode. Part of the trusted base; imports nothing (`scripts/check_layering.sh`) |
| `Bridge/SlhDsa/` | SLH-DSA. Data: `Bytes.lean`, `Address.lean`. Hash functions: `Hash.lean` (`Refines`, what a proof needs from the hash, and `Sizes`, the limits on the parameters), `Shake.lean` (SHAKE satisfies `Refines`), `Sha2Stream.lean` (the crate's calls into the streaming SHA-256 and SHA-512), `Sha2.lean` (SHA-2 satisfies `Refines` and `RefinesSecret`, through HMAC and MGF1), `ByteHashes.lean` (the shape that both families share, for which the proofs below about byte strings, keys and the public functions hold). One file per algorithm: `Digits.lean`, `Climb.lean` (a Merkle path as a loop, without translated code), `Wots.lean`, `Xmss.lean`, `Fors.lean`, `Hypertree.lean`, `Verify.lean`. Byte strings: `Parse.lean` (reading a signature), `Wire.lean` (the code's format is the model's). `Fips205.lean` and `Fips205Sha2.lean` have the theorems for the six SHAKE and the six SHA-2 sets.<br>Key generation and signing: `Secret.lean` (`RefinesSecret`, the hash functions that take secrets), `AuthPath.lean` (authentication paths), `WotsSign.lean`, `XmssSign.lean`, `ForsSign.lean`, `HypertreeSign.lean`, `Digest.lean` (splitting the message digest), `Sign.lean`. Byte strings: `Serialize.lean` (writing a signature), `Keys.lean` (key formats). `Random.lean` (what a proof needs from a random generator), `PreHash.lean` (the crate's check of a digest), `Model.lean` (the model on byte strings, without translated code), `Interface.lean` (the public functions for any parameters). `Fips205Sign.lean` and `Fips205Sha2Sign.lean` have the theorems for the sets.<br>assay-slhdsa: `AssayModel.lean` (its functions are those of `Model.lean`, without translated code), `AssayApi.lean` (`IsAssayModel`, what it means for the public functions to be assay-slhdsa's, and what follows), `Fips205Assay.lean` (they are, for the twelve sets).<br>Security: `RandomOracle.lean` (the random-oracle scheme answered by any hash functions with `Refines` and `RefinesSecret` runs the crate's internal functions), `Security.lean` (the public functions as a signature scheme, equal to the random-oracle scheme answered by SHAKE256, and VCVio's bound for the latter). `Fips205Security.lean` has the theorems for the six sets. For SHA-2: `Sha2Rom.lean` (the model's SHA-2 primitives as a byte family, `sha2RomHashes`, which give the same bytes as the crate's checked family), `Sha2Security.lean` (the public functions as a signature scheme for any byte family, and equal to the SHA-2 random-oracle scheme answered by SHA-256 and SHA-512, with VCVio's bound for the latter). `Fips205Sha2Security.lean` has the theorems for the six SHA-2 sets. `LeanBoot.lean`: lean-boot's specification of SLH-DSA-SHA2-128s verification is the model's, and the SHA-2 random-oracle scheme with lean-boot's verification carries VCVio's bound; a plain file, as lean-boot is not a module |
| `Bridge/MlDsa/` | ML-DSA. `Model.lean`: FIPS 204 on byte strings, built on VCVio's `MLDSA` specification and Keccak, without translated code. Its samplers (`RejNTTPoly`, `RejBoundedPoly`, `SampleInBall`) are machines fed SHAKE output one byte at a time: `exact` reads as much as they need, as FIPS 204 does, and `within n` stops after `n` bytes and can be run; `keygen_within`, `sign_within` (`SignWithin.lean`) and `verify_within` say the two agree when the bytes suffice. The model coefficient by coefficient, without translated code: `NttModel.lean`, `EncodingBits.lean`, `SampleModel.lean` (the samplers as the crate's accumulators). The code: `Scalar.lean` (Montgomery reduction, `Power2Round`, `Decompose`, hints), `Vector.lean`, `Forward.lean` and `Inverse.lean` (the NTTs), `PolyOps.lean` and `Rounding.lean` (polynomials and vectors), `Hash.lean` (the SHAKE wrappers, four lanes at a time), `Serialize.lean`, `Pack.lean`, `Unpack.lean`, `KeyEncoding.lean` and `SigEncoding.lean` (every encoding, and the hint check), `Sample.lean`, `SampleEta.lean` and `SampleBall.lean` (the samplers), `Matrix.lean`. The headlines: `Keygen.lean` and `Fips204Keygen.lean`; `SignMath.lean` (the crate's checks are FIPS 204's when the secret is in range), `SignAttempt.lean`, `SignLoop.lean` and `Fips204Sign44.lean` to `Fips204Sign87.lean`; `VerifyMath.lean` and `Fips204Verify44.lean` to `Fips204Verify87.lean`; `Release.lean` for the release build. Hypotheses: the samplers finish within `3 L` bytes, counting the lanes past the last entry that the crate samples because it runs four at a time (`keygenLanes`, `signWithin`, and the matrix and `SampleInBall` for verification), and for signing a secret key whose `s₁` and `s₂` lie in `[-η, η]` (`skInRange`) |
| `Bridge/MlKem/` | ML-KEM. `Model.lean`: FIPS 203 on byte strings, built on VCVio's `MLKEM` specification and Keccak, without translated code. `sampleNTT` reads SHAKE128 until it has 256 numbers, as FIPS 203 does; `sampleNTTWithin` stops after a given number of iterations and can be run. The model coefficient by coefficient, without translated code: `NttModel.lean`, `CbdModel.lean`, `EncodingBits.lean`. The portable vectors: `Scalar.lean` (Barrett and Montgomery reduction), `Vector.lean`, `Compress.lean`, `Serialize.lean`. Polynomials: `Poly.lean`, `Forward.lean` and `Inverse.lean` (the NTT and its inverse, with the bounds that keep every step from overflowing), `Multiply.lean`, `PolyOps.lean`, `Matrix.lean`, `Encode.lean`. Sampling: `Cbd.lean`, `Sample.lean` (rejection sampling), `SampleXof.lean` and `SampleMatrix.lean` (the matrix, from `Bridge/Keccak/Shake128.lean`), `Noise.lean`. IND-CPA: `IndCpaKeys.lean`, `IndCpaKeygen.lean`, `IndCpaEncrypt.lean`, `IndCpaDecrypt.lean`. IND-CCA: `IndCca.lean` (the crate's functions as byte strings, with its constant-time comparison and selection), `Kem.lean` (those byte strings are the model's). `Fips203.lean` has the theorems for the three sets, and `Release.lean` the same for the release build |
| `Bridge/Unchecked/` | The release build. `Sha2.lean`, `Sha3.lean`, `Fips205.lean`, `MlKem.lean` and `MlDsa.lean` prove `f.agrees` for every function `f` of a crate: whenever `f` returns with the checks, it returns the same without them. `Security.lean` and `Sha2Security.lean` carry the security statements over, and `Fips205Assay.lean` the equality with assay-slhdsa |
| `CrossCheck.lean` | Imports the plain files of `Bridge` that use packages which are not Lean modules (Lean-sha256 and lean-boot), which the module `Bridge` cannot import; a library root of its own, so that CI builds and audits them |
| `Translated/` | Generated Lean, one directory per crate: `Types.lean`, `Funs.lean` (the build with overflow checks and debug assertions, namespace `<crate>`) and `Unchecked.lean` (the release build, namespace `<crate>.unchecked`). Never edited by hand, except `TypesExternal.lean`, `FunsExternal.lean` and `UncheckedExternal.lean`, which are hand-written, and `Translated/CoreExternal.lean`, the external functions of Rust's core library that several crates call |
| `translation/` | `tools.sh` pins the translator. Per crate: the pin and the functions to translate (`crate.sh`), the patches with their reasons, and the external types and functions Aeneas asks for |
| `scripts/setup_lean_env.sh` | Installs elan and Lean. Based on Assay's script; this copy also does not cut off the first download of the packages |
| `scripts/translate.sh` | Fetches the pinned tools and source, checks a fork against the published crate, applies the patches, writes `Translated/` |
| `scripts/translate_from_source.sh` | Builds Aeneas and Charon from source with Nix, runs `translate.sh` with them, and fails if a committed file changes |
| `scripts/check_vendor.sh` | Checks that the crates the `fips205` fork vendors are the published archives with the bridge's `source.patch` |
| `scripts/common.sh` | Functions shared by the scripts that download pinned sources |
| `scripts/fetch_vectors.sh` | Fetches NIST's test vectors into `kat/`, SHA-256 verified |
| `tests/TranslationTests.lean` | Runs the translated code on NIST's vectors and against the models |
| `tests/Fips205Sets.lean` | The translated SLH-DSA functions of each parameter set on byte strings, with the crate's translated hash code or VCVio's hash functions; shared by the test programs (library `TestSupport`) |
| `tests/AcvpTests.lean` | Runs the translated SLH-DSA on NIST's ACVP vectors |
| `tests/MlKemSets.lean` | Both builds of the translated ML-KEM and its model on byte strings, for the three parameter sets; shared by the test programs (library `TestSupport`) |
| `tests/MlKemTests.lean` | Runs both builds of the translated ML-KEM and its model on NIST's ACVP vectors, and compares them on random inputs |
| `tests/MlDsaTests.lean` | Runs both builds of the translated ML-DSA and its model on the NIST ACVP vectors the crate supports, counting the skipped ones, and compares them on random inputs |
| `tests/differential/`, `tests/DifferentialTests.lean`, `scripts/check_differential.sh` | Run the translated code against the compiled crates (a Rust program on the pinned fork, built by the stable compiler) on random and modified inputs, through Assay's differential runner |
| `tests/differential-mlkem/`, `tests/MlKemDifferentialTests.lean` | The same for ML-KEM, against the published `libcrux-ml-kem`: its portable functions, and the ones its users call, which choose AVX2 or Neon code at run time. `scripts/check_differential.sh` runs both programs |
| `scripts/replay_proofs.sh`, `scripts/ExportDeclarations.lean` | Replay every declaration the bridge rests on with Lean's kernel in a fresh environment, and check them with nanoda from an export |
| `tests/intrinsics/`, `tests/IntrinsicTests.lean`, `scripts/check_intrinsics.sh` | Run the x86 intrinsics on the processor (a Rust program) and check the models of `Bridge/X86/` against the results |
| `scripts/HeadlineStatements.lean` | The headline theorems restated in full, so that a changed claim breaks the build |
| `docs/API_SURFACE.md` | Headline theorems and their status |
| `docs/PLAN.md` | Route, milestones, trusted base, decisions |

## 3. Translating

`scripts/translate.sh` translates each crate twice, from the same patched source: with overflow
checks and debug assertions, which is Cargo's `dev` profile, and without them, which is the
`release` profile. The script requires that both builds have the same types and call the same
external functions. If an external function is a function of another translated crate, it differs
between the builds: `FunsExternal.lean` then imports that crate's `Funs.lean`, and
`UncheckedExternal.lean` its `Unchecked.lean`. `output.patch` repairs the first translation,
`output-unchecked.patch` the second.

To translate more functions of a crate, add them to `START_FROM` in its `crate.sh`. To leave one out
and model it by hand, add it to `OPAQUE`. To add a
crate, create `translation/<crate>/crate.sh` and list the crate in `Bridge/Implementations.lean`.
Then:

1. Run `scripts/translate.sh`. It stops on any error or unsupported construct. If the source must
   change, write the smallest `source.patch`, state the reason at its top, and run the crate's own
   tests with the patch applied. Changes of more than a few lines go into a fork instead: a branch
   that starts at the published version's commit and also commits a `Cargo.lock`. Set
   `CRATE_REPOSITORY`, `CRATE_COMMIT` and `CRATE_BASE` in `crate.sh`; the script checks that the
   branch builds on the published source.
2. Compare `FunsExternal_Template.txt` with `Translated/<Module>/FunsExternal.lean`, and
   `TypesExternal_Template.txt` with `TypesExternal.lean`. Define each new function and type from
   its Rust source, once for both builds. Never copy an `axiom`. A processor intrinsic is defined from the vendor's
   pseudocode, in `Bridge/X86/`, and added to `tests/intrinsics`, so that CI compares it with the
   processor. A run-time check of the processor's features stays untranslated (`OPAQUE`) and
   answers an `opaque` constant, so that a proof has to cover both branches.
3. Run `lake build`. If the generated Lean does not compile, repair it in `output.patch` and
   `output-unchecked.patch`, again with the reason at the top.
4. Extend `tests/TranslationTests.lean` or `tests/AcvpTests.lean`, and `tests/DifferentialTests.lean`
   with the reference in `tests/differential`, and run them in full once (`--full`, and for the
   differential tests the `DIFF_*` variables). `lake exe acvp_tests --full SHAKE-128f` runs one parameter set. If the code handles arrays of
   thousands of elements, import `Bridge.Refine.Compile` in `FunsExternal.lean`: without it, a
   write to part of an array takes quadratic time.

The `Translation` workflow repeats step 1 on every pull request and fails if a committed file
changes. It also runs `scripts/check_vendor.sh`, so a crate that the fork vendors needs its
`crate.sh`, `source.patch` and `LICENSE` here. When the fork's pin moves, move the `rev` in
`tests/differential/Cargo.toml` with it and start its `Cargo.lock` from the fork's, so that the
compiled reference uses the dependency versions that were translated. When the pin of
`libcrux-ml-kem` moves, do the same in `tests/differential-mlkem`, with the `Cargo.lock` of the
crate's archive.

## 4. Proving

A proof about translated code has two halves, joined at a pure function that has the code's
structure and the model's types:

1. **Code equals the pure function.** On an input of the form `encode A`, the code returns `ok` of
   an encoded result. Evaluate straight-line code with `simp` and equations such as
   `Bridge.Refine.index_make`. Turn a `for` loop into a fold with
   `Bridge.Refine.loop_range_eq_foldl`, using `next_of_lt` and `next_of_not_lt` for the iterator.
   If the body can fail on states that do not occur, such as a slice that is too short, use
   `loop_range_eq_foldl_of_inv`. Describe a write to part of a buffer with `Bridge.Refine.overwrite`:
   `overwrite_overwrite` joins consecutive writes.
   For a loop over anything but a range, or with several variables, use
   `Bridge.Refine.loop_of_states`: give the state after `i` rounds as a function of `i`, with its
   full type. Name machine integers by their value, `u32 n` or `usz n`: the lemmas of
   `Bridge/Refine/Nat.lean` then compute with `n`.
2. **The pure function equals the model.** This half mentions neither `Result` nor Aeneas's types.

Prove a scheme's algorithms for any hash functions that satisfy a contract, as
`Bridge.SlhDsa.Refines` does, and for any parameters within stated limits. The parameter sets are
then instances, whose limits `decide` checks. Where several families of hash functions share a
shape, state the proofs for the shape (`Bridge.SlhDsa.ByteHashes`): a new family then needs only
its own `Refines` and the statements for its sets.

When the code under a contract has a limit on its input, such as a hash that drops bytes past a
total length, put the limit in the contract as a downward-closed predicate on lengths
(`Bridge.SlhDsa.Refines.msgOk`), and let a family without a limit take `True`. The shared proofs
then carry one hypothesis, and the statements for each set turn it into a plain bound.

A crate that calls another translated crate keeps that crate's names: Aeneas leaves the calls
external, and the other crate's translation defines them, so `FunsExternal.lean` only imports it.
The proofs about the callee then apply to the caller unchanged.

State a theorem about a function that draws random bytes for every generator, with the bytes it
returns as a hypothesis (`Bridge.SlhDsa.Fills`). If `simp` does not rewrite with `bind_ok` because
the types on the two sides only agree after unfolding, apply `congrArg (· >>= _)` and `bind_ok` as
terms.

Carry a security bound over as an equation between signature schemes (`SignatureAlg`), with the
code's functions on one side and the model's random-oracle scheme, its oracle answered by the real
hash, on the other: VCVio's bounds are about the random-oracle scheme, and the equation is what
relates it to the code. The code's scheme must use the code's own formats, so state the model's
scheme in them with VCVio's wire adapter (`SignatureAlg.Wire.scheme`) and, for a key type of the
code's own, `Bridge.withSecretKey`. Classical `Bridge.SlhDsa.resultValue` turns a call that the
theorems show to return into its value, since Aeneas's `Result` cannot be matched on.

Prove everything about the build with checks. There `a + b` returns a `Result`, and an equation
with `ok` says that no operation overflows and no debug assertion fails. Rewrite a checked
operation with the lemmas of `Bridge/Refine/Checked.lean`, whose side condition is that the exact
result fits (`usize_add`, `u32_mul_ok`), and an assertion with `massert_of`.

The release build then needs no proof of its own. For a new crate, add a file under
`Bridge/Unchecked/` with `derive_agrees_all <crate>`, which states and proves `f.agrees` for every
function of the crate. By hand it needs:

- for each trait whose dictionaries are passed to functions, a structure marked
  `@[agrees_relation]` that says that the methods agree, with a proof `refl`, and its fields marked
  `@[agrees]`;
- for each recursive function, a theorem marked `@[agrees]`, by `fixpoint_induct` and `agree`
  (`fors_node_agrees` is an example). Run `derive_agrees` on the functions it calls first;
- for a function whose two versions have different types, a theorem about its caller. This happens
  when only a debug assertion uses a variable of a loop (`serialize_agrees`).
- for a trait whose methods take another trait's dictionary, a relation without `refl` that
  assumes the other relation (`VariantAgrees`), and a theorem for each of its dictionaries;
- for a `match` on a scalar literal, a theorem by `split` (`sample_from_binomial_distribution_agrees`);
  where the branches call functions, run `derive_agrees` on them first, since a theorem cannot add
  declarations (`commitment_serialize_agrees`);
- for cloning through two different dictionaries, a theorem that the dictionaries agree
  (`poly_clone_agrees`, with `cloneArray_agrees` for arrays).

The command knows the checked arithmetic of unsigned and signed integers, and shifts by unsigned or
signed distances (`checkedRules` in `AgreeTactic.lean`); a new kind of operation needs a rule in
`Agree.lean` and a line there.

The command pairs a step of each version when they call the same function; a step returning a
machine integer is paired only with one of the same type, so that a size the checked build computes
for an assertion is dropped rather than matched with a later step.

If the command stops, it prints the two steps that it could not match.

State results as an equation with `ok`, which says at once that the code does not panic, does not
diverge, and returns that value. A definition of the model can only be unfolded if VCVio or
Assay exposes its body; `VCVio.Algorithms.Keccak.round`, `f1600`, `absorb` and `squeezeXof` are
exposed, the step mappings on `Keccak.State` are not.

A headline theorem goes into `scripts/HeadlineStatements.lean` and `docs/API_SURFACE.md` in the
pull request that proves it.

## 5. Gates

CI calls `assay-gates.yml`: the build without warnings, no `sorry`, no `axiom` declarations,
manifest drift, hypothesis consumption, the axiom audit, the headline statement freeze, and the
naming rule. It then runs this repository's layering check, the tests, and the differential tests
on the six fast SLH-DSA parameter sets, one case each, and on the three ML-KEM sets, two cases
each. To run the gates locally after `lake build`:

```bash
A=.lake/packages/assay
$A/gates/check_no_sorry.sh Bridge Translated
$A/gates/check_no_axiom_decls.sh Bridge Translated
python3 $A/gates/check_manifest_drift.py
python3 $A/gates/audit_hypothesis_consumption.py Bridge Translated
$A/gates/axiom_audit.sh Bridge Translated
lake env lean scripts/HeadlineStatements.lean
$A/gates/check_naming.sh origin/main
scripts/check_layering.sh
```

The SLH-DSA and hash tests on a pull request are a sample; `lake exe mlkem_tests` runs all of NIST's
ML-KEM vectors, in about 2 minutes, and `lake exe mldsa_tests` all of NIST's ML-DSA vectors for
what the crate offers, in about 20 minutes. The `Full NIST vectors` workflow runs the two other test programs
with `--full` every Sunday, with one job per SLH-DSA parameter set, because a job on a GitHub-hosted
runner may take at most 6 hours.

- To run it on a branch, for example after a change to a translation, start it by hand under
  Actions. A pull request that changes the workflow file runs it too.
- If a scheduled run does not pass, it opens an issue, or comments on the one that is open.
- GitHub disables the schedule of a public repository after 60 days without activity. Enable it
  again under Actions.
- A new parameter set needs a line in the workflow's matrix.

The `Independent checks` workflow runs every Sunday too, and on a pull request that changes it or
its scripts:

- `scripts/replay_proofs.sh kernel` and `nanoda`, one job each: Lean's kernel replays every
  declaration under `Bridge` and `Translated` and everything they import into a fresh environment,
  and nanoda checks the same declarations from an export, with only the three standard axioms. The
  toolchain also ships `lean4lean`, but the one in Lean 4.36.0 cannot read that version's `.olean`
  files ("incompatible header"), so it is not run.
- `scripts/translate_from_source.sh`: Aeneas and Charon built from source must regenerate
  `Translated/` exactly.
- The differential tests on all twelve parameter sets, ten cases each with VCVio's hash functions,
  and for SHAKE-128f and SHA2-128f one case end to end, with the translated hash code (half an hour
  and ten minutes; a larger set would take hours). For ML-KEM, 100 cases of each set.
- A failure opens an issue, as for the NIST vectors.

The gates apply to generated code as well. Two consequences:

- Aeneas writes `sorry` for a body it cannot translate and an `axiom` for each external
  function. Neither passes, so every translated function must be complete and every external
  function needs a definition.
- `bv_decide`, Aeneas's `bv_tac` and `native_decide` can add a native-evaluation axiom, which
  the axiom audit rejects. Prove bit identities by extensionality or with `decide +kernel`.

## 6. Rules

- Use the latest stable dependencies. If a translator forces an older pin, record it in the
  plan and ask before adopting it.
- Open each pull request against `main`, complete and tested locally. Do not stack them.
- Keep `README.md`, this file and `PLAN.md` current in the pull request that changes them.
- Follow Assay's conventions for Lean files, names and docstrings (its `CLAUDE.md`).
- State what a theorem covers wherever it is cited: the crate, the version, the functions,
  the translated configuration and the remaining assumptions.
- Name only public repositories. A crash or a divergence found in an implementation goes to
  its maintainer privately and stays out of this repository until it is disclosed.
