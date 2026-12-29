# Plan

Status: **approved by Adam, 2026-12-22**. Milestones 0 to 8 are done, 8a removes their hash
assumptions, 8b adds SHA-256 with the x86 SHA extensions, proved on a model of the instructions,
8c covers builds with overflow checks, and 8d carries the unforgeability bound to the SHA-2 sets.
8e translates ML-KEM and tests it, before its proofs, 8f adds the checks of § 7 and § 8 that
the build does not run, and 8g proves ML-KEM equal to its model; milestones 9 and 10 wait for a
public model.

## Summary

- **Primary route: Charon and Aeneas**, from portable Rust source to Lean. It is the only route
  that is mature for cryptography, targets Lean, and today shares Assay's exact Lean and
  Mathlib pins.
- **No secondary route now.** Eurydice (Rust to C) is the option to add if a C consumer
  appears, and LNSym if an AArch64 kernel matters.
- **First target: SHAKE in `libcrux-sha3`**, then **SLH-DSA in the `fips205` crate**.
- **SLH-DSA has been done elsewhere.** Two public projects already prove Rust SLH-DSA correct
  through Aeneas (§ 2.3). What remains open is a proof about a crate people already use,
  connected to the model Assay builds on.
- **ML-KEM in `libcrux-ml-kem`** (Adam's choice, 2026-12-25): translated and tested first
  (milestone 8e), then proved equal to a model built on VCVio's ML-KEM specification (8g).
- **LMS/HSS, FAEST and SDitH come later**, each behind a condition in § 6. LESS is not
  scheduled: NIST did not advance it to the third round.

Everything marked *trial* below was run on 2026-12-22 in a scratch directory, before any
milestone. None of its output is in this repository. § 6 records what each finished milestone
found.

## 1. Goal and scope

### 1.1 The theorems

For each covered implementation there are three functional theorems. For signing:

```lean
theorem sign_eq_model (sk msg ctx rnd : …) (h : InputsFit sk msg ctx rnd) :
    Translated.sign sk msg ctx rnd = .ok (encode (Model.sign (decode sk) msg ctx rnd))
```

and the same for key generation, from its seeds, and for verification, whose result is the
model's verdict on *every* byte string, including malformed ones.

- The equation is in Aeneas's result monad. Equality with `.ok` therefore also says that the
  function terminates and does not panic, overflow or index out of bounds. A build without
  overflow checks is a second translation, proved to return the same (§ 8).
- `InputsFit` holds only machine limits, such as a message length that fits in `usize`. It
  must be satisfiable and as weak as the code allows.
- Randomness is an explicit argument. The wrapper that draws it from an RNG is covered
  separately, by modelling the RNG as a byte stream, as Assay's harness does.

### 1.2 How security carries over

The model's bounds are in the random-oracle model, where the hash is an oracle. The code
calls a fixed hash. The transfer therefore has two steps, which should not be merged:

1. **Any hash.** The scheme code is generic in its hash functions (a Rust trait). Prove
   `translated[H] = model[H]` for every deterministic `H` satisfying the trait's contract. The
   model's bound for a random `H` then holds for the translated code run with that `H`, by
   rewriting along the equation.
2. **The real hash.** Prove that the hash crate computes SHAKE256 or SHA-2, so the translated
   code at the real hash is the model at `approvedPrimitives`.

Between the two lies the usual random-oracle heuristic. No theorem removes it, and each
security corollary must say so. For the SLH-DSA SHAKE sets the bound to transfer is
`SLHDSA.Security.wireStrongAdvantage_le_securityBound_validatedParams` in VCVio's
`HashSig/SLHDSA/Security/Wire.lean`, or its hedged counterpart. It is stated for a fixed
context and a query-bounded adversary, and the corollary inherits both.

### 1.3 Not covered

- **Side channels.** Nothing here shows that code is constant-time.
- **SIMD, assembly and runtime dispatch.** Only the portable configuration is translated. A
  build that selects an AVX2 or Neon backend runs code outside the theorem.
- **Compilation below MIR**, meaning rustc's code generation, LLVM, the linker and the CPU.
- **Erasure of secrets.** `zeroize` calls are modelled as having no effect on results.
- **State persistence** for LMS/HSS. The theorem will say which leaf a signature uses and what
  the next state is, not that the caller stores it.
- **FFI wrappers, key-encoding formats and the quality of the RNG.**

## 2. Route survey

As of 2026-12-22. Commits are those read for this survey; sources are in Appendix A.

### 2.1 Routes to Lean

| Route | State | Verdict |
|---|---|---|
| **Charon + Aeneas** | Main at Lean 4.36.0, last commit 2026-12-20. Used for SymCrypt's SHA-3 and ML-KEM, which run in Windows Insider builds [2] | **Primary** |
| **hax** 0.5.1 | Its recommended Lean backend *is* Charon + Aeneas; its older direct Lean backend is labelled legacy. F\* is the backend marked stable | Same translator plus contracts and a fork of the Lean library. Not needed |
| **LNSym** | AArch64 machine code; Lean 4.35.0. Proofs cover SHA-512, AES-GCM parts and small programs | Later option for one kernel |
| **C, in Lean** | Now possible: ProofCert (Lean 4.35.0) proves C functions against a Lean port of CompCert's C semantics. CompCert4Lean ports the compiler. Both date from late 2026 | Promising but new. Revisit if a C-only target matters |
| **C, in Rocq** (VST, CompCert) | Mature | Theorems would be in another prover, so Assay's could not be applied |
| **Eurydice** (Rust to C) | Active. Its guarantee is informal | A way to ship C from verified Rust, with a larger trusted base |
| **Lean as the artifact** | Lean compiles to C with a runtime and a garbage collector | Nobody deploys it, and it gives no control over timing |
| **Verified compiler from a Lean DSL** | Fiat-Crypto and Jasmin are Rocq projects. The Lean counterparts found (`trust-lean`, `catcrypt-compiler`, `lean-jasmin`) are early | A research project of its own |

### 2.2 Aeneas in detail

**Rust subset.** Safe Rust with loops, traits, slices, arrays, iterators and closures. From the
README and the trial, it rejects:

- `unsafe`, raw pointers, interior mutability and concurrency;
- function pointers (`Arrow types are not supported yet`);
- `return` or `?` inside nested loops, and `break` to an outer loop;
- most nested borrows, and types that instantiate a generic with `&mut`;
- in practice, crates built on `typenum`, `hybrid-array` and the `digest` traits.

SIMD intrinsics have no built-in model. SymCrypt wraps each one and supplies a Rust or Lean
model, tested against hardware [1].

**Pins.** Aeneas moved to Lean 4.31.0 on 2026-07-06, 4.35.0 on 2026-10-15 and 4.36.0 on
2026-11-20, so it skipped three stable releases. It bumps Charon about twice a week, and each
bump can change the generated Lean.

**Standard library.** Models are hand-written in `Aeneas/Std`. Functions without one become
`axiom`s in a template file, which this project must replace with definitions. Outside its
tests the library declares six axioms (atomics, `Pin`, `PanicInfo`, and one lemma about
`get_unchecked`).

**Proof automation.** `step` and `step*` (formerly `progress`) walk through monadic code,
`scalar_tac` proves bounds, and `bv_tac` and `bvify` handle bit vectors. In the trial `step*`
and `scalar_tac` used only Lean's standard axioms. `bv_tac` on a goal that needs its SAT
solver added a native axiom, **which Assay's axiom audit rejects**. Keccak and SHA-2 bit
identities therefore need another proof. Bit extensionality worked for the SHA-2 majority
identity.

### 2.3 Precedents

| Project | What it proves | Size | Toolchain |
|---|---|---|---|
| SymCrypt [1, 2] | SHA-3, ML-KEM, AES-GCM and others, with SIMD | 16,680 lines of Rust; 206,907 of hand- or agent-written Lean | Lean 4.31.0 on the public branch |
| provencrypt [3] | SHA3-256 in `libcrux-iot-sha3` | about 15,700 lines of Lean | Lean 4.31.0 |
| rust-pq [4] | All 12 SLH-DSA sets: correctness, link to VCVio's scheme, security, source-level leakage | about 25,000 lines in its specification and core proof directories | Lean 4.36.0 |
| rind [5] | SLH-DSA (12 sets), ML-KEM, ML-DSA and more, down to assembly | not counted | Lean 4.36.0 |

SymCrypt's proofs use `native_decide` and `bv_decide` [1]. rust-pq states that its core proofs use
only the three standard axioms, which is evidence that the stricter gate is workable. The claims
about rust-pq and rind are theirs: neither was rebuilt for this survey.

### 2.4 Candidate implementations

Downloads are crates.io totals on 2026-12-22. "Trial" is the result with Aeneas `6aaefc2`.

| Scheme | Crate | Licence | Maintenance and code | Trial |
|---|---|---|---|---|
| SHA-3 | `libcrux-sha3` 0.0.13 | Apache-2.0 | 7.2M downloads, active. The crate forbids `unsafe`; SIMD is in separate modules. Pre-release by its own account | `portable::shake256`: 1,472 lines of Lean; the only untranslated bodies are two debug-assertion closures |
| SHA-3 | `keccak` 0.2.4 | Apache-2.0/MIT | 233M downloads, active; `unsafe` in its SIMD backends | Fails on function pointers. The portable permutation alone did not finish in 200 s |
| SHA-2 | `libcrux-sha2` 0.0.11 | Apache-2.0 | Active; portable code generated from HACL\* | SHA-256 and SHA-512 translate with no errors: 3,406 lines, 14 external functions |
| ML-KEM | **`libcrux-ml-kem` 0.0.13** | Apache-2.0 | Active; portable code beside AVX2 and Neon code, chosen at run time | Trial 2026-12-25: the portable functions of the three sets translate with no errors with checks, one without (a negation); milestone 8e |
| SLH-DSA | **`fips205` 0.5.0** | MIT/Apache-2.0 | 1.2M downloads, active, no `unsafe`, states constant-time key generation and signing at source level, no audit found | Fails as published. After a patch of about 200 lines, no Aeneas errors (§ 2.5) |
| SLH-DSA | `slh-dsa` 0.2.0 | Apache-2.0/MIT | 2.4M downloads, active, no `unsafe`, unaudited | Fails with 721 internal errors, from `hybrid-array` and `typenum` |
| LMS/HSS | `hbs-lms` 0.1.1 | Apache-2.0 | 45K downloads, last release 2024-09-08, last commit written 2024-09-30 and merged 2025-11-17, no `unsafe` | Verification only: 1,700 lines, three nested-borrow errors |
| LMS | `lms-signature` 0.1.0-rc.2 | Apache-2.0/MIT | 14K downloads, active repository, no HSS found | Fails, for the same reason as `slh-dsa` |
| FAEST | `faest` 0.3.0 | Apache-2.0/MIT | 10K downloads, active, tracks specification version 3; `unsafe` SIMD backends beside portable code | Fails: over 1,900 errors, then out of memory at 15 GB |
| SDitH | none found | | The team publishes C (reference and AVX2). Version 3.0 is dated 2026-08-31 | |
| LESS | `less` 0.1.0 | MIT | 227 downloads, no repository listed | Not tried |

`oqs` (liboqs-rust) wraps the C library, so it offers no Rust to translate. libcrux has no
SLH-DSA, LMS, FAEST, SDitH or LESS crate.

### 2.5 What the trial showed

1. **One pin works.** A scratch package requiring Assay `f9fe695` and Aeneas `6aaefc2` resolved
   to one Mathlib (`fc4f59e`) and built `Assay.Kat`, `Assay.SecurityLevel` and `Aeneas` together.
2. **Translated code runs.** SHAKE256 from `libcrux-sha3` matched VCVio's `Keccak.shake256` on
   18 combinations of input and output length, including the rate boundaries, and depends only
   on the three standard axioms.
3. **Generated Lean needs small repairs.** The SHAKE256 output had three type errors, all
   where a trait method has a const generic, and the two assertion closures had to be filled
   in. The definitions for external functions were stubs, good enough to run but not reviewed.
4. **`fips205` is close.** It keeps its hash functions in a struct of function pointers. The
   patch turns that struct into a trait and moves one inner loop of FORS signing into its own
   function. The crate's own tests passed for the two sets tried. Aeneas then translated the internal key
   generation, signing and verification of SHAKE-128s with no errors, into 2,456 lines, with
   the SHAKE calls left opaque. That Lean does **not** compile yet. The errors seen are
   const-generic arguments, shifts by an `i32`, and a missing `Iterator::zip` model.

## 3. Decision

**Aeneas on portable Rust source**, weighed as follows.

| Criterion | Assessment |
|---|---|
| Automation and maturity | The best available in Lean, with published proofs of the same primitives |
| Trusted base | Charon, Aeneas and the Rust library models are trusted. Larger than LNSym's or CompCert's, smaller than Eurydice's |
| Latest stable Lean and Mathlib | Equal to Assay today; it can lag by months (§ 5) |
| Coverage | Good for hash-based schemes. FAEST needs a different or restructured crate. SDitH needs a Rust implementation |
| Deployed artifact | Yes for `libcrux-sha3`. For `fips205`, the fork; the published crate only if upstream accepts the changes |

**Why `fips205` over the alternatives.** `slh-dsa` is used more, but making it translatable would
mean modelling `typenum`, `hybrid-array` and `digest`, or rewriting it. rust-pq is already proved,
so covering it again would add little; its public proofs are a useful guide and cross-check.
`fips205` has real users, plain arrays and no proof that this survey found.

**The hash seam.** `fips205` calls RustCrypto's `sha3` and `sha2` crates, which do not translate.
The trait from the patch also lets the scheme run on `libcrux-sha3`. So there are two honest
claims:

- `fips205` on verified SHAKE: a theorem with no hash assumption, about a configuration that
  upstream would have to offer;
- `fips205` as shipped: the same theorem, with "RustCrypto's `sha3` computes SHAKE256" as an
  explicit assumption.

Milestone 4 follows the second; milestone 8a moves to the first, in the fork, which now calls
`libcrux-sha3` and `libcrux-sha2` (§ 6, 8a). Until then, in the fork, all SHAKE calls went through one function,
`hashers::shake::shake256`, and only its body calls `sha3`. The translation leaves that function
out, and `Translated/Fips205/FunsExternal.lean` defines it by VCVio's SHAKE256.

## 4. Architecture

### 4.1 Layout

```
Bridge/                 hand-written Lean
  Implementations.lean  pinned crates as data
  Refine/               machine words, slices, loops (reusable, no scheme content)
  Keccak/  Sha2/        shared primitives
  SlhDsa/  …            one directory per scheme
  Unchecked/            the release build returns the same
Translated/<Crate>/     generated Lean; never edited
  Types.lean  Funs.lean                   the build with overflow checks and debug assertions
  Unchecked.lean                          the release build
  TypesExternal.lean  FunsExternal.lean   hand-written models of external types and functions
  UncheckedExternal.lean                  the same for the release build, where it differs
translation/
  tools.sh              the pinned translator
  <crate>/              pin, functions to translate, patches, external functions asked for
scripts/translate.sh    regenerates Translated/
tests/                  tests that run the translated code
```

`Translated` is a second Lake library. Generated files turn off the style linters they cannot
satisfy themselves, so nothing is relaxed for `Bridge`. Both are roots of every gate. `TypesExternal.lean`,
`FunsExternal.lean` and `UncheckedExternal.lean` are the only hand-written files under `Translated/`, because generated code
imports them; they are part of the trusted base and are reviewed as such.

### 4.2 Generating and pinning

The source is the archive published on crates.io, because that is what users build. Each
`translation/<crate>/crate.sh` records its version and SHA-256, the features, and the functions
to start from. The archive contains the `Cargo.lock` that pins its dependencies. The Aeneas and
Charon binaries are pinned by release and SHA-256 in `translation/tools.sh`, and the Rust nightly
by the toolchain file inside that release. `scripts/translate.sh` does everything from those
files, with no manual step, and treats any translator error as fatal. It translates each crate
twice, as Cargo's `dev` and `release` profiles compile it (milestone 8c).

For `fips205` the source is a pinned commit of [our fork](https://github.com/swva-technologies/fips205),
whose branch `aeneas-0.5.0` starts at the commit of the published version. The script checks that
this commit has the published source, so everything that differs from the crate on crates.io is in
the branch's own commits. The branch also commits a `Cargo.lock` with the published versions.

Two kinds of change are allowed. Each states its reason:

- **`source.patch`**, or commits in a fork when the change is large, only to reach the supported
  subset. The crate's own tests must pass with it. It can be offered upstream when upstream would
  gain from it.
- **`output.patch`**, only to repair Lean that does not compile. It is part of the trusted base
  and is dropped when Aeneas fixes the cause.

Aeneas also writes templates listing the external types and functions it needs. The script commits
them as `TypesExternal_Template.txt` and `FunsExternal_Template.txt`, so a change in what must be
modelled by hand shows up as a diff. A crate's `OPAQUE` list names functions of its own that are
left out of the translation and modelled by hand as well.

### 4.3 The no-diff check

A CI job runs `scripts/translate.sh` from a clean checkout and fails if a committed file changes.
It is a separate workflow, because Assay's gates install no Rust. It runs on every pull request,
so a stale translation cannot merge.

### 4.4 The refinement layer

Each layer relates generated code to the next and is proved once:

| Generated | Assay or VCVio | Content |
|---|---|---|
| `Std.U8` … `Std.U64` | `UInt8` … `UInt64`, `BitVec` | Conversions that commute with `+`, `^^^`, `&&&`, shifts, rotations and byte order |
| `Slice U8`, `Array U8 n` | `ByteArray`, `List Byte`, `Bytes n` | Conversions, sub-slices, updates, `copy_from_slice`, concatenation |
| `loop` over a range or iterator | `Nat.fold`, `List.foldl`, `Fin` recursion | One rule per loop shape, from an invariant to an equation with `.ok` |
| Scheme structs | the model's keys and signatures | An encoding per type, and its inverse on well-formed values |

Proofs go through a pure intermediate function that has the code's structure and the model's
types: code equals intermediate by `step*`, and intermediate equals model by ordinary Lean.
This is the structure SymCrypt uses, and it keeps Aeneas's types out of the second half.

### 4.5 What could move into Assay

Lemmas that mention no Aeneas type: `ByteArray` slicing and block lemmas (next to
`Assay.Kat.Bytes`), Keccak and SHA-2 reformulations (VCVio's `Algorithms`), and an ACVP or
`.rsp` adapter for models that return `Result`. Nothing that imports Aeneas moves.

VCVio's `Interop/Aeneas` already lifts Rust programs into its oracle monad, with rules for
panics and divergence. The bridge should reuse it if a corollary needs that lift. It is not
required for § 1.1, and it pins hax and a fork of Aeneas, so it is not a dependency for now.

## 5. Toolchain strategy

**Today there is no conflict.** Assay, VCVio (upstream and the fork) and Aeneas are all on Lean
4.36.0 with Mathlib `fc4f59e`.

**Flag:** 4.36.0 is not the latest stable release. Lean and Mathlib 4.37.1 are out. The bridge
follows Assay, which follows VCVio, so it cannot move first. A pull request adding 4.37 support
to Aeneas exists (#1655) but is not in its main branch.

| Option | For | Against |
|---|---|---|
| **A. Shared pin**: one Lake package; Aeneas at an upstream commit on Assay's toolchain | One set of theorems, no copies, prebuilt library | The bridge waits when Aeneas lags |
| B. Fork of the Aeneas Lean library, ported to Assay's toolchain | Never waits | Tactic code is hard to port; the library must still match the translator |
| C. Specification-only package without Mathlib, shared by both sides | Tolerates Mathlib drift | Lean's own version must still match, and Aeneas needs Mathlib. Assay's theorems would be out of reach |

**Recommendation: A, with B as a time-limited fallback.**

- The bridge's pin is Assay's pin. Aeneas is the newest upstream main commit on that Lean and
  Mathlib.
- When Assay moves first, the bridge stays on the last Assay commit both support. Assay never
  waits for the bridge.
- If the gap exceeds one stable Lean release or blocks a milestone, port the library on a
  temporary fork and offer the port upstream. The repository for that fork would be Adam's to
  create.
- Aeneas moves only when needed, not with every nightly, because each move can change generated
  code.

## 6. Milestones

One pull request each, against `main`, with every gate passing locally first. Where a
milestone's proof is too large to review at once, it is split at a proved boundary, and each
part merges on its own.

**How effort is estimated.** In lines of hand-written Lean, since that is what the precedents
report. SymCrypt has about 12 lines of Lean per line of Rust; `libcrux-sha3`'s portable path
and `fips205`'s core are about 1,000 and 2,000 lines. For calendar time, the only published figure found
is SymCrypt's: an additional algorithm takes "about a week of agent time plus a few days of
human review", for a team that built the tool. Expect the first proofs here to be slower.

| # | Milestone | Size (lines of Lean) | Depends on |
|---|---|---|---|
| 0 | Skeleton and plan | this pull request | |
| 1 | Translation pipeline, SHAKE running | 500 | approval |
| 2 | Refinement layer and Keccak-f | 4,000–6,000 | 1 |
| 3 | SHA-3 and SHAKE | 4,000–8,000 | 2 |
| 4 | SLH-DSA translated and passing ACVP | 500–1,000 | 1 |
| 5 | SLH-DSA verification, SHAKE | 3,000–5,000 | 3, 4 |
| 6 | SLH-DSA key generation and signing, SHAKE | 2,500–4,000 | 5 |
| 7 | Security corollaries | 1,000–2,000 | 6 |
| 8 | SHA-2 and the six SHA-2 sets | 3,000–6,000 | 6 |
| 8a | `fips205` on the proved hashes, no hash assumption | 2,500 (done) | 8 |
| 8b | SHA-NI SHA-256 on x86, with a proved model of the instructions | 700 (done) | 8a |
| 8c | Builds with overflow checks and debug assertions | 2,500 (done) | 8b |
| 8d | Security corollaries for the SHA-2 sets | 1,700 (done) | 7, 8c, VCVio's SHA-2 bound |
| 8e | ML-KEM translated and passing ACVP, with a pure model | 500 (done) | 8c |
| 8f | Checks of the trusted tools: proof replay, translator from source, differential tests, vendored copies | 300, with 200 of Rust and scripts (done) | 8d |
| 8g | ML-KEM proved equal to its model, both builds | 13,600 (done) | 8e |
| 8h | ML-KEM against the compiled crate | 400, with 100 of Rust (done) | 8f, 8g |
| 8i | Lean-sha256 and lean-boot's SLH-DSA verification proved equal to the models | 930 (done) | 8d, a request from lean-boot |
| 8j | ML-DSA translated and passing ACVP, with a pure model | 950 (done) | 8g |
| 8k | `fips205` proved equal to assay-slhdsa, both builds | 1,400 (done) | 8c, public model |
| 8l | ML-DSA proved equal to its model, both builds | 21,500 (done) | 8j |
| 9 | LMS/HSS verification, then signing | 6,000–12,000 | 8, public model |
| 10 | FAEST or SDitH: feasibility report, then a plan | report only | public model |

### 0. Skeleton and plan

**Exit:** the package builds on Assay, CI runs the shared gates without warnings, and this plan
is approved.

### 1. Translation pipeline, SHAKE running

Add Aeneas to the lakefile, `scripts/translate.sh`, the no-diff workflow, and the translation of
`libcrux-sha3`'s portable SHA-3 and SHAKE functions, with reviewed definitions for its external functions.

**Exit:** regeneration gives no diff in CI; all gates pass on both libraries; the translated
functions reproduce NIST's SHA-3 and SHAKE vectors and agree with VCVio's Keccak on random
inputs. **Risks:** output patches multiply; generated names trip the naming rule. **Stop if**
the translation needs edits that cannot be written as patches with a reason.

**Done, 2026-12-22.** What it found:

- The six one-shot functions of `libcrux_sha3::portable` translate with no errors after a
  source patch that removes two debug assertions. A release build does not contain them.
- One output patch is needed. Aeneas 6aaefc2 declares the const generic of two trait methods
  implicit and then calls them without it. The patch adds the argument in four places.
- Three external functions needed definitions, all of them `zeroize`.
- The translation agrees with every short, long and variable-output vector NIST publishes for
  the six functions, and with VCVio's Keccak on random inputs. NIST's Monte Carlo tests were not
  run.
- It takes about 20 ms per permutation, since Aeneas models slices as lists. CI therefore runs
  every tenth long-message and variable-output vector. Milestone 4 must plan for this: one
  SLH-DSA-SHAKE signature needs about 100,000 permutations at 128f and 2,100,000 at 128s, so
  signing vectors need VCVio's faster hash behind the trait.
- The tests need a native executable, which compiles all of Mathlib's C code once: 4 minutes on
  4 cores, then cached.

### 2. Refinement layer and Keccak-f

**Exit:** the translated permutation equals VCVio's `Keccak` permutation on every state; `Bridge/Refine` imports no
Keccak module. **Risks:** no `bv_tac` (§ 2.2), so the chi and rotation steps need
hand-written lemmas; elaboration time on long monadic bodies.

**Done, 2026-12-22.** What it found:

- The theorem is `Bridge.Keccak.lanes_keccakf1600`, with no hypotheses.
- The proof is about 600 lines, not 4,000–6,000. `simp` evaluates each step mapping on 25 named
  lanes in a few seconds, so none of the three risks came up: no bit-level lemma beyond rotation
  is needed, because the code and the model combine the same words with the same operations.
- The estimates for later milestones stay as they are until milestone 3 shows whether loops over
  byte slices are as cheap.
- The refinement layer holds only what this proof uses: `u64`, arrays of fixed length, and loops
  over a range. Bytes, slices and byte order (§ 4.4) come with milestone 3, which is their first
  user.
- VCVio does not expose the step mappings on its lane structure to other packages, so the proof
  has its own lane-by-lane round and proves it equal to VCVio's public `round`.

### 3. SHA-3 and SHAKE

**Exit:** for every input and output length that fits in `usize`, the translated SHA3-256,
SHA3-512, SHAKE128 and SHAKE256 return VCVio's bytes. The theorems are frozen in
`scripts/HeadlineStatements.lean`, and `docs/API_SURFACE.md` records their status. **Risks:** absorption and
squeezing at block boundaries, which is where provencrypt spent much of its proof.

**Done, 2026-12-22.** What it found:

- The theorems are `Bridge.Keccak.sha224_eq`, `sha256_eq`, `sha384_eq`, `sha512_eq`, `shake128_eq`
  and `shake256_eq`. All six functions are covered, since they are instances of one theorem,
  `keccak1_eq`, about the sponge at any rate that is a multiple of 8. The only hypothesis is the
  digest length of the four SHA-3 functions.
- The proof is about 1,400 lines, not 4,000–8,000. A quarter is about the model alone: VCVio's
  sponge works byte by byte and the code word by word.
- Block boundaries are cheap once both sides are functions of the byte index: a write to the
  output is `Bridge.Refine.overwrite`, and consecutive writes join into one.
- The proof covers the length arithmetic: no index computation overflows, for 32-bit and 64-bit
  `usize`. Since milestone 8c the theorems state it.
- Milestones 2 and 3 took about a seventh and a third of their lowest estimates, so the later
  estimates are probably high too. They are revised after milestone 4, which shows what the
  translated `fips205` looks like.

### 4. SLH-DSA translated and passing ACVP

Bring the `fips205` patch to a form its maintainer could accept and offer it upstream, after Adam
agrees to the contact. Translate it at SHAKE-128s and run it through `Assay.Kat.Acvp`.

**Exit:** the generated Lean compiles; ACVP key-generation, signing and verification vectors for
SHAKE-128s pass, sampled if needed and with the sample stated; the crate's own tests pass with the patch.
**Risks:** the maintainer declines the patch (question 2); interpreted signing at `128s` may be
too slow for CI, in which case CI samples signing at `128f`.

**Done, 2026-12-22, with a fork instead of an offer upstream** (§ 10, decision 2). What it found:

- All six SHAKE sets are translated, not only 128s, because the code is shared: five more sets add
  about 3,000 generated lines. The translation covers every public function that takes its
  randomness as an argument, including the pre-hash variants.
- The fork changes about 180 lines of the crate. The commit message lists the changes and why each
  is needed. The crate's own tests pass, including every NIST vector for all twelve sets. A program
  that uses one parameter set keeps its size; one that uses all twelve grows by about a third,
  because the SHA-2 and SHAKE sets of one size no longer share code.
- The output patch makes three repairs in nine places. None changes a result.
- 3 external types and 19 external functions are modelled by hand. `shake256` is the one that
  matters: it is the assumption that RustCrypto's `sha3` computes SHAKE256.
- The translation returns NIST's bytes and verdicts on all 624 ACVP tests for the SHAKE sets, in
  one run of 90 minutes on 4 cores. CI runs 277 of them: all 252 verification tests, one key-generation test per set,
  one signing test from each of the 18 groups with a fast (`f`) set, and one signing test at 128s.
  That takes about 2 minutes on 4 cores.
- Aeneas's arrays are slow to compute with: a write to part of an array is quadratic in its length,
  so writing out one 17,088-byte signature took more than five minutes. `Bridge/Refine/Compile.lean`
  gives the compiler linear-time versions and proves them equal to the originals. A 128f
  signature now takes about 4 seconds and a 128s signature a little over a minute.
- **Estimates.** Milestones 2 and 3 took about two lines of Lean per line of Rust, not twelve.
  Verification in `fips205` is about 500 lines of Rust but needs two things that SHA-3 did not:
  addresses, and an intermediate form between loops and the model's recursive trees. The estimates
  of milestones 5, 6 and 8 are therefore cut by about half, not to a sixth.

### 5. SLH-DSA verification, SHAKE

The code is const-generic, so prove it for any valid parameters, then instantiate SHAKE-128s
and the other five SHAKE sets. Verification comes first because it handles untrusted input
and is the smaller half.

**Exit:** for every public key, message, context and signature byte string, the translated
verdict equals the verdict of VCVio's `HashSig` model, for six sets. **Risks:** the model is
stated with recursive trees and the code with loops, so WOTS+, XMSS and FORS each need an
intermediate form.

**Done, 2026-12-22.** What it found:

- The theorems are `Bridge.SlhDsa.verify_shake_128s` and its five siblings. They have no
  hypotheses. The types fix the lengths of the public key and the signature; the message and the
  context are any slices, and a context over 255 bytes is rejected as in the model. They rest on
  the assumption of § 8 that RustCrypto's `sha3` computes SHAKE256.
- The proof is about 3,500 lines, within the estimate. Reading the signature, its digits and its
  addresses takes about a third of it.
- Only one intermediate form was needed. XMSS and FORS verification both climb a Merkle path, and
  one lemma, `climb_eq_climbTo`, turns the model's recursion into the code's loop.
- `slh_verify_internal_eq` holds for any hash functions that satisfy `Refines`, and for any
  parameters within `Sizes`. This is the first step of § 1.2 for verification, and milestone 8
  can reuse it for the SHA-2 sets.
- `hash_verify` is not covered. It takes the digest and the hash function's identifier from the
  caller, where the model takes the message and also checks that the hash function is strong enough
  for the parameter set. The two agree only for the hash functions that the model accepts, so it needs
  a statement of its own. Milestone 6 has it.

### 6. SLH-DSA key generation and signing, SHAKE

**Exit:** the theorems of § 1.1 for six sets, from explicit seeds and randomizer, plus the
RNG wrapper over a byte stream. **Risks:** recursive tree hashing needs termination proofs.

**Done, 2026-12-22.** What it found:

- The theorems are `Bridge.SlhDsa.keygen_shake_128s`, `sign_shake_128s`, `hash_sign_shake_128s`,
  `hash_verify_shake_128s` and their siblings for the other five sets. As for verification, they
  rest on the assumption that RustCrypto's `sha3` computes SHAKE256. They hold for every private key
  of the crate's type, and every message, context, digest and hash identifier.
- The proof is about 4,400 lines, a little over the estimate. A third of it states the results for
  each of the six sets. The recursive tree hashing was no obstacle: the code recurses on the height,
  as the model does.
- The statement about random generators is more general than planned: it holds for every generator,
  with the bytes that it returns as a hypothesis. A generator that reads a sequence of bytes is one
  instance.
- `hash_sign` and `hash_verify` take a digest and a hash identifier. The theorems cover every pair,
  including those that the crate rejects. For a digest under one of the twelve hash functions that
  the model names, the result is that of FIPS 205's Algorithms 23 and 25 on the message. The crate
  leaves the check of the hash function's strength (FIPS 205 § 10.2) to its caller, as its
  documentation says.
- Reading a private key recomputes its public root and rejects a key whose root is wrong. The
  theorem says exactly that.
- `slh_keygen_internal_eq` and `slh_sign_internal_eq` hold for any hash functions that satisfy
  `Refines` and `RefinesSecret`, so the first step of § 1.2 now covers all three algorithms.

### 7. Security corollaries

**Exit:** the two steps of § 1.2 as separate theorems, each naming its hypotheses, and a
reviewed paragraph on what may be claimed publicly. **Risk:** the model's oracle and the
trait's functions split their inputs differently, so the encoding must be shown to agree.

**Done, 2026-12-22.** What it found:

- Step 1 is `Bridge/SlhDsa/RandomOracle.lean`. For any hash functions that satisfy `Refines` and
  `RefinesSecret`, VCVio's random-oracle scheme `SLHDSA.Security.romScheme`, with each query
  answered by those functions, runs the crate's `slh_keygen_internal`, `slh_sign_internal` and
  `slh_verify_internal` with the same functions (`keygen_answeredScheme`, `sign_answeredScheme`,
  `verify_answeredScheme`). Its hypotheses are `Refines`, `RefinesSecret` and VCVio's condition
  `hprf` that the secret-key PRF is the tweakable hash at secret-key addresses.
- Step 2 is `Bridge/SlhDsa/Security.lean` and `Bridge/SlhDsa/Fips205Security.lean`. The crate's
  public functions of a parameter set form a signature scheme, `Api.scheme`: key generation draws
  three uniform seeds and calls `keygen_from_seed` and `into_bytes`; signing draws `n` uniform
  bytes and calls `try_sign_with_rng` with a generator that returns them; verification calls
  `try_from_bytes` and `verify`. `crateScheme_shake_128s_eq` and its five siblings prove that this
  scheme is VCVio's random-oracle scheme in the crate's formats (`romWireScheme`, built from
  `shakeRomScheme` and VCVio's wire adapter) with every query answered by SHAKE256. Their only
  assumption is the one of milestones 5 and 6, that RustCrypto's `sha3` computes SHAKE256.
- `unforgeable_shake_128s` and its siblings pair that equation with VCVio's bound
  (`shakeStrongAdvantage_le_securityBound_hedged_validatedParams`, through
  `SignatureAlg.Wire.strongUnforgeableAdvantage_le`): against every adversary that makes at most
  `qh` oracle queries and `qs` signing queries, the strong unforgeability advantage against the
  random-oracle scheme is at most `byteBoundHedged + honestAdrsCount / 2^256 * weakSeedFactor`.
- The risk did not arise: milestone 5 had already related the model's oracle inputs to the trait's
  calls. The work was in the formats. The crate's private keys are its own type, so the scheme
  takes them through an equivalence (`Bridge.withSecretKey`), which leaves the advantage unchanged.
- Only hedged signing is covered. Deterministic signing uses the public seed of the private key,
  while the model's scheme takes the randomizer from the public key; the two agree on honestly
  generated keys but not on every input, so the scheme equation fails. The model's deterministic
  bound would need a scheme of its own.
- The step is about 830 lines.

**What may be claimed publicly.** For the six SHAKE parameter sets of `fips205` 0.5.0 with our
changes, it is proved in Lean that the crate's key generation from seeds, hedged signing and
verification, as a signature scheme with a fixed context, are exactly VCVio's model of SLH-DSA in
the random-oracle model with every oracle query answered by SHAKE256 (status **Proved**; until
milestone 8a this assumed that RustCrypto's `sha3` crate computes SHAKE256). VCVio proves that the
random-oracle scheme is strongly unforgeable under chosen-message attack, with an explicit bound in
the number of oracle and signing queries. Any claim that the crate is unforgeable must say that it
rests on the random-oracle heuristic (that SHAKE256 behaves like a random oracle here), which no
theorem proves; and that it covers a fixed context, hedged signing, adversaries with bounded
queries, and seeds and randomizers drawn uniformly. It does not cover deterministic signing,
`hash_sign` and `hash_verify` (whose correctness, not security, is proved), the quality of the
random generator, side channels, or the compiled binary (§ 1.3).

### 8. SHA-2 and the six SHA-2 sets

**Exit:** SHA-256 and SHA-512 from `libcrux-sha2` equal VCVio's; HMAC and MGF1 as `fips205` uses
them equal the model's; § 1.1 for the six SHA-2 sets. The random-oracle corollary stays limited to
the SHAKE sets unless the model gains a bound for SHA-2.

**Done, 2026-12-22.** What it found:

- `Bridge.Sha2.sha256_eq` and `sha512_eq`: on every message of fewer than `2^32` bytes,
  `libcrux-sha2`'s portable `sha256` and `sha512` return VCVio's digest. The crate converts the
  length to a `u32` and panics on longer messages, so the hypothesis is the crate's own limit.
  Translating the crate needed a source patch: HACL\*'s `unroll_for!` makes 64 or 80 copies of a
  round, which exhaust Charon's stack, and Aeneas does not translate a loop inside a loop. The patch
  writes the copies as loops and the inner loops as functions, with the same statements in the same
  order. As for Keccak, every bit identity is proved without `bv_decide`.
- `fips205` 0.5.0 computes HMAC and MGF1 itself, but its HMAC called RustCrypto's `sha2` hasher
  directly, and `H_msg` copied the message into a fixed array of slices. The fork routes every call
  through `sha2_256`, and in categories 3 and 5 also `sha2_512`, which hash a list of slices and a
  list of message parts into an output buffer, and splits HMAC's padding and MGF1's blocks into
  functions of their own. Only `sha2_256` and `sha2_512` are then modelled, as VCVio's SHA-256 and
  SHA-512. The crate's tests pass with the change.
- `Bridge/SlhDsa/Sha2.lean` proves that `hashers::sha2_cat_1` and `hashers::sha2_cat_3_5` compute
  the model's `sha2Primitives`: the compressed address `ADRSc`, `F`, `H` and `T_l` with their
  padding to the SHA-256 or SHA-512 block, `PRF`, `PRF_msg` through the crate's HMAC, and `H_msg`
  through its MGF1. Two conditions appear, both true for every set: the model's checked `PRF` and
  address key agree with the crate on the addresses of `InDomain`, as for SHAKE; and in categories
  3 and 5 the crate's `T_l` always uses SHA-512, while the model uses SHA-256 for a list of one
  node, so the lists must have more than one node (`len` and `k` are never 1).
- The proofs of milestones 5 and 6 about byte strings, keys and the public functions used only
  that the SHAKE bundle's seeds and nodes are byte vectors with the identity codec. They are now
  stated for any such family (`Bridge.SlhDsa.ByteHashes`), and the SHA-2 sets reuse them:
  `verify_sha2_128s`, `keygen_sha2_128s`, `sign_sha2_128s`, `hash_sign_sha2_128s`,
  `hash_verify_sha2_128s` and their siblings (status then **Proved for modelled SHA-256 and
  SHA-512**; milestone 8a removed the model).
- VCVio had no unforgeability bound for the SHA-2 sets, so milestone 7 had no counterpart here
  until milestone 8d.
- The step is about 5,600 lines: 2,700 for SHA-2, 1,200 for the crate's hash functions, 1,600 for
  the statements of the six sets, and the rest for the shared shape. This is within the estimate.

### 8a. `fips205` on the proved hashes

**Exit:** every theorem about `fips205` holds without a model of a hash function: the crate calls
code that is translated and proved here.

**Done, 2026-12-23.** What it found:

- The fork (commit `65846f4`) calls `libcrux-sha3` 0.0.13 for SHAKE256 and `libcrux-sha2` 0.0.11
  for SHA-256 and SHA-512, instead of RustCrypto's `sha3` and `sha2`. `fips205` uses no allocator
  and hashes lists of parts, so it uses the incremental APIs: `Shake256Xof` (`new`, `absorb`,
  `absorb_final`, `squeeze`) and HACL\*'s streaming `Sha256` and `Sha512` (`new`, `update`,
  `finish`). Both crates are copied into the fork's `vendor/` with the patches that the translation
  applies, their licence, and the archive hashes, so the compiled code is the translated source.
  The fork's minimum Rust version rises from 1.85 to 1.88, libcrux's. The crate's tests pass.
- Aeneas leaves the calls into the two crates external in the translation of `fips205`, and the
  translations of the crates define them under the same names. `FunsExternal.lean` therefore only
  imports them, and has no hash function left to model.
- `Bridge/Keccak/Xof.lean` proves the incremental SHAKE256: each `absorb` appends its bytes, and
  `absorb_final` with no bytes followed by one `squeeze` gives VCVio's SHAKE256 of everything
  absorbed. `Bridge/Sha2/Stream256.lean` and `Stream512.lean` do the same for the streaming SHA-2,
  with an invariant on HACL\*'s state (a buffer of up to one block and the blocks processed).
  `Bridge/SlhDsa/Shake.lean` and `Sha2Stream.lean` prove the crate's calls.
- **HACL\*'s streaming `update` drops input past `2^61 - 1` bytes.** It returns an error code once
  the total would pass that length, and `impl_hacl` ignores the code, so the bytes are left out
  and `finish` returns the digest of a prefix. The SHA-2 theorems therefore need a bound. It is a
  field of the hash contract, `Refines.msgOk`, downward closed, `True` for SHAKE and `n < 2^59` for
  SHA-2, which leaves room for what `H_msg` and `PRF_msg` hash besides the message. The headline
  theorems for signing and verification with the SHA-2 sets take messages of fewer than
  `2^59 - 257` bytes (the context adds at most 257). Key generation, the keys and the pre-hash
  variants hash at most a few kilobytes and need no bound. `update` itself takes at most
  `2^32 - 1` bytes, so the fork splits larger slices.
- Speed of the fork on a 4-core x86 machine, with RustCrypto's crates before and libcrux's after
  (128-bit sets): SHAKE is about 1.9 times faster (SHAKE-128f: key generation 3.91 to 2.43 ms,
  signing 76.9 to 40.4 ms, verification 4.79 to 2.45 ms). SHA-2 is about 4.7 times slower
  (SHA2-128f: 0.53 to 2.54 ms, 14.0 to 50.5 ms, 0.73 to 3.63 ms), because RustCrypto's `sha2`
  uses the CPU's SHA instructions and libcrux's portable code does not. Milestone 8b adds them.
- Executing the translated hash code is slow: Aeneas's `Result` is a coinductive tree, and every
  step allocates. Most ACVP tests now plug VCVio's hash functions into the crate's hash trait
  (§ 7); a sample runs end to end. Proved linear-time versions of seven more Aeneas array and
  slice functions (`Bridge/Refine/Compile.lean`) remove the quadratic list rebuilding that the
  hash code hit; what remains is the cost of the monad itself.
- The step is about 2,500 lines: 800 for the incremental SHAKE256, 1,250 for the streaming SHA-2,
  450 for the crate's calls, and the rest to carry the bound through.

### 8b. SHA-NI SHA-256 on x86

Adam chose this on 2026-12-22: a proved model of the CPU's instructions is better than an
assumption that a library is right.

**Plan.** A small SHA-NI implementation of SHA-256's compression function in the fork, selected at
run time when the CPU has the instructions, with the portable code otherwise. A Lean model of each
intrinsic it uses (`_mm_sha256rnds2_epu32`, `_mm_sha256msg1_epu32`, `_mm_sha256msg2_epu32` and the
SSE shuffles), written from the pseudocode in Intel's manual. A differential test of the model
against the CPU on random inputs. A proof that the SHA-NI rounds compute FIPS 180-4's compression
function, and that the dispatch returns the same bytes on both branches. SHA-512 and ARM stay
portable.

**Exit:** the SHA-2 theorems of 8a hold for the fork with the dispatch, with the intrinsic models
named in the trusted base and tested against hardware.

**Done, 2026-12-23.** What it found:

- The fork (commit `2c0e0be`) vendors `libcrux-sha2` with a patch that adds `src/shani.rs` on
  x86_64: the 64 rounds of a block with `SHA256RNDS2`, `SHA256MSG1` and `SHA256MSG2`, four rounds
  and four schedule words per pass of a loop, with the state in Intel's `ABEF` and `CDGH` registers.
  `sha256_update` calls it when `CPUID` reports SHA, SSSE3 and SSE4.1, and the portable compression,
  now `sha256_update_portable`, otherwise. The code uses eight intrinsics; registers are filled and
  read with `_mm_set_epi32` and `_mm_extract_epi32`, so no pointer reaches the translation. A Rust
  test compares the two compressions on 10,000 random blocks.
- Charon and Aeneas translate the module as it is. The intrinsics and the type `__m128i` stay
  external; `TypesExternal.lean` makes the type a `BitVec 128`, and `FunsExternal.lean` maps each
  intrinsic to its model in `Bridge/X86/Intrinsics.lean`, a transcription of Intel's pseudocode that
  imports nothing. `shani::available`, which reads `CPUID` and caches the answer in an atomic, is
  not translated: its answer is an opaque constant, so the proof of `sha256_update` is a case split,
  and holds whichever compression the processor runs. A wrong answer could only make the program run
  an instruction the processor lacks, which faults; it cannot change the bytes.
- `tests/intrinsics` calls the eight intrinsics on the processor with pseudorandom operands, and
  every immediate value, and `lake exe intrinsic_tests` checks the models against the results. CI
  runs both (`scripts/check_intrinsics.sh`); here 1.6 million calls matched on an Intel Xeon. The
  test fails on a processor without the extensions.
- `Bridge/Sha2/ShaNiRounds.lean` proves, on the models alone, that `SHA256RNDS2` runs two rounds of
  FIPS 180-4 and that the three schedule instructions compute the next four words;
  `Bridge/Sha2/ShaNi.lean` proves that the translated loop runs the 64 rounds and that
  `sha256_update` computes the model's block on both branches. The SHA-2 theorems of 8a carry over
  unchanged.
- Speed of the fork (SHA2-128f, SHA2-128s; key generation, signing, verification): 2.54, 50.5, 3.63
  ms and 153, 1171, 1.31 ms with the portable code; 1.01, 24.2, 1.39 ms and 67, 525, 0.51 ms with
  SHA-NI. RustCrypto's `sha2` took 0.53, 14.0, 0.73 ms and 33, 248, 0.25 ms. The remaining gap is not
  yet measured; a likely cause is HACL\*'s streaming state, which every short hash sets up and pads.
- The step is about 700 lines of Lean: 140 for the models, 470 for the proofs, and the tests.

### 8c. Builds with overflow checks

Adam approved this on 2026-12-23. Until then the crates were translated as `cargo build --release`
compiles them, where integers wrap around, so the theorems said nothing about a build in which an
overflow panics.

**Exit:** every theorem holds for a build with overflow checks and debug assertions, and still for
the default release build.

**Done, 2026-12-23.** What it found:

- **No integer operation overflows and no debug assertion fails** in any function that the headline
  theorems cover, on any input that they allow. No hypothesis had to be added or tightened.
- `scripts/translate.sh` translates each crate twice. With checks, Aeneas writes `a + b` as an
  operation that can fail, and `debug_assert!` as `massert`. All proofs of milestones 2 to 8b are now
  about this translation. That took about 600 changed lines and `Bridge/Refine/Checked.lean`; most
  of the bounds were in the proofs already.
- The release build is a second translation, in the namespace `<crate>.unchecked`. For each of the
  780 functions and trait instances that can differ, a theorem `f.agrees` says that whenever `f`
  returns with the checks, it returns the same without them. The statements and proofs come from a
  tactic (`Bridge/Refine/AgreeTactic.lean`) that walks through both versions side by side, and the
  kernel checks each proof. By hand are the relations for seven traits, six recursive functions,
  and two functions in which a loop returns one variable more with the assertions than without.
- So a change to a crate needs one proof, about the build with checks, as before.
- `libcrux-sha3`'s source patch (fork commit `a1fa403`) removes one more debug assertion, that all lanes
  absorb inputs of equal length, which is trivial for one lane, and simplifies another. Aeneas could
  not translate them. A release build is not affected.
- A build with overflow checks but no debug assertions, which `overflow-checks = true` in a release
  profile gives, is covered by an argument and not by a theorem: it does the operations of the
  first build without its assertions, and an assertion that passes has no effect.
- The step is about 1,900 new lines of Lean, 550 of them the tactic, and 600 changed ones.

### 8d. Security corollaries for the SHA-2 sets

Adam approved this on 2026-12-23, choosing SHA-256 and SHA-512 as random oracles. VCVio first
gained the bound (`HashSig/SLHDSA/Security/Sha2Bound.lean`), and Assay's VCVio pin moved to it.

**Exit:** milestone 7 for the six SHA-2 sets.

**Done, 2026-12-24.** What it found:

- VCVio's SHA-2 model `sha2RomScheme` queries two random oracles, for SHA-256 and SHA-512, on
  FIPS 205's byte layouts, and computes HMAC and MGF1 on top of them. Its bound
  `sha2StrongAdvantage_le_sha2Bound_validatedParams` holds for every FIPS set with uniform seeds,
  hedged or deterministic: `securityBound + sha2BadBound + 3 / 256^n`, where `sha2BadBound` counts
  digest collisions and seeds that make two roles' inputs collide.
- The model's `PRF` is the tweakable hash at every address, while the crate's checked family
  (`sha2Hashes`) agrees with it only on the addresses of `InDomain`. `Bridge/SlhDsa/Sha2Rom.lean`
  builds the model's primitives as a byte family, `sha2RomHashes`, and proves that key generation,
  signing and verification on byte strings give the same bytes with both families. The crate's
  theorems of milestones 6 and 8 then hold for `sha2RomHashes`.
- `crateScheme_sha2_128s_eq` and its five siblings prove that the crate's public functions, as a
  signature scheme on messages of fewer than `2^59 - 257` bytes (the limit of milestone 8a), are the
  SHA-2 random-oracle scheme in the crate's formats with every query answered by VCVio's SHA-256 and
  SHA-512. `unforgeable_sha2_128s` and its siblings pair that with VCVio's bound, and
  `uncheckedScheme_sha2_128s_eq` and its siblings carry the equation to the release build.
- As for SHAKE, only hedged signing is covered, for the reason given in milestone 7.
- A comparison between terms of the two families makes Lean compute hashes, which takes minutes, so
  the proofs keep the families apart: field by field, with each family's codecs rewritten to bytes.
  One restatement in the headline file needs a higher heartbeat limit.
- The step is about 1,330 lines, plus 355 in the headline file.

**What may be claimed publicly.** As in milestone 7, for the six SHA-2 sets and messages of fewer
than `2^59 - 257` bytes, with SHA-256 and SHA-512 in place of SHAKE256 (status **Proved** for the
equation). Any claim that the crate is unforgeable must also say that it rests on the heuristic that
SHA-256 and SHA-512 behave as random oracles, which is weaker than for SHAKE: they are
Merkle–Damgård constructions, and the model hides attacks on that structure, such as length
extension (eprint 2022/1061). VCVio's bound is about 0.5 to 1 bit below the SHAKE bound
(about 125.7 bits for SLH-DSA-SHA2-128s at `2^64` queries). A proof from an ideal compression
function, which would close this gap, is planned in VCVio.

### 8e. ML-KEM translated, with a model

Adam chose ML-KEM on 2026-12-25, after a review of what the bridge should cover next. The crate is
`libcrux-ml-kem` 0.0.13, the portable code of the three parameter sets of FIPS 203.

**Exit:** both builds of the portable key generation, encapsulation, decapsulation and key checks
translate and compile; the translation and a pure model reproduce all of NIST's ACVP vectors for
ML-KEM; no proof yet.

**Done, 2026-12-25.** What it found:

- With checks, the crate translates with no errors. Without them, Aeneas cannot translate the
  wrapping negation of an `i16` in `ntt_multiply`; the source patch writes it as `0 - x`, which is
  the same value in both builds. The crate's tests (nine unit tests and a doc test) pass with it, on the
  portable code. The Lean of both builds needs an output patch of about 160 lines:
  a const generic that Aeneas leaves implicit, closures whose type Lean cannot infer, external
  functions called on mutable references, and names that a parameter shadows.
- The crate calls `libcrux-sha3`'s incremental SHAKE128 (`shake128_init`,
  `shake128_absorb_final`, `shake128_squeeze_first_three_blocks`, `shake128_squeeze_next_block`) and
  clones its state. These are now translated with the rest of `libcrux-sha3`, not yet proved.
- Its other external functions are the casts and barriers of `libcrux-secrets`, `black_box`,
  `zeroize` and iterators over arrays. They are defined in `FunsExternal.lean`; the array iterator
  and `black_box`, which `fips205` needs too, moved to `Translated/CoreExternal.lean`. In the
  release build Aeneas leaves some shift amounts as `i32`, `u8` or `usize` where the shift takes a
  `u32`; `UncheckedExternal.lean` adds three coercions, scoped to that translation.
- `Bridge/MlKem/Model.lean` builds FIPS 203 on VCVio's `MLKEM` specification, with SHA-3 and SHAKE
  from VCVio's Keccak. VCVio's executable instance reads a fixed 840 bytes of SHAKE128 for a matrix
  entry; FIPS 203's `SampleNTT` reads until it has 256 numbers. The model's `sampleNTT` does that,
  and `sampleNTTWithin` stops after a given number of iterations; `keygen_within`,
  `encaps_within` and `decaps_within` say that the algorithms return the same with both when the
  limit suffices. The tests run the second with 280 iterations and fail if they are too few.
- Run, both translations and the model reproduce all 240 ACVP tests: 75 key generations and 165
  tests of encapsulation, decapsulation (with implicit rejection) and the two key checks. On random
  seeds the three also agree with each other, and reject a modified ciphertext. All of it takes about
  2 minutes, so CI runs every test.
- NIST's ACVP-Server release moved from 1.1.0.43 to 1.1.0.44, which has the same groups and counts
  for SLH-DSA with fresh values.

**Next:** prove that the translation equals the model (with the SHAKE128 functions), milestone 8g.

### 8g. ML-KEM proved equal to its model

Adam approved this on 2026-12-27.

**Exit:** for the three parameter sets, the portable key generation, encapsulation, decapsulation
and key checks of both builds return the model's bytes on every input, with the translated hash
code.

**Done, 2026-12-27.** What it found:

- The headline theorems are in `Bridge/MlKem/Fips203.lean` and `Release.lean`. Key generation,
  encapsulation and decapsulation need one hypothesis, `matrixWithin params limit ρ`: rejection
  sampling for every entry of the matrix of `ρ` ends within `limit` rounds. The crate's loop runs
  until it has 256 coefficients, so without it the crate does not return, while the model reads
  FIPS 203's unbounded loop as zero. The key checks need nothing.
- No operation overflows and no debug assertion fails, on any input. The bounds that show it: the
  forward NTT starts from coefficients of at most 3 (the binomial noise) or below 3329 (a decoded
  ciphertext), and grows by at most 3328 a layer; the inverse NTT starts at most at 15,812 and reduces to 2497; the products
  in the NTT domain take inputs of at most 4096.
- `libcrux` keeps its NTT constants multiplied by `2^16` and leaves a factor `2^-16` after the
  products in the NTT domain; the proofs follow each Montgomery factor to where the code removes it
  (`to_standard_domain`, or the constant 1441 after the inverse NTT).
- The matrix is sampled transposed for encryption: entry `(r, c)` of `sample_matrix_A` is FIPS 203's
  `Â[r, c]` with `transpose`, and `Â[c, r]` without.
- Decapsulation's comparison of ciphertexts and its choice between the two keys are constant-time
  code on bytes; they are proved to compute the comparison and the choice.
- `libcrux-sha3`'s incremental SHAKE128 (`Bridge/Keccak/Shake128.lean`) is proved to squeeze
  FIPS 202's SHAKE128 of the absorbed input, block after block.
- The release build: `derive_agrees_all libcrux_ml_kem` needed new rules for the checked arithmetic
  of `i16`, `i32`, `u8` and `u16` and for shifts by signed and unsigned distances of any width,
  which ML-KEM uses and the earlier crates did not, and relations for the vector operations, the hash
  functions and the variant, whose methods take the hash functions. Five functions `match` on a
  literal parameter and have short proofs by hand.
- VCVio has no IND-CCA theorem for the full scheme, so no security statement carries over yet.

### 8f. Checks of the trusted tools

Adam approved this on 2026-12-25, alongside ML-KEM. § 7 and § 8 promised checks that did not exist
yet: a replay of the proofs by an independent checker, Aeneas built from source, and differential
runs against the compiled crate. Nothing checked either that the fork compiles the hash code that
is translated.

**Exit:** each check runs in CI, and passes.

**Done, 2026-12-25.** What it found:

- **Proof replay** (`scripts/replay_proofs.sh`, weekly). Lean 4.36.0 ships three checkers besides
  its kernel. `leanchecker --fresh` replays every declaration that `Bridge` imports, Mathlib's,
  VCVio's and Aeneas's included, from the `.olean` files into a fresh environment, so a prebuilt
  `.olean` that does not hold what its source proves fails, and so does a declaration that skipped
  the kernel. It uses the same kernel, so it is not independent. `nanoda_bin` is: a type checker
  for Lean written in Rust. It checks an export of every declaration under `Bridge` and
  `Translated` and everything they depend on, 52,873 declarations (a 411 MB export), in about
  1.5 minutes after a 3-minute export, with only `propext`, `Classical.choice` and `Quot.sound`
  allowed. `lean4lean`, the third, cannot read 4.36.0's own `.olean` files ("incompatible header"),
  so it is not run.
- **Translator from source** (`scripts/translate_from_source.sh`, weekly). Aeneas's release archive
  is built by its Nix flake, attribute `aeneas-static-release`, so the job builds that attribute at
  the pinned commit, with Charon at the commit of the flake's lock file, and runs
  `scripts/translate.sh` with it (`AENEAS_TOOLS`). The committed translation must come out
  unchanged. This removes the release binaries from the trusted base; the hash in
  `translation/tools.sh` only shows that the archive is the one reviewed.
- **Differential tests** (`scripts/check_differential.sh`; the six fast sets on each pull request,
  all twelve weekly). `tests/differential` is a Rust program on the pinned fork, built by the stable
  compiler in release mode, whose `Cargo.lock` keeps the fork's versions of every dependency they
  share. It speaks the line protocol of Assay's `Assay.Kat.Differential`, so the same runner that
  checks C references checks this one, with NIST's AES-256 CTR DRBG as the random source on both
  sides: equal keys and signatures, and equal verdicts on the honest signature and on modified
  inputs. It also answers the ten `libcrux` hash functions, compared on messages around every
  block boundary and of random lengths. The test functions of `tests/AcvpTests.lean` moved into
  `tests/Fips205Sets.lean`, shared by both programs, and return errors instead of throwing them.
  Everything agreed on the first run. On each pull request the sample (the hash functions and one
  case of each fast set) adds under two minutes; end to end, with the translated hash code, one case
  takes about 30 minutes with SHAKE-128f and 10 with SHA2-128f, so the weekly run does that for
  those two sets only. Replacing the reference's answers with wrong ones, for a hash or for a
  verdict, fails the run.
- The translator built from source took 43 minutes on two cores and regenerated `Translated/`
  byte for byte. Lean's fresh replay took 20 minutes, and nanoda rejects an export that uses an
  axiom outside the three allowed.
- **The fork's vendored copies** (`scripts/check_vendor.sh`, on each pull request). For each crate
  in the fork's `vendor/`, the published archive with the bridge's `source.patch` must equal the
  copy file for file, apart from the archive's `Cargo.lock` and the added `LICENSE`, which must be
  the bridge's; the fork's patch files must be the bridge's, and its `Cargo.toml` must require the
  translated version.

### 8h. ML-KEM against the compiled crate

Adam approved this on 2026-12-28.

**Exit:** both builds of the translated ML-KEM return the same bytes as the compiled
`libcrux-ml-kem` on random and modified inputs, for the three parameter sets, in CI.

**Done, 2026-12-28.** What it found:

- `tests/differential-mlkem` is a Rust program on the published crate, without the bridge's
  source patch, so that patch (`0 - x` for `-x`) is tested too. It is a package of its own, because
  its `Cargo.lock` must keep the versions in the archive of `libcrux-ml-kem`, which differ from the
  fork's. `scripts/check_differential.sh` checks that it locks the two archives that are translated.
- A case is 26 requests, or 27 with the last case's ciphertext: the honest key generation,
  encapsulation, decapsulation and key checks, and the same with changed ciphertexts, encapsulation
  keys and decapsulation keys. The changes include coefficients at and around `q`, which the key
  check must judge, and keys that fail the check, for which the crate still returns bytes.
- Each answer is compared with the portable functions, which are translated, and with the
  crate's default functions, which on the processors of CI run AVX2 code. Everything agreed, the AVX2
  code included, also on keys that fail the check.
- Three faults planted in a copy of the crate each failed the run, which named the side that differed
  from the model: a ciphertext comparison that always succeeds, rejection sampling that accepts `q`,
  and a wrong modulus in one AVX2 reduction. Only the encapsulation to a random, invalid key showed
  the last one.
- One case takes about 30 seconds for ML-KEM-1024, nearly all of it running the Lean translation. A pull
  request runs two cases of each set, and the weekly run 100.

### 8i. Lean-sha256 and lean-boot's SLH-DSA verification

Adam asked for this on 2026-12-28, as the cross-check of lean-boot's plan (its row 10.8). lean-boot
is a UEFI firmware for the guests of Odo; it checks SLH-DSA-SHA2-128s signatures with a
specification and a proof of its own, in Lean, and both it and Odo link the SHA-256 of
[Lean-sha256](https://github.com/swva-technologies/lean-sha256). Neither is translated from Rust and
neither uses VCVio, so a proof that their specifications are VCVio's functions checks the two
models against each other.

**Exit:** both equalities are theorems here, and VCVio's bound on forging a signature is stated for
lean-boot's specification.

**Done, 2026-12-28.**

- Both projects are on Lean 4.37.1 and build unchanged on this repository's 4.36.0; they are
  required at pinned commits, and only their specifications are imported. They are not Lean
  modules, so the two files that import them (`Bridge/Sha2/Lean256.lean`,
  `Bridge/SlhDsa/LeanBoot.lean`) are plain files, which `Bridge` cannot import;
  the root `CrossCheck` imports them, for the build, the axiom audit and the proof replay.
- `Bridge.Sha2.sha256_eq_digest`: Lean-sha256's `Spec.digest` is VCVio's `sha256` on every message.
  The proof goes through the model's padding and blocks of milestone 8 (`Blocks256.lean`).
- `Bridge.SlhDsa.LeanBoot.leanBoot_verify_eq`: lean-boot's `verify` is VCVio's strict decoders
  followed by `verifyInternal` on the SHA-2 primitives, for every key, signature and message,
  whatever the secret-key `PRF` (verification never calls it). `leanBoot_verify_message_eq`: on a
  message that starts with a pure context, it is `slh_verify`.
- `Bridge.SlhDsa.LeanBoot.leanBoot_unforgeable`: the SHA-2 random-oracle scheme of milestone 8d in
  FIPS 205's formats verifies as lean-boot does once SHA-256 and SHA-512 answer the queries, and
  carries VCVio's bound. The random-oracle heuristic is the same as in 8d.
- Nothing disagreed: no change to either project's specification was needed.

### 8j. ML-DSA translated, with a model

Adam approved this on 2026-12-28, as the next step after ML-KEM. The crate is `libcrux-ml-dsa`
0.0.13, the latest release, from the same `libcrux` commit as `libcrux-ml-kem`: the portable code of
the three parameter sets of FIPS 204.

**Exit:** both builds of the portable key generation, signing and verification (internal, external
with a context, and HashML-DSA with SHAKE128) translate and compile; the translation and a pure
model reproduce NIST's ACVP vectors for what the crate offers; no proof yet.

**Done, 2026-12-28.** What it found:

- Aeneas cannot translate three things in the crate as published, at the pinned commit or at the
  latest nightly (`2026.12.28-f06cd91`, which also needs Lean `v4.38.0-rc2`, not yet stable, so
  the pin stays). The source patch rewrites each without changing a result, and the crate's own
  tests (19, on the portable code) pass with it:
  - the nested loops of `power2round_vector` and `decompose_vector`: the inner loop becomes a
    function of its own;
  - the borrow of an `Option` of a borrowed domain-separation context in
    `derive_message_representative`: the callers take the context apart
    (`DomainSeparationContext::into_parts`) and pass its slice and its pre-hash OID;
  - in the release build, the wrapping negation of an `i32` in `compute_one_hint`, written
    `0 - gamma2`.
- The Lean of both builds needs an output patch of about 290 lines: const generics of the SHAKE256
  instances that Aeneas leaves explicit where the trait has them implicit, and calls to functions of
  the module `matrix` from functions with a parameter named `matrix`.
- The crate calls five more functions of `libcrux-sha3`'s incremental SHAKE128 and SHAKE256
  (`shake128_squeeze_first_five_blocks`, `shake256_init`, `shake256_absorb_final`,
  `shake256_squeeze_first_block`, `shake256_squeeze_next_block`); they are now translated with the
  rest of `libcrux-sha3`, not yet proved. Its other external functions are byte operations and
  the no-op classification barriers of `libcrux-secrets`.
- `Bridge/MlDsa/Model.lean` builds FIPS 204 on VCVio's `MLDSA` specification, with SHAKE from
  VCVio's Keccak. VCVio's executable samplers call C through the FFI, and its pure ones read fixed
  lengths; FIPS 204's `RejNTTPoly`, `RejBoundedPoly` and `SampleInBall` read until done. The model
  writes each as a machine fed one byte at a time, run on the unbounded stream (`exact`) or on its
  first `n` bytes (`within n`); `keygen_within` and `verify_within` say that the algorithms return
  the same with both when the bytes suffice (signing's statement is left to the proofs). Signing
  gives up after 814 attempts, as the crate does and FIPS 204, Appendix C, allows.
- Run, both translations and the model reproduce the 75 key generations and the 188 signing and
  94 verification tests that the crate supports, and agree on random seeds and messages through
  each interface, where they also reject a modified signature. NIST's other 258 signing and
  verification tests (85 to 87 of the 180 of each parameter set) give the message representative
  `μ` from outside, or pre-hash with a function other than SHAKE128, which the crate does not
  offer; they are skipped and counted. The tests take about 20 minutes on four cores, so CI runs all of them.

**Next:** prove that the translation equals the model, as for ML-KEM in 8g, with the incremental
SHAKE256. Done in 8l.

### 8k. `fips205` against assay-slhdsa

Adam asked for this on 2026-12-28, once Assay's model of SLH-DSA, [assay-slhdsa](https://github.com/swva-technologies/assay-slhdsa), was
public. Milestones 5 to 8 prove the crate equal to VCVio's SLH-DSA, put on byte strings by
`Bridge/SlhDsa/Model.lean`. assay-slhdsa puts the same VCVio algorithms on byte strings in the shape
of NIST's test vectors, and proves theorems about those functions.

**Exit:** the crate's public functions are assay-slhdsa's, for all twelve parameter sets and both
builds.

**Done, 2026-12-29.**

- `Bridge/SlhDsa/AssayModel.lean`: the two models are the same functions, for key generation, and for
  signing and verification with pure and with pre-hash framing. They differ on seeds and
  randomizers of the wrong length only, which the crate's types exclude.
- `Bridge.SlhDsa.isAssayModel_shake_128s` and its eleven siblings: the crate's public functions
  return on every input, and what they return is what `SlhDsa.keygen`, `SlhDsa.sign` and
  `SlhDsa.verify` compute. For the SHA-2 sets, messages have fewer than `2^59 - 257` bytes, as in
  milestone 8a. `Bridge.Unchecked.unchecked_isAssayModel_*` says the same of the release build.
- `Bridge.SlhDsa.IsAssayModel.verify_sign` carries assay-slhdsa's correctness theorem over: the crate
  accepts what it signs, for all seeds, messages and contexts.
- assay-slhdsa's unforgeability theorems restate VCVio's bounds for the six SHAKE sets. Those bounds
  already hold for the crate's scheme by milestone 7, so nothing is added there.
- `hash_sign` and `hash_verify` take the digest from the caller. They are assay-slhdsa's functions if
  the digest is that of the message under one of the model's twelve hash functions.
- Assay's pin moved to its current main, and with it VCVio's. No proof changed.

### 8l. ML-DSA proved equal to its model

Adam approved this on 2026-12-28.

**Exit:** for the three parameter sets, the portable key generation, signing and verification of
both builds return the model's bytes on every input that the hypotheses below allow, with the
translated hash code.

**Done, 2026-12-29.** What it found:

- The headline theorems are `generate_key_pair_44_eq` and its siblings
  (`Bridge/MlDsa/Fips204Keygen.lean`), `sign44_eq`, `sign65_eq` and `sign87_eq`
  (`Fips204Sign44.lean` to `Fips204Sign87.lean`), `verify44_eq`, `verify65_eq` and `verify87_eq`
  (`Fips204Verify44.lean` to `Fips204Verify87.lean`), and `release_*` in `Release.lean` for the
  release build. The public functions are FIPS 204's `ML-DSA.KeyGen`, `ML-DSA.Sign` and
  `ML-DSA.Verify` with the unbounded samplers (`exact`): a context of more than 255 bytes gives
  the crate's error, and signing that gives up after 814 attempts gives `RejectionSamplingError`.
- Rejection sampling: the crate loops until a sampler has what it needs, while the model reads
  FIPS 204's unbounded loops as giving up. Each theorem assumes that the samplers it runs finish
  within `3 L` bytes of SHAKE for some `L` (`keygenLanes`, `signWithin`, and for verification the
  matrix and `SampleInBall`). The crate samples the matrix and the secret vectors four SHAKE lanes
  at a time, so the hypothesis covers the entries up to the next multiple of four, which the crate
  computes and drops and the model never computes.
- Signing assumes that the coefficients of `s₁` and `s₂` in the secret key lie in `[-η, η]`
  (`skInRange`), as they do in every key from key generation. The crate checks the low bits of
  `w - c s₂` as `LowBits(w) - c s₂`, which is the same only while `c s₂` is small, and its bounds
  for overflow use the range too.
- Verification needs nothing about the signature: a malformed hint encoding is rejected by both
  (`sigDecode_cases`), and so is a response that is too large.
- No operation overflows and no debug assertion fails under these hypotheses. The bounds: NTT
  outputs at most `2^26`, Montgomery products at most 4,321,153 or 6,287,361, the inverse NTT
  output at most 4,211,198, the matrix's entries in `[0, q)`.
- `libcrux-sha3`'s incremental SHAKE256 (`Bridge/Keccak/Shake256.lean`) is proved to squeeze FIPS
  202's SHAKE256, block after block; the crate hashes the commitment from a copy of the state
  initialized before the loop.
- `sign_within`, left open in 8j, is proved: signing returns the same with the samplers stopped
  after `n` bytes when the bytes suffice.
- The release build: `derive_agrees_all libcrux_ml_dsa` needed the checked arithmetic and shifts of
  `i64`, relations for the vector operations, the SHAKE256 and SHAKE128 functions, their four-lane
  forms and the sampler, a rule for cloning arrays of polynomials, and short hand proofs for seven
  functions that `match` on a literal parameter. The tactic no longer pairs a step that returns a
  machine integer with a step of another type, which the checked build's size computations had
  confused.
- VCVio's EUF-CMA bounds (`euf_cma_mldsa44_bounded` and its siblings) are about its signature
  with the matrix given explicitly and the hash a random oracle; relating them to the byte-level
  functions proved here is a follow-up, so no security statement carries over yet.

### 9. LMS/HSS

**Starts when** a public Assay model of LMS/HSS exists. Repeat the crate survey first: `hbs-lms` is the only crate found with
both LMS and HSS, but its last release is from September 2024 and it has had almost no commits since. Verification comes first, as
that is what secure-boot code runs.

**Exit:** verification equals the model on all byte strings for the parameter sets of SP 800-208
that the crate supports; signing equals the model and advances the state by one leaf. **Risks:**
nested borrows need source changes, and an inactive crate may not accept them.

### 10. FAEST or SDitH

**Starts when** a public Assay model exists for the version the implementation follows. The first
pull request is a report, not a proof. Known obstacles:

- **VOLE:** batch commitments over large seed trees, and matrix transposition over bytes. The
  proofs in `Assay.Vole` are about functions and fields, so each needs a byte-level form.
- **Field arithmetic:** `F_2^128` to `F_2^256`, multiplied by carry-less instructions or by
  bit-sliced portable code. Without `bv_tac` the portable code needs algebraic proofs.
  `Assay.BinaryField` supplies the target.
- **SIMD:** the fast paths are intrinsics. A theorem about the portable path covers only builds that select it.
- **Translatability:** `faest` fails today in the same way as `slh-dsa`, at a larger scale. SDitH has no Rust
  implementation, so it would have to be written, or proved in C.
- **Moving targets:** both are in NIST's third round, which NIST expects to last about two years.

**Exit:** a report that names one scheme, one implementation and one commit, with a translation
trial and a milestone list, or that recommends waiting.

## 7. Testing before proofs

Aeneas's output is executable, so each translation is tested before anyone proves
anything about it. This finds wrong external models, wrong options and bad patches cheaply.

1. **Official vectors**, with a panic or divergence counted as a failed test. Signature schemes
   go through `Assay.Kat.Acvp` (`tests/AcvpTests.lean`) or `Assay.Kat.Runner`; the hash functions
   use NIST's CAVP files.
2. **Differential runs** through `Assay.Kat.Differential`, with the compiled crate as the
   reference process and the translation as the model, on random and modified inputs
   (`scripts/check_differential.sh`, milestone 8f). A mismatch means the translation, our model of
   the Rust library, a patch or one of the compilers is wrong. The compiled crate is built by the
   stable compiler, which is not the nightly whose MIR Charon reads. The hash functions and ML-KEM
   (milestone 8h) are compared the same way.
3. **Model against translation** on the same inputs, before the equivalence proof.

The tests run the translation of the build with overflow checks; for ML-KEM they also run the
release build, as they did before its proof. A theorem says that the release build's translation
returns the same (milestones 8c and 8g), so a vector that passes on the first passes on the second.

CI runs a bounded sample on each pull request, and all the vectors once a week
(`.github/workflows/full-vectors.yml`). The differential tests run on the six fast SLH-DSA sets and
on ML-KEM on each pull request, and on all sets, with more cases, once a week
(`.github/workflows/independent-checks.yml`). A full run is recorded in the pull request that changes a
translation. Tests stay after the proof: they check the trusted parts, which no theorem covers.

Code that is proved can be swapped for its model in a test when executing it is too slow. Since
milestone 8a, `fips205` hashes with translated `libcrux` code, which runs 30 to 80 times slower than
VCVio's hash functions (one SHAKE-128f key generation takes 82 s instead of about 1 s). Most ACVP
tests therefore run the crate's generic functions with VCVio's hash functions in its `Hashers`
trait, and a sample of key-generation and verification tests runs the public functions end to end.
The output names the hash functions of every line, so a full run is not read as covering the
translated hash code.

## 8. Trusted base and assumptions

An end-to-end claim relies on all of the following.

| Item | What could be wrong | Mitigation |
|---|---|---|
| Lean's kernel and the axioms `propext`, `Classical.choice`, `Quot.sound` | A kernel bug | The axiom audit; every week nanoda, an independent checker, checks every declaration the bridge rests on (`scripts/replay_proofs.sh`) |
| Prebuilt Mathlib and Aeneas libraries | A bad binary, which `lake build` does not recheck | Pinned commits; every week Lean's kernel replays every imported declaration from the `.olean` files into a fresh environment, and nanoda checks them from an export |
| Charon and Aeneas binaries | A release that was not built from its source | Pinned by hash; every week both are built from source and must make the committed translation (`scripts/translate_from_source.sh`) |
| Charon | MIR translated wrongly | § 7 |
| Aeneas | A wrong functional translation. The method is proved on paper, the tool is not | § 7 |
| Aeneas's Rust library models, and ours in `FunsExternal.lean` | A model that differs from Rust | Definitions only; review; differential tests (§ 7) |
| The models of the x86 intrinsics (`Bridge/X86/Intrinsics.lean`) | A model that differs from the processor | Transcribed from Intel's pseudocode, importing nothing; compared with the processor on every CI run (`scripts/check_intrinsics.sh`) |
| The check for the SHA extensions (`shani::available`, not translated) | A wrong answer | The proofs hold for either answer; a wrong `true` makes the processor fault on an instruction it lacks, without changing any bytes |
| `Translated/CoreExternal.lean`, shared by the crates | The same | The same |
| The coercions of shift amounts in `Translated/LibcruxMlKem/UncheckedExternal.lean` | A shift by a different amount | Scoped to the release build of `libcrux-ml-kem`; that build passes the same tests |
| The copies of `libcrux-sha2` and `libcrux-sha3` in the fork | A copy that differs from the translated source | Checked on every pull request against the published archive and the patch (`scripts/check_vendor.sh`) |
| Source and output patches | A patch that changes behaviour | Kept small, reasoned, offered upstream; the crate's tests |
| rustc from MIR down, LLVM, linker, CPU | Miscompilation | None here |
| One MIR for two compilers | Charon uses a pinned nightly, users another rustc | Differential tests with the stable compiler (§ 7) |
| The configuration | A user enables SIMD or other features | Each theorem names its target, features and profile |
| The model | Assay's or VCVio's model differs from the standard | Official vectors; the model's own proofs |
| The hash as a random oracle | The standard heuristic | Stated in every security corollary |
| Computational assumptions | They may be false | Named in the model's theorems |

**Overflow.** Each crate is translated as `cargo build` compiles it, with overflow checks and debug
assertions, and as `cargo build --release` does, without them. The theorems are about the first, so
they exclude an overflow and a failing assertion, and `Bridge/Unchecked/` proves that the second
returns the same. A profile that turns on only one of the two kinds of check is not translated. It
runs a part of the checks of the first build, so it is covered as far as one accepts that a check
that passes has no effect. The debug assertions that `libcrux-sha3`'s source patch removes
(its header names them) are covered by that patch's argument only.

## 9. Gates

Assay's reusable workflow at the pinned commit: no warnings, no `sorry`, no `axiom`, manifest
drift, hypothesis consumption, the axiom audit, the headline freeze and the naming rule. They
cover generated code too. This repository adds the no-diff check from milestone 1, the import
layering of `Bridge/Refine` from milestone 2, and from milestone 8f the check of the fork's vendored
crates and a sample of the differential tests. The weekly `Independent checks` workflow replays the
proofs with Lean's kernel and nanoda, builds the translator from source, and runs the differential
tests in full.

**The audit stays strict.** Allowing `bv_decide` would make bit-level proofs much shorter, but
it adds Lean's compiler and a native-code check to the trusted base, and Assay's results
could no longer be quoted under one standard.

## 10. Decisions

Adam approved the plan with its recommendations on 2026-12-22:

1. **SLH-DSA target.** `fips205` stays the target, although rust-pq and rind have verified their
   own implementations.
2. **Upstream contact.** Adam forked the crate on 2026-12-22 as [swva-technologies/fips205](https://github.com/swva-technologies/fips205), so
   the changes live in a repository this project controls. They can still be offered to the
   maintainer. Nothing is sent before Adam has seen it and agreed.
3. **Native proofs.** `bv_decide` stays banned.
4. **LESS** stays unscheduled.
5. **Lean version.** Work starts on 4.36.0, where Assay, VCVio and Aeneas agree.

Still open: which scheme's model becomes public first, and when. Adam will decide. This orders
milestones 9 and 10.

## Appendix A. Sources

Read on 2026-12-22 unless noted. Web pages may have been served from a cache up to eleven weeks
older.

1. S. Ho et al., *Scaling Verification of Cryptographic Software with Aeneas, Rust, and Lean*,
   draft technical report, September 2026. <https://arxiv.org/abs/2609.15648>
2. Microsoft Research, *Verifying Rust cryptography in SymCrypt, from standards to code*,
   2026-07-13. <https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/>
   Code: <https://github.com/microsoft/SymCrypt>, branch `feature/verifiedcrypto`, `c2e575a`.
3. *SHA-3 with hax 0.4*, 2026-10-12. <https://pereq.eu/blog/sha3-hax-0-4/>
   Code: <https://github.com/cryspen/provencrypt>, `9f7380e`.
4. <https://github.com/danrobinson/rust-pq>, `456f185`, 2026-12-03.
5. <https://github.com/kixel-ai/rind>, `b46f6a5`, 2026-12-22; `proofs/docs/slhdsa.md`.
6. <https://github.com/AeneasVerif/aeneas>, `6aaefc2`, 2026-12-20, release
   `nightly-2026.12.21-6aaefc2`; pull request #1655, seen by title only.
   <https://github.com/AeneasVerif/charon>, pinned at `bea3fcc`.
   S. Ho and J. Protzenko, ICFP 2022. <https://arxiv.org/abs/2206.07185>
7. <https://github.com/cryspen/hax>, `44918ab`, 2026-12-21; release notes of `cargo-hax` 0.5.0.
8. <https://github.com/leanprover/LNSym>, `9dbef10`, 2026-11-28.
9. <https://github.com/facebookresearch/proofcert>, `554a866`, 2026-12-18.
   <https://github.com/Certora/clean>, `123f7f7`, 2026-09-08 (experimental, non-commercial licence).
10. *CompCert4Lean*. <https://arxiv.org/abs/2611.21084>; <https://github.com/fanlong/compcert4lean>,
    `0dff26a`, whose README says that proof completion is in progress.
11. <https://github.com/AeneasVerif/eurydice>, `96487a1`, 2026-12-15.
12. Found by search and judged from the listing only: <https://github.com/lambdaclass/trust-lean>,
    <https://github.com/spitters/catcrypt-compiler>, <https://github.com/gdahia/lean-jasmin>.
13. Crates: <https://github.com/integritychain/fips205> `927c39c`;
    <https://github.com/RustCrypto/signatures> `6d6cb06`; <https://github.com/RustCrypto/sponges> `b8020aa`;
    <https://github.com/cryspen/libcrux> `ba253df`; <https://github.com/ait-crypto/faest-rs> `0cc2680`;
    <https://github.com/Fraunhofer-AISEC/hbs-lms-rust> `7063cc8`;
    <https://github.com/open-quantum-safe/liboqs-rust> `53517f1`. Versions, dates and downloads from the
    crates.io API.
14. NIST, *NIST advances 9 candidates to the 3rd round*, 2026-05-14.
    <https://csrc.nist.gov/News/2026/nist-advances-9-candidates-to-the-3rd-round-of-pqc>
    Reasons, including for LESS: NIST IR 8610.
    <https://nvlpubs.nist.gov/nistpubs/ir/2026/NIST.IR.8610.pdf>
15. SDitH versions: <https://sdith.org/resources.html>
