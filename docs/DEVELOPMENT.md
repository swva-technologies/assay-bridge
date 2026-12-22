# Development

How this repository is organised and the rules for changing it. The reasons for the route,
and the order of work, are in [`PLAN.md`](PLAN.md). Items marked *planned* do not exist yet.

## 1. Pins

```
Mathlib, VCVio  →  assay  →  assay-bridge
Mathlib         →  aeneas  ↗   (planned, milestone 1)
```

- Assay is pinned at a commit in `lakefile.lean`. Lean, Mathlib and VCVio come through it.
- `lean-toolchain` equals Assay's, and `.github/workflows/lean4-build.yml` calls Assay's
  reusable workflow at the same commit as the lakefile.
- Aeneas's Lean library (*planned*) is pinned at an upstream commit whose Lean and Mathlib
  pins equal Assay's. Charon is the commit that Aeneas commit names in `charon-pin`.

To move a pin, change Assay first, then this repository's lakefile, manifest, toolchain and
workflow in one pull request. If Aeneas has no commit on Assay's toolchain, the bridge stays
on its current pins ([`PLAN.md` § 5](PLAN.md#5-toolchain-strategy)).

## 2. Layout

| Path | Content |
|---|---|
| `Bridge.lean`, `Bridge/` | Hand-written Lean. `Bridge/Implementations.lean` lists the pinned implementations as data |
| `Translated/` (*planned*) | Generated Lean, one directory per crate. Never edited by hand |
| `translation/` (*planned*) | Per crate: the pin, the translator options, and source patches with the reason for each |
| `scripts/setup_lean_env.sh` | Installs elan and Lean. Based on Assay's script; this copy also installs elan's proxies and keeps existing elan settings |
| `scripts/translate.sh` (*planned*) | Fetches the pinned tools and source, applies the patches, writes `Translated/` |
| `docs/PLAN.md` | Route, milestones, trusted base, open questions |

## 3. Gates

CI calls `assay-gates.yml`: the build without warnings, no `sorry`, no `axiom` declarations,
manifest drift, hypothesis consumption, the axiom audit, the headline statement freeze when
`scripts/HeadlineStatements.lean` exists, and the naming rule. To run them locally after
`lake build`:

```bash
A=.lake/packages/assay
$A/gates/check_no_sorry.sh Bridge
$A/gates/check_no_axiom_decls.sh Bridge
python3 $A/gates/check_manifest_drift.py
python3 $A/gates/audit_hypothesis_consumption.py Bridge
$A/gates/axiom_audit.sh Bridge
$A/gates/check_naming.sh origin/main
```

The gates apply to generated code as well. Two consequences:

- Aeneas writes `sorry` for a body it cannot translate and an `axiom` for each external
  function. Neither passes, so every translated function must be complete and every external
  function needs a definition.
- `bv_decide`, Aeneas's `bv_tac` and `native_decide` can add a native-evaluation axiom, which
  the axiom audit rejects. Prove bit identities by extensionality or with `decide +kernel`.

## 4. Rules

- Use the latest stable dependencies. If a translator forces an older pin, record it in the
  plan and ask before adopting it.
- Open each pull request against `main`, complete and tested locally. Do not stack them.
- Keep `README.md`, this file and `PLAN.md` current in the pull request that changes them.
- Follow Assay's conventions for Lean files, names and docstrings (its `CLAUDE.md`).
- State what a theorem covers wherever it is cited: the crate, the version, the functions,
  the translated configuration and the remaining assumptions.
- Name only public repositories. A crash or a divergence found in an implementation goes to
  its maintainer privately and stays out of this repository until it is disclosed.
