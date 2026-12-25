import Lean
import LeanExport.Basic

/-!
# Export of the bridge's declarations for an independent checker

Writes, in Lean's NDJSON export format (the toolchain's `lean4export`), every declaration of the
modules under the given roots and every declaration they depend on, down to Lean's prelude: the
input of an external type checker such as `nanoda_bin`, which shares no code with Lean's kernel.
The roots must be built.

Declarations whose definitions are unsafe or partial are left out: the kernel does not check
their bodies, and no safe declaration can depend on them.

Usage: `lake env lean --run scripts/ExportDeclarations.lean Bridge Translated > export.ndjson`.
-/

open Lean

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let roots := args.map String.toName
  if roots.isEmpty then
    IO.eprintln "usage: lake env lean --run scripts/ExportDeclarations.lean ROOT..."
    return 2
  let env ← importModules (roots.toArray.map ({ module := · })) {}
  let mut names := #[]
  for (name, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless roots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!) do continue
    let skip : Bool := match ci with
      | .defnInfo d => d.safety != .safe
      | _ => ci.isUnsafe
    unless skip do names := names.push name
  if names.isEmpty then
    IO.eprintln s!"no declarations under {args}"
    return 1
  IO.eprintln s!"exporting {names.size} declarations of {args} and their dependencies"
  LeanExport.dumpEnv env (some (names.qsort Name.lt).toList)
  return 0
