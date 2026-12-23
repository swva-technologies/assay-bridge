import Bridge.X86.Intrinsics
import Std.Data.HashMap

/-!
# The x86 intrinsic models against the processor

Reads the calls that `tests/intrinsics` made on the processor, one per line
(`name imm8 operands... result`, registers and words in hexadecimal), and checks that the
functions of `Bridge.X86.Intrinsics` give the same results. `scripts/check_intrinsics.sh` runs
both.

Usage: `lake exe intrinsic_tests FILE`.
-/

open Bridge.X86

/-- A hexadecimal number. -/
def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc c => do
    let n ← acc
    let d ← if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    pure (16 * n + d)) (if s.isEmpty then none else some 0)

/-- A register: 32 hexadecimal digits. -/
def parseReg (s : String) : Option M128 :=
  if s.length = 32 then (parseHex s).map (BitVec.ofNat 128) else none

/-- A word: 8 hexadecimal digits. -/
def parseWord (s : String) : Option (BitVec 32) :=
  if s.length = 8 then (parseHex s).map (BitVec.ofNat 32) else none

/-- Whether the model gives the processor's result on one line; `none` if the line is malformed.
-/
def checkLine (line : String) : Option Bool := do
  match line.splitOn " " with
  | ["set_epi32", "0", e3, e2, e1, e0, r] =>
    pure (setEpi32 (← parseWord e3) (← parseWord e2) (← parseWord e1) (← parseWord e0) =
      (← parseReg r))
  | ["add_epi32", "0", a, b, r] =>
    pure (addEpi32 (← parseReg a) (← parseReg b) = (← parseReg r))
  | ["sha256msg1", "0", a, b, r] =>
    pure (sha256msg1 (← parseReg a) (← parseReg b) = (← parseReg r))
  | ["sha256msg2", "0", a, b, r] =>
    pure (sha256msg2 (← parseReg a) (← parseReg b) = (← parseReg r))
  | ["sha256rnds2", "0", a, b, k, r] =>
    pure (sha256rnds2 (← parseReg a) (← parseReg b) (← parseReg k) = (← parseReg r))
  | ["shuffle_epi32", imm, a, r] =>
    pure (shuffleEpi32 (← parseReg a) (BitVec.ofNat 8 (← imm.toNat?)) = (← parseReg r))
  | ["alignr_epi8", imm, a, b, r] =>
    pure (alignrEpi8 (← parseReg a) (← parseReg b) (BitVec.ofNat 8 (← imm.toNat?)) =
      (← parseReg r))
  | ["extract_epi32", imm, a, r] =>
    pure (extractEpi32 (← parseReg a) (BitVec.ofNat 8 (← imm.toNat?)) = (← parseWord r))
  | _ => none

/-- Check every line of the file; fail on the first malformed or differing one. -/
def main (args : List String) : IO UInt32 := do
  let [file] := args | do
    IO.eprintln "usage: intrinsic_tests FILE"
    return 2
  let lines := (← IO.FS.lines file).filter fun l => !l.isEmpty && !l.startsWith "#"
  if lines.isEmpty then
    IO.eprintln s!"{file} has no calls"
    return 1
  let mut counts : Std.HashMap String Nat := {}
  for line in lines do
    match checkLine line with
    | some true =>
      let name := (line.splitOn " ").headD ""
      counts := counts.insert name (counts.getD name 0 + 1)
    | some false =>
      IO.eprintln s!"the model differs from the processor: {line}"
      return 1
    | none =>
      IO.eprintln s!"malformed line: {line}"
      return 1
  for (name, n) in counts.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    IO.println s!"{name}: {n} calls match"
  IO.println s!"all {lines.size} calls match the model"
  return 0
