import QuiverMutation
import QuiverMutation.UserImpl.No
import QuiverMutation.AdjDescent.Correct
import QuiverMutation.AdjDescent.AnyClass
import QuiverMutation.AdjDescent.Wiggles
import QuiverMutation.FK.Main

/-!
# Axioms used by the reported theorems, part 3 of 3

Split of `Tests/Axioms.lean` (kept unchanged) into parts that each run in well under 90 s;
run all parts with `scripts/check_axioms.sh` from `lean/`. Every line below should print
`[propext, Classical.choice, Quot.sound]` (or a subset, or no axioms at all).
This part: `#check_no_axioms` (no `axiom` declaration in `QuiverMutation.*`, only standard axioms reachable) and the source scan (no line of a `.lean` file under `QuiverMutation/` starts with `axiom`).
-/

open QuiverMutation

open Lean Elab Command in
/-- No `axiom` declaration in a `QuiverMutation.*` module, and only Lean's standard axioms are
reachable from its constants (union over all of them, by `collectAxioms`). Same check as
`#check_no_axioms` in `Tests/Axioms.lean`, with the module test hoisted out of the loop over all
constants (looking up `env.header.moduleNames` per constant made the original take over 100 s). -/
elab "#check_no_axioms" : command => do
  let env ← getEnv
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let inQM : Array Bool := env.header.moduleNames.map (·.getRoot == `QuiverMutation)
  let mut own : Array Name := #[]
  let mut all : NameSet := {}
  let mut count := 0
  for (n, ci) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    unless inQM[idx.toNat]! do continue
    count := count + 1
    if ci matches .axiomInfo _ then own := own.push n
    for a in (← collectAxioms n) do all := all.insert a
  unless own.isEmpty do throwError "axiom declarations in QuiverMutation: {own}"
  let axs := all.toArray.qsort Name.lt
  let bad := axs.filter (!std.contains ·)
  unless bad.isEmpty do throwError "non-standard axioms reachable from QuiverMutation: {bad}"
  logInfo m!"{count} QuiverMutation constants; axioms used by any of them: {axs.toList}"

#check_no_axioms


/- No line of a source file under `QuiverMutation/` starts with `axiom` (cf.
`grep -rn '^axiom\|^\s*axiom ' QuiverMutation/`). -/
#eval show IO Unit from do
  let dir : System.FilePath := "QuiverMutation"
  unless ← dir.isDir do throw <| IO.userError "run from lean/: QuiverMutation/ not found"
  let files ← dir.walkDir
  let mut nfiles := 0
  let mut bad : Array String := #[]
  for f in files do
    if f.extension == some "lean" then
      nfiles := nfiles + 1
      for l in ← IO.FS.lines f do
        if (l.dropWhile Char.isWhitespace).startsWith "axiom" then bad := bad.push s!"{f}: {l}"
  unless bad.isEmpty do throw <| IO.userError s!"lines starting with `axiom`: {bad}"
  IO.println s!"no line starts with `axiom` in the {nfiles} files under QuiverMutation/"
