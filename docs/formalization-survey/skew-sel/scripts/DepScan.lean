import QuiverMutation.SelectStage
/-! Declaration-level dependency scan for `select_stage` (SKEWSEL scratch; not part of the build).
Run from `lean/`: `lake env lean ../docs/formalization-survey/skew-sel/scripts/DepScan.lean > ...` -/
open Lean Elab Command

partial def closureOf (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        for m in ci.getUsedConstantsAsSet do
          if !seen.contains m then stack := m :: stack
  return seen

def scan (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let cl := closureOf env [root]
  for n in cl.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`QuiverMutation).isPrefixOf mod do continue
    let rng? ← liftCoreM (findDeclarationRanges? n)
    let (l0, l1) := match rng? with
      | some r => (r.range.pos.line, r.range.endPos.line)
      | none => (0, 0)
    if l1 == 0 then continue
    let sk := match env.find? n with
      | some ci => if ci.type.getUsedConstants.contains `QuiverMutation.IsSkew then "S" else "-"
      | none => "-"
    IO.println s!"{mod} {l0} {l1} {sk} {n}"

#eval scan `QuiverMutation.select_stage
