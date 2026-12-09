import QuiverMutation.E2E.A_XN6
import QuiverMutation.DecideFinal
/-! Declaration-level dependency scan (SKEW agent, scratch; not part of the build).
Run from `lean/`: `lake env lean ../docs/formalization-survey/skew/scripts/DepScan.lean`.
For a root constant, computes the transitive closure of used constants and, per QuiverMutation module,
the number of declarations and their source lines (declaration ranges). -/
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
  let mut perMod : Std.HashMap Name (Nat × Nat) := {}
  let mut skewDecls : Nat := 0
  for n in cl.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`QuiverMutation).isPrefixOf mod do continue
    let rng? ← liftCoreM (findDeclarationRanges? n)
    let lines := match rng? with
      | some r => r.range.endPos.line - r.range.pos.line + 1
      | none => 0
    if lines == 0 then continue
    let (c, l) := perMod.getD mod (0, 0)
    perMod := perMod.insert mod (c + 1, l + lines)
    -- does the declaration's type mention IsSkew?
    match env.find? n with
    | some ci => if ci.type.getUsedConstants.contains `QuiverMutation.IsSkew then skewDecls := skewDecls + 1
    | none => pure ()
  let arr := perMod.toArray.qsort (fun a b => a.2.2 > b.2.2)
  let tot := arr.foldl (fun s x => s + x.2.2) 0
  let totc := arr.foldl (fun s x => s + x.2.1) 0
  IO.println s!"ROOT {root}: {arr.size} modules, {totc} decls, {tot} lines, {skewDecls} decls with IsSkew in type"
  for (m, c, l) in arr do
    IO.println s!"{l} {c} {m}"

#eval scan `QuiverMutation.mutationAcyclic_in_P
#eval scan `QuiverMutation.mutationAcyclic_in_P_N6X
