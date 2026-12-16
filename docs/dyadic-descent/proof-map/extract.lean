-- The wrapper prepends imports for the captured Plane modules.
open Lean Elab Command
namespace MapSnapshot
private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "primitive"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
private def origin (env : Environment) (name : Name) : Name := Id.run do
  let some i := env.getModuleIdxFor? name | return `_kernel
  return env.header.moduleNames[i.toNat]!
private def record (env : Environment) (h : IO.FS.Handle) (ci : ConstantInfo) (localDecl : Bool) : MetaM Unit := do
  let n := ci.name
  let m := origin env n
  let r ← findDeclarationRanges? n
  let l := r.map (fun x => #[x.range.pos.line, x.range.endPos.line, x.selectionRange.pos.line, x.range.pos.column, x.range.endPos.column])
  let deps := if localDecl then ci.getUsedConstantsAsSet.toList.map (·.toString) else []
  let sign := if localDecl then ci.type.getUsedConstants.toList.map (·.toString) else []
  let type ← try
    let f ← Meta.ppExpr ci.type
    pure (f.pretty 105)
    catch _ => pure (toString ci.type)
  h.putStrLn (Json.compress (Json.arr #[toJson n.toString, toJson m.toString, toJson (kind ci), toJson l, toJson deps, toJson sign, toJson type, toJson localDecl]))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
set_option pp.proofs false in
run_cmd liftTermElabM do
  let env ← getEnv
  let path := (← IO.getEnv "SNAPDIR").get!
  let h ← IO.FS.Handle.mk (path ++ "/decls.jsonl") .write
  let mut ext : NameSet := {}
  let mut seen : NameSet := {}
  let mods ← IO.FS.Handle.mk (path ++ "/mods.txt") .write
  for (m,d) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `QuiverMutation then
      mods.putStrLn m.toString
      for c in d.constants do
        if seen.contains c.name then continue
        seen := seen.insert c.name
        let some c := env.find? c.name | throwError "not in environment: {c.name}"
        record env h c true
        for name in c.getUsedConstantsAsSet do
          if (origin env name).getRoot != `QuiverMutation then ext := ext.insert name
  h.flush
  mods.flush
  IO.println s!"project declarations done; {ext.toList.length} external leaves"
  for name in ext do
    let some ci := env.find? name | throwError "unresolved dependency {name}"
    record env h ci false
  h.flush
end MapSnapshot
