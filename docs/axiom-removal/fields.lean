import QuiverMutation
open Lean Meta Elab Command

/-- modules considered "cluster layer" -/
def clusterMods : List Name :=
  [`QuiverMutation.ClusterCat, `QuiverMutation.ClusterMut, `QuiverMutation.ClusterIndex,
   `QuiverMutation.ClusterRound, `QuiverMutation.ClusterStab, `QuiverMutation.Derived,
   `QuiverMutation.Transjective, `QuiverMutation.FuKeller, `QuiverMutation.Axioms.FuKeller,
   `QuiverMutation.FKChain, `QuiverMutation.FieldRedundancy]

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `current

partial def collect (env : Environment) (n : Name) (seen : IO.Ref NameSet) : IO Unit := do
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  unless (modOf env n).getRoot == `QuiverMutation || (modOf env n) == `current do return
  match env.find? n with
  | none => pure ()
  | some ci =>
    let mut ns := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then ns := ns ++ v.getUsedConstants
    for m in ns do collect env m seen

def directRefs (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    let ns := ci.type.getUsedConstants
    match ci.value? (allowOpaque := true) with
    | some v => ns ++ v.getUsedConstants
    | none => ns

elab "#interface " id:ident : command => do
  let env ← getEnv
  let n := id.getId
  let seen ← IO.mkRef ({} : NameSet)
  collect env n seen
  let s ← seen.get
  -- fields
  let structs := [`QuiverMutation.DerivedModel, `QuiverMutation.DerivedModel.ClusterModel,
    `QuiverMutation.DerivedModel.IndexData]
  let mut out : Array String := #[]
  for st in structs do
    if let some info := getStructureInfo? env st then
      for f in info.fieldNames do
        if s.contains (st ++ f) then out := out.push s!"{st.componentsRev.head!}.{f}"
  -- interface: cluster-layer constants referenced directly from non-cluster-layer constants
  let mut iface : NameSet := {}
  for c in s.toList do
    let mc := modOf env c
    if mc.getRoot == `QuiverMutation && !(clusterMods.contains mc) then
      for d in directRefs env c do
        let md := modOf env d
        if clusterMods.contains md && !(d.isInternal) then
          iface := iface.insert d
  let axs := s.toList.filter fun c => match env.find? c with
    | some (.axiomInfo _) => true | _ => false
  logInfo m!"{n}\n  axioms: {axs}\n  fields: {out}\n  interface: {iface.toList}"

#interface QuiverMutation.theoremB'
#interface QuiverMutation.tauShift
#interface QuiverMutation.select_pass'
#interface QuiverMutation.select_unique'
#interface QuiverMutation.select_pass_minus'
#interface QuiverMutation.select_unique_minus'
#interface QuiverMutation.select_exists'
#interface QuiverMutation.perronNO'
#interface QuiverMutation.select_exists_minus'
#interface QuiverMutation.perronNO_minus'
#interface QuiverMutation.chain
