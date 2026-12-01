import QuiverMutation.KLR.Explicit.Datum
open Undecidability Undecidability.Explicit Turing
attribute [local instance high] instOTE
abbrev G1 := FixedMachine.TapeSymbol
abbrev L1 := FixedMachine.OneTapeState
abbrev V1 := Option FixedMachine.Symbol
def allStmts : List (TM1.Stmt G1 L1 V1) :=
  (Exec.S₁L Exec.univCodeE).flatMap fun l => Exec.stmts₁L (FixedMachine.oneTapeProgram l)
/-- class id of each of the 2048 codes -/
def classIds {β : Type} [DecidableEq β] (sig : G1 → β) : List Nat :=
  let sigs := (List.range 2048).map fun m => sig (Exec.decΓ m)
  let uniq := sigs.dedup
  sigs.map fun s => uniq.idxOf s
/-- distinct binary statements of one read tree: branch nodes, move-right nodes, 12 per leaf class -/
def treeCount (ids : List Nat) : Nat :=
  let arr := ids.toArray
  let D : Nat → Nat := fun j =>
    (((List.range (2 ^ j)).map fun low =>
      (List.range (2 ^ (11 - j))).map fun h => arr.getD (low + 2 ^ j * h) 0).dedup).length
  let Ds := (List.range 12).map D
  (Ds.take 11).sum + (Ds.drop 1).sum + 11 * Ds.getLastD 0
def nodeCount : TM1.Stmt G1 L1 V1 → Nat
  | .move _ _ => 11
  | .halt => 1
  | .write f _ => treeCount (classIds fun x => Exec.optΓL.map fun s => Exec.encΓ (f x s))
  | .load f _ => treeCount (classIds fun x => Exec.optΓL.map fun s => Exec.optΓL.idxOf (f x s))
  | .branch p _ _ => treeCount (classIds fun x => Exec.optΓL.map fun s => p x s)
  | .goto l => treeCount (classIds fun x => Exec.optΓL.map fun s => l x s)
def kind : TM1.Stmt G1 L1 V1 → Nat
  | .move _ _ => 0 | .write _ _ => 1 | .load _ _ => 2 | .branch _ _ _ => 3 | .goto _ => 4 | .halt => 5
def sample (k : Nat) : List (TM1.Stmt G1 L1 V1) :=
  (allStmts.zipIdx.filter fun p => p.2 % k == 0).map Prod.fst
#eval
  let s := (sample 400).map fun q => (kind q, nodeCount q)
  (List.range 6).map fun i =>
    let l := (s.filter fun p => p.1 == i).map Prod.snd
    (i, l.length, l.sum, l.foldl max 0, l.foldl min 1000000)
