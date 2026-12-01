import QuiverMutation.KLR.Explicit.Datum
open Undecidability Undecidability.Explicit Turing
attribute [local instance high] instOTE
def kind {Γ Λ σ : Type} : TM1.Stmt Γ Λ σ → Nat
  | .move _ _ => 0 | .write _ _ => 1 | .load _ _ => 2 | .branch _ _ _ => 3 | .goto _ => 4 | .halt => 5
def allStmts : List (TM1.Stmt FixedMachine.TapeSymbol FixedMachine.OneTapeState (Option FixedMachine.Symbol)) :=
  (Exec.S₁L Exec.univCodeE).flatMap fun l => Exec.stmts₁L (FixedMachine.oneTapeProgram l)
#eval let ks := allStmts.map kind
  (ks.length, (List.range 6).map fun i => ks.count i)
#eval (List.range 2048).map (fun m => Exec.encΓ (Exec.decΓ m)) |>.take 40
#eval ((List.range 2048).filter fun m => Exec.encΓ (Exec.decΓ m) = m).length
