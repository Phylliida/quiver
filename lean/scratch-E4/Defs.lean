import QuiverMutation.Exec.UnivCode

open Turing PartrecToTM2 ToPartrec

namespace E4Scratch

def optΓL : List (Option Γ') := [none, some .consₗ, some .cons, some .bit0, some .bit1]

def trStmts₁L : Λ' → List Λ'
  | Q@(Λ'.move _ _ _ q) => Q :: trStmts₁L q
  | Q@(Λ'.push _ _ q) => Q :: trStmts₁L q
  | Q@(Λ'.read q) => Q :: (trStmts₁L (q none) ++ trStmts₁L (q (some .consₗ)) ++
      trStmts₁L (q (some .cons)) ++ trStmts₁L (q (some .bit0)) ++ trStmts₁L (q (some .bit1)))
  | Q@(Λ'.clear _ _ q) => Q :: trStmts₁L q
  | Q@(Λ'.copy q) => Q :: trStmts₁L q
  | Q@(Λ'.succ q) => Q :: unrev q :: trStmts₁L q
  | Q@(Λ'.pred q₁ q₂) => Q :: (trStmts₁L q₁ ++ unrev q₂ :: trStmts₁L q₂)
  | Q@(Λ'.ret _) => [Q]

def codeSupp'L : Code → Cont' → List Λ'
  | c@Code.zero', k => trStmts₁L (trNormal c k)
  | c@Code.succ, k => trStmts₁L (trNormal c k)
  | c@Code.tail, k => trStmts₁L (trNormal c k)
  | c@(Code.cons f fs), k =>
    trStmts₁L (trNormal c k) ++
      (codeSupp'L f (Cont'.cons₁ fs k) ++
        (trStmts₁L
            (move₂ (fun _ => false) K'.main K'.aux <|
              move₂ (fun s => s = Γ'.consₗ) K'.stack K'.main <|
                move₂ (fun _ => false) K'.aux K'.stack <| trNormal fs (Cont'.cons₂ k)) ++
          (codeSupp'L fs (Cont'.cons₂ k) ++ trStmts₁L (head K'.stack <| Λ'.ret k))))
  | c@(Code.comp f g), k =>
    trStmts₁L (trNormal c k) ++
      (codeSupp'L g (Cont'.comp f k) ++ (trStmts₁L (trNormal f k) ++ codeSupp'L f k))
  | c@(Code.case f g), k => trStmts₁L (trNormal c k) ++ (codeSupp'L f k ++ codeSupp'L g k)
  | c@(Code.fix f), k =>
    trStmts₁L (trNormal c k) ++
      (codeSupp'L f (Cont'.fix f k) ++
        (trStmts₁L (Λ'.clear natEnd K'.main <| trNormal f (Cont'.fix f k)) ++ [Λ'.ret k]))

abbrev Γ₂ : K' → Type := fun _ => Γ'
abbrev L1 := TM2to1.Λ' K' Γ₂ Λ' (Option Γ')
abbrev G1 := TM2to1.Γ' K' Γ₂
abbrev S1 := TM1.Stmt G1 L1 (Option Γ')

def trStmts₁L₂ : TM2.Stmt Γ₂ Λ' (Option Γ') → List L1
  | .push k f q => .go k (.push f) q :: .ret q :: trStmts₁L₂ q
  | .peek k f q => .go k (.peek f) q :: .ret q :: trStmts₁L₂ q
  | .pop k f q => .go k (.pop f) q :: .ret q :: trStmts₁L₂ q
  | .load _ q => trStmts₁L₂ q
  | .branch _ q₁ q₂ => trStmts₁L₂ q₁ ++ trStmts₁L₂ q₂
  | _ => []

def stmts₁L : S1 → List S1
  | Q@(.move _ q) => Q :: stmts₁L q
  | Q@(.write _ q) => Q :: stmts₁L q
  | Q@(.load _ q) => Q :: stmts₁L q
  | Q@(.branch _ q₁ q₂) => Q :: (stmts₁L q₁ ++ stmts₁L q₂)
  | Q => [Q]

def counts (c : Code) : ℕ × ℕ × ℕ × ℕ :=
  let S2 := codeSupp'L c Cont'.halt
  let T1 : List L1 := S2.flatMap fun l => (TM2to1.Λ'.normal l :: trStmts₁L₂ (PartrecToTM2.tr l))
  let St : List S1 := T1.flatMap fun l => stmts₁L (TM2to1.tr PartrecToTM2.tr l)
  (Exec.csize c, S2.length, T1.length, St.length)

#eval counts Code.id
#eval (Exec.csize Code.id, (codeSupp Code.id Cont'.halt).card)
#eval counts Exec.addC
#eval (Exec.csize Exec.addC, (codeSupp Exec.addC Cont'.halt).card)
#eval counts Exec.pairC
#eval (Exec.csize Exec.pairC, (codeSupp Exec.pairC Cont'.halt).card)
end E4Scratch
