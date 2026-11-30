import Mathlib
open Turing ToPartrec PartrecToTM2

def csize : Code → ℕ
  | .zero' | .succ | .tail => 1
  | .cons f g | .comp f g | .case f g => csize f + csize g + 1
  | .fix f => csize f + 1

abbrev Γ₂ : K' → Type := fun _ => Γ'
abbrev L1 := TM2to1.Λ' K' Γ₂ Λ' (Option Γ')
abbrev G1 := TM2to1.Γ' K' Γ₂
abbrev S1 := TM1.Stmt G1 L1 (Option Γ')

def trStmts₁L : TM2.Stmt Γ₂ Λ' (Option Γ') → List L1
  | .push k f q => .go k (.push f) q :: .ret q :: trStmts₁L q
  | .peek k f q => .go k (.peek f) q :: .ret q :: trStmts₁L q
  | .pop k f q => .go k (.pop f) q :: .ret q :: trStmts₁L q
  | .load _ q => trStmts₁L q
  | .branch _ q₁ q₂ => trStmts₁L q₁ ++ trStmts₁L q₂
  | _ => []

def stmts₁L : S1 → List S1
  | Q@(.move _ q) => Q :: stmts₁L q
  | Q@(.write _ q) => Q :: stmts₁L q
  | Q@(.load _ q) => Q :: stmts₁L q
  | Q@(.branch _ q₁ q₂) => Q :: (stmts₁L q₁ ++ stmts₁L q₂)
  | Q => [Q]

def counts (c : Code) : ℕ × ℕ × ℕ × ℕ :=
  let S2 := (codeSupp c Cont'.halt).val
  let T1 : Multiset L1 := S2.bind fun l => ((TM2to1.Λ'.normal l :: trStmts₁L (PartrecToTM2.tr l) : List L1) : Multiset L1)
  let St : Multiset S1 := T1.bind fun l => ((stmts₁L (TM2to1.tr PartrecToTM2.tr l)) : Multiset S1)
  (csize c, Multiset.card S2, Multiset.card T1, Multiset.card St)

def addC : Code := Code.prec Code.id (Code.comp Code.succ (Code.comp Code.head (Code.comp Code.tail Code.tail)))
def mulC : Code := Code.prec Code.zero (Code.comp addC (Code.cons (Code.comp Code.head (Code.comp Code.tail Code.tail)) (Code.comp Code.head Code.tail)))
def bigC : ℕ → Code
  | 0 => mulC
  | n + 1 => Code.comp (bigC n) (Code.cons mulC Code.tail)

#eval counts (bigC 5)
#eval counts (bigC 11)
