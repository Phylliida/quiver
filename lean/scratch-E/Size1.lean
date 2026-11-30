import Mathlib
open Turing ToPartrec PartrecToTM2

def csize : Code → ℕ
  | .zero' | .succ | .tail => 1
  | .cons f g | .comp f g | .case f g => csize f + csize g + 1
  | .fix f => csize f + 1

def addC : Code := Code.prec Code.id (Code.comp Code.succ (Code.comp Code.head (Code.comp Code.tail Code.tail)))
def mulC : Code := Code.prec Code.zero (Code.comp addC (Code.cons (Code.comp Code.head (Code.comp Code.tail Code.tail)) (Code.comp Code.head Code.tail)))

#eval (csize Code.id, (codeSupp Code.id Cont'.halt).card)
#eval (csize addC, (codeSupp addC Cont'.halt).card)
#eval (csize mulC, (codeSupp mulC Cont'.halt).card)
#eval (csize (Code.rfind mulC), (codeSupp (Code.rfind mulC) Cont'.halt).card)
