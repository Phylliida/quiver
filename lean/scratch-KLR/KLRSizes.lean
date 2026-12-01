import QuiverMutation.Tang.InstanceSC2
import QuiverMutation.Tang.InstanceM
import QuiverMutation.WordProblem.TwoGen
/-! Scratch transcription (assessment only) of the Kegel–Li–Ren `3/9` host presentation
(`GroupUndecidability/Host/Presentation.lean`, `presentation F E P`), parametric in the standing datum. -/
open Tang WordProblem

namespace KLR
abbrev W := Word 3
def g (i : Fin 3) : W := [(i, true)]
def inv (w : W) : W := (w.map fun x => (x.1, !x.2)).reverse
def pow (w : W) (n : ℕ) : W := (List.replicate n w).flatten
def rel (u v : W) : W := u ++ inv v
def comm (u v : W) : W := inv u ++ inv v ++ u ++ v
def D := g 0
def S := g 1
def Z := g 2
def tW : W := inv Z ++ D ++ Z
def cW : W := inv Z ++ tW ++ Z
def yW : W := inv Z ++ cW ++ Z
def eW : W := inv yW ++ inv D ++ yW
def kW : W := inv yW ++ tW ++ yW
def s2W : W := inv yW ++ inv S ++ yW
def pos (q : List (Fin 2)) : W := q.flatMap fun i => if i = 0 then S else s2W
/-- the synchronizing code `η(x) = s₁s₂²s₁`, `η(y) = s₁s₂³s₁` -/
def eta (q : List (Fin 2)) : List (Fin 2) := q.flatMap fun i => if i = 0 then [0,1,1,0] else [0,1,1,1,0]
def simRel (F E : Fin 3 → List (Fin 2)) (i : Fin 3) : W :=
  rel (inv cW ++ pow D (i.val+1) ++ pos (F i) ++ pow eW (i.val+1) ++ cW)
      (pow D (i.val+1) ++ pos (E i) ++ pow eW (i.val+1))
/-- The nine relators of `presentation F E P` (unreduced, as in the Lean source). -/
def rels (F E : Fin 3 → List (Fin 2)) (P : List (Fin 2)) : List W :=
  [ rel (inv S ++ pow D 4 ++ S) D,
    rel (inv S ++ eW ++ S) (pow eW 4),
    comm S cW,
    simRel F E 0, simRel F E 1, simRel F E 2,
    comm D tW,
    comm (inv (pos P) ++ tW ++ pos P) kW,
    rel (inv yW ++ eW ++ yW) D ]
/-- The datum with Matiyasevich's two known rules; `U₃, V₃, P₀` unknown (placeholders). -/
def Fd (U₃ : List (Fin 2)) : Fin 3 → List (Fin 2) := ![eta [0,0,1,0,1], eta [0,0,1,1], eta U₃]
def Ed (V₃ : List (Fin 2)) : Fin 3 → List (Fin 2) := ![eta [1,0,0], eta [1,0,0], eta V₃]
def demo : List W := rels (Fd [0,1]) (Ed [1,0]) (eta [0,1])
end KLR

#eval KLR.demo.length
#eval KLR.demo.map List.length
#eval (NSC2 KLR.demo, NSC2 (twoGenRels KLR.demo), NSC1 KLR.demo, NSC1 (twoGenRels KLR.demo))
#eval (NM KLR.demo, NM (twoGenRels KLR.demo), NTT KLR.demo, NTT (twoGenRels KLR.demo))
#eval (mTP KLR.demo, mTP (twoGenRels KLR.demo))
#eval (twoGenRels KLR.demo).map List.length
