import QuiverMutation.WordProblem.Presentation

open WordProblem

#print axioms isTrivial_commWord
#print axioms ψ_injective
#print axioms isTrivial_iff_evalW
#print axioms χ_comp_ψ
#print axioms relators_hold
#check @isTrivial_commWord
#check @presRels

-- computability of presRels on a toy machine
def toyMM : ModMachine where
  M := 2
  δ a b := if a = 1 ∧ b = 1 then some (3, .right) else none
  M_pos := by decide
  δ00 := by decide

#eval toyMM.quads
#eval (presRels toyMM).length   -- 1 + 3*1 + 1 + 1 = 6
#eval presRels toyMM
