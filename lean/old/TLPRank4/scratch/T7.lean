import QuiverMutation.TLPRank4.Decide
open QuiverMutation QuiverMutation.TLP
def P3 : Mat 3 := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
-- identity order (0,1,2): TLP; reversed order (2,1,0): not linearly proper
#eval tlpRank4Test P3 (Equiv.refl _)
#eval tlpRank4Test P3 (Equiv.swap 0 2)
-- directed triangle 0→1→2→0 weights 2: any tearing of the cyclic order is TLP
def T3 : Mat 3 := !![0, 2, -2; -2, 0, 2; 2, -2, 0]
#eval tlpRank4Test T3 (Equiv.refl _)
-- a 4-vertex path a→b weight 3 plus pendant arrows
def Q4 : Mat 4 := !![0, 3, 0, 0; -3, 0, 2, 0; 0, -2, 0, 1; 0, 0, -1, 0]
#eval tlpRank4Test Q4 (Equiv.refl _)
#eval tlpRank4Test Q4 (Equiv.swap 0 3)
