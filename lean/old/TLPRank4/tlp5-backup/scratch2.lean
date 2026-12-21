import QuiverMutation.TLPRank4.TwoIndex
open QuiverMutation QuiverMutation.TLP
def P3 : Mat 3 := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
#eval twoIndexOK P3 1 0 2
-- a cut path 0 → 1 → 2 with order 2,0,1 (successive cuts impossible? check)
#eval twoIndexOK P3 (Equiv.swap 0 2) 0 2
