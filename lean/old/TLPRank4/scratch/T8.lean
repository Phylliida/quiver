import QuiverMutation.TLPRank4.Decide
open QuiverMutation QuiverMutation.TLP
-- B_2 = D(2; (2,4), (3,5)) on x=0, a=1, b=2, y=3: a→b 2, b→x 3, x→a 2, b→y 5, y→a 4
def Bm : Mat 4 := !![0, 2, -3, 0; -2, 0, 2, -4; 3, -2, 0, 5; 0, 4, -5, 0]
#eval tlpRank4Test Bm (Equiv.refl _)
-- B_5
def Bm5 : Mat 4 := !![0, 5, -6, 0; -5, 0, 2, -7; 6, -2, 0, 8; 0, 7, -8, 0]
#eval tlpRank4Test Bm5 (Equiv.refl _)
