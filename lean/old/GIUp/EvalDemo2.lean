import QuiverMutation.GIUp.Final2
/-! Scratch: computability of the GIUP2 reductions (not part of the build). -/
open QuiverMutation GIUp
def A2 : Mat 2 := !![0, 1; -1, 0]
-- gadget: number of vertices and edges of the gadget graph of A2 (s = 2)
#eval (gN 2 2, (List.finRange (gN 2 2)).foldl (fun acc i => acc + (List.finRange (gN 2 2)).foldl (fun a j => a + (gadMat A2 2 i j).toNat) 0) 0 / 2)
-- lower bound: triangle vs path on 3 vertices
def tri : Mat 3 := !![0, 1, 1; 1, 0, 1; 1, 1, 0]
def path3 : Mat 3 := !![0, 1, 0; 1, 0, 1; 0, 1, 0]
#eval (giToMeq tri tri).1        -- 7 + 21 - ... quiver size
#eval (giToMeq tri path3).1      -- edge counts differ -> 2
#eval (edgesOf (join4 tri)).length
