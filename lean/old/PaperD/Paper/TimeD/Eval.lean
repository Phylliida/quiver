import QuiverMutation.Paper.TimeD.Defs
import QuiverMutation.Paper.Descent.Example

/-!
# Evaluating the costed descent (sanity check, not a proof)

`descentC` is computable. On Example 5.3 (`U = U_m`, `w = (1, -(4m+5), 4m+1)`) it outputs `W_m`
(`descentC (Um 1) (wm 1)` gives the rows `[0, -2, 1], [1, -2, 0], [2, -3, 0]` of `W₁`), `descentVC` gives
`V = W_mᵀ U_m W_m`, and the cap `5` abandons the run for `m = 2` (initial contact `2m + 2 = 6`).
-/

namespace QuiverMutation.Paper

#eval (descentC (Um 1) (wm 1)).val.map
  (fun W => (List.finRange 3).map fun i => (List.finRange 3).map fun j => W i j)
#eval ((descentC (Um 1) (wm 1)).cost, (descentC (Um 5) (wm 5)).cost)
#eval (descentVC (Um 2) (wm 2)).val.map
  (fun p => (List.finRange 3).map fun i => (List.finRange 3).map fun j => p.2 i j)
#eval ((descentCapC (Um 2) (wm 2) 5).val.isSome, (descentCapC (Um 2) (wm 2) 1000).val.isSome)

end QuiverMutation.Paper
