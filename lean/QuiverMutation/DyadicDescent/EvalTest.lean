import QuiverMutation.DyadicDescent.Spec

/-! Sanity `#eval`s of `reduceD` on the regression tests of `test_mutation_acyclic_dyadic.py`. -/

namespace QuiverMutation.DyadicDescent

def showOutcome {n : ℕ} : Outcome n → String
  | .ok V => toString ((List.finRange n).map fun a => (List.finRange n).map fun b => V a b)
  | .more => "more"
  | .obstruct => "obstruct"

-- test_close_double_edge with k = 2^64: expect [[1,0,-2],[0,1,-2],[0,0,1]]
#eval showOutcome (reduceD (n := 3) !![1, -(2^64)-2, 2^64; 0, 1, -2; 0, 0, 1] ![1, 2^64+3, -(2^64)-1] 0)
-- test_flip_then_restart: expect [[1,-3],[0,1]]
#eval showOutcome (reduceD (n := 2) !![1, 3; 0, 1] ![4, 11] 0)
-- test_orthogonal_swap: expect [[1,0,0],[0,1,-1],[0,0,1]]
#eval showOutcome (reduceD (n := 3) !![1, 0, 1; 0, 1, 0; 0, 0, 1] ![1, 3, 3] 0)
-- note example: U = [[1,-12,10],[0,1,-2],[0,0,1]], w = (1,13,-11): expect [[1,0,-2],[0,1,-2],[0,0,1]]
#eval showOutcome (reduceD (n := 3) !![1, -12, 10; 0, 1, -2; 0, 0, 1] ![1, 13, -11] 0)

end QuiverMutation.DyadicDescent
