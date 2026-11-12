import QuiverMutation.Decide
open QuiverMutation
-- `certSearch` is an ordinary program; a tiny box suffices for these rank-2 quivers.
#eval certSearch 1 (!![0, 1; -1, 0] : Mat 2)   -- acyclic: true
#eval certSearch 1 (!![0, -1; 1, 0] : Mat 2)   -- acyclic (other orientation): true
#eval certSearch 1 (!![0, 3; 1, 0] : Mat 2)    -- not skew: false
