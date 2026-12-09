import QuiverMutation.PAIndepStair.StairSem
namespace PAIndepStair
open Turing
theorem opening_test (R : LB) : Go (C 0 bl ((R.cons 0).cons 0)) (C 22 ((bl.cons 0).cons 1) R) 0 := by
  stp; stp; stp; stp; stp; stp; stp; stp; stp; stp
  simp only [bl_cons]
  exact Go.refl _
end PAIndepStair
