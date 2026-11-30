import QuiverMutation.Tang.InstancePair
open Tang
def r0 : List (WordProblem.Word 1) := []
#print axioms Tang.isTrivial_iff_mutEquivP
#print axioms Tang.quiverOfP_skew
-- main block (0,4), first slim gadget vertex 24 to its marker 240, triangle weight at frozen 240
#eval (NTS r0, quiverOfP r0 (XT r0) ⟨0, by decide⟩ ⟨4, by decide⟩, quiverOfS r0 (XT r0) ⟨0, by decide⟩ ⟨4, by decide⟩,
  quiverOfP r0 (XT r0) ⟨24, by decide⟩ ⟨240, by decide⟩, quiverOfS r0 (XT r0) ⟨24, by decide⟩ ⟨240, by decide⟩)
#eval ((List.finRange (NTS r0)).map fun j => (quiverOfP r0 (XT r0) ⟨0, by decide⟩ j)).filter (· ≠ 0)
