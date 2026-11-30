import QuiverMutation.Tang.InstanceS2
#print axioms Tang.NTTof_eq
#print axioms Tang.eTTg
#print axioms Tang.quiverOfS2
#print axioms Tang.quiverOfS2_skew
#print axioms Tang.isTrivial_iff_mutEquivS2
open Tang
-- main block (indices < 24) agrees with the earlier instances; last 6 indices are the anchors
#eval (quiverOfS2 ([] : List (WordProblem.Word 1)) (XT _)) ⟨0, by decide⟩ ⟨4, by decide⟩
-- anchor (true,0) = index 256 (= 24 + 216 + 16), (true,1) = 257: weight 4Q; frozen marker 240 to anchor 256: 4 p_f Q
#eval [(256, 257), (257, 256), (240, 256), (240, 259), (241, 256)].map fun (i, j) =>
  if h : i < 262 ∧ j < 262 then (quiverOfS2 ([] : List (WordProblem.Word 1)) (XT _)) ⟨i, h.1⟩ ⟨j, h.2⟩
  else 0
#eval (QT ([] : List (WordProblem.Word 1)), pT ([] : List (WordProblem.Word 1)) (Sum.inl (⟨0, by decide⟩, false)))
