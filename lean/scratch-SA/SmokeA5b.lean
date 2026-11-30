import QuiverMutation.Tang.InstanceS
open Tang
-- index 24: first slim gadget vertex (pair (marker (0,false), data (0,0)), vertex 0);
-- 25: vertex 1 of the same gadget; 240: marker (0,false); 252: data row (0,0)
#eval [(24, 25), (24, 240), (24, 252), (240, 24), (252, 24), (24, 241)].map fun (i, j) =>
  if h : i < 352 ∧ j < 352 then (quiverOfS ([] : List (WordProblem.Word 1)) (XT _)) ⟨i, h.1⟩ ⟨j, h.2⟩
  else 0
#eval pT ([] : List (WordProblem.Word 1)) (Sum.inl (⟨0, by decide⟩, false))
#eval pT ([] : List (WordProblem.Word 1)) (Sum.inr (0, 0))
