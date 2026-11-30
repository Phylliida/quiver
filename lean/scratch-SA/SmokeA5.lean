import QuiverMutation.Tang.InstanceS
open Tang
-- main block: same numbering as the full instance on the first 4·mT = 24 indices
#eval (quiverOfS ([] : List (WordProblem.Word 1)) (XT _)) ⟨0, by decide⟩ ⟨4, by decide⟩
#eval (quiverOf ([] : List (WordProblem.Word 1)) (XT _)) ⟨0, by decide⟩ ⟨4, by decide⟩
#eval (quiverOfS ([] : List (WordProblem.Word 1)) (XT _)) ⟨4, by decide⟩ ⟨0, by decide⟩
