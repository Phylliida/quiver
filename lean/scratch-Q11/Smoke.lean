import QuiverMutation.Tang.Instance
open Tang
#eval (quiverOf ([] : List (WordProblem.Word 1)) (XT _)) ⟨0, by decide⟩ ⟨4, by decide⟩
#eval (quiverOf ([] : List (WordProblem.Word 1)) (XT _)) ⟨4, by decide⟩ ⟨0, by decide⟩
#eval Kstar (ET ([] : List (WordProblem.Word 1)))
