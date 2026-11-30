import QuiverMutation.Tang.Computability
open Tang
set_option maxHeartbeats 400000
variable {k : ℕ} (rels : List (WordProblem.Word k))
example (u : WordProblem.Word k) (i j : Fin (NT rels)) :
    quiverOf rels (YT rels u) i j = quiverOf rels (Yof rels (∑ q : V4, (wmat (commW u)) q.1 q.2 • ebasis q)) i j := by
  rw [YT_eq_Yof]
  sorry
