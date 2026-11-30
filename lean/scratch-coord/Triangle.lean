import QuiverMutation.Tang.Instance
open Tang
def trivial1 : List (WordProblem.Word 1) := []
-- the last 6 vertices are the two attached triangles of the last frozen vertex
def triBlk : List (List ℤ) :=
  let N := NT trivial1
  (List.range 6).map fun a => (List.range 6).map fun b =>
    if h : N - 6 + a < N ∧ N - 6 + b < N then quiverOf trivial1 (XT trivial1) ⟨N - 6 + a, h.1⟩ ⟨N - 6 + b, h.2⟩ else 0
#eval triBlk
