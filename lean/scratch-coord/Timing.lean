import QuiverMutation.Tang.Instance
open Tang
def a1 : Fin 1 × Bool := (0, true)
def trivial1 : List (WordProblem.Word 1) := []
-- nonzero entries in row i of the source quiver B_G, for G = ℤ = ⟨a⟩
def rowNZ (i : ℕ) : ℕ :=
  if h : i < NT trivial1 then
    ((List.finRange (NT trivial1)).filter fun j => quiverOf trivial1 (XT trivial1) ⟨i, h⟩ j ≠ 0).length
  else 0
#eval rowNZ 0
#eval (List.range 20).map rowNZ
