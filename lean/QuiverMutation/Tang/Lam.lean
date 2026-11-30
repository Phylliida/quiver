import QuiverMutation.Tang.Words

/-!
# The 4×4 matrices `Lam a b` and `LT rels u` (shared by Q9, Q11, Q12)

`Lam a b` is the matrix of `X ↦ a * X * adj2 b` on `V4 = Fin 2 × Fin 2`
(BLUEPRINT-Q §2.8.4), and `LT rels u := Lam (wmat (commW u)) 1` is the target matrix of
eq. (membership) for the input word `u` (§2.8.5). Both are computable.
-/

namespace Tang

/-- `Lam a b *ᵥ vec X = vec (a * X * adj2 b)`. -/
def Lam (a b : Matrix (Fin 2) (Fin 2) ℤ) : Matrix V4 V4 ℤ := fun p q => a p.1 q.1 * adj2 b q.2 p.2

/-- The target matrix of eq. (membership) for the input word `u` (`rels` only fixes `k`). -/
def LT {k : ℕ} (_rels : List (WordProblem.Word k)) (u : WordProblem.Word k) : Matrix V4 V4 ℤ :=
  Lam (wmat (commW u)) 1

end Tang
