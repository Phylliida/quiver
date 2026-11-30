import QuiverMutation.Basic

/-!
# Materialized matrices for compiled code

`Mat n = Fin n → Fin n → ℤ` is a function type, so a matrix built from another one (`mutate k B`, a product, …)
is a closure that recomputes its entries from the previous matrix on every access; a chain of `d` such steps costs
exponentially many entry evaluations.

Memoizing *inside* a function that returns `Mat n` does not help: the compiler eta-expands definitions of function
type to their full arity, so `def f (M : Mat n) : Mat n := let a := …; fun i j => a[i][j]` becomes
`f M i j := let a := …; a[i][j]`, and the array is rebuilt on every access. A matrix is shared only where it is
stored as **data** (an `Option`, a pair, a structure field such as `Costed.val`) as `arrMat (matArr M)`: the
argument `matArr M` (an `Array (Array ℤ)`) is evaluated once when the value is built, and `arrMat a` is a partial
application whose calls are array reads (`arrMat` is `@[noinline]` so that the partial application is kept).

`arrMat_matArr : arrMat (matArr M) = M` lets fast versions of loop steps be proved equal to the originals, which
are then replaced in compiled code by `@[csimp]` lemmas (proved equations, no axioms).
-/

namespace QuiverMutation

variable {n : ℕ}

/-- The entries of `M`, row by row. -/
def matArr (M : Mat n) : Array (Array ℤ) := Array.ofFn fun i => Array.ofFn fun j => M i j

/-- The matrix whose entries are read from `a` (`0` out of range). -/
@[noinline] def arrMat (a : Array (Array ℤ)) : Mat n := fun i j => (a.getD i.val #[]).getD j.val 0

@[simp] lemma arrMat_matArr (M : Mat n) : arrMat (matArr M) = M := by
  funext i j
  simp [arrMat, matArr]

/-- The entries of a vector. -/
def vecArr (v : Vec n) : Array ℤ := Array.ofFn v

/-- The vector whose entries are read from `a`. -/
@[noinline] def arrVec (a : Array ℤ) : Vec n := fun i => a.getD i.val 0

@[simp] lemma arrVec_vecArr (v : Vec n) : arrVec (vecArr v) = v := by
  funext i
  simp [arrVec, vecArr]

end QuiverMutation
