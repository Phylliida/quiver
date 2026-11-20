import QuiverMutation.DecideCost
open QuiverMutation QuiverMutation.Costed

/-- `decideC` with the box `X` in place of `certBox n β`. -/
def decideCX {n : ℕ} (X : ℕ) (B : Mat n) : Bool × ℕ :=
  let K := max (maxAbs B) 2
  let R := iterC (bfsStepC K) ((2 * K + 1) ^ (n * n) + 1) {B}
  let S := anyF R.val (n * n) (certSearchC X)
  (S.val, 3 * n * n + 5 * (n + 3) ^ 4 + 12 + R.cost + S.cost)

/-- The harness is `decideC` when `X = certBox n β`. -/
example {n : ℕ} (B : Mat n) :
    decideCX (certBox n (maxAbs B)) B = ((decideC B).val, (decideC B).cost) := by
  simp only [decideCX, decideC, cost_bind, cost_tick, val_bind, val_tick, Prod.mk.injEq]
  exact ⟨trivial, by ring⟩

#eval decideCX 0 !![(0 : ℤ), 0; 0, 0]
#eval decideCX 0 !![(0 : ℤ), 1; -1, 0]
