import QuiverMutation.DecideCost
open QuiverMutation QuiverMutation.Costed

def cs {n : ℕ} (X : ℕ) (M : Mat n) : Bool × ℕ := ((certSearchC X M).val, (certSearchC X M).cost)
def bf {n : ℕ} (K j : ℕ) (B : Mat n) : ℕ × ℕ :=
  ((iterC (bfsStepC K) j {B}).val.card, (iterC (bfsStepC K) j {B}).cost)

#eval cs 0 !![(0 : ℤ), 0; 0, 0]
#eval cs 1 !![(0 : ℤ), 0; 0, 0]
#eval cs 0 !![(0 : ℤ), 1; -1, 0]
#eval cs 1 !![(0 : ℤ), 1; -1, 0]
#eval cs 1 !![(0 : ℤ), -1; 1, 0]
#eval cs 1 !![(0 : ℤ), 2; -2, 0]
#eval cs 1 !![(0 : ℤ), 3; -3, 0]
#eval (List.range 4).map fun j => bf 2 j !![(0 : ℤ), 0; 0, 0]
#eval (List.range 4).map fun j => bf 2 j !![(0 : ℤ), 1; -1, 0]
#eval (List.range 4).map fun j => bf 3 j !![(0 : ℤ), 3; -3, 0]
