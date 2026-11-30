import QuiverMutation.KDesc.Frozen

/-!
# Regression and timing tests for kernel-vector descent with frozen rows (BLUEPRINT-K, K7)

`#guard` lines fail the build if a result changes; `#eval timeKD …` prints wall-clock times.

* `X : XMat 3 2`: active block the rank-3 strict source `(4,4,4)`, two frozen rows and a frozen–frozen
  entry `5`. `X'` differs from `X` only in the frozen–frozen entry (`7`), so it has the same active block but
  is **not** `MutEquivFr`-equivalent to `X`. `X''` swaps the two frozen indices: equivalent under
  `MutEquivFrS` but not under `MutEquivFr`.
* `X7 : XMat 7 2`: the 7×7 strict source `B7` with two frozen rows; the input is a 9-letter active word
  applied to it (closure-heavy input, materialized by `kdSourceFr`).
-/

namespace KDesc.FrozenTests

open QuiverMutation KDesc Tang

/-- An extended matrix from a square matrix of size `n + m` (rows `0..n-1` active). -/
def ofSq {n m : ℕ} (A : Mat (n + m)) : XMat n m := fun i j => A (finSumFinEquiv i) (finSumFinEquiv j)

def X : XMat 3 2 := ofSq !![0, 4, -4, 1, -3; -4, 0, 4, -2, 0; 4, -4, 0, 3, 2; -1, 2, -3, 0, 5; 3, 0, -2, -5, 0]
def X' : XMat 3 2 := ofSq !![0, 4, -4, 1, -3; -4, 0, 4, -2, 0; 4, -4, 0, 3, 2; -1, 2, -3, 0, 7; 3, 0, -2, -7, 0]
def X'' : XMat 3 2 := frz (Equiv.swap 0 1) X
/-- Active block: the Markov quiver (flat, not a strict source). -/
def XMarkov : XMat 3 2 :=
  ofSq !![0, 2, -2, 1, -3; -2, 0, 2, -2, 0; 2, -2, 0, 3, 2; -1, 2, -3, 0, 5; 3, 0, -2, -5, 0]

def Y : XMat 3 2 := gmutateSeq ([0, 1, 2, 0, 2].map Sum.inl) X

#guard kdSourceFr X == some X
#guard kdSourceFr Y == some X
#guard kdDecideFr (grelabel ((Equiv.swap (0 : Fin 3) 2).sumCongr 1) Y) X
#guard kdMemFr X' && !kdDecideFr X X'
#guard !kdDecideFr X X'' && kdDecideFrS X X''
#guard kdDecideFrS (grelabel ((Equiv.swap (0 : Fin 3) 1).sumCongr (Equiv.swap 0 1)) Y) X
#guard !kdMemFr XMarkov

def B7 : Mat 7 := !![0, -2, 4, 0, 2, -2, -4; 2, 0, -4, 2, -4, -4, 4; -4, 4, 0, 4, -4, -2, 2;
  0, -2, -4, 0, 2, 4, 2; -2, 4, 4, -2, 0, 0, 0; 2, 4, 2, -4, 0, 0, -4; 4, -4, -2, -2, 0, 4, 0]

/-- `B7` with two frozen rows `b_{a,f} = a − 2f + 1` and frozen–frozen entry `b_{0,1} = 3`. -/
def X7 : XMat 7 2 := fun i j => match i, j with
  | Sum.inl a, Sum.inl b => B7 a b
  | Sum.inl a, Sum.inr f => (a.val : ℤ) - 2 * f.val + 1
  | Sum.inr f, Sum.inl a => -((a.val : ℤ) - 2 * f.val + 1)
  | Sum.inr f, Sum.inr g => if f.val < g.val then 3 else if g.val < f.val then -3 else 0

def Y7 : XMat 7 2 := gmutateSeq ([0, 3, 1, 5, 2, 6, 4, 0, 2].map Sum.inl) X7

#guard kdSourceFr Y7 == some X7
#guard kdDecideFr (grelabel ((Equiv.swap (1 : Fin 7) 4).sumCongr 1) Y7) X7

/-- Print a result and the wall-clock time taken to compute it. -/
def timeKD (name : String) (f : Unit → Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  IO.println s!"{name}: {r}"
  let t1 ← IO.monoMsNow
  IO.println s!"  {t1 - t0} ms"

#eval timeKD "3+2 frozen: kdSourceFr Y = X" fun _ => kdSourceFr Y == some X
#eval timeKD "3+2 frozen: frozen-frozen entry differs, kdDecideFr (expect false)" fun _ => kdDecideFr X X'
#eval timeKD "7+2 frozen: kdSourceFr Y7 = X7" fun _ => kdSourceFr Y7 == some X7
#eval timeKD "7+2 frozen: relabelled Y7 vs X7, kdDecideFr" fun _ =>
  kdDecideFr (grelabel ((Equiv.swap (1 : Fin 7) 4).sumCongr 1) Y7) X7

end KDesc.FrozenTests
