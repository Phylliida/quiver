import QuiverMutation.SimpleDesc.PhaseRule
import QuiverMutation.DecideCost

/-!
# PHASE with a step counter (definitions)

`descendPhC F U h₀ fuel : Costed (Res n)` runs the phase descent `descendPh` of `PhaseRule.lean`
(`docs/adjacent-descent/simple-poly/PHASE-PROOF.md` §0.2) and counts its steps in the unit-cost integer RAM of
`DecideCost.lean`: one step per integer or rational addition, subtraction, multiplication, division, rounding,
comparison or membership test; reading an entry of the input or of a stored vector or matrix is free. Steps are
counted by a `tick k` placed next to the computation it pays for (the docstrings list the counts); the loops are
loops of the monad.

The implementation differs from the reference definitions in two places, both proved value-preserving in
`PhaseCostVal.lean`:
* the positive sorts (`pdSortC`) and the corrections (`corrLoopC`) keep the **pairing vector** `pv = p(W)` up to
  date (`pv' = pv − p_l·G_{l·}` after a firing at `l`, `2n` steps) instead of recomputing every pairing;
* the growth loop (`growLoopC`) keeps the vector `G b` up to date (`n` steps per increment).
The pairing matrix `G = E + Eᵀ` of a call is computed once per call (`n²` steps) and then read for free.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix

variable {n : ℕ}

/-! ### Gaussian elimination -/

/-- `Affine.gsolve` with a step counter: at size `k + 1`, `k + 1` tests for the pivot row, `3k² + 3k` steps for
the reduced system (three operations per entry), `2k + 2` for the back substitution. -/
def gsolveC : (k : ℕ) → (Fin k → Fin k → ℚ) → (Fin k → ℚ) → Costed (Fin k → ℚ)
  | 0, _, _ => pure Fin.elim0
  | k + 1, M, r => do
    tick (k + 1)
    match (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) with
    | none => pure fun _ => 0
    | some i => do
      tick (3 * k * k + 3 * k)
      let x' ← gsolveC k (fun j l => M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ)
        (fun j => r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i)
      tick (2 * k + 2)
      pure (Fin.cons ((r i - ∑ l, M i l.succ * x' l) / M i 0) x')

/-! ### The growth loop -/

/-- `growLoop` keeping `g = G b`: a scan of the `n` labels (membership and sign, `2n`), the test `b_l = 6` (`1`),
and the increment `b_l + 1`, `g + G_{·l}` (`n + 1`). -/
def growLoopC (G : Mat n) (A : Finset (Fin n)) : ℕ → Vec n → Vec n → Costed (GO n)
  | 0, _, _ => pure .oof
  | k + 1, b, g => do
    tick (2 * n)
    match (List.finRange n).find? (fun l => decide (l ∈ A) && decide (g l < 0)) with
    | none => pure (.ok b)
    | some l => do
      tick 1
      if b l = 6 then pure .indef
      else do
        tick (n + 1)
        growLoopC G A k (b + ev l) (fun m => g m + G m l)

/-- The connected component of `j` in `A` by `n` reach steps, each a scan of the `n × n` pairs (`n²`) and a union
(`2n`). -/
def compC (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : Costed (Finset (Fin n)) := do
  tick (n * (n * n + 2 * n))
  pure (comp G A j)

/-- Continue with `f` after `cont` (costed). -/
def bindC (x : PO n) (f : Vec n → Costed (PO n)) : Costed (PO n) :=
  match x with
  | .cont W => f W
  | .stop W ε => pure (.stop W ε)
  | .reset W A => pure (.reset W A)
  | .rej => pure .rej
  | .oof => pure .oof

namespace Ctx

variable (c : Ctx n)

/-- `pv' = pv − a·G_{i·}`: the pairing vector after a firing at `i` with value `a`. -/
def updP (pv : Vec n) (a : ℤ) (i : Fin n) : Vec n := fun j => pv j - a * c.G i j

/-- The height check of `e_y − W` (the signed height `h_y − h·W`, `2n + 1` steps, and at most `8` comparisons and
multiplications in `hcheck`), then `k` if the call continues. -/
def chkThenC (W : Vec n) (k : Costed (PO n)) : Costed (PO n) := do
  tick (2 * n + 9)
  match hcheck c.H (c.ht W) with
  | .cont => k
  | .stop ε => pure (.stop W ε)
  | .rej => pure .rej

/-- The height check alone. -/
def chkC (W : Vec n) : Costed (PO n) := c.chkThenC W (pure (.cont W))

/-- Sweep: each firing computes one pairing (`2n + 1`) and adds it at one coordinate (`1`). -/
def sweepC : List (Fin n) → Vec n → Costed (PO n)
  | [], W => pure (.cont W)
  | i :: l, W => do
    tick (2 * n + 2)
    c.chkThenC (c.fire W i) (sweepC l (c.fire W i))

/-- PD sort with the pairing vector `pv`: a scan (`2n`); a firing adds `pv_l` at `l` (`1`) and updates `pv`
(`2n`). -/
def pdSortC (C : Finset (Fin n)) : ℕ → Vec n → Vec n → Costed (PO n)
  | 0, _, _ => pure .oof
  | k + 1, W, pv => do
    tick (2 * n)
    match (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < pv l)) with
    | none => pure (.cont W)
    | some l => do
      tick (2 * n + 1)
      c.chkThenC (W + pv l • ev l) (pdSortC C k (W + pv l • ev l) (c.updP pv (pv l) l))

/-- Corrections with the pairing vector `pv`: as `pdSortC`, without height checks. -/
def corrLoopC (J : Finset (Fin n)) : ℕ → Vec n → Vec n → Costed (Option (Vec n))
  | 0, _, _ => pure none
  | k + 1, W, pv => do
    tick (2 * n)
    match (List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < pv l)) with
    | none => pure (some W)
    | some l => do
      tick (2 * n + 1)
      corrLoopC J k (W + pv l • ev l) (c.updP pv (pv l) l)

/-- The translation part of the fold, given the pairing vector `pv = p(W)`: the node `o` and the list `F`
(`4n`), the solve (`gsolveC`), the rounded coefficients (`n(k + 3)`: a search in `F`, a division, a rounding),
`pᵀf` (`2n`), `fᵀGf` (`3n² + n`), the coefficient `cc` (`3`) and `L f + cc d` (`3n`). -/
def foldTC (J : Finset (Fin n)) (d W pv : Vec n) : Costed (Vec n) := do
  tick (4 * n)
  let F := c.delList J d
  let k := F.length
  let w ← gsolveC k (fun a b => (c.G (F.get a) (F.get b) : ℚ)) (fun a => (pv (F.get a) : ℚ))
  tick (n * (k + 3) + 3 * n * n + 6 * n + 3)
  let L := c.lev J d W
  let f : Vec n := fun l => match (List.finRange k).find? (fun a => F.get a = l) with
    | some a => roundQ (w a / (L : ℚ))
    | none => 0
  let cc := (∑ l ∈ J, pv l * f l) - L * ((∑ l ∈ J, ∑ m ∈ J, f l * c.G l m * f m) / 2)
  pure (L • f + cc • d)

/-- The reflection branch of the affine operation: the label `i` (`2n`), `g` (`2n`), `k` (`4`), `β` (`2n`),
`a = βᵀp` (`2n`), `W + aβ` (`2n`). -/
def reflW (J : Finset (Fin n)) (d W : Vec n) : Vec n :=
  let i := ((List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < c.p W l))).getD c.y
  let g := ∑ l ∈ J, d l * c.h l
  let k := (c.ht W - 2 * c.h i) / (2 * g)
  let β := ev i + k • d
  let a := ∑ l, β l * c.p W l
  W + a • β

/-- Affine operation: the pairing vector (`n(2n + 1)`) and the sign test on `J` (`n`); the level (`2n + 1`); the
fold branch adds `t` (`n`), recomputes the pairing vector (`n(2n + 1)`) and runs the corrections; the reflection
branch costs `10n + 4`. -/
def affOpC (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) : Costed (PO n) := do
  tick (n * (2 * n + 1) + n)
  if ∀ l ∈ J, c.p W l ≤ 0 then pure (.cont W)
  else do
    tick (2 * n + 1)
    if 0 < c.lev J d W then do
      let t ← c.foldTC J d W (c.p W)
      tick (n + n * (2 * n + 1))
      let r ← c.corrLoopC J fc (W + t) (c.p (W + t))
      match r with
      | none => pure .oof
      | some W' => c.chkC W'
    else do
      tick (10 * n + 4)
      c.chkC (c.reflW J d W)

/-- Sort a component: the affine test (`n(2n + 1)`); the marks (`n`) or the pairing vector (`n(2n + 1)`). -/
def sortCompC (F : Fuel) (C : Finset (Fin n)) (b W : Vec n) : Costed (PO n) := do
  tick (n * (2 * n + 1))
  if ∀ l ∈ C, gb c.G b l = 0 then do
    tick n
    c.affOpC C (marks C b) F.corr W
  else do
    tick (n * (2 * n + 1))
    c.pdSortC C F.pd W (c.p W)

/-- Insert the listed labels; the vector `G b` of each new start vector is computed afresh (`n(2n + 1)`). -/
def insertAllC (F : Fuel) : List (Fin n) → Finset (Fin n) → Vec n → Costed (GO n)
  | [], _, b => pure (.ok b)
  | j :: l, A, b => do
    tick (n * (2 * n + 1))
    let r ← growLoopC c.G (insert j A) F.grow (Function.update b j 1)
      (fun m => gb c.G (Function.update b j 1) m)
    match r with
    | .ok b' => insertAllC F l (insert j A) b'
    | .indef => pure .indef
    | .oof => pure .oof

/-- Sort the component of each listed label. -/
def sortAllC (F : Fuel) (A : Finset (Fin n)) (b : Vec n) : List (Fin n) → Vec n → Costed (PO n)
  | [], W => pure (.cont W)
  | j :: l, W => do
    let C ← compC c.G A j
    let r ← c.sortCompC F C b W
    bindC r (sortAllC F A b l)

/-- Sparse choice: the pairing vector (`n(2n + 1)`), the occupied-neighbour counts (`2n²`) and the tests (`8n`). -/
def chooseJC (A : Finset (Fin n)) (W : Vec n) : Costed (Option (Fin n)) := do
  tick (n * (2 * n + 1) + 2 * n * n + 8 * n)
  pure (c.chooseJ A W)

/-- Enlarge: the choice, a firing (`2n + 2`) with its height check, the growth vector of the new start vector
(`n(2n + 1)`) and its growth loop, the component and its sort. -/
def enlargeC (F : Fuel) : ℕ → Finset (Fin n) → Vec n → Vec n → Costed (PO n)
  | 0, _, _, _ => pure .oof
  | k + 1, A, b, W => do
    let oj ← c.chooseJC A W
    match oj with
    | none => pure (.stop W 1)
    | some j => do
      tick (2 * n + 2)
      c.chkThenC (c.fire W j) (do
        tick (n * (2 * n + 1))
        let r ← growLoopC c.G (insert j A) F.grow (Function.update b j 1)
          (fun m => gb c.G (Function.update b j 1) m)
        match r with
        | .oof => pure .oof
        | .indef => pure (.reset (c.fire W j) (insert j A))
        | .ok b' => do
          let C ← compC c.G (insert j A) j
          let r' ← c.sortCompC F C b' (c.fire W j)
          bindC r' (enlargeC F k (insert j A) b'))

/-- One phase: the pairing vector and the list of positive labels of `S` (`n(2n + 1) + 3n`), the sweep, the set
`A` (`n`), the insertions, the sorts and the enlargement. -/
def phaseC (F : Fuel) (W : Vec n) : Costed (PO n) := do
  tick (n * (2 * n + 1) + 3 * n)
  if c.posList W = [] then pure (.stop W 1)
  else do
    let r ← c.sweepC (c.posList W) W
    bindC r fun W₁ => do
      tick n
      let g ← c.insertAllC F (c.posList W) ∅ 0
      match g with
      | .oof => pure .oof
      | .indef => pure (.reset W₁ (c.posList W).toFinset)
      | .ok b => do
        let r' ← c.sortAllC F (c.posList W).toFinset b (c.posList W) W₁
        bindC r' (c.enlargeC F F.enl (c.posList W).toFinset b)

/-- A call: phases until the call ends. -/
def callLoopC (F : Fuel) : ℕ → Vec n → Costed (CO n)
  | 0, _ => pure .oof
  | k + 1, W => do
    let r ← c.phaseC F W
    match r with
    | .cont W' => pure (.ok W' 1)
    | .stop W' ε => pure (.ok W' ε)
    | .reset W' _ => callLoopC F k W'
    | .rej => pure .rej
    | .oof => pure .oof

end Ctx

/-- One outer iteration: the pair choice (`n²` candidate tests of `5` steps, `n²` comparisons of `4` steps in
`argBest`, `1` height comparison); the pairing matrix `G = E + Eᵀ` (`n²`), the close-pair test (`3n`) and the
close-pair move (`10`); the call; the new column `ε(e_y − W)` (`2n`). -/
def stepPhC (F : Fuel) (E : Mat n) (h : Vec n) : Costed (SO n) := do
  tick (9 * n * n + 1)
  match choosePair E h with
  | none => pure .done
  | some (x, y) =>
    if h x = h y then pure .reject
    else do
      tick (n * n + 3 * n + 10)
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then
        pure (if symA E x y = 1 then .next (colOp y (ev y - ev x))
          else if symA E x y = 2 then
            if h x - h x / (h y - h x) * (h y - h x) = 0 then .reject
            else .next (pdivMat x y (h x / (h y - h x)))
          else .reject)
      else do
        let r ← c.callLoopC F F.phases 0
        match r with
        | .ok W ε => do
          tick (2 * n)
          pure (.next (colOp y (ε • (ev y - W))))
        | .rej => pure .reject
        | .oof => pure .oof

/-- The outer loop; a frame write `E ↦ Mᵀ E M`, `h ↦ h M` is charged as two dense matrix products (`4n³`) and a
vector-matrix product (`2n²`). -/
def loopPhC (F : Fuel) : ℕ → Mat n → Vec n → Costed (Res n)
  | 0, _, _ => pure .outOfFuel
  | f + 1, E, h => do
    let s ← stepPhC F E h
    match s with
    | .done => pure (.ok E h)
    | .reject => pure .rejected
    | .next M => do
      tick (4 * n ^ 3 + 2 * n ^ 2)
      loopPhC F f (Mᵀ * E * M) (h ᵥ* M)
    | .oof => pure .outOfFuel

/-- **PHASE with a step counter**: the zero test (`n`), the sign normalization (charged as dense products,
`4n³ + 2n²`), the loop. -/
def descendPhC (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : Costed (Res n) := do
  tick (n + 4 * n ^ 3 + 2 * n ^ 2)
  if (List.finRange n).any fun j => decide (h₀ j = 0) then pure .rejected
  else loopPhC F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)

end QuiverMutation.SimpleDesc.Phase
