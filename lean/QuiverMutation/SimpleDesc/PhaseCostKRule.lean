import QuiverMutation.SimpleDesc.PhaseRule

/-!
# PHASE with per-phase cut-offs (`descendPhK`, `descendPhKL`): definitions

`descendPhK` is the phase descent `descendPh` (`PhaseRule.lean`) with two **per-phase budgets**, both reset at the
start of every phase; a phase that would exceed a budget **rejects**:

* **K1 (firings)**: at most `4n²` simple firings per phase in the sweep, the enlargement (the firing of the new
  label) and the PD sorts (the corrections of a fold are not counted);
* **K2 (folds)**: the sizes `|J|` of the components folded in a phase (affine operations with level `L > 0`) sum
  to at most `n`.

On valid inputs the budgets are never exceeded, so `descendPhK` is `descendPh` (`PhaseCostKValid*.lean`); on every
input they make a phase cost `O(n³)` unit steps (`PhaseCostK*Bound*.lean`). `descendPhKL` adds the global phase
budget of `descendPhL` (`PhaseLinCount.lean`).

The outer machinery is written once for an arbitrary phase function `ph` (`callLoopG`, `stepPhG`, `loopPhG`,
`descendPhG`, and the budgeted `callLoopLG`, `stepPhLG`, `loopPhLG`, `descendPhLRunG`); with `ph = phase` it is
`descendPh` (resp. `descendPhLRun`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix

variable {n : ℕ}

/-- The per-phase counters: counted firings `fc` and folded size `fs`. -/
structure KS where
  fc : ℕ
  fs : ℕ

/-- The firing budget of a phase. -/
def fireBud (n : ℕ) : ℕ := 4 * n ^ 2

namespace Ctx

variable (c : Ctx n)

/-- Continue after `cont` (with counters). -/
def bindK : PO n × KS → (Vec n → KS → PO n × KS) → PO n × KS
  | (.cont W, k), f => f W k
  | r, _ => r

/-- A counted firing at `i` with its height check: reject if the firing budget is used up. -/
def fireK (W : Vec n) (i : Fin n) (k : KS) : PO n × KS :=
  if fireBud n ≤ k.fc then (.rej, k) else (c.chk (c.fire W i), ⟨k.fc + 1, k.fs⟩)

/-- Sweep with the firing budget. -/
def sweepK : List (Fin n) → Vec n → KS → PO n × KS
  | [], W, k => (.cont W, k)
  | i :: l, W, k => bindK (c.fireK W i k) (sweepK l)

/-- PD sort with the firing budget. -/
def pdSortK (C : Finset (Fin n)) : ℕ → Vec n → KS → PO n × KS
  | 0, _, k => (.oof, k)
  | f + 1, W, k =>
    match (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with
    | none => (.cont W, k)
    | some l => bindK (c.fireK W l k) (pdSortK C f)

/-- Affine operation with the fold budget (a fold on `J` needs `fs + |J| ≤ n`). -/
def affOpK (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) (k : KS) : PO n × KS :=
  if ∀ l ∈ J, c.p W l ≤ 0 then (.cont W, k)
  else if 0 < c.lev J d W then
    if n < k.fs + J.card then (.rej, k)
    else
      (match c.corrLoop J fc (W + c.foldT J d W) with
        | none => .oof
        | some W' => c.chk W', ⟨k.fc, k.fs + J.card⟩)
  else (c.affOp J d fc W, k)

/-- Sort a component (with the budgets). -/
def sortCompK (F : Fuel) (C : Finset (Fin n)) (b : Vec n) (W : Vec n) (k : KS) : PO n × KS :=
  if ∀ l ∈ C, gb c.G b l = 0 then c.affOpK C (marks C b) F.corr W k
  else c.pdSortK C F.pd W k

/-- Sort the component of each listed label (with the budgets). -/
def sortAllK (F : Fuel) (A : Finset (Fin n)) (b : Vec n) : List (Fin n) → Vec n → KS → PO n × KS
  | [], W, k => (.cont W, k)
  | j :: l, W, k => bindK (c.sortCompK F (comp c.G A j) b W k) (sortAllK F A b l)

/-- Enlarge (with the budgets). -/
def enlargeK (F : Fuel) : ℕ → Finset (Fin n) → Vec n → Vec n → KS → PO n × KS
  | 0, _, _, _, k => (.oof, k)
  | f + 1, A, b, W, k =>
    match c.chooseJ A W with
    | none => (.stop W 1, k)
    | some j => bindK (c.fireK W j k) fun W₁ k₁ =>
      match growLoop c.G (insert j A) F.grow (Function.update b j 1) with
      | .oof => (.oof, k₁)
      | .indef => (.reset W₁ (insert j A), k₁)
      | .ok b' => bindK (c.sortCompK F (comp c.G (insert j A) j) b' W₁ k₁) (enlargeK F f (insert j A) b')

/-- **One phase with the per-phase budgets** (counters start at `0`). -/
def phaseK (F : Fuel) (W : Vec n) : PO n :=
  if c.posList W = [] then .stop W 1
  else (bindK (c.sweepK (c.posList W) W ⟨0, 0⟩) fun W₁ k₁ =>
    match c.insertAll F (c.posList W) ∅ 0 with
    | .oof => (.oof, k₁)
    | .indef => (.reset W₁ (c.posList W).toFinset, k₁)
    | .ok b =>
      let A := (c.posList W).toFinset
      bindK (c.sortAllK F A b (c.posList W) W₁ k₁) (c.enlargeK F F.enl A b)).1

end Ctx

/-! ### The outer machinery for an arbitrary phase function -/

section Generic

variable (ph : Ctx n → Vec n → PO n)

/-- A call with the phase function `ph`. -/
def callLoopG (c : Ctx n) : ℕ → Vec n → Ctx.CO n
  | 0, _ => .oof
  | k + 1, W =>
    match ph c W with
    | .cont W' => .ok W' 1
    | .stop W' ε => .ok W' ε
    | .reset W' _ => callLoopG c k W'
    | .rej => .rej
    | .oof => .oof

/-- One outer iteration with the phase function `ph`. -/
def stepPhG (F : Fuel) (E : Mat n) (h : Vec n) : SO n :=
  match choosePair E h with
  | none => .done
  | some (x, y) =>
    if h x = h y then .reject
    else
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then
        if symA E x y = 1 then .next (colOp y (ev y - ev x))
        else if symA E x y = 2 then
          if h x - h x / (h y - h x) * (h y - h x) = 0 then .reject
          else .next (pdivMat x y (h x / (h y - h x)))
        else .reject
      else
        match callLoopG ph c F.phases 0 with
        | .ok W ε => .next (colOp y (ε • (ev y - W)))
        | .rej => .reject
        | .oof => .oof

/-- The outer loop with the phase function `ph`. -/
def loopPhG (F : Fuel) : ℕ → Mat n → Vec n → Res n
  | 0, _, _ => .outOfFuel
  | f + 1, E, h =>
    match stepPhG ph F E h with
    | .done => .ok E h
    | .reject => .rejected
    | .next M => loopPhG F f (Mᵀ * E * M) (h ᵥ* M)
    | .oof => .outOfFuel

/-- PHASE with the phase function `ph`. -/
def descendPhG (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : Res n :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then .rejected
  else loopPhG ph F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)

/-- A call with a budget `N` of phase evaluations (as `Ctx.callLoopL`), with the phase function `ph`. -/
def callLoopLG (c : Ctx n) : ℕ → ℕ → Vec n → Ctx.CO n × ℕ
  | 0, _, _ => (.oof, 0)
  | _ + 1, 0, _ => (.rej, 0)
  | k + 1, N + 1, W =>
    match ph c W with
    | .cont W' => (.ok W' 1, 1)
    | .stop W' ε => (.ok W' ε, 1)
    | .reset W' _ => ((callLoopLG c k N W').1, (callLoopLG c k N W').2 + 1)
    | .rej => (.rej, 1)
    | .oof => (.oof, 1)

/-- One outer iteration with a phase budget (as `stepPhL`), with the phase function `ph`. -/
def stepPhLG (F : Fuel) (E : Mat n) (h : Vec n) (N : ℕ) : SO n × ℕ :=
  match choosePair E h with
  | none => (.done, 0)
  | some (x, y) =>
    if h x = h y then (.reject, 0)
    else
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then
        if symA E x y = 1 then (.next (colOp y (ev y - ev x)), 0)
        else if symA E x y = 2 then
          if h x - h x / (h y - h x) * (h y - h x) = 0 then (.reject, 0)
          else (.next (pdivMat x y (h x / (h y - h x))), 0)
        else (.reject, 0)
      else
        match callLoopLG ph c F.phases N 0 with
        | (.ok W ε, m) => (.next (colOp y (ε • (ev y - W))), m)
        | (.rej, m) => (.reject, m)
        | (.oof, m) => (.oof, m)

/-- The outer loop with a global phase budget (as `loopPhL`), with the phase function `ph`. -/
def loopPhLG (F : Fuel) : ℕ → Mat n → Vec n → ℕ → Res n × ℕ
  | 0, _, _, _ => (.outOfFuel, 0)
  | f + 1, E, h, N =>
    match stepPhLG ph F E h N with
    | (.done, m) => (.ok E h, m)
    | (.reject, m) => (.rejected, m)
    | (.next M, m) => ((loopPhLG F f (Mᵀ * E * M) (h ᵥ* M) (N - m)).1,
        m + (loopPhLG F f (Mᵀ * E * M) (h ᵥ* M) (N - m)).2)
    | (.oof, m) => (.outOfFuel, m)

/-- PHASE with a global phase budget (as `descendPhLRun`), with the phase function `ph`. -/
def descendPhLRunG (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) : Res n × ℕ :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then (.rejected, 0)
  else loopPhLG ph F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) N

end Generic

/-- **PHASE with per-phase budgets** (K1: `≤ 4n²` firings, K2: folded sizes `≤ n`, per phase). -/
def descendPhK (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : Res n :=
  descendPhG (fun c W => c.phaseK F W) F U h₀ fuel

/-- **PHASE with per-phase budgets and a global phase budget `N`**. -/
def descendPhKL (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) : Res n :=
  (descendPhLRunG (fun c W => c.phaseK F W) F U h₀ fuel N).1

end QuiverMutation.SimpleDesc.Phase
