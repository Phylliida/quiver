import QuiverMutation.SimpleDesc.PhaseCostKRule
import QuiverMutation.SimpleDesc.PhaseCostComp

/-!
# PHASE with per-phase cut-offs and a step counter (definitions)

Costed versions of `phaseK` and of the outer machinery of `PhaseCostKRule.lean`, in the cost model of
`DecideCost.lean` (see `PhaseCostDefs.lean`). Differences from the reference definitions (value-preserving,
`PhaseCostKVal.lean`):
* components by the frontier search `compKC` (`3n²` steps);
* the PD sort keeps the pairing vector `pv = p(W)` (a firing costs `O(n)`);
* the corrections of a fold scan the sorted list `Jl` of `J` and update the pairings only on `J` (they read nothing
  else): `O(|J|)` per correction.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix QuiverMutation.Costed

variable {n : ℕ}

/-- The labels of `J` in increasing order. -/
def jList (J : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (fun l => decide (l ∈ J))

namespace Ctx

variable (c : Ctx n)

/-- A counted firing with pairing value `a = p_i`, its budget test (`1`), the update of `W` (`1`) and the height
check (`2n + 9`); the continuation `k` runs after `cont` with the new counters. -/
def fireKC (W : Vec n) (i : Fin n) (a : ℤ) (s : KS) (k : Vec n → KS → Costed (PO n × KS)) :
    Costed (PO n × KS) := do
  tick 1
  if fireBud n ≤ s.fc then pure (.rej, s)
  else do
    tick (2 * n + 10)
    match hcheck c.H (c.ht (W + a • ev i)) with
    | .cont => k (W + a • ev i) ⟨s.fc + 1, s.fs⟩
    | .stop ε => pure (.stop (W + a • ev i) ε, ⟨s.fc + 1, s.fs⟩)
    | .rej => pure (.rej, ⟨s.fc + 1, s.fs⟩)

/-- Continue after `cont` (costed). -/
def bindKC (r : PO n × KS) (f : Vec n → KS → Costed (PO n × KS)) : Costed (PO n × KS) :=
  match r with
  | (.cont W, s) => f W s
  | r => pure r

/-- Sweep: each firing computes its pairing (`2n + 1`). -/
def sweepKC : List (Fin n) → Vec n → KS → Costed (PO n × KS)
  | [], W, s => pure (.cont W, s)
  | i :: l, W, s => do
    tick (2 * n + 1)
    c.fireKC W i (c.p W i) s (sweepKC l)

/-- PD sort with the pairing vector `pv`: a scan (`2n`), a firing with the update of `pv` (`2n`). -/
def pdSortKC (C : Finset (Fin n)) : ℕ → Vec n → Vec n → KS → Costed (PO n × KS)
  | 0, _, _, s => pure (.oof, s)
  | f + 1, W, pv, s => do
    tick (2 * n)
    match (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < pv l)) with
    | none => pure (.cont W, s)
    | some l => do
      tick (2 * n)
      c.fireKC W l (pv l) s (fun W' s' => pdSortKC C f W' (c.updP pv (pv l) l) s')

/-- Corrections on the list `Jl` with pairings kept on `Jl` only: a scan (`|Jl|`), a firing (`1`) and the update
on `Jl` (`2|Jl|`). -/
def corrLoopKC (Jl : List (Fin n)) : ℕ → Vec n → Vec n → Costed (Option (Vec n))
  | 0, _, _ => pure none
  | f + 1, W, pv => do
    tick Jl.length
    match Jl.find? (fun l => decide (0 < pv l)) with
    | none => pure (some W)
    | some l => do
      tick (2 * Jl.length + 1)
      corrLoopKC Jl f (W + pv l • ev l) (fun m => if m ∈ Jl then pv m - pv l * c.G l m else pv m)

/-- Affine operation with the fold budget: the pairing vector and the sign test (`n(2n + 1) + n`); the level
(`2n + 1`); the budget test with `|J|` (`n + 1`); the fold: `foldTC`, `W + t`, the pairings of `W + t` and the list
`Jl` (`n(2n + 1) + 2n`), the corrections, the height check (`2n + 9`); the reflection branch (`12n + 13`). -/
def affOpKC (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) (s : KS) : Costed (PO n × KS) := do
  tick (n * (2 * n + 1) + n)
  if ∀ l ∈ J, c.p W l ≤ 0 then pure (.cont W, s)
  else do
    tick (2 * n + 1)
    if 0 < c.lev J d W then do
      tick (n + 1)
      if n < s.fs + J.card then pure (.rej, s)
      else do
        let t ← c.foldTC J d W (c.p W)
        tick (n * (2 * n + 1) + 2 * n)
        let r ← c.corrLoopKC (jList J) fc (W + t) (c.p (W + t))
        match r with
        | none => pure (.oof, ⟨s.fc, s.fs + J.card⟩)
        | some W' => do
          tick (2 * n + 9)
          pure (c.chk W', ⟨s.fc, s.fs + J.card⟩)
    else do
      tick (12 * n + 13)
      pure (c.affOp J d fc W, s)

/-- Sort a component: the affine test (`n(2n + 1)`); the marks (`n`) or the pairing vector (`n(2n + 1)`). -/
def sortCompKC (F : Fuel) (C : Finset (Fin n)) (b W : Vec n) (s : KS) : Costed (PO n × KS) := do
  tick (n * (2 * n + 1))
  if ∀ l ∈ C, gb c.G b l = 0 then do
    tick n
    c.affOpKC C (marks C b) F.corr W s
  else do
    tick (n * (2 * n + 1))
    c.pdSortKC C F.pd W (c.p W) s

/-- Sort the component of each listed label. -/
def sortAllKC (F : Fuel) (A : Finset (Fin n)) (b : Vec n) : List (Fin n) → Vec n → KS → Costed (PO n × KS)
  | [], W, s => pure (.cont W, s)
  | j :: l, W, s => do
    let C ← compKC c.G A j
    let r ← c.sortCompKC F C b W s
    bindKC r (sortAllKC F A b l)

/-- Enlarge: the choice (`chooseJC`), the pairing of the chosen label (`2n + 1`), the counted firing, the growth
vector of the new start vector (`n(2n + 1)`), its growth loop, the component and its sort. -/
def enlargeKC (F : Fuel) : ℕ → Finset (Fin n) → Vec n → Vec n → KS → Costed (PO n × KS)
  | 0, _, _, _, s => pure (.oof, s)
  | f + 1, A, b, W, s => do
    let oj ← c.chooseJC A W
    match oj with
    | none => pure (.stop W 1, s)
    | some j => do
      tick (2 * n + 1)
      c.fireKC W j (c.p W j) s fun W₁ s₁ => do
        tick (n * (2 * n + 1))
        let g ← growLoopC c.G (insert j A) F.grow (Function.update b j 1)
          (fun m => gb c.G (Function.update b j 1) m)
        match g with
        | .oof => pure (.oof, s₁)
        | .indef => pure (.reset W₁ (insert j A), s₁)
        | .ok b' => do
          let C ← compKC c.G (insert j A) j
          let r ← c.sortCompKC F C b' W₁ s₁
          bindKC r (enlargeKC F f (insert j A) b')

/-- One phase with counters: the pairing vector and the positive list (`n(2n + 1) + 3n`), the sweep, the set
`A` (`n`), the insertions, the sorts and the enlargement. -/
def phaseKSC (F : Fuel) (W : Vec n) : Costed (PO n × KS) := do
  tick (n * (2 * n + 1) + 3 * n)
  if c.posList W = [] then pure (.stop W 1, ⟨0, 0⟩)
  else do
    let r ← c.sweepKC (c.posList W) W ⟨0, 0⟩
    bindKC r fun W₁ s₁ => do
      tick n
      let g ← c.insertAllC F (c.posList W) ∅ 0
      match g with
      | .oof => pure (.oof, s₁)
      | .indef => pure (.reset W₁ (c.posList W).toFinset, s₁)
      | .ok b => do
        let r' ← c.sortAllKC F (c.posList W).toFinset b (c.posList W) W₁ s₁
        bindKC r' (c.enlargeKC F F.enl (c.posList W).toFinset b)

/-- One phase with the per-phase budgets, costed. -/
def phaseKC (F : Fuel) (W : Vec n) : Costed (PO n) := do
  let r ← c.phaseKSC F W
  pure r.1

end Ctx

/-! ### Costed outer machinery for a costed phase function -/

section GenericC

variable (phC : Ctx n → Vec n → Costed (PO n))

/-- A call, costed. -/
def callLoopGC (c : Ctx n) : ℕ → Vec n → Costed (Ctx.CO n)
  | 0, _ => pure .oof
  | k + 1, W => do
    let r ← phC c W
    match r with
    | .cont W' => pure (.ok W' 1)
    | .stop W' ε => pure (.ok W' ε)
    | .reset W' _ => callLoopGC c k W'
    | .rej => pure .rej
    | .oof => pure .oof

/-- The close-pair move of `stepPh` (value only). -/
def closeMove (E : Mat n) (h : Vec n) (x y : Fin n) : SO n :=
  if symA E x y = 1 then .next (colOp y (ev y - ev x))
  else if symA E x y = 2 then
    if h x - h x / (h y - h x) * (h y - h x) = 0 then .reject
    else .next (pdivMat x y (h x / (h y - h x)))
  else .reject

/-- One outer iteration, costed as in `stepPhC`. -/
def stepPhGC (F : Fuel) (E : Mat n) (h : Vec n) : Costed (SO n) := do
  tick (9 * n * n + 1)
  match choosePair E h with
  | none => pure .done
  | some (x, y) =>
    if h x = h y then pure .reject
    else do
      tick (n * n + 3 * n + 10)
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then pure (closeMove E h x y)
      else do
        let r ← callLoopGC phC c F.phases 0
        match r with
        | .ok W ε => do
          tick (2 * n)
          pure (.next (colOp y (ε • (ev y - W))))
        | .rej => pure .reject
        | .oof => pure .oof

/-- The outer loop, costed as in `loopPhC`. -/
def loopPhGC (F : Fuel) : ℕ → Mat n → Vec n → Costed (Res n)
  | 0, _, _ => pure .outOfFuel
  | f + 1, E, h => do
    let s ← stepPhGC phC F E h
    match s with
    | .done => pure (.ok E h)
    | .reject => pure .rejected
    | .next M => do
      tick (4 * n ^ 3 + 2 * n ^ 2)
      loopPhGC F f (Mᵀ * E * M) (h ᵥ* M)
    | .oof => pure .outOfFuel

/-- The whole run, costed as in `descendPhC`. -/
def descendPhGC (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : Costed (Res n) := do
  tick (n + 4 * n ^ 3 + 2 * n ^ 2)
  if (List.finRange n).any fun j => decide (h₀ j = 0) then pure .rejected
  else loopPhGC phC F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)

/-- A call with a phase budget, costed (the budget test is one comparison). -/
def callLoopLGC (c : Ctx n) : ℕ → ℕ → Vec n → Costed (Ctx.CO n × ℕ)
  | 0, _, _ => pure (.oof, 0)
  | _ + 1, 0, _ => do tick 1; pure (.rej, 0)
  | k + 1, N + 1, W => do
    tick 1
    let r ← phC c W
    match r with
    | .cont W' => pure (.ok W' 1, 1)
    | .stop W' ε => pure (.ok W' ε, 1)
    | .reset W' _ => do
      let q ← callLoopLGC c k N W'
      pure (q.1, q.2 + 1)
    | .rej => pure (.rej, 1)
    | .oof => pure (.oof, 1)

/-- One outer iteration with a phase budget, costed. -/
def stepPhLGC (F : Fuel) (E : Mat n) (h : Vec n) (N : ℕ) : Costed (SO n × ℕ) := do
  tick (9 * n * n + 1)
  match choosePair E h with
  | none => pure (.done, 0)
  | some (x, y) =>
    if h x = h y then pure (.reject, 0)
    else do
      tick (n * n + 3 * n + 10)
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then pure (closeMove E h x y, 0)
      else do
        let r ← callLoopLGC phC c F.phases N 0
        match r with
        | (.ok W ε, m) => do
          tick (2 * n)
          pure (.next (colOp y (ε • (ev y - W))), m)
        | (.rej, m) => pure (.reject, m)
        | (.oof, m) => pure (.oof, m)

/-- The outer loop with a global phase budget, costed (one subtraction for the remaining budget). -/
def loopPhLGC (F : Fuel) : ℕ → Mat n → Vec n → ℕ → Costed (Res n × ℕ)
  | 0, _, _, _ => pure (.outOfFuel, 0)
  | f + 1, E, h, N => do
    let s ← stepPhLGC phC F E h N
    match s with
    | (.done, m) => pure (.ok E h, m)
    | (.reject, m) => pure (.rejected, m)
    | (.next M, m) => do
      tick (4 * n ^ 3 + 2 * n ^ 2 + 1)
      let q ← loopPhLGC F f (Mᵀ * E * M) (h ᵥ* M) (N - m)
      pure (q.1, m + q.2)
    | (.oof, m) => pure (.outOfFuel, m)

/-- The whole run with a global phase budget, costed. -/
def descendPhLRunGC (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) : Costed (Res n × ℕ) := do
  tick (n + 4 * n ^ 3 + 2 * n ^ 2)
  if (List.finRange n).any fun j => decide (h₀ j = 0) then pure (.rejected, 0)
  else loopPhLGC phC F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) N

end GenericC

/-- **`descendPhK` with a step counter.** -/
def descendPhKC (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : Costed (Res n) :=
  descendPhGC (fun c W => c.phaseKC F W) F U h₀ fuel

/-- **`descendPhKL` with a step counter.** -/
def descendPhKLC (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) : Costed (Res n) := do
  let r ← descendPhLRunGC (fun c W => c.phaseKC F W) F U h₀ fuel N
  pure r.1

end QuiverMutation.SimpleDesc.Phase
