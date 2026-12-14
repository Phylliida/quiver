import QuiverMutation.SimpleDesc.PhaseRule

/-!
# LPB: the phase count of PHASE and the phase-limited rule (`LPB-PROOF.md` §0.1, Corollary LPB-L, §9)

* `Ctx.callCnt F k W` is the number of evaluations of `Ctx.phase` made by `Ctx.callLoop F k W`; `stepCnt`,
  `loopCnt`, `descendPhCnt` sum it along `stepPh`, `loopPh`, `descendPh` (the phase count `Φ = #calls + #resets`
  of `LPB-PROOF.md` §0.1). Nothing in `PhaseRule.lean` is changed.
* `descendPhLRun F U h₀ fuel N` is PHASE with one **global budget** `N` of phase evaluations, threaded through the
  calls: a call that asks for a phase when the budget is exhausted **rejects**. It returns the result and the
  number of evaluations of `Ctx.phase` it made. `descendPhL` is its result.

Main facts: `descendPhLRun_eq` (the limited run is the unlimited run if its phase count fits the budget, and a
rejection after exactly `N` evaluations otherwise), hence `descendPhL_cnt_le` (every input: at most `N`
evaluations) and `descendPhL_eq` (`descendPhCnt ≤ N → descendPhL = descendPh`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix

variable {n : ℕ}

namespace Ctx

variable (c : Ctx n)

/-- **Phase count of a call**: the number of evaluations of `Ctx.phase` made by `callLoop F k W`. -/
def callCnt (F : Fuel) : ℕ → Vec n → ℕ
  | 0, _ => 0
  | k + 1, W =>
    match c.phase F W with
    | .reset W' _ => callCnt F k W' + 1
    | _ => 1

/-- **A call with a budget** `N` of phase evaluations: as `callLoop`, but a phase requested with budget `0`
rejects. Returns the outcome and the number of evaluations of `Ctx.phase` made. -/
def callLoopL (F : Fuel) : ℕ → ℕ → Vec n → CO n × ℕ
  | 0, _, _ => (.oof, 0)
  | _ + 1, 0, _ => (.rej, 0)
  | k + 1, N + 1, W =>
    match c.phase F W with
    | .cont W' => (.ok W' 1, 1)
    | .stop W' ε => (.ok W' ε, 1)
    | .reset W' _ => ((callLoopL F k N W').1, (callLoopL F k N W').2 + 1)
    | .rej => (.rej, 1)
    | .oof => (.oof, 1)

/-- The limited call is the call if its phase count fits the budget, else a rejection after `N` phases. -/
theorem callLoopL_eq (F : Fuel) : ∀ (k N : ℕ) (W : Vec n),
    c.callLoopL F k N W = if c.callCnt F k W ≤ N then (c.callLoop F k W, c.callCnt F k W) else (.rej, N)
  | 0, N, W => by simp [callLoopL, callCnt, callLoop]
  | k + 1, 0, W => by
    have : 1 ≤ c.callCnt F (k + 1) W := by
      simp only [callCnt]; split <;> omega
    simp only [callLoopL, if_neg (show ¬ c.callCnt F (k + 1) W ≤ 0 by omega)]
  | k + 1, N + 1, W => by
    have ih := callLoopL_eq F k N
    rcases hph : c.phase F W with W' | ⟨W', ε⟩ | ⟨W', A⟩ | _ | _ <;>
      simp only [callLoopL, callCnt, callLoop, hph]
    · simp
    · simp
    · rw [ih]
      by_cases hle : c.callCnt F k W' ≤ N
      · simp [hle]
      · simp [hle]
    · simp
    · simp

end Ctx

/-- Phase count of an outer iteration: the phases of its call (`0` if it makes no call). -/
def stepCnt (F : Fuel) (E : Mat n) (h : Vec n) : ℕ :=
  match choosePair E h with
  | none => 0
  | some (x, y) =>
    if h x = h y then 0
    else
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then 0
      else c.callCnt F F.phases 0

/-- **One outer iteration with a budget** `N`: as `stepPh`, with the limited call. Returns the outcome and the
number of phase evaluations made. -/
def stepPhL (F : Fuel) (E : Mat n) (h : Vec n) (N : ℕ) : SO n × ℕ :=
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
        match c.callLoopL F F.phases N 0 with
        | (.ok W ε, m) => (.next (colOp y (ε • (ev y - W))), m)
        | (.rej, m) => (.reject, m)
        | (.oof, m) => (.oof, m)

theorem stepPhL_eq (F : Fuel) (E : Mat n) (h : Vec n) (N : ℕ) :
    stepPhL F E h N = if stepCnt F E h ≤ N then (stepPh F E h, stepCnt F E h) else (.reject, N) := by
  unfold stepPhL stepCnt stepPh
  rcases choosePair E h with _ | ⟨x, y⟩
  · simp
  simp only
  split_ifs <;> try simp_all
  all_goals rw [Ctx.callLoopL_eq]
  · rw [if_pos (by assumption)]
    rcases (⟨E, h, y⟩ : Ctx n).callLoop F F.phases 0 with ⟨W, ε⟩ | _ | _ <;> rfl
  · rw [if_neg (by omega)]

/-- Phase count of the outer loop. -/
def loopCnt (F : Fuel) : ℕ → Mat n → Vec n → ℕ
  | 0, _, _ => 0
  | f + 1, E, h =>
    stepCnt F E h +
      match stepPh F E h with
      | .next M => loopCnt F f (Mᵀ * E * M) (h ᵥ* M)
      | _ => 0

/-- **The outer loop with a global budget** `N` of phase evaluations. Returns the result and the number of phase
evaluations made. -/
def loopPhL (F : Fuel) : ℕ → Mat n → Vec n → ℕ → Res n × ℕ
  | 0, _, _, _ => (.outOfFuel, 0)
  | f + 1, E, h, N =>
    match stepPhL F E h N with
    | (.done, m) => (.ok E h, m)
    | (.reject, m) => (.rejected, m)
    | (.next M, m) => ((loopPhL F f (Mᵀ * E * M) (h ᵥ* M) (N - m)).1,
        m + (loopPhL F f (Mᵀ * E * M) (h ᵥ* M) (N - m)).2)
    | (.oof, m) => (.outOfFuel, m)

theorem loopPhL_eq (F : Fuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (N : ℕ),
    loopPhL F f E h N = if loopCnt F f E h ≤ N then (loopPh F f E h, loopCnt F f E h) else (.rejected, N)
  | 0, E, h, N => by simp [loopPhL, loopCnt, loopPh]
  | f + 1, E, h, N => by
    simp only [loopPhL, loopCnt, loopPh]
    rw [stepPhL_eq]
    by_cases hs : stepCnt F E h ≤ N
    · rw [if_pos hs]
      rcases stepPh F E h with _ | _ | M | _
      · simp [hs]
      · simp [hs]
      · simp only
        rw [loopPhL_eq F f]
        by_cases hl : loopCnt F f (Mᵀ * E * M) (h ᵥ* M) ≤ N - stepCnt F E h
        · rw [if_pos hl, if_pos (by omega)]
        · rw [if_neg hl, if_neg (by omega)]
          simp only [Prod.mk.injEq, true_and]; omega
      · simp [hs]
    · rw [if_neg hs, if_neg (by omega)]

/-- **Phase count of PHASE**: the number of evaluations of `Ctx.phase` in the run `descendPh F U h₀ fuel`
(`LPB-PROOF.md` §0.1: `Φ = #calls + #resets`). -/
def descendPhCnt (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : ℕ :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then 0
  else loopCnt F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)

/-- **PHASE with a global phase budget** `N` (`LPB-PROOF.md` Corollary LPB-L): the result and the number of
evaluations of `Ctx.phase` made. -/
def descendPhLRun (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) : Res n × ℕ :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then (.rejected, 0)
  else loopPhL F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) N

/-- The result of PHASE with a global phase budget `N`. -/
def descendPhL (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) : Res n := (descendPhLRun F U h₀ fuel N).1

/-- **The limited run**: if the phase count of PHASE fits the budget, the limited run is PHASE (same result, same
number of phase evaluations); otherwise it rejects after exactly `N` phase evaluations. -/
theorem descendPhLRun_eq (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) :
    descendPhLRun F U h₀ fuel N =
      if descendPhCnt F U h₀ fuel ≤ N then (descendPh F U h₀ fuel, descendPhCnt F U h₀ fuel)
      else (.rejected, N) := by
  unfold descendPhLRun descendPhCnt descendPh
  split_ifs <;> simp_all [loopPhL_eq]

/-- **Every input**: PHASE with a global budget `N` evaluates `Ctx.phase` at most `N` times. -/
theorem descendPhL_cnt_le (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) :
    (descendPhLRun F U h₀ fuel N).2 ≤ N := by
  rw [descendPhLRun_eq]; split_ifs with h
  · exact h
  · exact le_rfl

/-- If the phase count fits the budget, the limited rule returns the result of PHASE. -/
theorem descendPhL_eq {F : Fuel} {U : Mat n} {h₀ : Vec n} {fuel N : ℕ} (h : descendPhCnt F U h₀ fuel ≤ N) :
    descendPhL F U h₀ fuel N = descendPh F U h₀ fuel := by
  unfold descendPhL; rw [descendPhLRun_eq, if_pos h]

end QuiverMutation.SimpleDesc.Phase
