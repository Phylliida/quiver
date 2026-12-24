import QuiverMutation.SimpleDesc.EvictRepW

/-!
# LEVICT: PHASE with persistent sorting by local eviction (definitions)

`docs/adjacent-descent/simple-poly/LEVICT-PROOF.md` §0.2 (the rule of `LOCAL-EVICTION.md`). The outer iteration
is PHASE's (`Phase.stepPh`: pair choice, close-pair moves, one frame write per call); only the **call** differs.

**Call** (`evCall`, state `St`): the accumulated subtraction `W` (target `e_y − W`), the **residents** `A ⊆ S`,
their **residence totals** `R` (subtraction at a resident since its last admission; bookkeeping only), the
admission counter `k`, the block **snapshot** `snap` and the set `srv` of labels admitted in the current block.
One **selection step** (`sel`):
1. *Exhaustion*: if no label of `S` pairs positively, the call ends (`ε = 1`).
2. *Entrant* (`entrant`): when `k ≡ 0 (mod n)` a block starts (`snap` = positive labels of `S`, `srv = ∅`);
   *service*: the least unserved snapshot label (with positive pairing — by Lemma 3.3 this guard never matters);
   otherwise *fill*: a positive label of `S` with the fewest resident neighbours.
3. *Pruning* (`prune`): while `A ∪ {x}` is not PSD (exact clear-at-7 test `test`), evict `K ∖ {x}` where `K`
   (`witnessSet`) is obtained from `A ∪ {x}` by one pass of "drop a resident if the rest stays indefinite": an
   inclusion-minimal non-PSD set, hence connected, containing `x`, of size `≤ 10` (`EvictPrune.lean`). Each
   eviction is one *event*.
4. *Admission*: `A ← A ∪ {x}`, fire `x` with its pairing, height check.
5. *Sort of the new component* `J` of `x` in `A` (`sortJ`): affine (the growth vector vanishes on `J`) — PHASE's
   affine operation `affOp` (rounded fold, or fallback; one height check); positive definite — `pdEv`: the
   positive play is evaluated in bulk without checks (`corrLoop`), and committed if its endpoint passes the
   height check, otherwise *replayed* with a check after every firing (Lemma 2.3). The replay order is free
   (`LEVICT-PROOF.md` §0.2, "any `i`"): it is the field `EvFuel.rep` (any `Rep`, i.e. any replay satisfying
   `ReplayOK`, `EvictRep.lean`); the default `Rep.least` is PHASE's least-first `Ctx.pdSort` (the original rule),
   `Rep.work` the worklist replay `pdRepW` (`EvictRepW.lean`; `descendEvW`).

All loops have explicit fuel (`EvFuel`); all functions are computable.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Phase

variable {n : ℕ}

/-- Fuels of the eviction rule: growth increments per PSD test, firings per PD sort, corrections per fold,
admissions per call, events per admission; and the **PD replay** (`LEVICT-PROOF.md` §0.2 step 5, "any `i`"): any
replay satisfying `ReplayOK` (`EvictRep.lean`), by default PHASE's least-first `Ctx.pdSort` (the original rule). -/
structure EvFuel where
  grow : ℕ
  pd : ℕ
  corr : ℕ
  adm : ℕ
  prune : ℕ
  rep : Rep := Rep.least

/-- The PHASE fuel record with the same growth/PD/correction fuels. -/
def EvFuel.ph (F : EvFuel) : Fuel := ⟨0, F.grow, F.pd, F.corr, 0⟩

/-- Indefiniteness flag of a growth outcome. -/
def isIndef : GO n → Bool
  | .indef => true
  | _ => false

/-- **PSD test** of a set `P`: insert its labels in increasing order into the growth vector (clear-at-7). -/
def test (c : Ctx n) (F : EvFuel) (P : Finset (Fin n)) : GO n := c.insertAll F.ph (toL P) ∅ 0

/-- One pass of minimization: keep `x`; drop a listed label if the rest is still indefinite. -/
def shrink (c : Ctx n) (F : EvFuel) (x : Fin n) : List (Fin n) → Finset (Fin n) → Finset (Fin n)
  | [], K => K
  | l :: ls, K =>
    if l ≠ x ∧ isIndef (test c F (K.erase l)) = true then shrink c F x ls (K.erase l) else shrink c F x ls K

/-- **The eviction set** `K` for the entrant `x` and residents `A` (step 3); `K ∖ {x}` is evicted. -/
def witnessSet (c : Ctx n) (F : EvFuel) (x : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  shrink c F x (toL A) (insert x A)

/-- Outcome of pruning: the final residents, the growth vector of `A ∪ {x}`, the evicted sets (one per event, in
order); or out of fuel. -/
inductive PR (n : ℕ) where
  | ok : Finset (Fin n) → Vec n → List (Finset (Fin n)) → PR n
  | oof : PR n

/-- **Pruning** (step 3): evict witness sets until `A ∪ {x}` is PSD. -/
def prune (c : Ctx n) (F : EvFuel) (x : Fin n) : ℕ → Finset (Fin n) → PR n
  | 0, _ => .oof
  | k + 1, A =>
    match test c F (insert x A) with
    | .ok b => .ok A b []
    | .indef =>
      match prune c F x k (A \ witnessSet c F x A) with
      | .ok A' b evs => .ok A' b ((witnessSet c F x A).erase x :: evs)
      | .oof => .oof
    | .oof => .oof

/-- The positive labels of `S`. -/
def posSet (c : Ctx n) (W : Vec n) : Finset (Fin n) := Finset.univ.filter fun j => c.inS j ∧ 0 < c.p W j

/-- **Entrant** (step 2): the least unserved positive snapshot label; otherwise a positive label of `S` with the
fewest resident neighbours (least such). -/
def entrant (c : Ctx n) (A snap srv : Finset (Fin n)) (W : Vec n) : Fin n :=
  match (List.finRange n).find? (fun j => decide (j ∈ snap) && decide (j ∉ srv) && decide (c.inS j) &&
      decide (0 < c.p W j)) with
  | some j => j
  | none => ((toL (posSet c W)).argmin (c.nbr A)).getD c.y

/-- **PD sort with bulk evaluation and one replay** (Lemma 2.3) with the replay `r`: the positive play without
checks; commit its endpoint if it passes the height check, otherwise replay with a check after every firing. -/
def pdEvR (r : Rep) (c : Ctx n) (C : Finset (Fin n)) (fuel : ℕ) (W : Vec n) : PO n :=
  match c.corrLoop C fuel W with
  | none => .oof
  | some W' =>
    match hcheck c.H (c.ht W') with
    | .cont => .cont W'
    | _ => r.f n c C fuel W

/-- The PD step of the original rule (least-first replay `Ctx.pdSort`); `pdEvR Rep.least = pdEv` (`rfl`). -/
def pdEv (c : Ctx n) (C : Finset (Fin n)) (fuel : ℕ) (W : Vec n) : PO n :=
  match c.corrLoop C fuel W with
  | none => .oof
  | some W' =>
    match hcheck c.H (c.ht W') with
    | .cont => .cont W'
    | _ => c.pdSort C fuel W

lemma pdEvR_least (c : Ctx n) (C : Finset (Fin n)) (fuel : ℕ) (W : Vec n) :
    pdEvR Rep.least c C fuel W = pdEv c C fuel W := rfl

/-- **Sort of the new component** `C` with growth vector `b` (step 5; PD replay `F.rep`). -/
def sortJ (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) : PO n :=
  if ∀ l ∈ C, gb c.G b l = 0 then c.affOp C (Ctx.marks C b) F.corr W else pdEvR F.rep c C F.pd W

/-- The state of a call at a selection time. -/
structure St (n : ℕ) where
  /-- accumulated subtraction `U_call` -/
  W : Vec n
  /-- residents -/
  A : Finset (Fin n)
  /-- residence totals -/
  R : Vec n
  /-- admissions so far -/
  k : ℕ
  /-- block snapshot -/
  snap : Finset (Fin n)
  /-- labels admitted in the current block -/
  srv : Finset (Fin n)

/-- The initial call state. -/
def St.init : St n := ⟨0, ∅, 0, 0, ∅, ∅⟩

/-- Outcome of a selection step. -/
inductive SR (n : ℕ) where
  | next : St n → SR n
  | stop : Vec n → ℤ → SR n
  | rej : SR n
  | oof : SR n

/-- The new residence totals after an admission of `x` with residents `A'` (old total `W`, new total `W'`). -/
def newR (A' : Finset (Fin n)) (x : Fin n) (R W W' : Vec n) : Vec n :=
  fun l => if l ∈ A' then (if l = x then 0 else R l) + (W' l - W l) else 0

/-- **One admission** of the entrant `x` (steps 3–5), with the block bookkeeping `snap`, `srv`. -/
def admitStep (c : Ctx n) (F : EvFuel) (s : St n) (snap srv : Finset (Fin n)) (x : Fin n) : SR n :=
  match prune c F x F.prune s.A with
  | .oof => .oof
  | .ok A b _ =>
    let A' := insert x A
    match (c.chk (c.fire s.W x)).bind (sortJ c F (Phase.comp c.G A' x) b) with
    | .cont W' => .next ⟨W', A', newR A' x s.R s.W W', s.k + 1, snap, insert x srv⟩
    | .stop W' ε => .stop W' ε
    | .reset _ _ => .oof
    | .rej => .rej
    | .oof => .oof

/-- **One selection step** (steps 1–5). -/
def sel (c : Ctx n) (F : EvFuel) (s : St n) : SR n :=
  if ∀ j, c.inS j → c.p s.W j ≤ 0 then .stop s.W 1
  else
    let snap := if s.k % n = 0 then posSet c s.W else s.snap
    let srv := if s.k % n = 0 then ∅ else s.srv
    admitStep c F s snap srv (entrant c s.A snap srv s.W)

/-- The selection loop with fuel. -/
def evLoop (c : Ctx n) (F : EvFuel) : ℕ → St n → Ctx.CO n
  | 0, _ => .oof
  | k + 1, s =>
    match sel c F s with
    | .next s' => evLoop c F k s'
    | .stop W ε => .ok W ε
    | .rej => .rej
    | .oof => .oof

/-- **A call of LEVICT.** -/
def evCall (c : Ctx n) (F : EvFuel) : Ctx.CO n := evLoop c F F.adm St.init

/-- The outer result of a call on target `y`. -/
def callSO (y : Fin n) : Ctx.CO n → SO n
  | .ok W ε => .next (colOp y (ε • (ev y - W)))
  | .rej => .reject
  | .oof => .oof

/-- **One outer iteration of LEVICT** (PHASE's, with the eviction call). -/
def stepEv (F : EvFuel) (E : Mat n) (h : Vec n) : SO n :=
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
      else callSO y (evCall c F)

/-- The outer loop with fuel. -/
def loopEv (F : EvFuel) : ℕ → Mat n → Vec n → Res n
  | 0, _, _ => .outOfFuel
  | f + 1, E, h =>
    match stepEv F E h with
    | .done => .ok E h
    | .reject => .rejected
    | .next M => loopEv F f (Mᵀ * E * M) (h ᵥ* M)
    | .oof => .outOfFuel

/-- **LEVICT** with fuel: reject a zero initial height, normalize signs, run the loop. -/
def descendEv (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : Res n :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then .rejected
  else loopEv F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)

/-! ### The replay choice -/

/-- The same fuels with the replay `r`. -/
def EvFuel.withRep (F : EvFuel) (r : Rep) : EvFuel := { F with rep := r }

/-- The same fuels with the worklist replay `pdRepW` (`EvictRepW.lean`). -/
def EvFuel.work (F : EvFuel) : EvFuel := F.withRep Rep.work

/-- **LEVICT with the PD replay `r`** (any replay satisfying `ReplayOK`). -/
def descendEvR (r : Rep) (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : Res n :=
  descendEv (F.withRep r) U h₀ fuel

/-- **LEVICT with the worklist PD replay** `pdRepW`. -/
def descendEvW (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : Res n := descendEvR Rep.work F U h₀ fuel

lemma descendEvW_eq (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) :
    descendEvW F U h₀ fuel = descendEv F.work U h₀ fuel := rfl

/-- The original rule is the case of the least-first replay. -/
lemma descendEv_eq_R (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) :
    descendEv F U h₀ fuel = descendEvR F.rep F U h₀ fuel := by
  cases F; rfl

end QuiverMutation.SimpleDesc.Evict
