import QuiverMutation.SkewP.UnitGlueS

/-!
# (SKEWP port, skew-symmetrizable) The one-vertex extension algorithm (computable, with a step counter)

Mechanical port of `UnitAlgoDefs.lean` to skew-symmetrizable `B` (symmetrizer `ds`), see `SkewP/UnitAdmS.lean`.
Guard `|b_ij| ≤ 4`, fuel `n^8 + 1`.
-/

namespace QuiverMutation.SkewP

open Matrix Costed QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {ds : Fin n → ℤ}


namespace UnitAlgoS

open QuiverMutation.UnitAlgo

/-- The outcome of a source game, with the final matrix and the whole mutation list. -/
inductive GOut (n : ℕ) where
  | done (M : Mat n) (ms : List (Fin n))
  | blocked (M : Mat n) (ms : List (Fin n))
  | failed

/-- The guard: every entry is in `[-4, 4]` (skew-symmetrizable finite/affine classes have `|b_ij| ≤ 4`). -/
def guardOK (M : Mat n) : Bool := decide (∀ i j, |M i j| ≤ 4)

/-! ### Step counts -/

/-- A mutation followed by the guard. -/
def cMut (n : ℕ) : ℕ := 16 * n * n

/-- `ancSet`: the initial filter and `n` rounds of predecessor closure. -/
def cAnc (n : ℕ) : ℕ := 2 * n ^ 3 + 3 * n ^ 2 + 2 * n

/-- One round of the ancestor loop: `ancSet`, the emptiness test, the source scan. -/
def cSrc (n : ℕ) : ℕ := cAnc n + n + n * (2 * n + 1)

/-- One round of the game before the firing: the positivity scan and the search for a pickable vertex. -/
def cPick (n : ℕ) : ℕ := 2 * n + n * (cAnc n + 2 * n + 2)

/-- The acyclicity check. -/
def cCheck (n : ℕ) : ℕ := n * (cAnc n + n + 2) + 2 * n * n

/-- The rounds of a source game. -/
def fuel (n : ℕ) : ℕ := n ^ 8 + 1

/-! ### The algorithm -/

/-- Mutate at `k` and check the guard (`none`: abandon). -/
def mutG (k : Fin n) (M : Mat n) (ms : List (Fin n)) : Costed (Option (Mat n × List (Fin n))) :=
  tick (cMut n) >>= fun _ => pure (if guardOK (mutate k M) then some (mutate k M, ms ++ [k]) else none)

/-- `mutG` for compiled code: the mutated matrix is materialized once (`MatArr.lean`), so the states of the games
are array reads instead of nested closures. -/
def mutGFast (k : Fin n) (M : Mat n) (ms : List (Fin n)) : Costed (Option (Mat n × List (Fin n))) :=
  tick (cMut n) >>= fun _ =>
    let M' : Mat n := arrMat (matArr (mutate k M))
    pure (if guardOK M' then some (M', ms ++ [k]) else none)

/-- Compiled code runs `mutGFast` (a proved equation). -/
@[csimp] theorem mutG_eq_mutGFast : @mutG = @mutGFast := by
  funext n k M ms
  simp only [mutG, mutGFast, arrMat_matArr]

/-- `a` is a source of `H`. -/
def isSrcB (M : Mat n) (H : Finset (Fin n)) (a : Fin n) : Bool := decide (∀ j ∈ H, 0 ≤ M a j)

/-- Mutate the strict `H`-ancestors of `i`, one source of `H` at a time. -/
def ancLoop (H : Finset (Fin n)) (i : Fin n) :
    ℕ → Mat n → List (Fin n) → Costed (Option (Mat n × List (Fin n)))
  | 0, M, ms => tick (cAnc n + n) >>= fun _ => pure (if ancSet M H i = ∅ then some (M, ms) else none)
  | f + 1, M, ms => tick (cSrc n) >>= fun _ =>
    if ancSet M H i = ∅ then pure (some (M, ms)) else
    match (List.finRange n).find? (fun a => decide (a ∈ ancSet M H i) && isSrcB M H a) with
    | none => pure none
    | some a => mutG a M ms >>= fun r =>
      match r with
      | none => pure none
      | some (M', ms') => ancLoop H i f M' ms'

/-- `i ∈ H`, `z_i > 0`, and every strict `H`-ancestor of `i` has `z = 0`. -/
def pickB (M : Mat n) (H : Finset (Fin n)) (d i : Fin n) : Bool :=
  decide (i ∈ H ∧ 0 < M d i ∧ ∀ a ∈ ancSet M H i, M d a = 0)

/-- Mutate the strict ancestors of `i`, then `i`. -/
def fireC (H : Finset (Fin n)) (i : Fin n) (M : Mat n) (ms : List (Fin n)) :
    Costed (Option (Mat n × List (Fin n))) :=
  ancLoop H i n M ms >>= fun r =>
  match r with
  | none => pure none
  | some (M1, ms1) => mutG i M1 ms1

/-- **The source game** `(H, d)` with `f` rounds. -/
def gameC (H : Finset (Fin n)) (d : Fin n) : ℕ → Mat n → List (Fin n) → Costed (GOut n)
  | 0, _, _ => pure .failed
  | f + 1, M, ms => tick (cPick n) >>= fun _ =>
    if ∀ i ∈ H, M d i ≤ 0 then pure (.done M ms) else
    match (List.finRange n).find? (pickB M H d) with
    | none => pure (.blocked M ms)
    | some i => fireC H i M ms >>= fun r =>
      match r with
      | none => pure .failed
      | some (M', ms') => gameC H d f M' ms'

/-- The intermediate insertions: the games `(I, u)` for `u ≠ v` in the order of the list. -/
def insLoop (v : Fin n) :
    List (Fin n) → Finset (Fin n) → Mat n → List (Fin n) → Costed (Option (Mat n × List (Fin n)))
  | [], _, M, ms => pure (some (M, ms))
  | u :: us, I, M, ms => tick 1 >>= fun _ =>
    if u = v then insLoop v us I M ms else
    gameC I u (fuel n) M ms >>= fun g =>
    match g with
    | .done M' ms' => insLoop v us (insert u I) M' ms'
    | _ => pure none

/-- The ranking of the final check. -/
def rk (M : Mat n) (i : Fin n) : ℕ := n * (ancSet M Finset.univ i).card + i.val

/-- **The acyclicity check**: `rk` increases along every arrow. -/
def checkC (M : Mat n) : Costed Bool :=
  tick (cCheck n) >>= fun _ => pure (decide (∀ i j, 0 < M i j → rk M i < rk M j))

/-- After a blocked final game: the pivot game at the first `p ≠ v` with `z_p > 0`. -/
def pivotC (M : Mat n) (ms : List (Fin n)) (v : Fin n) : Costed Bool :=
  tick (2 * n) >>= fun _ =>
  match (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) with
  | none => pure false
  | some p => gameC (Finset.univ.erase p) p (fuel n) M ms >>= fun g =>
    match g with
    | .done M' _ => checkC M'
    | _ => pure false

/-- **The extension for a choice of `v`.** -/
def extC (B : Mat n) (v : Fin n) : Costed Bool :=
  insLoop v (List.finRange n) ∅ B [] >>= fun r =>
  match r with
  | none => pure false
  | some (M, ms) => gameC (Finset.univ.erase v) v (fuel n) M ms >>= fun g =>
    match g with
    | .done M' _ => checkC M'
    | .blocked M' ms' => pivotC M' ms' v
    | .failed => pure false

/-- `l.any p`, running every test. -/
def anyL {α : Type} : List α → (α → Costed Bool) → Costed Bool
  | [], _ => pure false
  | a :: l, p => p a >>= fun b => anyL l p >>= fun c => pure (b || c)

end UnitAlgoS

open UnitAlgoS in
/-- **The one-vertex extension algorithm.** -/
def decideUnitCS {n : ℕ} (B : Mat n) : Costed Bool :=
  tick (n * n * (Nat.size (maxAbs B) + 1)) >>= fun _ =>
  if guardOK B then anyL (List.finRange n) (extC B) else pure false

end QuiverMutation.SkewP
