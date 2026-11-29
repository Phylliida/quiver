import QuiverMutation.Affine.Macro

/-!
# The fueled affine macro (computable)

`affMacroF A O X S y` is the affine macro with every loop bounded by explicit fuel, for heights below
`h_min · 2^X`:

* **a budget** `2^X` on the total fired value (legal plays from heights `≤ h_min 2^X` fire less): a firing
  beyond it stops the simulation (`simPB`), a computed state beyond it counts as flagged (`flagX`); so every
  oracle query is on a vector `Γ y − Σ F_σ Γ σ` with `Σ |F_σ| ≤ 2^X`. The budget only uses pairings, so the
  macro commutes with frame changes;
* **no oracle search**: the upper end of the parameter range is computed from `X` (`Uf`, `N = 2^X + 1`);
* **shears without `δ`**: a positive play of `classBound m + 1` letters from `(1, …, 1)` has two inversion
  roots in one class modulo `δ` (`discF`); their difference is a positive null vector `δ`, so the shear
  `s_u s_{u+δ}` has functional `(u, ·)`. Conjugating to the simple roots along path words (`pathWords`)
  gives shears with functionals the rows of `M` (`shearF`);
* **coefficients** by a verified Gaussian elimination (`gsolve`), capped by a Cramer bound (`cvB`);
* the tail fuel `classBound m · (m · b(δ) + 1) + 1`, the block fuel `classBound m + 1`.

No fallback is needed: on valid inputs the fast path finishes each affine component.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel UGFinite

set_option linter.unusedSectionVars false

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ} (O : Oracle φ) (S : Finset (Fin n)) (y : Fin n)

/-! ### The fired-total budget -/

/-- The simulation with a budget on the total fired value: a firing beyond the budget stops it. Returns the
state, whether it finished, and the remaining budget. -/
def simPB (P : Finset (Fin n)) : ℕ → ℕ → (Fin n → Vec n) → Costed ((Fin n → Vec n) × Bool × ℕ)
  | 0, b, Γ => pure (Γ, false, b)
  | f + 1, b, Γ => do
    let t ← tposC O A S y Γ
    if t then pure (Γ, true, b)
    else match selC A P y Γ with
      | none => pure (Γ, true, b)
      | some σ => do
        tick (4 * n * n * n + 4)
        if (posR A Γ y σ).toNat ≤ b then simPB P f (b - (posR A Γ y σ).toNat) (fireAt A Γ y σ)
        else pure (Γ, false, b)

/-- The total fired value of an extended matrix on the positions `p` (absolute values). -/
def firedSum {m : ℕ} (X : EMat (Fin m)) (p : Fin m → ℤ) : ℕ := ∑ a, (actR X p a).natAbs

/-! ### A discrepancy from a positive play -/

/-- A positive play of at most `s` letters (least positive coordinate first). -/
def playList {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : (Fin m → ℤ) → ℕ → List (Fin m)
  | _, 0 => []
  | q, s + 1 => match firstPos q with
    | none => []
    | some a => a :: playList M (fireG M q a) s

/-- The inversion root of letter `j`: `rootW (w.take j) (e w_j)`. -/
def invRoot {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (w : List (Fin m)) (a0 : Fin m) (j : ℕ) : Fin m → ℤ :=
  rootW M (w.take j) (UGFinite.e (w.getD j a0))

/-- The first pair `j < j'` of inversion roots in one class (`Q (z_j − z_j') = 0`). -/
def findPair {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (w : List (Fin m)) (a0 : Fin m) : Option (ℕ × ℕ) :=
  ((List.range w.length).flatMap fun j => (List.range w.length).filterMap fun j' =>
    if j < j' ∧ Q M (invRoot M w a0 j - invRoot M w a0 j') (invRoot M w a0 j - invRoot M w a0 j') = 0
    then some (j, j') else none).head?

/-- The discrepancy: `(δ, w_u, a_u, w_u', a_u')` with `rootW w_u' (e a_u') = rootW w_u (e a_u) + δ`, `δ > 0`. -/
def discF {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (a0 : Fin m) :
    Option ((Fin m → ℤ) × List (Fin m) × Fin m × List (Fin m) × Fin m) :=
  let w := playList M (fun _ => 1) (classBound m + 1)
  match findPair M w a0 with
  | none => none
  | some (j, j') =>
    if decide (∀ i, 0 < invRoot M w a0 j' i - invRoot M w a0 j i) then
      some (invRoot M w a0 j' - invRoot M w a0 j, w.take j, w.getD j a0, w.take j', w.getD j' a0)
    else if decide (∀ i, 0 < invRoot M w a0 j i - invRoot M w a0 j' i) then
      some (invRoot M w a0 j - invRoot M w a0 j', w.take j', w.getD j' a0, w.take j, w.getD j a0)
    else none

/-! ### Path words and shears -/

/-- One step along an edge `p — c`: `s_p s_c` maps `e_p` to `e_c` if `M p c = −1`; `s_p` maps `e_p` to
`−e_p ≡ e_c` if `M p c = −2`. -/
def stepWord {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (p c : Fin m) : List (Fin m) :=
  if M p c = -2 then [p] else [p, c]

/-- One round of the path search. -/
def pathsStep {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (paths : Fin m → Option (List (Fin m))) :
    Fin m → Option (List (Fin m)) := fun c =>
  match paths c with
  | some π => some π
  | none => match (List.finRange m).find? (fun p => (paths p).isSome && decide (M p c ≠ 0)) with
    | none => none
    | some p => (paths p).map fun π => stepWord M p c ++ π

/-- Path words from `a`: `rootW (π c) (e a) ≡ e c` modulo `δ`. -/
def pathWords {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (a : Fin m) : Fin m → Option (List (Fin m)) :=
  (pathsStep M)^[m] fun c => if c = a then some [] else none

/-- Shear data: a positive null vector and, for each node `c`, a word acting as `x ↦ x − (e_c, x) δ`. -/
structure ShearF (m : ℕ) where
  δ : Fin m → ℤ
  words : Fin m → List (Fin m)

/-- The shear data. -/
def shearF {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (a0 : Fin m) : Option (ShearF m) :=
  match discF M a0 with
  | none => none
  | some (δ, wu, au, wu', au') =>
    let base := wu.reverse ++ (reflWord wu au ++ reflWord wu' au') ++ wu
    if decide (∀ c, (pathWords M au c).isSome) then
      some ⟨δ, fun c => (pathWords M au c).getD [] ++ base ++ ((pathWords M au c).getD []).reverse⟩
    else none

/-! ### A verified linear solver -/

/-- Gaussian elimination: eliminate the first variable with the first row having a nonzero first entry. -/
def gsolve : (k : ℕ) → (Fin k → Fin k → ℚ) → (Fin k → ℚ) → Fin k → ℚ
  | 0, _, _ => Fin.elim0
  | k + 1, M, r =>
    match (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) with
    | none => fun _ => 0
    | some i =>
      let x' := gsolve k (fun j l => M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ)
        (fun j => r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i)
      Fin.cons ((r i - ∑ l, M i l.succ * x' l) / M i 0) x'

/-- The index embedding `Fin (m − 1) → Fin m`. -/
def emb {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i.val, by have := i.isLt; omega⟩

/-- Coefficients of a functional killing `δ` in the rows of `M` other than the last one. -/
def coeffF {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℚ) : Fin (m - 1) → ℚ :=
  gsolve (m - 1) (fun i j => (M (emb j) (emb i) : ℚ)) (fun i => v (emb i))

/-- The Cramer bound on the coefficients: `m! · max(2, B)^m`. -/
def cvB (m B : ℕ) : ℚ := ((m.factorial * (max 2 B) ^ m : ℕ) : ℚ)

/-- The integer numerators `b(δ) v_j = b(δ) p_j − ℓ b_j`, summed in absolute value. -/
def bvBound {m : ℕ} (p b δ : Fin m → ℤ) : ℕ := ∑ j, (bdel b δ * p j - lev p δ * b j).natAbs

/-! ### Random access with the shear words -/

/-- The shear prefix for parameter `t`. -/
def shearPreF {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (T : Fin m → List (Fin m)) (cv : Fin (m - 1) → ℚ)
    (t : ℚ) : EMat (Fin m) :=
  (List.finRange (m - 1)).foldl (fun acc i =>
    acc * (if 0 < round (t * cv i) then powSq (mats M (T (emb i)).reverse) (round (t * cv i)).toNat
      else powSq (mats M (T (emb i))) (-round (t * cv i)).toNat)) 1

/-- Random access with the shear words. -/
def raF {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (T : Fin m → List (Fin m)) (cv : Fin (m - 1) → ℚ)
    (fuel : ℕ) (t : ℚ) (Q : Fin m → LQ) : Option (EMat (Fin m)) :=
  tailSort M (actS (shearPreF M T cv t) Q) fuel (shearPreF M T cv t)

/-- The step count of one random access (naive matrix products, `5 m³` steps each): the words, the powers,
the action on `Q`, the tail. -/
def raCostF {m : ℕ} (T : Fin m → List (Fin m)) (cv : Fin (m - 1) → ℚ) (fuel : ℕ) (t : ℚ) : ℕ :=
  ∑ i, ((T (emb i)).length + 1) * 5 * m ^ 3 + ∑ i, (2 * Nat.log2 (round (t * cv i)).natAbs + 3) * 5 * m ^ 3 +
    5 * m ^ 3 + fuel * (5 * m ^ 3 + 5 * m)

/-- Steps for the component data and the precomputation: the play of `classBound m + 1` letters, its
inversion roots for each pair, the path words, the solver and the checks. -/
def preCostF (n m : ℕ) : ℕ := 4 * m ^ 2 * n ^ 2 + 100 * (classBound m + 2) ^ 4 * (m + 1) ^ 4

/-- The upper end for `ℓ ≥ 0`: `(2 + N) / |v_{i₀}|`. -/
def Uf {m : ℕ} (v : Fin m → ℚ) (N : ℕ) : ℚ :=
  match (List.finRange m).find? (fun i => decide (v i ≠ 0)) with
  | none => 1
  | some i0 => (2 + N) / |v i0|

/-- The tail fuel. -/
def tailFuelF (m : ℕ) (bd : ℤ) : ℕ := classBound m * (m * bd.natAbs + 1) + 1

/-- The final block with a budget: stop at the first flagged state, or before the first firing beyond the
budget. Returns the state and the total fired value. -/
def blockB {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n) :
    (Fin m → LQ) → (Fin n → Vec n) → ℕ → ℕ → ℕ → Costed (Option ((Fin n → Vec n) × ℕ))
  | _, _, _, _, 0 => pure none
  | R, Γc, rem, used, f + 1 => match firstPos R with
    | none => pure none
    | some a => do
      tick (2 * n * n + 6 * n + 8 * m + 2)
      if 0 < posR A Γc y (c a) ∧ (posR A Γc y (c a)).toNat ≤ rem then do
        let fl ← flagC A O S y (fireAt A Γc y (c a))
        if fl then pure (some (fireAt A Γc y (c a), used + (posR A Γc y (c a)).toNat))
        else
          blockB M c (fireG M R a) (fireAt A Γc y (c a)) (rem - (posR A Γc y (c a)).toNat)
            (used + (posR A Γc y (c a)).toNat) f
      else pure (some (Γc, used))

/-- The flag test of a computed end state: over the budget counts as flagged. -/
def flagX (bud : ℕ) (Γ : Fin n → Vec n) (cs : List (Fin n)) (X : EMat (Fin cs.length)) : Costed Bool := do
  tick (2 * cs.length * cs.length)
  if firedSum X (posV A Γ y cs) ≤ bud then flagC A O S y (stateOf A Γ y cs X) else pure true

/-! ### The fueled fast path -/

/-- **The fueled fast path on one component**, with budget `bud`: returns the end state and the total fired
value. -/
def fastB (X bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    Costed (Option ((Fin n → Vec n) × ℕ)) :=
  if hm : 0 < cs.length then do
    tick (preCostF n cs.length)
    let f0 ← flagC A O S y Γ
    if f0 then pure (some (Γ, 0)) else
    if decide (∀ a, posR A Γ y (cs.get a) ≤ 0) then pure (some (Γ, 0)) else
    let M := compM A Γ cs
    let p := posV A Γ y cs
    match shearF M ⟨0, hm⟩ with
    | none => pure none
    | some sd =>
      if !(gcmCheck M && connCheck M && nullCheck M sd.δ &&
          decide (∀ i, sd.δ i ≤ 2 * (1 + 2 * (classBound cs.length : ℤ)))) then pure none else
      let δ := sd.δ
      let b := chooseB p δ
      let ℓ := lev p δ
      let cv := coeffF M (vvec p b δ)
      if !decide (∀ i, |cv i| ≤ cvB cs.length (bvBound p b δ)) then pure none else
      let U : ℚ := if ℓ < 0 then 1 / (-(ℓ : ℚ)) else Uf (vvec p b δ) (2 ^ X + 1)
      let fuel := tailFuelF cs.length (bdel b δ)
      let ra := fun t : ℚ => raF M sd.words cv fuel t (Qfam p b δ t)
      let rc := raCostF sd.words cv fuel
      do
      tick (rc U)
      match ra U with
      | none => pure none
      | some XU => do
        let fU ← flagX A O S y bud Γ cs XU
        if !fU then
          pure (if decide (ℓ < 0 ∧ ∀ a, posR A (stateOf A Γ y cs XU) y (cs.get a) ≤ 0)
            then some (stateOf A Γ y cs XU, firedSum XU p) else none)
        else do
          let r ← bisectC ra rc (flagX A O S y bud Γ cs) (bisectLen U p b δ) 0 1 U
          match r with
          | none => pure none
          | some (_, XL, tR) =>
            blockB A O S y M cs.get (actS XL (Qfam p b δ tR)) (stateOf A Γ y cs XL)
              (bud - firedSum XL p) (firedSum XL p) (classBound cs.length + 1)
  else pure none

/-- One component with budget `bud`: a short simulation, then the fueled fast path from where it stopped.
Returns the state and the remaining budget. -/
def compRunB (X bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) : Costed ((Fin n → Vec n) × ℕ) := do
  let r ← simPB A O S y cs.toFinset ((cs.length + 1) ^ 3 + 1) bud Γ
  if r.2.1 then pure (r.1, r.2.2) else do
    let o ← fastB A O S y X r.2.2 cs r.1
    match o with
    | none => pure (r.1, r.2.2)
    | some (Γ', used) => pure (Γ', r.2.2 - used)

/-- Every component of `P` in turn (the closure costs `4 n⁵` steps), threading the budget. -/
def phase1B (X : ℕ) (P : Finset (Fin n)) : List (Fin n) → ℕ → (Fin n → Vec n) → Costed (Fin n → Vec n)
  | [], _, Γ => pure Γ
  | i :: l, bud, Γ => do
    tick (4 * n ^ 5 + n * n)
    let r ← compRunB A O S y X bud (compOf A Γ P i) Γ
    phase1B X P l r.2 r.1

/-- **The fueled affine macro**, for heights below `h_min · 2^X`: every component in turn with total fired
budget `2^X`. -/
def affMacroF (X : ℕ) (Γ : Fin n → Vec n) (P : Finset (Fin n)) : Costed (Fin n → Vec n) :=
  if y ∈ P then pure Γ else phase1B A O S y X P (nodesOf P) (2 ^ X) Γ

end Affine

end QuiverMutation
