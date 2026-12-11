import QuiverMutation.SkewUG.MCompS

/-!
# The fueled affine macro, symmetrizable (definitions, SKEWAFF2)

Template: `Affine/MacroF.lean`. `affMacroFS G O X S y Γ P` plays `y` against the components of `P`, stopping at
the first flagged state, with every loop bounded by explicit fuel and a budget `2^X` on the total fired value:

* `simPBS`: the simulation with budget (fuel `(m+1)^8 + 1`, enough on positive definite components);
* `fastBS`: the fast path on an affine component: the null vector and the shears of `fastS`; the family
  `Qfam p b δ t` with `b = chooseBS p`; random access `raWS t` (shear powers at `sExp t`, then the greedy tail
  `tailW`, as a compressed word `CW`); the upper end `U` (`1/|ℓ|` if `ℓ < 0`, else from the budget); the
  bisection `bisectS` keeping an unflagged left end; the final block `blockBS` along the lexicographic sort of
  `Qfam tR` from the state at `tL`, stopping at the first flagged state.
* `compRunBS`, `phase1BS`, `affMacroFS`: every component of `P` in turn.

Cost model: as in `RootTestCostS.lean` (unit cost, rational operations included; each loop step is charged
with a documented count at the step).
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel UGFinite Affine

set_option linter.unusedSectionVars false

/-! ### Pure building blocks -/

section Pure

variable {m : ℕ}

/-- The weights: all ones, or `(2, 1, …, 1)` when the positions are constant (so that `p` is not a multiple of
`b` unless `p = 0`). -/
def chooseBS (p : Fin m → ℤ) : Fin m → ℤ :=
  if ∀ a b, p a = p b then fun a => if a.val = 0 then 2 else 1 else fun _ => 1

/-- A compressed word: exponents of the shear words, then a tail word. -/
structure CW (m : ℕ) where
  s : Fin (m - 1) → ℤ
  wt : List (Fin m)

/-- The word of a compressed word. -/
def CW.word (W : Fin (m - 1) → List (Fin m)) (X : CW m) : List (Fin m) := prefixW W X.s ++ X.wt

/-- The empty compressed word. -/
def CW.one : CW m := ⟨0, []⟩

/-- **Random access** at `t`: the exponents `sExp t` and the greedy tail of `Qfam t` after the prefix. -/
def raWS (R : Matrix (Fin m) (Fin m) ℤ) (W : Fin (m - 1) → List (Fin m)) (kk : Fin (m - 1) → ℤ)
    (cvS : Fin (m - 1) → ℚ) (b p δ : Fin m → ℤ) (fuel : ℕ) (t : ℚ) : Option (CW m) :=
  (prefixTot R W (sExp cvS kk (bdel b δ) t) (famP p b δ t) (fun j => -b j)).bind fun r =>
    (tailW R fuel r.2.1 r.2.2).map fun wt => ⟨sExp cvS kk (bdel b δ) t, wt⟩

/-- A functional pushed through a compressed word: fired totals and end functional. -/
def pushW (R : Matrix (Fin m) (Fin m) ℤ) (W : Fin (m - 1) → List (Fin m)) (X : CW m) (q : Fin m → ℤ) :
    Option ((Fin m → ℤ) × (Fin m → ℤ)) :=
  (prefixTot R W X.s q q).map fun r => (r.1 + regG R.transpose r.2.1 X.wt, playG R.transpose r.2.1 X.wt)

/-- The number of halvings: `2^k > U · H`. -/
def bisectLenS (U : ℚ) (H : ℤ) : ℕ := Nat.size ⌈U * H⌉₊ + 1

/-- The first index with `D_i ≠ 0`. -/
def firstD (p b δ : Fin m → ℤ) : Fin m → Fin m := fun a0 =>
  ((List.finRange m).find? fun i => decide (Dv p b δ i ≠ 0)).getD a0

end Pure

/-- Bisection on `[tL, tR]` keeping an unflagged left end: `k` steps (each a random access with `rc` steps and a
flag test). -/
def bisectS {α : Type} (ra : ℚ → Option α) (rc : ℕ) (fl : α → Costed Bool) :
    ℕ → ℚ → α → ℚ → Costed (Option (ℚ × α × ℚ))
  | 0, tL, XL, tR => pure (some (tL, XL, tR))
  | k + 1, tL, XL, tR => do
    tick (rc + 4)
    match ra ((tL + tR) / 2) with
    | none => pure none
    | some Xm => do
      let f ← fl Xm
      if f then bisectS ra rc fl k tL XL ((tL + tR) / 2)
      else bisectS ra rc fl k ((tL + tR) / 2) Xm tR

variable {n : ℕ} (G : Mat n) (O : RawO n) (S : Finset (Fin n)) (y : Fin n)

/-- The least node of `P` with positive position. -/
def selCS (P : Finset (Fin n)) (Γ : Fin n → Vec n) : Option (Fin n) :=
  (List.finRange n).find? fun σ => decide (σ ∈ P ∧ 0 < posS G Γ y σ)

/-- The simulation with a budget on the total fired value: a firing beyond the budget stops it. Returns the
state, whether it finished, and the remaining budget. Per step: the T-test, the selection (`n` positions, each
`4n²`), the firing (`2n`). -/
def simPBS (P : Finset (Fin n)) : ℕ → ℕ → (Fin n → Vec n) → Costed ((Fin n → Vec n) × Bool × ℕ)
  | 0, b, Γ => pure (Γ, false, b)
  | f + 1, b, Γ => do
    let t ← tposCS G O S y Γ
    if t then pure (Γ, true, b)
    else match selCS G y P Γ with
      | none => pure (Γ, true, b)
      | some σ => do
        tick (4 * n * n * n + 4)
        if (posS G Γ y σ).toNat ≤ b then simPBS P f (b - (posS G Γ y σ).toNat) (fireAtS G Γ y σ)
        else pure (Γ, false, b)

/-- The flag test of a computed state: over the budget counts as flagged (`2m` steps for the fired sum). -/
def flagXS (bud : ℕ) (Γ : Fin n → Vec n) (cs : List (Fin n)) (T : Fin cs.length → ℤ) : Costed Bool := do
  tick (2 * cs.length + 2)
  if firedSumS T ≤ bud then flagCS G O S y (stateOfS Γ y cs T) else pure true

/-- The final block with a budget: fire lexicographically positive coordinates of `(ph, βh)`, checking the actual
position and the budget, and stop at the first flagged state. Returns the state and the total fired value. -/
def blockBS {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n) :
    (Fin m → ℤ) → (Fin m → ℤ) → (Fin n → Vec n) → ℕ → ℕ → ℕ → Costed (Option ((Fin n → Vec n) × ℕ))
  | _, _, _, _, _, 0 => pure none
  | ph, βh, Γc, rem, used, f + 1 =>
    match (List.finRange m).find? (fun a => lexPos (ph a) (βh a)) with
    | none => pure none
    | some a => do
      tick (4 * n * n + 8 * m + 8)
      if 0 < posS G Γc y (c a) ∧ (posS G Γc y (c a)).toNat ≤ rem then do
        let fl ← flagCS G O S y (fireAtS G Γc y (c a))
        if fl then pure (some (fireAtS G Γc y (c a), used + (posS G Γc y (c a)).toNat))
        else
          blockBS M c (fireG M ph a) (fireG M βh a) (fireAtS G Γc y (c a)) (rem - (posS G Γc y (c a)).toNat)
            (used + (posS G Γc y (c a)).toNat) f
      else pure (some (Γc, used))

/-- The steps of one random access on `m ≤ n` nodes, charged as `cFastS n` of `RootTestCostS` (the prefix in closed
form, the tail with its fuel) plus the pushes of three functionals. -/
def rcS (n : ℕ) : ℕ := 4 * cFastS n

/-- The core of the fast path, for given shear words `W`, periods `kk`, weights `b`, null vector `δ`, coefficients
`cvS`, tail fuel and upper end `U`: random access at `U`; if flagged, bisection and the final block. -/
def fastCore (bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) (W : Fin (cs.length - 1) → List (Fin cs.length))
    (kk : Fin (cs.length - 1) → ℤ) (b p δ : Fin cs.length → ℤ) (cvS : Fin (cs.length - 1) → ℚ) (fuel : ℕ)
    (U : ℚ) : Costed (Option ((Fin n → Vec n) × ℕ)) :=
  let R := compRS G Γ cs
  let ra := raWS R W kk cvS b p δ fuel
  let flOf : CW cs.length → Costed Bool := fun Xc =>
    match pushW R W Xc p with
    | none => pure true
    | some r => flagXS G O S y bud Γ cs r.1
  do
  tick (rcS n)
  match ra U with
  | none => pure none
  | some XU => do
    let fU ← flOf XU
    if !fU then
      pure (match pushW R W XU p with
        | some r => if decide (lev p δ < 0 ∧ ∀ a, r.2 a ≤ 0) then some (stateOfS Γ y cs r.1, firedSumS r.1)
          else none
        | none => none)
    else do
      let r ← bisectS ra (rcS n) flOf (bisectLenS U (sepBoundS p b δ)) 0 CW.one U
      match r with
      | none => pure none
      | some (_, XL, tR) =>
        match pushW R W XL p, pushW R W XL (famP p b δ tR), pushW R W XL (fun j => -b j) with
        | some rL, some rP, some rB =>
          blockBS G O S y R.transpose cs.get rP.2 rB.2 (stateOfS Γ y cs rL.1)
            (bud - firedSumS rL.1) (firedSumS rL.1) ((cs.length + 1) ^ 10 + 1)
        | _, _, _ => pure none

/-- The upper end of the parameter range. -/
def upperS {m : ℕ} (X : ℕ) (p b δ : Fin m → ℤ) (i0 : Fin m) : ℚ :=
  if lev p δ < 0 then 1 / (-(lev p δ : ℚ))
  else (((2 ^ X + 1) * Kper m * bdel b δ + 3 : ℤ) : ℚ) / |(Dv p b δ i0 : ℚ)|

/-- **The fueled fast path on one component**, with budget `bud`: returns the end state and the total fired
value. -/
def fastBS (X bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) : Costed (Option ((Fin n → Vec n) × ℕ)) :=
  if hm : 0 < cs.length then do
    tick (cFastS n + 4 * n * n * n)
    let f0 ← flagCS G O S y Γ
    if f0 then pure (some (Γ, 0)) else
    if decide (∀ a, posS G Γ y (cs.get a) ≤ 0) then pure (some (Γ, 0)) else
    if nullOK (compRS G Γ cs) (nullV (compRS G Γ cs)) = false then pure none else
    if hsh : ∀ a : Fin (cs.length - 1), (shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).isSome then
      fastCore G O S y bud cs Γ
        (fun a => ((shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).get (hsh a)).2)
        (fun a => (((shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).get (hsh a)).1 : ℤ))
        (chooseBS (posVS G Γ y cs)) (posVS G Γ y cs) (nullV (compRS G Γ cs))
        (gsolve (cs.length - 1) (subAT (compRS G Γ cs)) (fun i =>
          ((bdel (chooseBS (posVS G Γ y cs)) (nullV (compRS G Γ cs)) * posVS G Γ y cs (emb i) -
            lev (posVS G Γ y cs) (nullV (compRS G Γ cs)) * chooseBS (posVS G Γ y cs) (emb i) : ℤ) : ℚ)))
        ((2 * cs.length * Kper cs.length *
          (bdel (chooseBS (posVS G Γ y cs)) (nullV (compRS G Γ cs))).toNat + 1) * (cs.length + 1) ^ 10)
        (upperS X (posVS G Γ y cs) (chooseBS (posVS G Γ y cs)) (nullV (compRS G Γ cs))
          (firstD (posVS G Γ y cs) (chooseBS (posVS G Γ y cs)) (nullV (compRS G Γ cs)) ⟨0, hm⟩))
    else pure none
  else pure none

/-- One component with budget `bud`: a short simulation, then the fueled fast path from where it stopped.
Returns the state and the remaining budget. -/
def compRunBS (X bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) : Costed ((Fin n → Vec n) × ℕ) := do
  let r ← simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ
  if r.2.1 then pure (r.1, r.2.2) else do
    let o ← fastBS G O S y X r.2.2 cs r.1
    match o with
    | none => pure (r.1, r.2.2)
    | some (Γ', used) => pure (Γ', r.2.2 - used)

/-- The component of `i` in `P`: `n` rounds of closure under nonzero pairings, as a node list. -/
def compOfS (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) : List (Fin n) :=
  nodesOf ((fun C : Finset (Fin n) => C ∪ P.filter fun τ => ∃ σ ∈ C, bil G (Γ σ) (Γ τ) ≠ 0)^[n]
    (if i ∈ P then {i} else ∅))

/-- Every component of `P` in turn (the closure costs `4 n⁵` steps), threading the budget. -/
def phase1BS (X : ℕ) (P : Finset (Fin n)) : List (Fin n) → ℕ → (Fin n → Vec n) → Costed (Fin n → Vec n)
  | [], _, Γ => pure Γ
  | i :: l, bud, Γ => do
    tick (4 * n ^ 5 + n * n)
    let r ← compRunBS G O S y X bud (compOfS G Γ P i) Γ
    phase1BS X P l r.2 r.1

/-- **The fueled affine macro (symmetrizable)**, for heights below `h_min · 2^X`: every component in turn with
total fired budget `2^X`. -/
def affMacroFS (X : ℕ) (Γ : Fin n → Vec n) (P : Finset (Fin n)) : Costed (Fin n → Vec n) :=
  if y ∈ P then pure Γ else phase1BS G O S y X P (nodesOf P) (2 ^ X) Γ

end SkewUG

end QuiverMutation
