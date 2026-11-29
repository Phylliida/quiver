import QuiverMutation.AccelImpl
import QuiverMutation.UGTest

/-!
# Computable ACCEL-R, stage B: REDUCE

The reduction of `y` modulo `S`, following the strategy of the proof of UG.
* At a T-position (`tposC`) it stops.
* Otherwise it **selects** the least positive node `i` of `S` (`selC`) and fires it.
  * If `A_{P ∪ {i}}` is not PSD (`UGTest.psdTest` on the Gram matrix of `S`), the phase ends: `P := ∅`.
  * Otherwise `P := P ∪ {i}` and the **macro block** fires positive nodes of `P` until none is left or a
    T-position is met. The block is simulated with fuel `(|S|+1)³ + 1`, which suffices on positive definite
    sets (`pd_play_length`). If the fuel runs out, the affine macro `affM` finishes the block.

Each selection with its block is one PSD macro and costs one unit of budget. The output is the end state and
the number of macros.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

variable {φ : Fin n → ℝ} (O : Oracle φ) (A : Mat n)

/-- The pairing of `y` with `σ`. -/
def posR (Γ : Fin n → Vec n) (y σ : Fin n) : ℤ := bil A (Γ y) (Γ σ)

/-- The Gram matrix of the vectors of `S`, for raw states. -/
def gramR (Γ : Fin n → Vec n) (S : Finset (Fin n)) : Matrix S S ℤ :=
  fun σ τ => bil A (Γ σ) (Γ τ)

/-- A scan running every costed test. -/
def anyC {α : Type} : List α → (α → Costed Bool) → Costed Bool
  | [], _ => pure false
  | a :: l, p => do
    let b ← p a
    let c ← anyC l p
    pure (b || c)

lemma val_anyC {α : Type} (l : List α) (p : α → Costed Bool) :
    (anyC l p).val = l.any fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [anyC, ih]

/-- The T-position test. -/
def tposC (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Costed Bool := do
  tick (2 * n * n * n)
  if ∀ σ ∈ S, posR A Γ y σ ≤ 0 then pure true
  else anyC ((List.finRange n).filter fun σ => decide (σ ∈ S ∧ 0 < posR A Γ y σ)) fun σ => do
    let s ← O.lin (posR A Γ y σ • Γ σ - Γ y)
    tick (2 * n)
    pure (decide (s ≠ SignType.neg))

/-- The least node of `T` with positive pairing. -/
def selC (T : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Option (Fin n) :=
  (List.finRange n).find? fun σ => decide (σ ∈ T ∧ 0 < posR A Γ y σ)

/-- Firing `y` at `σ`. -/
def fireAt (Γ : Fin n → Vec n) (y σ : Fin n) : Fin n → Vec n :=
  Function.update Γ y (Γ y - posR A Γ y σ • Γ σ)

/-- The cost charged for one PSD test (`O(r¹⁰)` sets times `231¹⁰` vectors times `r²`). -/
def psdCost (r : ℕ) : ℕ := (r + 1) ^ 12 * 231 ^ 10

/-- The macro block, simulated: fire positive nodes of `P` until none is left or a T-position. Returns the
state and whether the block finished within the fuel. On a state failing the cap test it stops at once and
reports completion; the next cap test of `reduceC` then aborts. So the affine macro only receives capped
states. -/
def simBlock (cap : (Fin n → Vec n) → Bool) (S P : Finset (Fin n)) (y : Fin n) :
    ℕ → (Fin n → Vec n) → Costed ((Fin n → Vec n) × Bool)
  | 0, Γ => pure (Γ, !cap Γ)
  | f + 1, Γ =>
    if !cap Γ then pure (Γ, true)
    else do
      let t ← tposC O A S y Γ
      if t then pure (Γ, true)
      else match selC A P y Γ with
        | none => pure (Γ, true)
        | some σ => do
          tick (2 * n * n * n)
          simBlock cap S P y f (fireAt A Γ y σ)

/-- **REDUCE** with a budget of macros; `affM` is the affine macro. Every state is checked against the cap test
`cap` before it is used, so on any input all entries handled stay within one firing of the cap. -/
def reduceC (affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n))
    (cap : (Fin n → Vec n) → Bool) (S : Finset (Fin n)) (y : Fin n) :
    ℕ → Finset (Fin n) → (Fin n → Vec n) → ℕ → Costed (Option ((Fin n → Vec n) × ℕ))
  | 0, _, _, _ => pure none
  | b + 1, P, Γ, k =>
    if !cap Γ then pure none
    else do
      let t ← tposC O A S y Γ
      if t then pure (some (Γ, k))
      else match selC A S y Γ with
        | none => pure none
        | some i => do
          tick (2 * n * n * n + psdCost S.card)
          let Γ1 := fireAt A Γ y i
          if UGTest.psdTest (gramR A Γ S) ((insert i P).subtype (· ∈ S)) then do
            let r ← simBlock O A cap S (insert i P) y ((S.card + 1) ^ 3 + 1) Γ1
            let Γ3 ← if r.2 then pure r.1 else affM r.1 (insert i P)
            reduceC affM cap S y b (insert i P) Γ3 (k + 1)
          else reduceC affM cap S y b ∅ Γ1 (k + 1)

end Accel

end QuiverMutation
