import QuiverMutation.SkewUG.PsdTestS
import QuiverMutation.SkewUG.MAlgS
import QuiverMutation.SkewUG.AccelUGS

/-!
# Computable symmetrizable ACCEL-R, stage B: REDUCE (SKEWAFF4)

Species version of `AccelReduce.lean`. The reduction of `y` modulo `S` follows the strategy of the proof of UG with
coroot pairings `posS G Γ y σ = ⟨(Γσ)^∨, Γy⟩` (pairing matrix `G`, in applications `symz d B`):
* at a T-position (`tposCS`) it stops;
* otherwise it selects the least positive node `i` of `S` (`selCS`) and fires it;
  * if `D·A` is not PSD on `P ∪ {i}` (`psdTestS` on the firing matrix `gramCS`), the phase ends: `P := ∅`;
  * otherwise `P := P ∪ {i}` and the fueled affine macro `affMacroFS` plays `y` inside `P` to its end.

Each selection with its block is one PSD macro and costs one unit of budget (`psdCostS` charges the PSD test).
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix Accel

variable {n : ℕ}

section Defs

variable (G : Mat n) (O : RawO n)

/-- The least node of `T` with positive position. -/
def selCS (T : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Option (Fin n) :=
  (List.finRange n).find? fun σ => decide (σ ∈ T ∧ 0 < posS G Γ y σ)

/-- The firing matrix `⟨(Γσ)^∨, Γτ⟩` of the vectors of `S`. -/
def gramCS (Γ : Fin n → Vec n) (S : Finset (Fin n)) : Matrix S S ℤ := fun σ τ => copG G (Γ σ) (Γ τ)

/-- The cost charged for one PSD test (`O(r¹⁰)` sets times `2310¹⁰` vectors times `r²`). -/
def psdCostS (r : ℕ) : ℕ := (r + 1) ^ 12 * 2310 ^ 10

/-- **REDUCE** (symmetrizable) with a budget of macros; `X` is the height exponent of the affine macro. -/
def reduceCS (X : ℕ) (cap : (Fin n → Vec n) → Bool) (S : Finset (Fin n)) (y : Fin n) :
    ℕ → Finset (Fin n) → (Fin n → Vec n) → ℕ → Costed (Option ((Fin n → Vec n) × ℕ))
  | 0, _, _, _ => pure none
  | b + 1, P, Γ, k =>
    if !cap Γ then pure none
    else do
      let t ← tposCS G O S y Γ
      if t then pure (some (Γ, k))
      else match selCS G S y Γ with
        | none => pure none
        | some i => do
          tick (4 * n * n * n + psdCostS S.card)
          let Γ1 := fireAtS G Γ y i
          if psdTestS (gramCS G Γ S) ((insert i P).subtype (· ∈ S)) then do
            let Γ3 ← affMacroFS G O S y X Γ1 (insert i P)
            reduceCS X cap S y b (insert i P) Γ3 (k + 1)
          else reduceCS X cap S y b ∅ Γ1 (k + 1)

end Defs

lemma selCS_some {G : Mat n} {T : Finset (Fin n)} {y : Fin n} {Γ : Fin n → Vec n} {σ : Fin n}
    (h : selCS G T y Γ = some σ) : σ ∈ T ∧ 0 < posS G Γ y σ := by
  have := List.find?_some h
  simpa using this

lemma selCS_none {G : Mat n} {T : Finset (Fin n)} {y : Fin n} {Γ : Fin n → Vec n}
    (h : selCS G T y Γ = none) : ∀ σ ∈ T, posS G Γ y σ ≤ 0 := by
  intro σ hσ
  have := List.find?_eq_none.1 h σ (List.mem_finRange σ)
  simp only [decide_eq_true_eq, not_and, not_lt] at this
  exact this hσ

end QuiverMutation.SkewUG.AccS
