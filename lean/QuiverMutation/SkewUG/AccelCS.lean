import QuiverMutation.SkewUG.RedProofS
import QuiverMutation.SkewUG.R2CostS
import QuiverMutation.AccelLoopProof

/-!
# Computable symmetrizable ACCEL-R, stage C: the main loop (SKEWAFF4)

Species version of `AccelLoop.lean`. `accelCS` runs ACCEL-R on the index set `I` with a budget. A thick macro
(the fast rank-2 descent `r2C` of the first pair whose end halves the height product, `findThickCS`) costs `1`; an
episode (top element by `Accel.topC`, recursive call on `I \ {y}`, then `reduceCS` with `Ub + 1` macros) whose
reduction uses `k` PSD macros costs `k + 1`. Parameters: pairing matrix `G` (= `symz d B`), oracle `O`, affine
macro exponent `X`, cap test `cap`, rank-2 search range `R` and loop fuel `F`, macro bound `Ub`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix Accel

variable {n : ℕ}

section Defs

variable (G : Mat n) (O : RawO n)

/-- The test for a thick positive pair `(i, j)` of `I`. -/
def thickPairCS (cap : (Fin n → Vec n) → Bool) (R F : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n)
    (p : Fin n × Fin n) : Costed Bool :=
  if p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≠ p.2 ∧ 0 < bil G (Γ p.1) (Γ p.2) then do
    tick (8 * n * n)
    thickR2C G O cap R F Γ p.1 p.2
  else pure false

/-- The first thick positive pair of `I`. -/
def findThickCS (cap : (Fin n → Vec n) → Bool) (R F : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) :
    Costed (Option (Fin n × Fin n)) :=
  findC (allPairs n) (thickPairCS G O cap R F I Γ)

/-- **The main loop of the symmetrizable ACCEL-R** with a budget. -/
def accelCS (X : ℕ) (cap : (Fin n → Vec n) → Bool) (R F Ub : ℕ) :
    (budget : ℕ) → (I : Finset (Fin n)) → (Γ : Fin n → Vec n) →
      Costed (Option {p : (Fin n → Vec n) × ℕ // p.2 ≤ budget})
  | budget, I, Γ =>
    if ¬ ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil G (Γ i) (Γ j) then pure (some ⟨(Γ, budget), le_rfl⟩)
    else if hb : budget = 0 then pure none
    else if !cap Γ then pure none
    else do
      tick (n * n * n)
      let th ← findThickCS G O cap R F I Γ
      match th with
      | some (i, j) => do
        tick (8 * n * n)
        let Γ1 ← r2C G O cap R F Γ i j
        let r ← accelCS X cap R F Ub (budget - 1) I Γ1
        pure (r.map fun p => ⟨p.1, by have := p.2; omega⟩)
      | none => do
        let oy ← topC O I Γ
        match oy with
        | none => pure none
        | some y =>
          if hy : y ∈ I then do
            let r1 ← accelCS X cap R F Ub budget (I.erase y) Γ
            match r1 with
            | none => pure none
            | some ⟨(Γ1, b1), hb1⟩ => do
              let r2 ← reduceCS G O X cap (I.erase y) y (Ub + 1) ∅ Γ1 0
              match r2 with
              | none => pure none
              | some (Γ2, k) =>
                if hk : k + 1 ≤ b1 then do
                  let r3 ← accelCS X cap R F Ub (b1 - k - 1) I Γ2
                  pure (r3.map fun p => ⟨p.1, by have := p.2; omega⟩)
                else pure none
          else pure none
termination_by budget I => (budget, I.card)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem hy)
  · exact Prod.Lex.left _ _ (by omega)

/-- The value of the loop, forgetting the bound on the remaining budget. -/
def accelVS (X : ℕ) (cap : (Fin n → Vec n) → Bool) (R F Ub budget : ℕ) (I : Finset (Fin n))
    (Γ : Fin n → Vec n) : Option ((Fin n → Vec n) × ℕ) :=
  (accelCS G O X cap R F Ub budget I Γ).val.map Subtype.val

variable {G O} {X : ℕ} {cap : (Fin n → Vec n) → Bool} {R F Ub : ℕ}

lemma accelVS_done {budget : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (h : ¬ ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil G (Γ i) (Γ j)) :
    accelVS G O X cap R F Ub budget I Γ = some (Γ, budget) := by
  unfold accelVS; rw [accelCS.eq_1, if_pos h]; rfl

lemma accelVS_thick {budget : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (hpos : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil G (Γ i) (Γ j)) (hb : budget ≠ 0)
    (hcap : cap Γ = true) {i j : Fin n} (hth : (findThickCS G O cap R F I Γ).val = some (i, j)) :
    accelVS G O X cap R F Ub budget I Γ =
      accelVS G O X cap R F Ub (budget - 1) I (r2C G O cap R F Γ i j).val := by
  unfold accelVS
  rw [accelCS.eq_1, if_neg (not_not.2 hpos), dif_neg hb, if_neg (by simp [hcap])]
  simp only [Costed.val_bind, hth, Costed.val_pure, Option.map_map]; rfl

lemma accelVS_episode {budget : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (hpos : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil G (Γ i) (Γ j)) (hb : budget ≠ 0)
    (hcap : cap Γ = true) (hth : (findThickCS G O cap R F I Γ).val = none) {y : Fin n}
    (hy : (topC O I Γ).val = some y) (hyI : y ∈ I) {Γ1 Γ2 : Fin n → Vec n} {b1 k : ℕ}
    (h1 : accelVS G O X cap R F Ub budget (I.erase y) Γ = some (Γ1, b1))
    (h2 : (reduceCS G O X cap (I.erase y) y (Ub + 1) ∅ Γ1 0).val = some (Γ2, k)) (hk : k + 1 ≤ b1) :
    accelVS G O X cap R F Ub budget I Γ = accelVS G O X cap R F Ub (b1 - k - 1) I Γ2 := by
  unfold accelVS at h1 ⊢
  rw [accelCS.eq_1, if_neg (not_not.2 hpos), dif_neg hb, if_neg (by simp [hcap])]
  simp only [Costed.val_bind, hth, hy, dif_pos hyI]
  rcases hr1 : (accelCS G O X cap R F Ub budget (I.erase y) Γ).val with _ | ⟨⟨Γ1', b1'⟩, hb1'⟩
  · rw [hr1] at h1; simp at h1
  · rw [hr1] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [Costed.val_bind, h2, dif_pos hk, Costed.val_pure, Option.map_map]; rfl

end Defs

end QuiverMutation.SkewUG.AccS
