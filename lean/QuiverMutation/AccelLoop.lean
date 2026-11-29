import QuiverMutation.AccelReduceProof

/-!
# Computable ACCEL-R, stage C: the main loop

`accelC` runs ACCEL-R on the index set `I` with a budget. A thick macro-move costs `1`, and an episode whose
reduction uses `k` PSD macros costs `k + 1`. It stops with `none` when
* the budget runs out, or
* the state fails the cap test `cap` (in the algorithm `capOK E`: an entry exceeds `E`), or
* a reduction does not finish within `Ub + 1` macros.

The recursion is well founded on `(budget, |I|)`: sub-calls of episodes keep the budget but shrink `I`, and
every other call lowers the budget.
* `findC`: the first element passing a costed test (`findC_some`, `findC_none`).
* `findThickC`: the first ordered positive pair with a thick macro-move.
* `topC`: an element of maximal height (`topC_spec`).
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

variable {φ : Fin n → ℝ} (O : Oracle φ) (A : Mat n)

/-- The first element of `l` passing the costed test `p`. -/
def findC {α : Type} : List α → (α → Costed Bool) → Costed (Option α)
  | [], _ => pure none
  | a :: l, p => do
    let b ← p a
    if b then pure (some a) else findC l p

lemma findC_some {α : Type} (l : List α) (p : α → Costed Bool) {a : α}
    (h : (findC l p).val = some a) : a ∈ l ∧ (p a).val = true := by
  induction l with
  | nil => simp [findC] at h
  | cons x l ih =>
    simp only [findC, Costed.val_bind] at h
    split_ifs at h with hx
    · simp only [Costed.val_pure, Option.some.injEq] at h; subst h; exact ⟨by simp, hx⟩
    · obtain ⟨h1, h2⟩ := ih h; exact ⟨by simp [h1], h2⟩

lemma findC_none {α : Type} (l : List α) (p : α → Costed Bool) (h : (findC l p).val = none) :
    ∀ a ∈ l, (p a).val = false := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro a ha
    simp only [findC, Costed.val_bind] at h
    by_cases hx : (p x).val = true
    · rw [if_pos hx] at h; simp at h
    · rw [if_neg hx] at h
      rcases List.mem_cons.1 ha with rfl | ha
      · simpa using hx
      · exact ih h a ha

/-- All ordered pairs of indices. -/
def allPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)

lemma mem_allPairs (p : Fin n × Fin n) : p ∈ allPairs n := by
  simp [allPairs]

/-- The test for a thick ordered positive pair `(i, j)` of `I`. -/
def thickPairC (E : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) (p : Fin n × Fin n) : Costed Bool :=
  if p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≠ p.2 ∧ 0 < bil A (Γ p.1) (Γ p.2) then do
    let lt ← ltC O (Γ p.1) (Γ p.2)
    if lt then thickC O A E (Γ p.1) (Γ p.2) else pure false
  else pure false

/-- The first thick ordered positive pair of `I`. -/
def findThickC (E : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) : Costed (Option (Fin n × Fin n)) :=
  findC (allPairs n) (thickPairC O A E I Γ)

/-- An element of `I` of maximal height (`none` iff `I` is empty). -/
def topC (I : Finset (Fin n)) (Γ : Fin n → Vec n) : Costed (Option (Fin n)) :=
  ((List.finRange n).filter (· ∈ I)).foldl (fun acc j => do
    let a ← acc
    match a with
    | none => pure (some j)
    | some y => do
      let lt ← ltC O (Γ y) (Γ j)
      pure (some (if lt then j else y))) (pure none)

/-- The entry cap, in the frame of computation. -/
def capOK (E : ℕ) (Γ : Fin n → Vec n) : Bool := decide (∀ i j, |Γ i j| ≤ (E : ℤ))

/-- **The main loop of ACCEL-R** with a budget. -/
def accelC (affM : Finset (Fin n) → Fin n → (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n))
    (cap : (Fin n → Vec n) → Bool) (E Ub : ℕ) :
    (budget : ℕ) → (I : Finset (Fin n)) → (Γ : Fin n → Vec n) →
      Costed (Option {p : (Fin n → Vec n) × ℕ // p.2 ≤ budget})
  | budget, I, Γ =>
    if ¬ ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil A (Γ i) (Γ j) then pure (some ⟨(Γ, budget), le_rfl⟩)
    else if hb : budget = 0 then pure none
    else if !cap Γ then pure none
    else do
      tick (n * n * n)
      let th ← findThickC O A E I Γ
      match th with
      | some (i, j) => do
        let mn ← macroNewC O A E (Γ i) (Γ j)
        let Γ1 := Function.update (Function.update Γ i mn.1) j mn.2
        let r ← accelC affM cap E Ub (budget - 1) I Γ1
        pure (r.map fun p => ⟨p.1, by have := p.2; omega⟩)
      | none => do
        let oy ← topC O I Γ
        match oy with
        | none => pure none
        | some y =>
          if hy : y ∈ I then do
            let r1 ← accelC affM cap E Ub budget (I.erase y) Γ
            match r1 with
            | none => pure none
            | some ⟨(Γ1, b1), hb1⟩ => do
              let r2 ← reduceC O A (affM (I.erase y) y) cap (I.erase y) y (Ub + 1) ∅ Γ1 0
              match r2 with
              | none => pure none
              | some (Γ2, k) =>
                if hk : k + 1 ≤ b1 then do
                  let r3 ← accelC affM cap E Ub (b1 - k - 1) I Γ2
                  pure (r3.map fun p => ⟨p.1, by have := p.2; omega⟩)
                else pure none
          else pure none
termination_by budget I => (budget, I.card)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem hy)
  · exact Prod.Lex.left _ _ (by omega)

end Accel

end QuiverMutation
