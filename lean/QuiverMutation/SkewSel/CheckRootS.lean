import QuiverMutation.DecideCost
import QuiverMutation.SkewSel.CheckerS

/-! # Costed certificate checking for skew-symmetrizable matrices -/

namespace QuiverMutation.SkewSel

open Costed QuiverMutation.SignCohSym

variable {n : ℕ} {d0 d : Fin n → ℤ} {B : Mat n}

/-- Arithmetic step budget for the algebraic checks. There are at most `n²` entries in each check,
and each bilinear form uses at most a constant times `n²` arithmetic steps. -/
def checkBaseS (n : ℕ) : ℕ := 128 * (n + 1) ^ 4

/-- Run the algebraic checks and charge separately for each call to the root test. -/
def checkWithRootsCS (c : CertificateS n) (d0 d : Fin n → ℤ) (B : Mat n)
    (root : Vec n → Costed Bool) : Costed Bool := do
  tick (checkBaseS n)
  let roots ← allC (List.finRange n) (fun a => root (c.r a))
  pure (c.checkAlgebra d0 d B && roots)

/-- Charge for a simple-reflection descent on each row of the certificate. -/
def checkCS (c : CertificateS n) (d0 d : Fin n → ℤ) (B : Mat n) : Costed Bool :=
  checkWithRootsCS c d0 d B (isRealRootC (cartan c.B0))

variable {c : CertificateS n}

/-- Any root test certified for the source Cartan matrix can drive the costed checker. -/
theorem val_checkWithRootsCS (root : Vec n → Costed Bool)
    (hroot : IsSymz d0 c.B0 → ∀ v, (root v).val = true ↔ IsRealRoot (cartan c.B0) v) :
    (checkWithRootsCS c d0 d B root).val = c.check d0 d B := by
  simp only [checkWithRootsCS, val_bind, val_pure, val_allC, CertificateS.check]
  by_cases hs : IsSymz d0 c.B0
  · have heq (v : Vec n) : (root v).val = isRealRootB (cartan c.B0) v :=
      Bool.eq_iff_iff.2 ((hroot hs v).trans (isRealRootB_iffS hs v).symm)
    simp only [heq]
  · have hfalse : c.checkAlgebra d0 d B = false := by
      simp [CertificateS.checkAlgebra, hs]
    simp [hfalse]

theorem val_checkCS (c : CertificateS n) (d0 d : Fin n → ℤ) (B : Mat n) :
    (checkCS c d0 d B).val = c.check d0 d B := by
  simp only [checkCS, checkWithRootsCS, val_bind, val_pure, val_allC, val_isRealRootC, CertificateS.check]

/-- The costed checker returns true exactly on valid certificates. -/
theorem checkCS_iff : (checkCS c d0 d B).val = true ↔ c.Valid d0 d B := by
  rw [val_checkCS, CertificateS.check_iff]

/-- A `true` costed check proves that the input is mutation-acyclic. -/
theorem mutationAcyclic_of_checkCS (h : (checkCS c d0 d B).val = true) : MutationAcyclic B :=
  (checkCS_iff.1 h).mutationAcyclic

theorem cost_checkWithRootsCS_le (root : Vec n → Costed Bool) (K : ℕ)
    (hroot : ∀ a, (root (c.r a)).cost ≤ K) :
    (checkWithRootsCS c d0 d B root).cost ≤ checkBaseS n + n * K := by
  simp only [checkWithRootsCS, cost_bind, cost_tick, cost_pure, Nat.add_zero]
  have h := cost_allC_le (List.finRange n) (fun a => root (c.r a)) K (fun a _ => hroot a)
  rw [List.length_finRange] at h
  exact Nat.add_le_add_left h _

/-- The step bound for the checker using ordinary descent, in terms of a bound on the vector
entries. -/
theorem cost_checkCS_le {X : ℕ} (hr : ∀ a i, |c.r a i| ≤ (X : ℤ)) :
    (checkCS c d0 d B).cost ≤ checkBaseS n + n * (5 * n + n * X * (3 * n * n + 3 * n)) :=
  cost_checkWithRootsCS_le _ _ (fun a => cost_isRealRootC_le (cartan c.B0) (hr a))

end QuiverMutation.SkewSel
