import QuiverMutation.CMatDichotomy.COnly
import QuiverMutation.CMatDichotomy.Instances

/-!
# The C-matrix dichotomy with C-matrices alone, for the explicit undecidable quivers

Instances of `cmatC_dichotomy`, `cmatC_dichotomy_upTo` and `cmatC_dichotomy_path` (`CMatDichotomy/COnly.lean`):

* **`klrSource_cmatC_dichotomy`**: the explicit 244-vertex `klrSource` (`KLR/Explicit/Datum.lean`);
* `klrSource_cmatC_dichotomy_path`: the path form with C-matrices only, for `klrSource`;
* the explicit 64-vertex `klrSourceN`, the explicit 62-vertex `klrSourceN3` and the existential 38-vertex quiver
  of `ren_undecidable_quiver38`.
-/

namespace CMatDichotomy

open QuiverMutation Undecidability.Explicit NormRoute

/-- **The C-matrix dichotomy with C-matrices alone, for the explicit 244-vertex quiver `klrSource`.**
"Is `C` a C-matrix of `klrSource`?" (labelled, and up to relabelling) is r.e., but not both decidable and
accompanied by a computable bound `f B` on the C-matrices `C` realising each exchange matrix `B = Cᵀ B₀ C`. -/
theorem klrSource_cmatC_dichotomy :
    (REPred (IsCMat klrSource) ∧
      ¬ (ComputablePred (IsCMat klrSource) ∧
        ∃ f : Mat 244 → ℕ, Computable f ∧ CMatOnlyBoundedBy klrSource f)) ∧
    (REPred (IsCMatUpTo klrSource) ∧
      ¬ (ComputablePred (IsCMatUpTo klrSource) ∧
        ∃ f : Mat 244 → ℕ, Computable f ∧ CMatOnlyBoundedUpTo klrSource f)) :=
  ⟨cmatC_dichotomy klrSource_undecidable.1 klrSource_undecidable.2,
    cmatC_dichotomy_upTo klrSource_undecidable.1 klrSource_undecidable.2⟩

/-- **Busy-Beaver form for `klrSource`, C-matrices alone**: if C-matrix membership for `klrSource` is decidable,
no computable function of the exchange matrix bounds the C-matrices realising it. -/
theorem klrSource_no_computable_cmatC_bound (hdec : ComputablePred (IsCMat klrSource)) :
    ¬ ∃ f : Mat 244 → ℕ, Computable f ∧ CMatOnlyBoundedBy klrSource f :=
  fun hf => klrSource_cmatC_dichotomy.1.2 ⟨hdec, hf⟩

/-- **The path form with C-matrices only, for `klrSource`.** -/
theorem klrSource_cmatC_dichotomy_path :
    ¬ ((∃ g : Mat 244 → ℕ, Computable g ∧ CPathBoundedBy klrSource g) ∧
      ∃ f : Mat 244 → ℕ, Computable f ∧ CMatOnlyBoundedBy klrSource f) :=
  cmatC_dichotomy_path klrSource_undecidable.1 klrSource_undecidable.2

/-- The C-alone dichotomy for the explicit 64-vertex quiver `klrSourceN`. -/
theorem klrSourceN_cmatC_dichotomy :
    ¬ (ComputablePred (IsCMat klrSourceN) ∧
        ∃ f : Mat 64 → ℕ, Computable f ∧ CMatOnlyBoundedBy klrSourceN f) ∧
    ¬ (ComputablePred (IsCMatUpTo klrSourceN) ∧
        ∃ f : Mat 64 → ℕ, Computable f ∧ CMatOnlyBoundedUpTo klrSourceN f) :=
  ⟨(cmatC_dichotomy klrSourceN_undecidable.1 klrSourceN_undecidable.2).2,
    (cmatC_dichotomy_upTo klrSourceN_undecidable.1 klrSourceN_undecidable.2).2⟩

/-- The C-alone dichotomy for the explicit 62-vertex quiver `klrSourceN3`. -/
theorem klrSourceN3_cmatC_dichotomy :
    ¬ (ComputablePred (IsCMat klrSourceN3) ∧
        ∃ f : Mat 62 → ℕ, Computable f ∧ CMatOnlyBoundedBy klrSourceN3 f) ∧
    ¬ (ComputablePred (IsCMatUpTo klrSourceN3) ∧
        ∃ f : Mat 62 → ℕ, Computable f ∧ CMatOnlyBoundedUpTo klrSourceN3 f) :=
  ⟨(cmatC_dichotomy klrSourceN3_undecidable.1 klrSourceN3_undecidable.2).2,
    (cmatC_dichotomy_upTo klrSourceN3_undecidable.1 klrSourceN3_undecidable.2).2⟩

/-- **A 38-vertex quiver satisfying the C-alone dichotomy** (existential, `ren_undecidable_quiver38`). -/
theorem exists_cmatC_dichotomy_38 : ∃ B₀ : Mat 38, IsSkew B₀ ∧
    ¬ (ComputablePred (IsCMat B₀) ∧ ∃ f : Mat 38 → ℕ, Computable f ∧ CMatOnlyBoundedBy B₀ f) ∧
    ¬ (ComputablePred (IsCMatUpTo B₀) ∧ ∃ f : Mat 38 → ℕ, Computable f ∧ CMatOnlyBoundedUpTo B₀ f) ∧
    ¬ ((∃ g : Mat 38 → ℕ, Computable g ∧ CPathBoundedBy B₀ g) ∧
      ∃ f : Mat 38 → ℕ, Computable f ∧ CMatOnlyBoundedBy B₀ f) := by
  obtain ⟨B₀, hskew, hund⟩ := ren_undecidable_quiver38
  exact ⟨B₀, hskew, (cmatC_dichotomy hskew hund).2, (cmatC_dichotomy_upTo hskew hund).2,
    cmatC_dichotomy_path hskew hund⟩

end CMatDichotomy
