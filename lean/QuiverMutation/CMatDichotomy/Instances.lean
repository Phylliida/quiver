import QuiverMutation.CMatDichotomy.PathBound
import QuiverMutation.KLR.Explicit.Datum
import QuiverMutation.NormRoute.InstancesN3
import QuiverMutation.Ren.QuiverN

/-!
# The C-matrix dichotomy for the explicit undecidable quivers

`docs/formalization-survey/misc/PLAN.md`. Instances of `CMatDichotomy.cmat_dichotomy_re` and
`cmat_dichotomy_upTo_re`:

* **`klrSource_cmat_dichotomy`**: the explicit 244-vertex `klrSource` (`KLR/Explicit/Datum.lean`), the `B₀` of the
  wiki statement (`docs/wiki/DECIDABILITY.md`);
* `klrSource_no_computable_cmat_bound`: the Busy-Beaver form for `klrSource`;
* `klrSource_cmat_dichotomy_path`: the path form (`CMatDichotomy/PathBound.lean`) for `klrSource`;
* the explicit 64-vertex `klrSourceN`, the explicit 62-vertex `klrSourceN3` and the existential 38-vertex
  quiver of `NormRoute.ren_undecidable_quiver38`.
-/

namespace CMatDichotomy

open QuiverMutation Undecidability.Explicit NormRoute

/-- **The C-matrix dichotomy for the explicit 244-vertex quiver `klrSource`.** Principal-coefficient seed
membership for `klrSource` (labelled seeds, and seeds up to relabelling) is r.e., but it is not both decidable
and accompanied by a computable bound `f B` on the entries of the C-matrices needed. -/
theorem klrSource_cmat_dichotomy :
    (REPred (fun p : Mat 244 × Mat 244 => IsPrincipalSeed klrSource p.1 p.2) ∧
      ¬ (ComputablePred (fun p : Mat 244 × Mat 244 => IsPrincipalSeed klrSource p.1 p.2) ∧
        ∃ f : Mat 244 → ℕ, Computable f ∧ CMatBoundedBy klrSource f)) ∧
    (REPred (fun p : Mat 244 × Mat 244 => IsPrincipalSeedUpTo klrSource p.1 p.2) ∧
      ¬ (ComputablePred (fun p : Mat 244 × Mat 244 => IsPrincipalSeedUpTo klrSource p.1 p.2) ∧
        ∃ f : Mat 244 → ℕ, Computable f ∧ CMatBoundedUpTo klrSource f)) :=
  ⟨cmat_dichotomy_re klrSource_undecidable.2, cmat_dichotomy_upTo_re klrSource_undecidable.2⟩

/-- **Busy-Beaver form for `klrSource`**: if principal-coefficient seed membership for `klrSource` is decidable,
then no computable function of the exchange matrix bounds the entries of the C-matrices needed. -/
theorem klrSource_no_computable_cmat_bound
    (hdec : ComputablePred fun p : Mat 244 × Mat 244 => IsPrincipalSeed klrSource p.1 p.2) :
    ¬ ∃ f : Mat 244 → ℕ, Computable f ∧ CMatBoundedBy klrSource f :=
  not_computable_cmat_bound klrSource_undecidable.2 hdec

/-- The same for seeds up to relabelling. -/
theorem klrSource_no_computable_cmat_bound_upTo
    (hdec : ComputablePred fun p : Mat 244 × Mat 244 => IsPrincipalSeedUpTo klrSource p.1 p.2) :
    ¬ ∃ f : Mat 244 → ℕ, Computable f ∧ CMatBoundedUpTo klrSource f :=
  not_computable_cmat_bound_upTo klrSource_undecidable.2 hdec

/-- **The path form for `klrSource`**: its seeds are not both reached inside a computable box `g B C` (exchange
matrices and C-matrices along the word) and accompanied by computably bounded C-matrices. -/
theorem klrSource_cmat_dichotomy_path :
    ¬ ((∃ g : Mat 244 → Mat 244 → ℕ, Computable₂ g ∧ SeedPathBoundedBy klrSource g) ∧
      ∃ f : Mat 244 → ℕ, Computable f ∧ CMatBoundedBy klrSource f) :=
  cmat_dichotomy_path klrSource_undecidable.2

/-- The C-matrix dichotomy for the explicit 64-vertex quiver `klrSourceN`. -/
theorem klrSourceN_cmat_dichotomy :
    ¬ (ComputablePred (fun p : Mat 64 × Mat 64 => IsPrincipalSeed klrSourceN p.1 p.2) ∧
        ∃ f : Mat 64 → ℕ, Computable f ∧ CMatBoundedBy klrSourceN f) ∧
    ¬ (ComputablePred (fun p : Mat 64 × Mat 64 => IsPrincipalSeedUpTo klrSourceN p.1 p.2) ∧
        ∃ f : Mat 64 → ℕ, Computable f ∧ CMatBoundedUpTo klrSourceN f) :=
  ⟨cmat_dichotomy klrSourceN_undecidable.2, cmat_dichotomy_upTo klrSourceN_undecidable.2⟩

/-- The C-matrix dichotomy for the explicit 62-vertex quiver `klrSourceN3`. -/
theorem klrSourceN3_cmat_dichotomy :
    ¬ (ComputablePred (fun p : Mat 62 × Mat 62 => IsPrincipalSeed klrSourceN3 p.1 p.2) ∧
        ∃ f : Mat 62 → ℕ, Computable f ∧ CMatBoundedBy klrSourceN3 f) ∧
    ¬ (ComputablePred (fun p : Mat 62 × Mat 62 => IsPrincipalSeedUpTo klrSourceN3 p.1 p.2) ∧
        ∃ f : Mat 62 → ℕ, Computable f ∧ CMatBoundedUpTo klrSourceN3 f) :=
  ⟨cmat_dichotomy klrSourceN3_undecidable.2, cmat_dichotomy_upTo klrSourceN3_undecidable.2⟩

/-- **A 38-vertex quiver satisfying the C-matrix dichotomy** (existential, from
`NormRoute.ren_undecidable_quiver38`). -/
theorem exists_cmat_dichotomy_38 : ∃ B₀ : Mat 38, IsSkew B₀ ∧
    ¬ (ComputablePred (fun p : Mat 38 × Mat 38 => IsPrincipalSeed B₀ p.1 p.2) ∧
        ∃ f : Mat 38 → ℕ, Computable f ∧ CMatBoundedBy B₀ f) ∧
    ¬ (ComputablePred (fun p : Mat 38 × Mat 38 => IsPrincipalSeedUpTo B₀ p.1 p.2) ∧
        ∃ f : Mat 38 → ℕ, Computable f ∧ CMatBoundedUpTo B₀ f) := by
  obtain ⟨B₀, hskew, hund⟩ := ren_undecidable_quiver38
  exact ⟨B₀, hskew, cmat_dichotomy hund, cmat_dichotomy_upTo hund⟩

end CMatDichotomy
