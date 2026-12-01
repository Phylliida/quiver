/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/PerfectificationSchur.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.PerfectificationOverlap
public import QuiverMutation.Ren.PerfectificationTietze
public import QuiverMutation.Ren.HomologySC

/-! The exact perfectification preserves torsion-free Schur multipliers. -/
@[expose] public section

set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements.Conversion.Relative

variable {k μ : ℕ}

theorem relativeGroup_schur_torsionFree (T : FP k μ)
    (hT : IsMulTorsionFree (Homology.Schur T.Group)) :
    IsMulTorsionFree (Homology.Schur (RelativeGroup T)) := by
  apply RelativeSmallCancellation.short_overlap_schur_torsionFree
    (FactorGroup T) (rowLength T) (rows T) (rows_nontrivial T) (rows_cyclically_reduced T)
    (fun i ↦ by have h := rowLength_ge T i; omega) (rows_triple_injective T)
  intro a
  cases a with
  | inl _ => exact hT
  | inr _ => exact Homology.cyclic_schur_torsionFree

theorem perfectification_schur_torsionFree (T : FP k μ)
    (hT : IsMulTorsionFree (Homology.Schur T.Group)) :
    IsMulTorsionFree (Homology.Schur (perfectification T).Group) := by
  let := relativeGroup_schur_torsionFree T hT
  let e := Homology.schurEquiv (equivPerfectification T)
  exact isMulTorsionFree_of_injective (hf := e.symm.injective) e.symm.toMonoidHom

end SmallPresentationStatements.Conversion.Relative

end Ren
