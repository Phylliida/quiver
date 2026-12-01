/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/ConversionClosed.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.ConversionRelationExtension
public import QuiverMutation.Ren.UniversalCentralExtension

/-! # Central closedness of the exact normalized finite presentation -/
public section

set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements.Conversion

/-- The generic universal-central-extension theorem applies to the actual perfect
quotient and the explicit isomorphism from the printed normalized rows. -/
theorem normalizedPresentation_centrallyClosed {k μ : ℕ} (T : FP k μ) :
    CentrallyClosed (normalizedPresentation T).Group := by
  have hperfect : commutator (FreeGroup (Fin 2) ⧸ perfectificationRelations T) = ⊤ :=
    perfectification_commutator_eq_top T
  exact (UniversalCentralExtension.relationDerived_centrallyClosed
    (perfectificationRelations T) hperfect).of_equiv (normalizedEquivRelationDerived T).symm

end SmallPresentationStatements.Conversion

end Ren
