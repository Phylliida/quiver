/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/PerfectificationConsequences.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.PerfectificationOverlap
public import QuiverMutation.Ren.PerfectificationTietze

/-! # The actual perfectification embeds its source and preserves torsion-freeness

These conclusions use the proved generic short-overlap
free-product theorem. The word hypotheses and the exact Tietze equivalence
are checked in the imported local modules.
-/
@[expose] public section

set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements.Conversion

variable {k μ : ℕ}

theorem perfectificationHom_injective (T : FP k μ) :
    Function.Injective (perfectificationHom T) := by
  have h := Relative.factorMap_injective T (.inl ())
  rw [← Relative.perfectToRelative_source T] at h
  exact fun x y hxy ↦ h (congrArg (Relative.perfectToRelative T) hxy)

theorem perfectification_torsionFree (T : FP k μ) (hT : IsMulTorsionFree T.Group) :
    IsMulTorsionFree (perfectification T).Group := by
  let : IsMulTorsionFree (Relative.RelativeGroup T) := Relative.relativeGroup_torsionfree T hT
  exact isMulTorsionFree_of_injective (hf := (Relative.equivPerfectification T).symm.injective)
    (Relative.equivPerfectification T).symm.toMonoidHom

end SmallPresentationStatements.Conversion

end Ren
