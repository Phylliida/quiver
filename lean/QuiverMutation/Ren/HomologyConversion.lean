/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/HomologyConversion.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.MitosisSchur
public import QuiverMutation.Ren.PerfectificationSchur

/-! Transport the actual normalized central kernel to its concrete Hopf kernel. -/
@[expose] public section

set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements.Conversion

variable {k μ : ℕ} (T : FP k μ)

def normalizedKernelToHopf : (normalizedProjection T).ker →*
    Homology.PresentationKernel (perfectificationRelations T) :=
  ((normalizedEquivRelationDerived T).toMonoidHom.comp (normalizedProjection T).ker.subtype).codRestrict _
    (fun z ↦ z.property)

theorem normalizedKernelToHopf_injective : Function.Injective (normalizedKernelToHopf T) := by
  intro x y h
  apply Subtype.ext
  apply (normalizedEquivRelationDerived T).injective
  exact congrArg Subtype.val h

theorem normalizedKernel_torsionFree_of_schur
    (h : IsMulTorsionFree (Homology.Schur (perfectification T).Group)) :
    IsMulTorsionFree (normalizedProjection T).ker := by
  let : IsMulTorsionFree (Homology.Schur (FreeGroup (Fin 2) ⧸ perfectificationRelations T)) := h
  obtain ⟨e⟩ := Homology.presentation_kernel_equiv (perfectificationRelations T)
  let : IsMulTorsionFree (Homology.PresentationKernel (perfectificationRelations T)) :=
    isMulTorsionFree_of_injective (hf := e.injective) e.toMonoidHom
  exact isMulTorsionFree_of_injective (hf := (normalizedKernelToHopf_injective T)) (normalizedKernelToHopf T)

/-- The actual normalized conversion after two finite mitoses has torsion-free
central kernel. The original group needs no homology hypothesis. -/
theorem doubled_normalizedKernel_torsionFree {n r : ℕ} (P : FP n r) :
    IsMulTorsionFree (normalizedProjection (doubled P)).ker := by
  apply normalizedKernel_torsionFree_of_schur
  exact Relative.perfectification_schur_torsionFree (doubled P)
    (MitosisModel.finite_double_schur_torsionFree P)

end SmallPresentationStatements.Conversion

end Ren
