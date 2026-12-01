/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Embedding/PositiveHost/HStage.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/


import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
import QuiverMutation.Ren.UniversalGroup.Embedding.PositiveHost.Symmetry
import QuiverMutation.Ren.UniversalGroup.Host.SymmetrySubgroups



set_option autoImplicit true

namespace Ren

/-! The proper positive h-extension. The associated subgroups use
the exact restrictions in `Host.SymmetrySubgroups`. -/

namespace UniversalGroup.Embedding.PositiveHost.HStage
noncomputable section
set_option maxHeartbeats 200000


set_option backward.isDefEq.respectTransparency false
open HNNLemmas SimulatorSymmetry
open UniversalGroup.SymmetrySubgroups

variable (G : PreparedInput) (D : ValievDatum G) (hintersections : ValievIntersections G D)

abbrev symmetryK := PositiveHost.equivK D.toCodeWords D.F_support D.E_support

include hintersections in
theorem common_map : (Common G D (minusH G D)).map (symmetryK G D).toMonoidHom =
    Common G D (plusH G D) := by
  rw [minus_common G D hintersections, plus_common G D hintersections,
    MonoidHom.map_closure, Set.image_singleton]
  simp only [symmetryK, MulEquiv.coe_toMonoidHom, PositiveHost.equivK_x1, Subgroup.closure_singleton_inv]

include hintersections in
theorem common_mem (x : minusH G D) :
    x ∈ Common G D (minusH G D) ↔ symmetryK G D x ∈ Common G D (plusH G D) := by
  rw [← common_map G D hintersections]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, heq⟩
    exact (symmetryK G D).injective heq ▸ hy

/-- Extend the five-letter symmetry across the input amalgam. -/
def amalgamEquiv : M G D (minusH G D) ≃* M G D (plusH G D) :=
  AmalgamRestriction.congrEquiv (Common G D (minusH G D)) G.presentation.Group
    (Common G D (plusH G D)) (symmetryK G D) (common_mem G D hintersections)

@[simp] theorem amalgamEquiv_base (x : minusH G D) :
    amalgamEquiv G D hintersections
      (CentralizingAmalgam.ofBase (Common G D (minusH G D)) G.presentation.Group x) =
    CentralizingAmalgam.ofBase (Common G D (plusH G D)) G.presentation.Group (symmetryK G D x) :=
  AmalgamRestriction.congrEquiv_ofBase _ _ _ _ _ x

@[simp] theorem amalgamEquiv_input (x : G.presentation.Group) :
    amalgamEquiv G D hintersections
      (CentralizingAmalgam.ofInput (Common G D (minusH G D)) G.presentation.Group x) =
    CentralizingAmalgam.ofInput (Common G D (plusH G D)) G.presentation.Group x :=
  AmalgamRestriction.congrEquiv_ofInput _ _ _ _ _ x

theorem associated_map : (associated G D (minusH G D)).map
    (amalgamEquiv G D hintersections).toMonoidHom = associated G D (plusH G D) := by
  rw [associated, Subgroup.map_map]
  have h : (amalgamEquiv G D hintersections).toMonoidHom.comp
      (CentralizingAmalgam.ofBase (Common G D (minusH G D)) G.presentation.Group) =
      (CentralizingAmalgam.ofBase (Common G D (plusH G D)) G.presentation.Group).comp
        (symmetryK G D).toMonoidHom := by
    ext x
    -- port: unfold the coercions first; checking the upstream `exact` made the kernel time out here
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom]
    exact amalgamEquiv_base G D hintersections x
  rw [h, ← Subgroup.map_map, common_map G D hintersections]
  rfl

def associatedEquiv : associated G D (minusH G D) ≃* associated G D (plusH G D) :=
  ((amalgamEquiv G D hintersections).subgroupMap (associated G D (minusH G D))).trans
    (MulEquiv.subgroupCongr (associated_map G D hintersections))

/-- The single-letter symmetry extends further while fixing `ell`. -/
def extensionEquiv : Extension G D (minusH G D) ≃* Extension G D (plusH G D) :=
  HNNLemmas.congr (amalgamEquiv G D hintersections)
    (associatedEquiv G D hintersections) (associatedEquiv G D hintersections)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

@[simp] theorem extensionEquiv_of (x : M G D (minusH G D)) :
    extensionEquiv G D hintersections (centralizerOf (associated G D (minusH G D)) x) =
      centralizerOf (associated G D (plusH G D)) (amalgamEquiv G D hintersections x) := rfl

@[simp] theorem extensionEquiv_stable :
    extensionEquiv G D hintersections (centralizerStable (associated G D (minusH G D))) =
      centralizerStable (associated G D (plusH G D)) := rfl

abbrev Domain := Extension G D (minusH G D)

def left : Domain G D →* EllStage.Model G D hintersections :=
  intoEll G D hintersections (minusH G D) (minus_exact G D hintersections)

def right : Domain G D →* EllStage.Model G D hintersections :=
  (intoEll G D hintersections (plusH G D) (plus_exact G D hintersections)).comp
    (extensionEquiv G D hintersections).toMonoidHom

theorem left_injective : Function.Injective (left G D hintersections) :=
  intoEll_injective G D hintersections _ _

theorem right_injective : Function.Injective (right G D hintersections) :=
  (intoEll_injective G D hintersections (plusH G D) (plus_exact G D hintersections)).comp (extensionEquiv G D hintersections).injective

/-- Parameter elements coming from the five-letter simulator subgroup. -/
def base (x : minusH G D) : Domain G D :=
  centralizerOf (associated G D (minusH G D))
    (CentralizingAmalgam.ofBase (Common G D (minusH G D)) G.presentation.Group x)

def input (x : G.presentation.Group) : Domain G D :=
  centralizerOf (associated G D (minusH G D))
    (CentralizingAmalgam.ofInput (Common G D (minusH G D)) G.presentation.Group x)

def ellParameter : Domain G D := (centralizerStable (associated G D (minusH G D)))⁻¹

@[simp] theorem left_base (x : minusH G D) :
    left G D hintersections (base G D x) =
      (EllStage.simulatorEmbedding G D hintersections).hom x := by
  simp only [left, base, intoEll_of, intoM_base, EllStage.simulatorEmbedding, MonoidHom.comp_apply]

set_option maxHeartbeats 30000 in
theorem T1 (x : minusH G D) : right G D hintersections (base G D x) =
    intoEll G D hintersections (plusH G D) (plus_exact G D hintersections)
      (extensionEquiv G D hintersections (base G D x)) := by
  rw [right, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
set_option maxHeartbeats 30000 in
theorem T4 (x : minusH G D) :
    right G D hintersections (base G D x) =
      (EllStage.simulatorEmbedding G D hintersections).hom (symmetryK G D x) := by
  rw [right, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, base, extensionEquiv_of, amalgamEquiv_base,
    intoEll_of]
  simp only [intoM_base, EllStage.simulatorEmbedding, MonoidHom.comp_apply]
end
end UniversalGroup.Embedding.PositiveHost.HStage
end Ren
