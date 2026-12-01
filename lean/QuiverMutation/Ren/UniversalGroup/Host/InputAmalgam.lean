/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Host/InputAmalgam.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Simulator.Data
public import QuiverMutation.Ren.UniversalGroup.Foundations.Amalgam.Centralizing

@[expose] public section

set_option autoImplicit true

namespace Ren

/-!
# The input amalgam of the host construction

Adjoin the input group to the simulator so that it centralizes the four grid
letters. The generic amalgam embedding supplies the initial faithful stage;
the subsequent `ell,h,a,b` extensions lead to the nineteen-relator host.
-/

namespace UniversalGroup


/-- The four grid letters in the simulator before adjoining the input.
The first is `x₀ = k⁻¹ f k`; the others are the images of `x₁,x₂,x₃` in `L`. -/
def simulatorGridValues (D : CodeWords) : Fin 4 → (simulatorK D).Group :=
  Fin.cons
    ((generators (simulatorK D) 7)⁻¹ * generators (simulatorK D) 5 *
      generators (simulatorK D) 7)
    (fun i => simulatorInclusion D ((simulatorL D).evalWord (simulatorLWords.x D i)))

def simulatorGrid (D : CodeWords) : Subgroup (simulatorK D).Group :=
  Subgroup.closure (Set.range (simulatorGridValues D))

/-- The concrete changed amalgam `M_*` of the construction. -/
abbrev InputAmalgam (G : PreparedInput) (D : CodeWords) :=
  CentralizingAmalgam.Model (simulatorGrid D) G.presentation.Group

def inputAmalgamEmbedding (G : PreparedInput) (D : CodeWords) :
    GroupEmbedding G.presentation.Group (InputAmalgam G D) :=
  ⟨CentralizingAmalgam.ofInput (simulatorGrid D) G.presentation.Group,
    CentralizingAmalgam.ofInput_injective (simulatorGrid D) G.presentation.Group⟩

/-- The eight commutations adjoined in the changed-amalgam construction. -/
theorem inputAmalgam_commute (G : PreparedInput) (D : CodeWords)
    (i : Fin 2) (j : Fin 4) :
    Commute ((inputAmalgamEmbedding G D).hom (generators G.presentation i))
      (CentralizingAmalgam.ofBase (simulatorGrid D) G.presentation.Group
        (simulatorGridValues D j)) := by
  exact (CentralizingAmalgam.commute (simulatorGrid D) G.presentation.Group
    ⟨simulatorGridValues D j, Subgroup.subset_closure ⟨j, rfl⟩⟩
    (generators G.presentation i)).symm

end UniversalGroup

end Ren
