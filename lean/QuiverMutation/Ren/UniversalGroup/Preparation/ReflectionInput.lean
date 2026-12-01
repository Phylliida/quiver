/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Preparation/ReflectionInput.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Preparation.ReflectionStage
public import QuiverMutation.Ren.UniversalGroup.Preparation.TwoGenerators

@[expose] public section

set_option autoImplicit true

namespace Ren

/-!
# Reflection input for two-generator preparation

The reflection extension provides an order-four element and an embedded free
family. These satisfy the marked input interface used by the two-generator
preparation and its quotient map.
-/
namespace UniversalGroup.PreparationReflectionInput
noncomputable section

variable (Q : FP n m)

def input : PreparationTwoGenerators.Input (PreparationReflectionStage.Model Q) (n+n+1) where
  u := PreparationReflectionStage.u Q
  fourthPower := PreparationReflectionStage.fourthPower Q
  j := PreparationReflectionStage.j Q
  injective := PreparationReflectionStage.j_injective Q
  rho := PreparationReflectionStage.rho Q
  rho_u := PreparationReflectionStage.rho_u Q
  rho_j := PreparationReflectionStage.rho_j Q
  generates := PreparationReflectionStage.generates Q

end
end UniversalGroup.PreparationReflectionInput

end Ren
