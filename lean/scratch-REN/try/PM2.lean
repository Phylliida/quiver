/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Embedding/PositiveHost/Model.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/


import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
import QuiverMutation.Ren.UniversalGroup.Embedding.PositiveHost.HGrid
import QuiverMutation.Ren.UniversalGroup.Host.AStage
import QuiverMutation.Ren.UniversalGroup.Host.BStage



set_option autoImplicit true

namespace Ren

/-!
# A faithful model of the six-generator presentation

The positive `h` extension, column shift by `a`, and row extension by `b`
preserve the input and the row/column grid. This module records their
coordinates; comparison with the positive nineteen-relator presentation is separate.
-/

namespace UniversalGroup.Embedding.PositiveHost.BaseModel
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2048

variable (G : PreparedInput) (D : ValievDatum G) (hi : ValievIntersections G D)

abbrev U := InputFreeSubgroup.Domain G
abbrev AStage := ShiftCompression.Stage (U G) (HGrid.product G D hi) (HGrid.product_injective G D hi)
set_option maxHeartbeats 20000 in
abbrev aGrid : U G × FreeGroup (Fin 2) →* AStage G D hi :=
  (ShiftCompression.productEmbedding (U G) (HGrid.product G D hi) (HGrid.product_injective G D hi) :)
theorem aGrid_injective : Function.Injective (aGrid G D hi) :=
  ShiftCompression.productEmbedding_injective _ _ _

end
end UniversalGroup.Embedding.PositiveHost.BaseModel
end Ren
