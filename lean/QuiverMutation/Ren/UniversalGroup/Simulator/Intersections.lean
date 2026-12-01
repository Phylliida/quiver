/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Simulator/Intersections.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Simulator.Recognition.AIntersection
public import QuiverMutation.Ren.UniversalGroup.Simulator.Recognition.BIntersection

@[expose] public section

set_option autoImplicit true

namespace Ren

/-!
# Valiev's simulator intersection theorem

The presentations and subgroup interfaces live in `Simulator.Data` so that
normal-form and recognition proofs can be imported here without a cycle.
-/

namespace UniversalGroup

/-- **Valiev's intersection theorem (Lemma 5.1).** Recognition in the core,
literal code-marker cancellation, and induction on reduced HNN words give
both exact intersections. -/
theorem valiev_intersections (G : PreparedInput) (D : ValievDatum G) :
    ValievIntersections G D := by
  exact ⟨SimulatorIntersectionAUpper.intersection_eq G D,
    SimulatorIntersectionBUpper.intersection_eq G D⟩

end UniversalGroup

end Ren
