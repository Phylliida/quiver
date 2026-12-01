/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Foundations/Conjugation.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import Mathlib.Tactic.Group

@[expose] public section

set_option autoImplicit true

namespace Ren

/-!
# Conjugation identities

These identities recover elements and commutation relations from their
simultaneous conjugates. They are used in the host and factor-swap construction.
-/

namespace UniversalGroup

variable {G : Type*} [Group G]

/-- Recover an element from its conjugate by a stable letter. -/
theorem eq_conjugate_of_inv_conjugate_eq {g y z : G}
    (h : g⁻¹ * y * g = z) : y = g * z * g⁻¹ := by
  calc
    y = g * (g⁻¹ * y * g) * g⁻¹ := by group
    _ = g * z * g⁻¹ := by rw [h]

/-- Commutation can be pulled back through simultaneous conjugation. -/
theorem commute_of_inv_conjugates {g y z : G}
    (h : Commute (g⁻¹ * y * g) (g⁻¹ * z * g)) : Commute y z := by
  apply (Commute.conj_iff g⁻¹).mp
  simpa only [inv_inv] using h

end UniversalGroup

end Ren
