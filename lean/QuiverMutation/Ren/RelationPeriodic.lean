/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/RelationPeriodic.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.CyclicModuleRelationTransport

/-! Finite-period complexes for actual quotient actions on relation abelianizations. -/
@[expose] public section

set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements.RelationAbelianization

variable {X : Type} (N : Subgroup (FreeGroup X)) [N.Normal]

theorem quotientAction_pow (q : FreeGroup X ⧸ N) (n : ℕ) :
    CyclicModule.quotientRelationAction N q ^ n = CyclicModule.quotientRelationAction N (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change (1 : AddMonoid.End _) = quotientAction N 1
    rw [quotientAction_one]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    exact (quotientAction_mul N (q ^ n) q).symm

theorem quotientAction_period (q : FreeGroup X ⧸ N) (n : ℕ) (h : q ^ n = 1) :
    CyclicModule.quotientRelationAction N q ^ n = 1 := by
  rw [quotientAction_pow, h]
  change quotientAction N 1 = _
  rw [quotientAction_one]
  rfl

/-- The norm/difference complex of an actual finite-period quotient conjugation action. -/
noncomputable def periodic (q : FreeGroup X ⧸ N) (n : ℕ) (h : q ^ n = 1) :
    CyclicModule.Periodic (Module N) :=
  CyclicModule.ofFiniteOrder (CyclicModule.quotientRelationAction N q) n
    (quotientAction_period N q n h)

end SmallPresentationStatements.RelationAbelianization

end Ren
