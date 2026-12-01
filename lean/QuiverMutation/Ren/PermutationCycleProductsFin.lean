/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/PermutationCycleProductsFin.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.PermutationCycleProducts
public import QuiverMutation.Ren.SmallCancellationGeometryRelativeFaces

/-! Exact based cycle readings of the standard finite rotation. -/

@[expose] public section

set_option autoImplicit true

namespace Ren

attribute [-simp] Equiv.Perm.iterate_eq_pow -- port: not a simp lemma in the upstream Mathlib

namespace SmallPresentationStatements.PermutationCycles

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem finRotate_period (a : Fin n) : Function.minimalPeriod (finRotate n) a = n := by
  let e : {d : Fin n // (finRotate n).SameCycle a d} ≃ Fin n := {
    toFun := Subtype.val
    invFun d := ⟨d, finRotate_sameCycle a d⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  simpa only [Fintype.card_fin] using Fintype.card_congr ((orbitEquiv (finRotate n) a).trans e)

/-- Starting at zero visits the finite positions in exactly their displayed order. -/
theorem cycleBoundary_finRotate_zero :
    cycleBoundary (finRotate n) 0 = List.ofFn (fun d : Fin n ↦ d) := by
  simp only [cycleBoundary, finRotate_period]
  apply congrArg List.ofFn
  funext k
  change (finRotate n)^[k.val] 0 = k
  rw [← finCycle_eq_finRotate_iterate]
  simp [finCycle_apply]

end SmallPresentationStatements.PermutationCycles

end Ren
