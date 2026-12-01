/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/SignedRelative.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/


import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
import QuiverMutation.Ren.SignedOverlap
import QuiverMutation.Ren.RelativeSmallCancellation
import QuiverMutation.Ren.Compat  -- port: needed on this toolchain

/-! # The signed-code application of generic free-product small cancellation -/


set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements.SignedCoding
namespace Relative

abbrev Pair (d : ℕ) := {p : Fin d × Fin d // p.1 ≠ p.2}
abbrev Factor (d : ℕ) := Pair d ⊕ Fin d
abbrev Row (d : ℕ) := Pair d × Fin 2

abbrev FactorGroup {L d : ℕ} (Q : FP 2 L) : Factor d → Type
  | .inl _ => Q.Group
  | .inr _ => Multiplicative ℤ

instance factorGroup {L d : ℕ} (Q : FP 2 L) (a : Factor d) : Group (FactorGroup Q a) := by
  cases a <;> infer_instance

example (Q : FP 2 3) (d : ℕ) (a : Factor d) (hT : Ren.IsMulTorsionFree Q.Group) : Ren.IsMulTorsionFree (FactorGroup Q a) := by
  cases a <;> dsimp [FactorGroup]
  · exact hT
  · infer_instance
example (Q : FP 2 3) (d : ℕ) (x : Fin d) : Ren.IsMulTorsionFree (FactorGroup Q (.inr x)) := inferInstance
example {L d : ℕ} (Q : FP 2 L) (x : Pair d) (g : Q.Group) : (show FactorGroup Q (.inl x) from g)⁻¹⁻¹ = g := by simp
end Relative
end SmallPresentationStatements.SignedCoding
end Ren
