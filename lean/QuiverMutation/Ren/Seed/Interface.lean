/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/Seed/Interface.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.Basic
public import QuiverMutation.Ren.UniversalGroup.Foundations.Presentation

/-! # Definition-preserving conversion of the upstream presentation record -/
@[expose] public section

set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements.Seed

def fromUpstream {n m : ℕ} (P : UniversalGroup.FP n m) : FP n m := ⟨P.relator⟩

def toUpstream {n m : ℕ} (P : FP n m) : UniversalGroup.FP n m := ⟨P.relator⟩

theorem universal_fromUpstream {n m : ℕ} (P : UniversalGroup.FP n m)
    (hP : UniversalGroup.IsUniversal P.Group) : IsUniversal (fromUpstream P).Group := by
  intro a b Q
  exact hP a b (toUpstream Q)

end SmallPresentationStatements.Seed

end Ren
