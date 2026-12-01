/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/StructuralDefinitions.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.Basic

/-! # Structural properties used by the small-presentation constructions -/
@[expose] public section

set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements

/-- Every central extension of the group admits a homomorphic section. -/
def CentrallyClosed (G : Type) [Group G] : Prop :=
  ∀ (E : Type) [Group E] (π : E →* G), Function.Surjective π →
    (∀ z ∈ π.ker, ∀ x : E, z * x = x * z) →
    ∃ σ : G →* E, π.comp σ = MonoidHom.id G

def Noncyclic (G : Type) [Group G] : Prop :=
  ¬ ∃ g : G, ∀ x : G, ∃ k : ℤ, g ^ k = x

end SmallPresentationStatements

end Ren
