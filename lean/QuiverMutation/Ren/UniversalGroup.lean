/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Embedding.Universality

@[expose] public section

set_option autoImplicit true

namespace Ren

/-!
# A two-generator thirteen-relator universal group

The protected preparation, faithful host, literal compression, and universal
assembly are proved without admissions. See `AxiomAudit.lean` and
`FORMALIZATION.md` for the audit checkpoints and proof guide.
-/

namespace UniversalGroup

/-- There is a presentation on two generator slots and thirteen relator slots
whose group contains every finitely presented group. -/
theorem exists_two_generator_thirteen_relator_universal_group :
    ∃ P : FP 2 13,
      ∀ (n m : ℕ) (Q : FP n m),
        ∃ f : PresentedGroup Q.relSet →* PresentedGroup P.relSet,
          Function.Injective f := by
  obtain ⟨D, hD⟩ := UniversalGroup.Embedding.exists_universal_datum
  exact ⟨UniversalGroup.Embedding.thirteenPresentation D, hD⟩

end UniversalGroup

end Ren
