import QuiverMutation.KLR.Borisov.Construction
import QuiverMutation.KLR.Borisov.Mod5.Sparsity

/-
Backported from https://github.com/32805433/Adian-Rabin, commit fb4a401e8fbdba36e7b35c11fde2baa15592e185,
original path `GroupUndecidability/Borisov/Criterion.lean`. MIT License, © 2026 Qiuyu Ren (see `QuiverMutation/KLR/LICENSE`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits.
-/

set_option autoImplicit true

/-!
# Borisov's simulation criterion

The forward implication is the relator calculation in `Construction.lean`.  The
converse is the complete normal-form argument, culminating in the mod-five
free-product syllable comparison that bounds a coefficient preimage by one
displayed rule letter.
-/

namespace Undecidability
namespace Borisov

/-- The deep normal-form direction in Borisov's simulation theorem. -/
theorem criterion_converse
    (datum : Thue.StandingDatum) (Q : List (Fin 2)) :
    (presentation datum).wordProblem (testWord Q) →
      ThueEq (Thue.systemOf datum.F datum.E) Q datum.P :=
  BorisovModFiveSparsity.criterion_converse datum Q

/-- Borisov's simulation theorem, specialized to the standing datum. -/
theorem criterion
    (datum : Thue.StandingDatum) (Q : List (Fin 2)) :
    ThueEq (Thue.systemOf datum.F datum.E) Q datum.P ↔
      (presentation datum).wordProblem (testWord Q) :=
  ⟨criterion_forward datum Q, criterion_converse datum Q⟩

end Borisov
end Undecidability
