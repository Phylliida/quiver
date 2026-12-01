import QuiverMutation.KLR.Host.Tower

/-
Backported from https://github.com/32805433/Adian-Rabin, commit fb4a401e8fbdba36e7b35c11fde2baa15592e185,
original path `GroupUndecidability/Host/Existence.lean`. MIT License, © 2026 Qiuyu Ren (see `QuiverMutation/KLR/LICENSE`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits.
-/

set_option autoImplicit true

namespace Undecidability
namespace Host

/-- A three-generator, nine-relator host with the extra normal-weight-one property. -/
theorem exists_threeNineHost :
    ∃ P : FP 3 9,
      (∃ z : Word 3, P.NormallyGenerates z) ∧
        ¬ ComputablePred P.wordProblem := by
  obtain ⟨datum⟩ := Thue.exists_standingDatum
  exact ⟨presentationOf datum, ⟨zWord, z_normallyGenerates datum⟩,
    wordProblem_unsolvable datum⟩

end Host
end Undecidability
