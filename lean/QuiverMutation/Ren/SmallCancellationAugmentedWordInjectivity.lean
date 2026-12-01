/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/SmallCancellationAugmentedWordInjectivity.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.SmallCancellationBandPieces

/-! The metric hypothesis distinguishes indexed oriented augmented row words. -/

@[expose] public section

set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements.RelativeSmallCancellation.Augmentation

variable {A I : Type} (G : A → Type) [∀ a, Group (G a)]
    (length : I → ℕ) [∀ i, NeZero (length i)]
    (rows : ∀ i, Fin (length i) → Syllable G)

/-- Equality of full marker/coefficient words forces equality of their original indexed origins. -/
theorem word_injective (hmetric : MetricSmallCancellation G length rows) :
    Function.Injective (word G length rows) := by
  intro a b h
  have hl := congrArg List.length h
  simp only [word_length] at hl
  apply origin_eq_of_full_overlap G length rows hmetric a b (by omega)
  intro t ht
  have hp : 2 * t < (word G length rows a).length := by rw [word_length]; omega
  have he := List.getElem_of_eq h hp
  simp only [word, List.getElem_ofFn, entry_even] at he
  exact syllable_eq_of_tag_and_value G (congrArg (fun x ↦ x.1.1) he) (congrArg Prod.snd he)

end SmallPresentationStatements.RelativeSmallCancellation.Augmentation

end Ren
