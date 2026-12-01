import QuiverMutation.KDesc.BusyBeaver
import QuiverMutation.KLR.StrictPos

/-!
# The Busy-Beaver corollary for the explicit Kegel–Li–Ren quivers

New file (not backported). `docs/kernel-descent/journal-BB.md`; generic part `KDesc/BusyBeaver.lean`.

For the explicit 244-vertex quiver `klrSource` (`KLR/Explicit/Datum.lean`) and the explicit 264-vertex strict
source `srcQSPtwo klrRels` (`KLR/StrictPos.lean`), no computable function of the target's size `∑ |b_ij|` bounds

* the length of a shortest connecting mutation word, or
* the largest arrow weight that some connecting word must pass through.

**Busy-Beaver analogy.** `B ∼ B₀` is semi-decidable (search all words), just as halting is. The distance
function `D(s) = max {dist(B₀, B) : B ∼ B₀, ∑ |b_ij| ≤ s}` plays the role of the Busy-Beaver function: it is
well defined, but it is not bounded by any computable function, since a computable bound would cut the search
off and decide the class (`KDesc.computablePred_within`). The same holds for the needed arrow weights, because
a word inside the box `|b_ij| ≤ M` can be shortened to at most `(2M+1)^(n²)` steps (`KDesc.within_of_bounded`).

**Contrast.** For strict sources of corank one, `KDesc` descends to the source and decides the class
(`KDesc.kdDecide_iff`), so such bounds are computable there; the 264-vertex strict source below shows that
strict positivity alone does not give them.
-/

namespace Undecidability
namespace Explicit

open QuiverMutation KDesc Tang WordProblem

/-- **The mutation distance to `klrSource` is not bounded by any computable function of the target's size.** -/
theorem klr_mutation_distance_not_computably_bounded :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧
      ∀ B : Mat 244, MutEquiv klrSource B → MutEquivWithin (f (matSize B)) klrSource B :=
  not_computable_length_bound klrSource_undecidable.2

/-- **The arrow weights needed to reach a target of `klrSource` are not bounded by any computable function of
the target's size.** -/
theorem klr_mutation_weight_not_computably_bounded :
    ¬ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ B : Mat 244, MutEquiv klrSource B → MutEquivBounded (g (matSize B)) klrSource B :=
  not_computable_weight_bound klrSource_undecidable.2

/-- The distance version for the explicit strict source `srcQSPtwo klrRels` (264 vertices, `NSP_klr`). -/
theorem klr_strictPos_distance_not_computably_bounded :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ B, MutEquiv (srcQSPtwo klrRels) B →
      MutEquivWithin (f (matSize B)) (srcQSPtwo klrRels) B :=
  not_computable_length_bound klr_strictPos.2.2.2.2.2

/-- The weight version for the explicit strict source `srcQSPtwo klrRels`. -/
theorem klr_strictPos_weight_not_computably_bounded :
    ¬ ∃ g : ℕ → ℕ, Computable g ∧ ∀ B, MutEquiv (srcQSPtwo klrRels) B →
      MutEquivBounded (g (matSize B)) (srcQSPtwo klrRels) B :=
  not_computable_weight_bound klr_strictPos.2.2.2.2.2

/-- **A 264-vertex strict source** (`KDesc.IsStrictSource`) **with neither a computable distance bound nor a
computable weight bound.** -/
theorem strictSource_264_not_computably_bounded : ∃ (B₀ : Mat 264) (v : Fin 264 → ℤ),
    KDesc.IsStrictSource B₀ v ∧
      (¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ B, MutEquiv B₀ B → MutEquivWithin (f (matSize B)) B₀ B) ∧
      (¬ ∃ g : ℕ → ℕ, Computable g ∧ ∀ B, MutEquiv B₀ B → MutEquivBounded (g (matSize B)) B₀ B) := by
  obtain ⟨B₀, v, h1, h2, h3, h4, h5, h6⟩ := klr_strictPos_264
  exact ⟨B₀, v, ⟨h1, h2, h4, h3, h5⟩, not_computable_length_bound h6, not_computable_weight_bound h6⟩

end Explicit
end Undecidability
