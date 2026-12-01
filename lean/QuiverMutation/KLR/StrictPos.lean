import QuiverMutation.Tang.StrictPosMain
import QuiverMutation.KLR.Explicit.Datum
import QuiverMutation.KDesc.Main

/-!
# An undecidable mutation class with a strictly positive kernel vector (KLR instance, milestone SP4)

New file (not backported). `docs/kernel-descent/journal-SP.md`. The companion of `KDesc.kdDecide_iff`:

* **Corank one is decidable** (`KDesc.kdDecide_iff`, `KDesc/Main.lean`): if `B` is mutation equivalent to a strict
  source `S` (`KDesc.IsStrictSource S v`: skew, all-even, `S *ᵥ v = 0`, `v > 0`, `2 v_k < budget S v k` for all
  `k`) with one-dimensional kernel, then `kdDecide B B' = true ↔ MutEquiv B B'` for every `B'`.
* **Strict sources in general are not** (`strictPos_undecidable`, `strictSource_undecidable`): there is a strict
  source `(B₀, v)`, with 264 vertices, whose mutation class `{B : B₀ ∼ B}` is undecidable.

The source is the self-cancelling stage-2 quiver of the two-generator form of Kegel–Li–Ren's explicit nine
relators (`Undecidability.Explicit.klrRels`), with negative copies of its four data vertices, distinct odd
scales and an oriented triangle through every coefficient vertex (`Tang/StrictPosSC2.lean`).
-/

namespace Undecidability
namespace Explicit

open QuiverMutation Tang WordProblem Matrix

theorem NSP_klr : NSP (twoGenRels klrRels) = 264 := by rw [NSP_twoGen, klrRels_length]

private lemma transport_SP {N N' : ℕ} (h : N = N')
    (hB : ∃ (B₀ : Mat N) (v : Fin N → ℤ), IsSkew B₀ ∧ (∀ i j, Even (B₀ i j)) ∧ (∀ i, 0 < v i) ∧
      B₀.mulVec v = 0 ∧ (∀ k, 2 * v k < budget B₀ v k) ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B)) :
    ∃ (B₀ : Mat N') (v : Fin N' → ℤ), IsSkew B₀ ∧ (∀ i j, Even (B₀ i j)) ∧ (∀ i, 0 < v i) ∧
      B₀.mulVec v = 0 ∧ (∀ k, 2 * v k < budget B₀ v k) ∧ ¬ ComputablePred (fun B : Mat N' => MutEquiv B₀ B) := by
  subst h; exact hB

/-- **The explicit instance**: the strictly positive quiver of `klrRels` (264 vertices). -/
theorem klr_strictPos :
    IsSkew (srcQSPtwo klrRels) ∧ (∀ i j, Even (srcQSPtwo klrRels i j)) ∧ (∀ i, 0 < vSPtwo klrRels i) ∧
      srcQSPtwo klrRels *ᵥ vSPtwo klrRels = 0 ∧
      (∀ i, 2 * vSPtwo klrRels i < budget (srcQSPtwo klrRels) (vSPtwo klrRels) i) ∧
      ¬ ComputablePred (fun B : Mat (NSP (twoGenRels klrRels)) => MutEquiv (srcQSPtwo klrRels) B) :=
  undecidable_strictPos_of_rels klrRels klrRels_undecidable

/-- **A 264-vertex strict source with undecidable mutation class.** -/
theorem klr_strictPos_264 : ∃ (B₀ : Mat 264) (v : Fin 264 → ℤ),
    IsSkew B₀ ∧ (∀ i j, Even (B₀ i j)) ∧ (∀ i, 0 < v i) ∧ B₀.mulVec v = 0 ∧
      (∀ k, 2 * v k < budget B₀ v k) ∧ ¬ ComputablePred (fun B : Mat 264 => MutEquiv B₀ B) :=
  transport_SP NSP_klr ⟨srcQSPtwo klrRels, vSPtwo klrRels, klr_strictPos⟩

/-- **An all-even strict source with a strictly positive kernel vector can have an undecidable mutation
class.** -/
theorem strictPos_undecidable : ∃ (N : ℕ) (B₀ : Mat N) (v : Fin N → ℤ),
    IsSkew B₀ ∧ (∀ i j, Even (B₀ i j)) ∧ (∀ i, 0 < v i) ∧ B₀.mulVec v = 0 ∧
      (∀ k, 2 * v k < budget B₀ v k) ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B) :=
  ⟨264, klr_strictPos_264⟩

/-- The same in the language of `KDesc` (compare `KDesc.kdDecide_iff_of_mem`). -/
theorem strictSource_undecidable : ∃ (N : ℕ) (B₀ : Mat N) (v : Fin N → ℤ),
    KDesc.IsStrictSource B₀ v ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B) := by
  obtain ⟨N, B₀, v, h1, h2, h3, h4, h5, h6⟩ := strictPos_undecidable
  exact ⟨N, B₀, v, ⟨h1, h2, h4, h3, h5⟩, h6⟩

end Explicit
end Undecidability
