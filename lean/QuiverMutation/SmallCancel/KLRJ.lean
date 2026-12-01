import QuiverMutation.SmallCancel.ComputJ
import QuiverMutation.SmallCancel.CollatzJ
import QuiverMutation.KLR.Explicit.Datum

/-!
# The undecidable 124-vertex KLR quiver (SC-M6)

The `3(r+1)` route for the nine explicit Kegel–Li–Ren relators `klrRels`: `m = 30` normals and
**`4 · 30 + 4 = 124`** vertices (down from 244). The first relator is `S⁻¹ D⁴ S D⁻¹` (`klr_head`, by a lazy kernel
reduction that never touches the long relators), and its normal completes the span.

* **`klr_quiverJ_iff`**: `u = 1` in the KLR group iff `klrSourceJ` and `klrTargetJ u` are mutation equivalent;
* **`klrSourceJ_undecidable`**: the mutation class of the explicit `124 × 124` quiver `klrSourceJ` is undecidable.
-/

namespace SmallCancel.QuiverJ

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ Tang QuiverMutation WordProblem
open Undecidability.Explicit

/-- The first KLR relator `S⁻¹ D⁴ S D⁻¹`. -/
def klrRel0 : Word 3 := [(1, false), (0, true), (0, true), (0, true), (0, true), (1, true), (0, false)]

set_option maxHeartbeats 0 in
theorem klr_head : klrRels.head? = some klrRel0 := by decide +kernel

theorem span_of_eq {k : ℕ} (h : Fin (k + 1) → List (Fin 3)) {rels : List (Word k)} {r0 : Word k}
    {rest : List (Word k)} (hr : rels = r0 :: rest)
    (hW : (w4 (relJW (hFtw h) r0)).d - (w4 (relJW (hFtw h) r0)).b - (w4 (relJW (hFtw h) r0)).a ≠ 0) :
    ∀ z, (∀ i, Tang.bil z (vJG rels h i) = 0) → z = 0 := by
  subst hr; exact span_TLJ (hFtw h) r0 rest hW

/-- The spanning condition for the KLR normals. -/
theorem klr_span : ∀ z, (∀ i, Tang.bil z (vJG klrRels hKLR i) = 0) → z = 0 :=
  span_of_eq hKLR (List.eq_cons_of_mem_head? klr_head) (by decide +kernel)

theorem hKLR_even : ∀ j, Even (hKLR j).length := fun j => ⟨27, by rw [hKLR_length]⟩

theorem klr_odd : Odd klrRels.length := by rw [klrRels_length]; decide

theorem klrJ_size : NSC2of (GJ klrRels hKLR).length = 124 := by
  rw [NSC2of_GJ, klrRels_length]

/-- **The explicit 124-vertex KLR source quiver.** -/
def klrSourceJ : Mat 124 := klrJ_size ▸ srcJ klrRels hKLR

/-- The KLR target quiver of the word `u`. -/
def klrTargetJ (u : Word 3) : Mat 124 := klrJ_size ▸ tgtJ klrRels hKLR u

/-- **`u = 1` in the KLR group iff the two `124 × 124` quivers are mutation equivalent.** -/
theorem klr_quiverJ_iff (u : Word 3) :
    IsTrivial klrRels u ↔ MutEquiv klrSourceJ (klrTargetJ u) :=
  (isTrivial_iff_mutEquivJ klrRels hKLR winHyp_klr hKLR_reduced hKLR_even klr_odd klr_span u).trans
    (mutEquiv_cast klrJ_size _ _).symm

private lemma transport_cast {N N' : ℕ} (h : N = N') (B₀ : Mat N)
    (hB : IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B)) :
    IsSkew (h ▸ B₀ : Mat N') ∧ ¬ ComputablePred (fun B : Mat N' => MutEquiv (h ▸ B₀ : Mat N') B) := by
  subst h; exact hB

/-- **The mutation class of the explicit 124-vertex quiver `klrSourceJ` is undecidable.** -/
theorem klrSourceJ_undecidable :
    IsSkew klrSourceJ ∧ ¬ ComputablePred (fun B : Mat 124 => MutEquiv klrSourceJ B) :=
  transport_cast klrJ_size _ (undecidable_quiverJ klrRels hKLR winHyp_klr hKLR_reduced hKLR_even klr_odd
    klr_span klrRels_undecidable)

/-- **There is an explicit 124-vertex quiver with undecidable mutation class.** -/
theorem exists_undecidable_quiver_124 :
    ∃ B₀ : Mat 124, IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat 124 => MutEquiv B₀ B) :=
  ⟨klrSourceJ, klrSourceJ_undecidable⟩

end SmallCancel.QuiverJ
