import QuiverMutation.NormRoute.QuiverN3
import QuiverMutation.NormRoute.CollatzN
import QuiverMutation.NormRoute.KLRN

/-!
# The 54-vertex Collatz quivers and the undecidable 62-vertex KLR quiver (norm route, N4)

The two-row stage-3 layer (`Tang/Stage3/`) on the norm-route normals: `4 m + 2` vertices with `m = r + 6`.

* **`collatz_quiverN3_iff`**: the Collatz trajectory of `n` reaches `1` iff `collatzSourceN3` and
  `collatzTargetN3 n` (both `54 × 54`, computable) are mutation equivalent (`m = 13`);
* **`klrSourceN3_undecidable`**: the mutation class of the explicit `62 × 62` quiver `klrSourceN3` is undecidable
  (`m = 15`).
-/

namespace NormRoute

open SmallCancel SmallCancel.QuiverJ Tang QuiverMutation WordProblem Collatz Undecidability.Explicit

/-! ### Collatz, 54 vertices -/

theorem collatzN3_size : NSC3of (GN collatzRels ξCol).length = 54 := by
  rw [NSC3of_GN, collatzRels_length]

/-- The 54-vertex Collatz source quiver. -/
def collatzSourceN3 : Mat 54 := collatzN3_size ▸ srcN3 collatzRels ξCol

/-- The 54-vertex Collatz target quiver of `n`. -/
def collatzTargetN3 (n : ℕ) : Mat 54 := collatzN3_size ▸ tgtN3 collatzRels ξCol (collatzWord n)

theorem collatzSourceN3_skew : IsSkew collatzSourceN3 :=
  skew_cast collatzN3_size _ (quiverOfSC3E_skew (EN collatzRels ξCol) (frameHyp_vN collatzRels ξCol)
    (admE_EN collatzRels ξCol) _)

/-- **The Collatz trajectory of `n` reaches 1 iff the two `54 × 54` quivers are mutation equivalent.** -/
theorem collatz_quiverN3_iff (n : ℕ) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceN3 (collatzTargetN3 n) := by
  refine (isTrivial_collatzWord_iff' n).symm.trans (Iff.trans ?_ (mutEquiv_cast collatzN3_size _ _).symm)
  exact isTrivial_iff_mutEquivN3 collatzRels ξCol winHyp_col hCol_reduced
    (by rw [collatzRels_length]; decide) (collatzWord n)

/-! ### KLR, 62 vertices -/

theorem klrN3_size : NSC3of (GN klrRels ξKLR).length = 62 := by
  rw [NSC3of_GN, klrRels_length]

/-- **The explicit 62-vertex KLR source quiver.** -/
def klrSourceN3 : Mat 62 := klrN3_size ▸ srcN3 klrRels ξKLR

/-- The KLR target quiver of the word `u`. -/
def klrTargetN3 (u : Word 3) : Mat 62 := klrN3_size ▸ tgtN3 klrRels ξKLR u

/-- **`u = 1` in the KLR group iff the two `62 × 62` quivers are mutation equivalent.** -/
theorem klr_quiverN3_iff (u : Word 3) :
    IsTrivial klrRels u ↔ MutEquiv klrSourceN3 (klrTargetN3 u) :=
  (isTrivial_iff_mutEquivN3 klrRels ξKLR winHyp_klrN hKLRn_reduced klr_odd u).trans
    (mutEquiv_cast klrN3_size _ _).symm

/-- **The mutation class of the explicit 62-vertex quiver `klrSourceN3` is undecidable.** -/
theorem klrSourceN3_undecidable :
    IsSkew klrSourceN3 ∧ ¬ ComputablePred (fun B : Mat 62 => MutEquiv klrSourceN3 B) :=
  transport_castN klrN3_size _ (undecidable_quiverN3 klrRels ξKLR winHyp_klrN hKLRn_reduced klr_odd
    klrRels_undecidable)

/-- **There is an explicit 62-vertex quiver with undecidable mutation class.** -/
theorem exists_undecidable_quiver_62 :
    ∃ B₀ : Mat 62, IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat 62 => MutEquiv B₀ B) :=
  ⟨klrSourceN3, klrSourceN3_undecidable⟩

end NormRoute
