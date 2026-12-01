import QuiverMutation.NormRoute.ComputN
import QuiverMutation.SmallCancel.KLRJ

/-!
# The undecidable 64-vertex KLR quiver (norm route, N3)

The norm route for the nine explicit Kegel–Li–Ren relators `klrRels`: `m = 9 + 6 = 15` normals and
**`4 · 15 + 4 = 64`** vertices (down from 124), with the certificate words `ξKLR` (`Cert.lean`). The pairing matrix
is injective by `OddInj.lean` for every normal list, so nothing about the (astronomically long) relator normals is
computed.

* **`klr_quiverN_iff`**: `u = 1` in the KLR group iff `klrSourceN` and `klrTargetN u` are mutation equivalent;
* **`klrSourceN_undecidable`**: the mutation class of the explicit `64 × 64` quiver `klrSourceN` is undecidable.
-/

namespace NormRoute

open SmallCancel SmallCancel.QuiverJ Tang QuiverMutation WordProblem Undecidability.Explicit

theorem klrN_size : NSC2of (GN klrRels ξKLR).length = 64 := by
  rw [NSC2of_GN, klrRels_length]

/-- **The explicit 64-vertex KLR source quiver.** -/
def klrSourceN : Mat 64 := klrN_size ▸ srcN klrRels ξKLR

/-- The KLR target quiver of the word `u`. -/
def klrTargetN (u : Word 3) : Mat 64 := klrN_size ▸ tgtN klrRels ξKLR u

/-- **`u = 1` in the KLR group iff the two `64 × 64` quivers are mutation equivalent.** -/
theorem klr_quiverN_iff (u : Word 3) :
    IsTrivial klrRels u ↔ MutEquiv klrSourceN (klrTargetN u) :=
  (isTrivial_iff_mutEquivN klrRels ξKLR winHyp_klrN hKLRn_reduced klr_odd u).trans
    (mutEquiv_cast klrN_size _ _).symm

theorem transport_castN {N N' : ℕ} (h : N = N') (B₀ : Mat N)
    (hB : IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B)) :
    IsSkew (h ▸ B₀ : Mat N') ∧ ¬ ComputablePred (fun B : Mat N' => MutEquiv (h ▸ B₀ : Mat N') B) := by
  subst h; exact hB

/-- **The mutation class of the explicit 64-vertex quiver `klrSourceN` is undecidable.** -/
theorem klrSourceN_undecidable :
    IsSkew klrSourceN ∧ ¬ ComputablePred (fun B : Mat 64 => MutEquiv klrSourceN B) :=
  transport_castN klrN_size _ (undecidable_quiverN klrRels ξKLR winHyp_klrN hKLRn_reduced klr_odd
    klrRels_undecidable)

/-- **There is an explicit 64-vertex quiver with undecidable mutation class.** -/
theorem exists_undecidable_quiver_64 :
    ∃ B₀ : Mat 64, IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat 64 => MutEquiv B₀ B) :=
  ⟨klrSourceN, klrSourceN_undecidable⟩

end NormRoute
