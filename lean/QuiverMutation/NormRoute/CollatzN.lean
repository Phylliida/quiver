import QuiverMutation.NormRoute.QuiverN
import QuiverMutation.SmallCancel.CollatzJ

/-!
# The 56-vertex Collatz quivers (norm route, N3)

The norm route for the seven Collatz relators: `m = 7 + 6 = 13` normals and **`4 · 13 + 4 = 56`** vertices (down from
100), with the certificate words `ξCol` (`Cert.lean`).

**`collatz_quiverN_iff`**: the Collatz trajectory of `n` reaches `1` iff `collatzSourceN` and `collatzTargetN n`
(both `56 × 56`, computable) are mutation equivalent.
-/

namespace NormRoute

open SmallCancel SmallCancel.QuiverJ Tang QuiverMutation WordProblem Collatz

theorem collatzN_size : NSC2of (GN collatzRels ξCol).length = 56 := by
  rw [NSC2of_GN, collatzRels_length]

/-- The 56-vertex Collatz source quiver. -/
def collatzSourceN : Mat 56 := collatzN_size ▸ srcN collatzRels ξCol

/-- The 56-vertex Collatz target quiver of `n`. -/
def collatzTargetN (n : ℕ) : Mat 56 := collatzN_size ▸ tgtN collatzRels ξCol (collatzWord n)

theorem skew_cast {N N' : ℕ} (h : N = N') (B : Mat N) (hB : IsSkew B) : IsSkew (h ▸ B : Mat N') := by
  subst h; exact hB

theorem collatzSourceN_skew : IsSkew collatzSourceN :=
  skew_cast collatzN_size _ (quiverOfSC2E_skew (EN collatzRels ξCol) (frameHyp_vN collatzRels ξCol)
    (admE_EN collatzRels ξCol) (XN collatzRels ξCol))

/-- **The Collatz trajectory of `n` reaches 1 iff the two `56 × 56` quivers are mutation equivalent.** -/
theorem collatz_quiverN_iff (n : ℕ) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceN (collatzTargetN n) := by
  refine (isTrivial_collatzWord_iff' n).symm.trans (Iff.trans ?_ (mutEquiv_cast collatzN_size _ _).symm)
  exact isTrivial_iff_mutEquivN collatzRels ξCol winHyp_col hCol_reduced
    (by rw [collatzRels_length]; decide) (collatzWord n)

end NormRoute
