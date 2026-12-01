import QuiverMutation.SmallCancel.QuiverJ
import QuiverMutation.Collatz.Presentation

/-!
# The 100-vertex Collatz quivers (SC-M6)

`docs/small-cancellation/BLUEPRINT-SC.md`, §5.2: the `3(r+1)` route for the seven Collatz relators gives
`m = 24` normals and **`4 · 24 + 4 = 100`** vertices (down from 196).

**`collatz_quiverJ_iff`**: the Collatz trajectory of `n` reaches `1` iff `collatzSourceJ` and
`collatzTargetJ n` (both `100 × 100`, computable) are mutation equivalent.
-/

namespace SmallCancel.QuiverJ

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ Tang QuiverMutation WordProblem
open Collatz

/-- The spanning condition for the Collatz normals (the first relator normal, checked by the kernel). -/
theorem collatz_span : ∀ z, (∀ i, Tang.bil z (vJG collatzRels hCollatz i) = 0) → z = 0 :=
  span_TLJ (hFtw hCollatz) (conjRel gt (aPow 2) (aPow 1)) _ (by decide +kernel)

theorem hCollatz_even : ∀ j, Even (hCollatz j).length := fun j => ⟨33, by rw [hCollatz_length]⟩

theorem collatzJ_size : NSC2of (GJ collatzRels hCollatz).length = 100 := by
  rw [NSC2of_GJ, collatzRels_length]

theorem mutEquiv_cast {N N' : ℕ} (e : N = N') (A B : Mat N) :
    MutEquiv (e ▸ A : Mat N') (e ▸ B) ↔ MutEquiv A B := by
  subst e; rfl

/-- The 100-vertex Collatz source quiver. -/
def collatzSourceJ : Mat 100 := collatzJ_size ▸ srcJ collatzRels hCollatz

/-- The 100-vertex Collatz target quiver of `n`. -/
def collatzTargetJ (n : ℕ) : Mat 100 := collatzJ_size ▸ tgtJ collatzRels hCollatz (collatzWord n)

/-- **The Collatz trajectory of `n` reaches 1 iff the two `100 × 100` quivers are mutation equivalent.** -/
theorem collatz_quiverJ_iff (n : ℕ) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceJ (collatzTargetJ n) := by
  refine (isTrivial_collatzWord_iff' n).symm.trans (Iff.trans ?_ (mutEquiv_cast collatzJ_size _ _).symm)
  exact isTrivial_iff_mutEquivJ collatzRels hCollatz winHyp_collatz hCollatz_reduced hCollatz_even
    (by rw [collatzRels_length]; decide) collatz_span (collatzWord n)

end SmallCancel.QuiverJ
