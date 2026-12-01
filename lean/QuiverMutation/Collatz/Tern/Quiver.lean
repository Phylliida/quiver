import QuiverMutation.Collatz.Tern.Presentation
import QuiverMutation.Tang.MetricSC2

/-!
# The 620-vertex ternary Collatz quiver family

`docs/collatz/BAND-BLUEPRINT.md`, §4 (B3). The self-cancelling stage-2 quivers of the ternary presentation
(`6` generators, `10` relators, letters `repNP 5`):

* **`tern_size : NSC2 ternRels = 620`** (`4 · (14 · 11) + 4`);
* `srcT : Mat 620`, `tgtT n : Mat 620` (computable; the target uses the ternary spelling, entries of `O(log n)` bits);
* **`tern_iff : (∃ k, collatz^[k] n = 1) ↔ MutEquiv srcT (tgtT n)`**.
-/

namespace Collatz.Tern

open Tang WordProblem QuiverMutation

/-- **The size**: `620 = 4 · ((2 · 6 + 2) · (10 + 1)) + 4`. -/
theorem tern_size : NSC2 ternRels = 620 := by
  rw [NSC2_eq', ternRels_length]

/-- The source of the ternary family. -/
def srcT : Mat 620 :=
  tern_size ▸ quiverOfSC2 (repNP 5) ternRels (XTP (repNP 5) ternRels)

/-- The target of the ternary family for `n`. -/
def tgtT (n : ℕ) : Mat 620 :=
  tern_size ▸ quiverOfSC2 (repNP 5) ternRels (YTP (repNP 5) ternRels (ternWord n))

theorem cast_mutEquivT {N N' : ℕ} (h : N = N') (B B' : Mat N) :
    MutEquiv (h ▸ B : Mat N') (h ▸ B' : Mat N') ↔ MutEquiv B B' := by
  subst h; rfl

theorem cast_wordT {N N' : ℕ} (h : N = N') (B B' : Mat N) (ks : List (Fin N'))
    (π : Equiv.Perm (Fin N')) (hw : mutateSeq ks (h ▸ B : Mat N') = relabel π (h ▸ B' : Mat N')) :
    ∃ (ks' : List (Fin N)) (π' : Equiv.Perm (Fin N)), ks'.length = ks.length ∧
      mutateSeq ks' B = relabel π' B' := by
  subst h; exact ⟨ks, π, rfl, hw⟩

/-- **The ternary family is the right one**: `srcT ∼ tgtT n` iff the Collatz orbit of `n` reaches `1`. -/
theorem tern_iff (n : ℕ) : (∃ k, collatz^[k] n = 1) ↔ MutEquiv srcT (tgtT n) := by
  have h1 := isTrivial_ternWord_iff n
  have h2 := isTrivial_iff_mutEquivSC2 (repNP 5) ternRels (ternWord n)
  have h3 := cast_mutEquivT tern_size (quiverOfSC2 (repNP 5) ternRels (XTP (repNP 5) ternRels))
    (quiverOfSC2 (repNP 5) ternRels (YTP (repNP 5) ternRels (ternWord n)))
  unfold srcT tgtT
  exact h1.symm.trans (h2.trans h3.symm)

end Collatz.Tern
