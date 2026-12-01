import QuiverMutation.Collatz.Tern.CUses
import QuiverMutation.Collatz.Tern.DistanceMain

/-!
# Splitting the band count

`docs/collatz/BAND-BLUEPRINT.md`, §8a. The charged relator uses split into acceptance uses (bounded below by
`2 δ(n) + 1`, `c_uses_ge`) and `t,s`-uses (including `[p,t], [p,s]`), so `band_lower` reduces to the `t,s`-count:

* `countP_charged_split`, **`bandLower_of_ts`**.
-/

namespace Collatz.Tern

open WordProblem Collatz Tang

theorem countP_charged_split (D : List (Word 6 × Word 6 × Bool)) :
    D.countP (fun q => charged q.2.1) =
      D.countP (fun q => isCRel q.2.1) + D.countP (fun q => charged q.2.1 && !isCRel q.2.1) := by
  induction D with
  | nil => rfl
  | cons q D ih =>
    simp only [List.countP_cons, ih]
    by_cases hc : isCRel q.2.1 = true
    · have := isCRel_charged hc
      simp [hc, this]; omega
    · simp only [Bool.not_eq_true] at hc
      simp [hc]
      omega

/-- **`band_lower` from the `t,s`-count.** -/
theorem bandLower_of_ts
    (h : ∀ (n : ℕ), (∃ k, collatz^[k] n = 1) → ∀ D : List (Word 6 × Word 6 × Bool),
      (∀ q ∈ D, q.2.1 ∈ ternRels) → dval D = FreeGroup.mk (ternWord n) →
        2 * DeltaW n ≤ D.countP (fun q => charged q.2.1 && !isCRel q.2.1)) :
    BandLower := by
  intro n hn D hD hv
  have h1 := c_uses_ge n hn D hD hv
  have h2 := h n hn D hD hv
  rw [countP_charged_split]
  omega

end Collatz.Tern
