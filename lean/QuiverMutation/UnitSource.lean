import QuiverMutation.UGCharge
import QuiverMutation.Roots

/-!
# The source game of the one-vertex extension algorithm is a numbers game

Let `v` be a distinguished vertex and `H` the quiver on the other vertices. Mutating at a vertex `k` that is a
source of `H`, with `b_vk ≥ 0`:
* changes the row `z = (b_vj)` of `v` by the numbers-game firing `z ↦ z − z_k A_{·k}` with `A = cartan B`
  (`mutate_source_row`; for `b_vk = 0` the row is unchanged);
* does not change `|b_ij|` on `H`, so the Cartan matrix of `H` is unchanged (`mutate_source_abs`).

With `UGFinite.play_length` (positive definite plays have at most `(s+1)³` firings), the source game on a
positive definite `H` has at most `(|H|+1)³` positive firings.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma pos_of_nonneg' {x : ℤ} (h : 0 ≤ x) : pos x = x := by unfold pos; omega

lemma pos_of_nonpos' {x : ℤ} (h : x ≤ 0) : pos x = 0 := by unfold pos; omega

/-- **Mutation at a source of `H` fires the row of `v`.** -/
theorem mutate_source_row {B : Mat n} (hB : IsSkew B) {v k : Fin n} (hvk : v ≠ k)
    (hsrc : ∀ j, j ≠ v → 0 ≤ B k j) (hz : 0 ≤ B v k) :
    ∀ i, i ≠ v → mutate k B v i = UGCharge.fire (cartan B) (fun j => B v j) k i := by
  intro i hiv
  unfold mutate UGCharge.fire cartan
  by_cases hik : i = k
  · subst hik
    simp only [hvk, false_or, if_true]
    ring
  · have hki := hsrc i hiv
    rw [if_neg (by rintro (h | h); exact hvk h; exact hik h), if_neg hik,
      pos_of_nonneg' hz, pos_of_nonneg' hki, pos_of_nonpos' (by omega : -B k i ≤ 0)]
    have : B i k = -B k i := by have := hB i k; omega
    rw [this, abs_neg, abs_of_nonneg hki]
    ring

/-- **Mutation at a source of `H` keeps the Cartan matrix of `H`.** -/
theorem mutate_source_abs {B : Mat n} (hB : IsSkew B) {v k : Fin n}
    (hsrc : ∀ j, j ≠ v → 0 ≤ B k j) : ∀ i j, i ≠ v → j ≠ v → |mutate k B i j| = |B i j| := by
  intro i j hiv hjv
  unfold mutate
  split_ifs with h
  · rw [abs_neg]
  · push Not at h
    have hik : B i k ≤ 0 := by have := hB i k; have := hsrc i hiv; omega
    rw [pos_of_nonpos' hik, pos_of_nonpos' (by have := hsrc j hjv; omega : -B k j ≤ 0)]
    ring_nf

end QuiverMutation
