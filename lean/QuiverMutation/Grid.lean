import QuiverMutation.Bounds
import QuiverMutation.GenSection

/-!
# A good grid value

With `t = ρ^{1/(2n+1)}`, the values `u_j = A / t^{2j}` (`0 ≤ j ≤ 2n`) step through one period `ρ²` of the walls
`tu(m, i) = ρ^{2m} tu(0, i)` in `2n + 1` equal logarithmic steps. By Lemma `goods`, one of them is at logarithmic
distance `≥ log ρ / (2(2n+1))` from every wall (`exists_good_grid`).
-/

namespace QuiverMutation

variable {n : ℕ} {B : Mat n}

open Classical in
/-- **A good grid value.** For `t^{2n+1} = ρ` and `A > 0`, some `j ≤ 2n` makes `u_j = A / t^{2j}` `δ`-good with
`δ = log ρ / (2(2n+1))`. -/
theorem exists_good_grid (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) {A t : ℝ}
    (hA : 0 < A) (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) :
    ∃ j ≤ 2 * n, ∀ x, Real.log sd.ρ / (2 * (2 * n + 1)) ≤
      |Real.log (A / (t ^ j) ^ 2) - Real.log (tu sd x)| := by
  have hρ1 := sd.one_lt
  have hlogρ : 0 < Real.log sd.ρ := Real.log_pos hρ1
  set ℓ := 2 * Real.log sd.ρ with hℓdef
  have hℓ : 0 < ℓ := by positivity
  have hg := goods hℓ (fun i => Real.log (tu sd (0, i))) (Real.log A)
  obtain ⟨j, hj⟩ : ((Finset.range (2 * n + 1)).filter fun j : ℕ => ∀ (m : ℤ) (i : Fin n),
      ℓ / (4 * (2 * n + 1)) ≤ |Real.log A - j * ℓ / (2 * n + 1) - (m * ℓ + Real.log (tu sd (0, i)))|).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_filter, Finset.mem_range] at hj
  refine ⟨j, by omega, fun x => ?_⟩
  have hlogt : Real.log t * (2 * n + 1) = Real.log sd.ρ := by
    rw [← htq, Real.log_pow]; push_cast; ring
  have htu0 : 0 < tu sd (0, x.2) := tu_pos hskew hup sd _
  have hρ0 : 0 < sd.ρ := by linarith
  have h1 : Real.log (A / (t ^ j) ^ 2) = Real.log A - j * ℓ / (2 * n + 1) := by
    rw [Real.log_div hA.ne' (by positivity), ← pow_mul, Real.log_pow, hℓdef, ← hlogt]
    push_cast; field_simp
  have h2 : Real.log (tu sd x) = x.1 * ℓ + Real.log (tu sd (0, x.2)) := by
    rw [tu_eq hskew hup sd x, Real.log_mul (by positivity) htu0.ne', Real.log_zpow, hℓdef]
    push_cast; ring
  rw [h1, h2]
  have := hj.2 x.1 x.2
  calc Real.log sd.ρ / (2 * (2 * n + 1)) = ℓ / (4 * (2 * n + 1)) := by rw [hℓdef]; field_simp; ring
    _ ≤ _ := this

end QuiverMutation
