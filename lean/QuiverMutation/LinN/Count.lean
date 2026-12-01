import Mathlib

/-!
# Theorem N, counting arithmetic (reduce-n-power §5, §7–§9; n⁵ part §4–§8)

`docs/lean-ug/LINN-BLUEPRINT.md` §7. The abstract summation steps of the final count:

* `overlap_telescope`: for intervals `[a_G, b_G)` with at most `n` of them containing any time, and `f`
  nonincreasing, `Σ_G (f a_G − f b_G) ≤ n (f 0 − f T)`. This gives (4.5) and (4.6) of the n⁵ part (`Σ λ_G`,
  `Σ d_G ≤ n L(0)`), its Lemma 4.3 (`Σ q_G ≤ n log₂ Q_ℓ`), and the n⁶ part's (5.2), (5.3) (disjoint intervals).
* `good_sum`: summing the per-(group, charge position) bound of Lemma 7.1 over `≤ n` charge positions:
  `N_good ≤ 300000 n (g + Σ log₂ M_G + Σ q_G)`.
* `reset_total_n5`, `macro_total_n5`: from `g ≤ 2n²(X+1)`, `Σ log₂ M_G ≤ 6n²(X+1)`, `Σ q_G ≤ 2n²(X+1)`,
  `s ≤ 4n²(X+1)`, `≤ 20n` bad resets per segment: `N_reset ≤ 4·10⁶ n³(X+1)`, and with `6n²` per phase,
  `N_phase ≤ N_reset + nE`, `E ≤ n(X+1)`: `N_macro ≤ 3·10⁷ n⁵(X+1)`.
* `reset_total_n6`, `macro_total_n6`: the n⁶ version (`g ≤ 3n³(X+1)`, `Σ log₂ M_G ≤ 6n³(X+1)`,
  `Σ q_G ≤ 2n²(X+1)`, `s ≤ 5n³(X+1)`): `N_macro ≤ 3·10⁷ n⁶(X+1)`.
-/

namespace QuiverMutation.LinN

open Finset

/-- **Bounded-overlap telescoping.** -/
theorem overlap_telescope {γ : Type*} (Gs : Finset γ) (a b : γ → ℕ) (f : ℕ → ℝ) {T n : ℕ}
    (hab : ∀ G ∈ Gs, a G ≤ b G) (hbT : ∀ G ∈ Gs, b G ≤ T) (hf : ∀ t, f (t + 1) ≤ f t)
    (hov : ∀ t < T, (Gs.filter fun G => a G ≤ t ∧ t < b G).card ≤ n) :
    ∑ G ∈ Gs, (f (a G) - f (b G)) ≤ n * (f 0 - f T) := by
  classical
  have htel : ∀ x y, x ≤ y → f x - f y = ∑ t ∈ Ico x y, (f t - f (t + 1)) := by
    intro x y hxy
    induction y, hxy using Nat.le_induction with
    | base => simp
    | succ y hy ih => rw [sum_Ico_succ_top hy, ← ih]; ring
  calc ∑ G ∈ Gs, (f (a G) - f (b G))
      = ∑ G ∈ Gs, ∑ t ∈ range T, (if a G ≤ t ∧ t < b G then f t - f (t + 1) else 0) := by
        refine sum_congr rfl fun G hG => ?_
        rw [htel _ _ (hab G hG), sum_ite, sum_const_zero, add_zero]
        congr 1
        ext t; simp only [mem_Ico, mem_filter, mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by have := hbT G hG; omega, h1, h2⟩
        · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    _ = ∑ t ∈ range T, (Gs.filter fun G => a G ≤ t ∧ t < b G).card * (f t - f (t + 1)) := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ range T, (n : ℝ) * (f t - f (t + 1)) := by
        refine sum_le_sum fun t ht => ?_
        have h1 : 0 ≤ f t - f (t + 1) := by linarith [hf t]
        have h2 : ((Gs.filter fun G => a G ≤ t ∧ t < b G).card : ℝ) ≤ n := by
          exact_mod_cast hov t (mem_range.1 ht)
        exact mul_le_mul_of_nonneg_right h2 h1
    _ = n * (f 0 - f T) := by
        rw [← mul_sum, htel 0 T (zero_le _), range_eq_Ico]

/-- **Summing Lemma 7.1** over groups and at most `n` charge positions per group. -/
theorem good_sum {γ κ : Type*} [Fintype κ] (Gs : Finset γ) (m : γ → κ → ℝ) (logM q : γ → ℝ)
    (hm : ∀ G ∈ Gs, ∀ j, m G j ≤ 300000 * (1 + logM G + q G)) (hpos : ∀ G ∈ Gs, 0 ≤ 1 + logM G + q G) :
    ∑ G ∈ Gs, ∑ j, m G j ≤
      300000 * Fintype.card κ * (Gs.card + ∑ G ∈ Gs, logM G + ∑ G ∈ Gs, q G) := by
  calc ∑ G ∈ Gs, ∑ j, m G j ≤ ∑ G ∈ Gs, ∑ _j : κ, 300000 * (1 + logM G + q G) :=
        sum_le_sum fun G hG => sum_le_sum fun j _ => hm G hG j
    _ = ∑ G ∈ Gs, (Fintype.card κ : ℝ) * (300000 * (1 + logM G + q G)) := by
        refine sum_congr rfl fun G _ => ?_
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ = 300000 * Fintype.card κ * (Gs.card + ∑ G ∈ Gs, logM G + ∑ G ∈ Gs, q G) := by
        rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]; ring

/-- **Total resets, n⁵ version** (n⁵ part §7). -/
theorem reset_total_n5 {n X g sumM sumq s Ngood Nbad : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (hg : g ≤ 2 * n ^ 2 * (X + 1)) (hM : sumM ≤ 6 * n ^ 2 * (X + 1)) (hq : sumq ≤ 2 * n ^ 2 * (X + 1))
    (hs : s ≤ 4 * n ^ 2 * (X + 1)) (hgood : Ngood ≤ 300000 * n * (g + sumM + sumq)) (hbad : Nbad ≤ 20 * n * s) :
    Ngood + Nbad ≤ 4000000 * n ^ 3 * (X + 1) := by
  have hX1 : 0 ≤ X + 1 := by linarith
  have h1 : Ngood ≤ 3000000 * n ^ 3 * (X + 1) := by
    have : g + sumM + sumq ≤ 10 * n ^ 2 * (X + 1) := by linarith
    calc Ngood ≤ 300000 * n * (g + sumM + sumq) := hgood
      _ ≤ 300000 * n * (10 * n ^ 2 * (X + 1)) := by gcongr
      _ = 3000000 * n ^ 3 * (X + 1) := by ring
  have h2 : Nbad ≤ 80 * n ^ 3 * (X + 1) := by
    calc Nbad ≤ 20 * n * s := hbad
      _ ≤ 20 * n * (4 * n ^ 2 * (X + 1)) := by gcongr
      _ = 80 * n ^ 3 * (X + 1) := by ring
  have : (0 : ℝ) ≤ n ^ 3 * (X + 1) := by positivity
  linarith

/-- **Total macro-steps, n⁵ version** (n⁵ part §8). -/
theorem macro_total_n5 {n X E Nreset Nphase Nmacro : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (hE : E ≤ n * (X + 1)) (hE0 : 0 ≤ E) (hreset : Nreset ≤ 4000000 * n ^ 3 * (X + 1))
    (hphase : Nphase ≤ Nreset + n * E) (hmacro : Nmacro ≤ 6 * n ^ 2 * Nphase + E) :
    Nmacro ≤ 30000000 * n ^ 5 * (X + 1) := by
  have hX1 : 0 ≤ X + 1 := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hph : Nphase ≤ 4000001 * n ^ 3 * (X + 1) := by
    have : n * E ≤ n ^ 3 * (X + 1) := by
      calc n * E ≤ n * (n * (X + 1)) := by gcongr
        _ = n ^ 2 * (X + 1) := by ring
        _ ≤ n ^ 3 * (X + 1) := by
            have : n ^ 2 ≤ n ^ 3 := by nlinarith
            exact mul_le_mul_of_nonneg_right this hX1
    linarith
  have h1 : 6 * n ^ 2 * Nphase ≤ 24000006 * n ^ 5 * (X + 1) := by
    calc 6 * n ^ 2 * Nphase ≤ 6 * n ^ 2 * (4000001 * n ^ 3 * (X + 1)) := by gcongr
      _ = 24000006 * n ^ 5 * (X + 1) := by ring
  have h2 : E ≤ n ^ 5 * (X + 1) := by
    have : n ≤ n ^ 5 := by
      calc n = n * 1 := by ring
        _ ≤ n * n ^ 4 := by gcongr; exact one_le_pow₀ hn
        _ = n ^ 5 := by ring
    calc E ≤ n * (X + 1) := hE
      _ ≤ n ^ 5 * (X + 1) := mul_le_mul_of_nonneg_right this hX1
  have : (0 : ℝ) ≤ n ^ 5 * (X + 1) := by positivity
  linarith

/-- **Total resets, n⁶ version** (reduce-n-power §8). -/
theorem reset_total_n6 {n X g sumM sumq s Ngood Nbad : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (hg : g ≤ 3 * n ^ 3 * (X + 1)) (hM : sumM ≤ 6 * n ^ 3 * (X + 1)) (hq : sumq ≤ 2 * n ^ 2 * (X + 1))
    (hs : s ≤ 5 * n ^ 3 * (X + 1)) (hgood : Ngood ≤ 300000 * n * (g + sumM + sumq)) (hbad : Nbad ≤ 20 * n * s) :
    Ngood + Nbad ≤ 4000000 * n ^ 4 * (X + 1) := by
  have hX1 : 0 ≤ X + 1 := by linarith
  have hn23 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h1 : Ngood ≤ 3300000 * n ^ 4 * (X + 1) := by
    have : g + sumM + sumq ≤ 11 * n ^ 3 * (X + 1) := by
      have : 2 * n ^ 2 * (X + 1) ≤ 2 * n ^ 3 * (X + 1) := by gcongr
      linarith
    calc Ngood ≤ 300000 * n * (g + sumM + sumq) := hgood
      _ ≤ 300000 * n * (11 * n ^ 3 * (X + 1)) := by gcongr
      _ = 3300000 * n ^ 4 * (X + 1) := by ring
  have h2 : Nbad ≤ 100 * n ^ 4 * (X + 1) := by
    calc Nbad ≤ 20 * n * s := hbad
      _ ≤ 20 * n * (5 * n ^ 3 * (X + 1)) := by gcongr
      _ = 100 * n ^ 4 * (X + 1) := by ring
  have : (0 : ℝ) ≤ n ^ 4 * (X + 1) := by positivity
  linarith

/-- **Total macro-steps, n⁶ version** (reduce-n-power §9.2). -/
theorem macro_total_n6 {n X E Nreset Nphase Nmacro : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (hE : E ≤ n * (X + 1)) (hE0 : 0 ≤ E) (hreset : Nreset ≤ 4000000 * n ^ 4 * (X + 1))
    (hphase : Nphase ≤ Nreset + n * E) (hmacro : Nmacro ≤ 6 * n ^ 2 * Nphase + E) :
    Nmacro ≤ 30000000 * n ^ 6 * (X + 1) := by
  have hX1 : 0 ≤ X + 1 := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hph : Nphase ≤ 4000001 * n ^ 4 * (X + 1) := by
    have : n * E ≤ n ^ 4 * (X + 1) := by
      calc n * E ≤ n * (n * (X + 1)) := by gcongr
        _ = n ^ 2 * (X + 1) := by ring
        _ ≤ n ^ 4 * (X + 1) := by
            have : n ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hn (by norm_num)
            exact mul_le_mul_of_nonneg_right this hX1
    linarith
  have h1 : 6 * n ^ 2 * Nphase ≤ 24000006 * n ^ 6 * (X + 1) := by
    calc 6 * n ^ 2 * Nphase ≤ 6 * n ^ 2 * (4000001 * n ^ 4 * (X + 1)) := by gcongr
      _ = 24000006 * n ^ 6 * (X + 1) := by ring
  have h2 : E ≤ n ^ 6 * (X + 1) := by
    have : n ≤ n ^ 6 := by
      calc n = n ^ 1 := by ring
        _ ≤ n ^ 6 := pow_le_pow_right₀ hn (by norm_num)
    calc E ≤ n * (X + 1) := hE
      _ ≤ n ^ 6 * (X + 1) := mul_le_mul_of_nonneg_right this hX1
  have : (0 : ℝ) ≤ n ^ 6 * (X + 1) := by positivity
  linarith

end QuiverMutation.LinN
