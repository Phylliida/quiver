import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# LEVICT §7, Theorem 7.7: the count along one chain (abstract)

`LEVICT-PROOF.md` Theorem 7.7, the count for a fixed group `G` and label `i`: the members `σ_0, …, σ_{N−1}` of `G`
containing `i`, with recorded values `ν_k = h_k(8m_k + L_k)` (`h` nonincreasing at piece steps, `L_k ≥ 1`, `1 ≤ m_k ≤ n`). Each
transition `k → k+1` is a **piece step** (same support, same segment: `16 L_{k+1} < L_k`, Lemma 7.6(c)), a **support
change** (`64 ν_{k+1} < 9 ν_k`, Lemma 7.6(b)) or a **segment boundary** (at most `s − 1` of them); `ν` is
nonincreasing (Lemma 7.6(a)). Then (`chain_count`)

  `N ≤ (s + Λ)(1 + c/4)`,  `Λ = log₂ ν_0 − log₂ ν_{N−1}`, `c ≥ log₂(1 + 8n)`.

Proof: the potential `Ψ_k = ¼ log₂(h_k L_k / ν_k) ∈ [−c/4, 0]` drops by at least `1 − Δ_k/4` at a piece step
(`Δ_k = log₂ ν_k − log₂ ν_{k+1} ≥ 0`) and rises by at most `c/4` at the other steps; a support change has `Δ_k ≥ 1`.
(This is slightly sharper than the note's `(s + Λ)(1 + (3+b)/4) + Λ/4`.)
-/

namespace QuiverMutation.SimpleDesc.EvictInc

open Finset

/-- The kinds of a transition. -/
inductive Step where
  | piece : Step
  | supp : Step
  | bdry : Step
deriving DecidableEq

/-- **The count along one chain.** -/
theorem chain_count {N : ℕ} (hN : 1 ≤ N) (ν h L m : ℕ → ℝ) (n c s : ℝ) (kind : ℕ → Step)
    (hν : ∀ k < N, ν k = h k * (8 * m k + L k)) (hh : ∀ k < N, 0 < h k)
    (hhm : ∀ k, k + 1 < N → kind k = .piece → h (k + 1) ≤ h k) (hL : ∀ k < N, 1 ≤ L k) (hm1 : ∀ k < N, 1 ≤ m k)
    (hmn : ∀ k < N, m k ≤ n) (hc : Real.logb 2 (1 + 8 * n) ≤ c)
    (hmono : ∀ k, k + 1 < N → ν (k + 1) ≤ ν k)
    (hP : ∀ k, k + 1 < N → kind k = .piece → 16 * L (k + 1) < L k)
    (hS : ∀ k, k + 1 < N → kind k = .supp → 64 * ν (k + 1) < 9 * ν k)
    (hB : (((range (N - 1)).filter (fun k => kind k = .bdry)).card : ℝ) ≤ s - 1) :
    (N : ℝ) ≤ (s + (Real.logb 2 (ν 0) - Real.logb 2 (ν (N - 1)))) * (1 + c / 4) := by
  classical
  set T := N - 1 with hT
  have hNT : N = T + 1 := by omega
  have hνpos : ∀ k < N, 0 < ν k := fun k hk => by
    rw [hν k hk]; have := hh k hk; have := hL k hk; have := hm1 k hk; positivity
  set lg : ℝ → ℝ := Real.logb 2
  set Δ : ℕ → ℝ := fun k => lg (ν k) - lg (ν (k + 1))
  set Ψ : ℕ → ℝ := fun k => (lg (h k) + lg (L k) - lg (ν k)) / 4
  have hlg_le : ∀ x y : ℝ, 0 < x → x ≤ y → lg x ≤ lg y := fun x y hx hxy =>
    Real.logb_le_logb_of_le (by norm_num) hx hxy
  -- `Δ ≥ 0`
  have hΔ0 : ∀ k < T, 0 ≤ Δ k := fun k hk => by
    have := hlg_le _ _ (hνpos (k + 1) (by omega)) (hmono k (by omega)); simp only [Δ]; linarith
  -- bounds on `Ψ`
  have hlg_mul : ∀ x y : ℝ, 0 < x → 0 < y → lg (x * y) = lg x + lg y := fun x y hx hy =>
    Real.logb_mul hx.ne' hy.ne'
  have hΨ : ∀ k < N, -c / 4 ≤ Ψ k ∧ Ψ k ≤ 0 := by
    intro k hk
    have hhk := hh k hk; have hLk := hL k hk; have hmk := hm1 k hk; have hmn' := hmn k hk
    have e : lg (h k) + lg (L k) - lg (ν k) = lg (L k) - lg (8 * m k + L k) := by
      rw [hν k hk, hlg_mul _ _ hhk (by positivity)]; ring
    simp only [Ψ]; rw [e]
    constructor
    · have h1 : 8 * m k + L k ≤ (1 + 8 * n) * L k := by nlinarith
      have h2 := hlg_le _ _ (by positivity) h1
      rw [hlg_mul _ _ (by nlinarith) (by linarith)] at h2
      have h3 : lg (1 + 8 * n) ≤ c := hc
      linarith
    · have := hlg_le _ _ (by linarith) (show L k ≤ 8 * m k + L k by linarith); linarith
  -- step bounds
  have hstep : ∀ k < T, Ψ (k + 1) - Ψ k ≤
      (if kind k = .piece then -1 + Δ k / 4 else c / 4) := by
    intro k hk
    split_ifs with hk'
    · have hP' := hP k (by omega) hk'
      have hL1 := hL (k + 1) (by omega)
      have hh1 := hhm k (by omega) hk'
      have hhk1 := hh (k + 1) (by omega)
      have a1 : lg (h (k + 1)) ≤ lg (h k) := hlg_le _ _ hhk1 hh1
      have a2 : lg (16 * L (k + 1)) ≤ lg (L k) := hlg_le _ _ (by positivity) hP'.le
      rw [hlg_mul _ _ (by norm_num) (by linarith)] at a2
      have a3 : lg 16 = 4 := by
        simp only [lg]; rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow]; simp
      simp only [Ψ, Δ]; linarith
    · have h1 := (hΨ (k + 1) (by omega)).2
      have h2 := (hΨ k (by omega)).1
      linarith
  -- telescoping
  have htele : ∑ k ∈ range T, (Ψ (k + 1) - Ψ k) = Ψ T - Ψ 0 := sum_range_sub Ψ T
  have hΛ : ∑ k ∈ range T, Δ k = lg (ν 0) - lg (ν T) := by
    have := sum_range_sub (fun k => -lg (ν k)) T
    simp only [Δ]; rw [show ∑ k ∈ range T, (lg (ν k) - lg (ν (k + 1))) =
      ∑ k ∈ range T, (-lg (ν (k + 1)) - -lg (ν k)) from sum_congr rfl fun k _ => by ring, this]; ring
  -- counts
  set nP := ((range T).filter (fun k => kind k = .piece)).card
  set nS := ((range T).filter (fun k => kind k = .supp)).card
  set nB := ((range T).filter (fun k => kind k = .bdry)).card
  have hcount : T = nP + nS + nB := by
    have h1 := card_filter_add_card_filter_not (s := range T) (fun k => kind k = .piece)
    have h2 := card_filter_add_card_filter_not (s := (range T).filter (fun k => ¬ kind k = .piece))
      (fun k => kind k = .supp)
    rw [filter_filter, filter_filter] at h2
    have e1 : (range T).filter (fun k => ¬ kind k = .piece ∧ kind k = .supp) =
        (range T).filter (fun k => kind k = .supp) := by
      congr 1; ext k; constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; decide, h⟩
    have e2 : (range T).filter (fun k => ¬ kind k = .piece ∧ ¬ kind k = .supp) =
        (range T).filter (fun k => kind k = .bdry) := by
      congr 1; ext k; constructor
      · rintro ⟨h1, h2⟩
        cases hk : kind k with
        | piece => exact absurd hk h1
        | supp => exact absurd hk h2
        | bdry => rfl
      · intro h; rw [h]; decide
    rw [e1, e2] at h2
    simp only [card_range] at h1
    omega
  -- the sum of the step bounds
  have hsplit : ∑ k ∈ range T, (if kind k = .piece then -1 + Δ k / 4 else c / 4) =
      -(nP : ℝ) + (∑ k ∈ (range T).filter (fun k => kind k = .piece), Δ k) / 4 + (c / 4) * (nS + nB) := by
    rw [sum_ite, sum_add_distrib, sum_const, sum_div, sum_const]
    have e : ((range T).filter (fun k => ¬ kind k = .piece)).card = nS + nB := by
      have := card_filter_add_card_filter_not (s := range T) (fun k => kind k = .piece)
      simp only [card_range] at this
      omega
    rw [e]; simp only [nsmul_eq_mul]; push_cast; ring
  have hsumstep := sum_le_sum fun k (hk : k ∈ range T) => hstep k (mem_range.1 hk)
  rw [htele, hsplit] at hsumstep
  have hΨT := (hΨ T (by omega)).1
  have hΨ0 := (hΨ 0 (by omega)).2
  -- support changes have `Δ ≥ 1`
  have hS1 : (nS : ℝ) ≤ ∑ k ∈ (range T).filter (fun k => kind k = .supp), Δ k := by
    rw [show (nS : ℝ) = ∑ k ∈ (range T).filter (fun k => kind k = .supp), (1 : ℝ) by simp [nS]]
    refine sum_le_sum fun k hk => ?_
    simp only [mem_filter, mem_range] at hk
    have h1 := hS k (by omega) hk.2
    have h2 := hνpos (k + 1) (by omega)
    have h3 : 2 * ν (k + 1) ≤ ν k := by nlinarith
    have h4 := hlg_le _ _ (by positivity) h3
    rw [hlg_mul _ _ (by norm_num) h2, show lg 2 = 1 by simp [lg]] at h4
    simp only [Δ]; linarith
  have hPS : (∑ k ∈ (range T).filter (fun k => kind k = .piece), Δ k) +
      ∑ k ∈ (range T).filter (fun k => kind k = .supp), Δ k ≤ ∑ k ∈ range T, Δ k := by
    rw [← sum_union (disjoint_filter.2 fun k _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))]
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => by
      simp only [mem_union, mem_filter] at hk; rcases hk with h | h <;> exact h.1)
      (fun k hk _ => hΔ0 k (mem_range.1 hk))
  have hPnn : 0 ≤ ∑ k ∈ (range T).filter (fun k => kind k = .piece), Δ k :=
    sum_nonneg fun k hk => hΔ0 k (mem_range.1 (mem_filter.1 hk).1)
  rw [hΛ] at hPS
  set Λ := lg (ν 0) - lg (ν T)
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) ≤ lg (1 + 8 * n) := by
      have := hmn 0 (by omega); have := hm1 0 (by omega)
      exact Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  have hNr : (N : ℝ) = 1 + nP + nS + nB := by rw [hNT, hcount]; push_cast; ring
  have hBr : (nB : ℝ) ≤ s - 1 := hB
  rw [hNr]
  show 1 + (nP : ℝ) + nS + nB ≤ (s + Λ) * (1 + c / 4)
  nlinarith

end QuiverMutation.SimpleDesc.EvictInc
