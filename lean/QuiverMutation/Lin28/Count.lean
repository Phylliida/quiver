import Mathlib

/-!
# Lin28 §7–§9: the counting layer (abstract form)

Prover log 28, §7–§9, as statements about real sequences. They do not mention roots; the strategy layer
(`Lin28/Strategy.lean`, `Lin28/Final.lean`) instantiates them.

* `episode_ratio_sum` (§7, episode-ratio lemma): if `ρ_0 ≤ X` and `ρ_{ε+1} ≤ n + 1 + L(e_ε) − L(s_{ε+1})`
  for a nonincreasing `L ≥ 0` with `L(0) ≤ nX`, and the episode times interleave
  (`s_ε ≤ e_ε ≤ s_{ε+1}`), then `Σ_ε ρ_ε ≤ (n+1)X + (n+1)B`.
* `episode_reset_bound` (§8, one episode): resets `[a_m, b_m)` (`m < N`) in time order, a potential `F ≥ 0` that
  drops by `c` across each reset, rises by at most `inc t ≥ 0` at each step, and satisfies the amplitude bound
  `F(b_{m₀+r−1}) ≤ M` whenever the `2r−1` resets `m₀, …, m₀+2r−2` contain no exceptional time. Then
  `N ≤ (2r−1)·E + 2r + (M + I)/c`, where `E` counts the exceptional times and `I ≥ Σ inc`.
  With `r ≤ 10` and `c = 1/7200`: `N ≤ 20(E+1) + 7200(M + I)` (`episode_reset_bound'`).
* `pair_reset_bound` (§8, one pair `(ℓ, K)`): summing the episode bounds gives `N_{ℓ,K} ≤ 10⁶(n+1)²(X+1)`.
* `macro_bound` (§9): `2(n+1)⁴(n·10n¹⁰·10⁶(n+1)²(X+1) + n(nX+1)) + nX + 1 ≤ 10¹³ n¹⁷ (X+1)`.
-/

namespace QuiverMutation.Lin28

open Finset

/-! ### §7: the episode-ratio lemma -/

/-- **Episode-ratio lemma** (log 28 §7), telescoping form. -/
theorem episode_ratio_sum {Bn : ℕ} (ρ L : ℕ → ℝ) (s e : ℕ → ℕ) {n X : ℝ}
    (hse : ∀ ε < Bn, s ε ≤ e ε) (hes : ∀ ε, ε + 1 < Bn → e ε ≤ s (ε + 1))
    (hLmono : ∀ t t', t ≤ t' → L t' ≤ L t) (hL0 : L 0 ≤ n * X) (hLnn : ∀ t, 0 ≤ L t)
    (hn : 0 ≤ n) (hX : 0 ≤ X) (hρ0 : 0 < Bn → ρ 0 ≤ X)
    (hρ : ∀ ε, ε + 1 < Bn → ρ (ε + 1) ≤ n + 1 + L (e ε) - L (s (ε + 1))) :
    ∑ ε ∈ range Bn, ρ ε ≤ (n + 1) * X + (n + 1) * Bn := by
  rcases Nat.eq_zero_or_pos Bn with rfl | hB
  · simp only [range_zero, sum_empty, Nat.cast_zero, mul_zero, add_zero]
    have := hLnn 0; nlinarith
  -- the partial sums
  have key : ∀ m, m + 1 ≤ Bn →
      ∑ ε ∈ range (m + 1), ρ ε ≤ X + m * (n + 1) + L (s 0) - L (s m) := by
    intro m
    induction m with
    | zero => intro _; simp only [zero_add, range_one, sum_singleton, CharP.cast_eq_zero, zero_mul,
        add_zero]; linarith [hρ0 hB]
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      have h1 := ih (by omega)
      have h2 := hρ m (by omega)
      have h3 : L (e m) ≤ L (s m) := hLmono _ _ (hse m (by omega))
      push_cast
      linarith
  have h := key (Bn - 1) (by omega)
  rw [Nat.sub_add_cancel hB] at h
  have h4 : L (s 0) ≤ L 0 := hLmono _ _ (Nat.zero_le _)
  have h5 := hLnn (s (Bn - 1))
  have h6 : ((Bn - 1 : ℕ) : ℝ) = Bn - 1 := by rw [Nat.cast_sub hB]; simp
  rw [h6] at h
  nlinarith

/-! ### §8: the reset count of one episode -/

section Episode

variable {N r : ℕ} {a b : ℕ → ℕ} {F inc : ℕ → ℝ} {Ex : Finset ℕ} {c M I : ℝ}

/-- Reset start times increase along the resets. -/
lemma a_mono (hab : ∀ m < N, a m < b m) (hba : ∀ m, m + 1 < N → b m ≤ a (m + 1)) :
    ∀ m m', m ≤ m' → m' < N → a m ≤ a m' := by
  intro m m' hmm' hm'
  induction m', hmm' using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans ((hab k (by omega)).le.trans (hba k hm'))

/-- A window of `2r − 1` resets starting at `m` is *dirty* if an exceptional time falls in its span. -/
def Dirty (r : ℕ) (a b : ℕ → ℕ) (Ex : Finset ℕ) (m : ℕ) : Prop :=
  ∃ t ∈ Ex, a m ≤ t ∧ t < b (m + 2 * r - 2)

/-- Each exceptional time makes at most `2r − 1` windows dirty, so at most `(2r − 1)·|Ex|` of the windows
starting below `m₁` are dirty. -/
lemma dirty_card (hr : 1 ≤ r) (hab : ∀ m < N, a m < b m) (hba : ∀ m, m + 1 < N → b m ≤ a (m + 1))
    (m₁ : ℕ) (hm₁ : m₁ + 2 * r - 2 ≤ N) (hall : ∀ m < m₁, Dirty r a b Ex m) :
    m₁ ≤ (2 * r - 1) * Ex.card := by
  classical
  -- the windows hit by `t`
  let W : ℕ → Finset ℕ := fun t => (range m₁).filter fun m => a m ≤ t ∧ t < b (m + 2 * r - 2)
  have hsub : range m₁ ⊆ Ex.biUnion W := by
    intro m hm
    obtain ⟨t, htE, h1, h2⟩ := hall m (mem_range.1 hm)
    exact mem_biUnion.2 ⟨t, htE, mem_filter.2 ⟨hm, h1, h2⟩⟩
  have hW : ∀ t, (W t).card ≤ 2 * r - 1 := by
    intro t
    by_cases hne : (W t).Nonempty
    · set m0 := (W t).min' hne
      have hm0 : m0 ∈ W t := min'_mem _ hne
      have hm0' := (mem_filter.1 hm0).2
      have hm0r := mem_range.1 (mem_filter.1 hm0).1
      have hsub' : W t ⊆ Ico m0 (m0 + (2 * r - 1)) := by
        intro m hm
        have hm' := (mem_filter.1 hm).2
        have hmr := mem_range.1 (mem_filter.1 hm).1
        refine mem_Ico.2 ⟨min'_le _ _ hm, ?_⟩
        by_contra hlt
        push Not at hlt
        -- `a m ≥ a (m0 + 2r − 1) ≥ b (m0 + 2r − 2) > t ≥ a m`
        have e1 : m0 + 2 * r - 2 + 1 = m0 + (2 * r - 1) := by omega
        have h1 : b (m0 + 2 * r - 2) ≤ a (m0 + (2 * r - 1)) := by
          rw [← e1]; exact hba _ (by omega)
        have h2 : a (m0 + (2 * r - 1)) ≤ a m := a_mono hab hba _ _ hlt (by omega)
        omega
      calc (W t).card ≤ (Ico m0 (m0 + (2 * r - 1))).card := card_le_card hsub'
        _ = 2 * r - 1 := by simp
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  calc m₁ = (range m₁).card := (card_range _).symm
    _ ≤ (Ex.biUnion W).card := card_le_card hsub
    _ ≤ ∑ t ∈ Ex, (W t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ Ex, (2 * r - 1) := sum_le_sum fun t _ => hW t
    _ = (2 * r - 1) * Ex.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Reset count of one episode** (log 28 §8), general form. -/
theorem episode_reset_bound (hr : 1 ≤ r) (hc : 0 < c) (hM : 0 ≤ M) (hI0 : 0 ≤ I)
    (hab : ∀ m < N, a m < b m) (hba : ∀ m, m + 1 < N → b m ≤ a (m + 1))
    (hcontr : ∀ m < N, F (b m) + c ≤ F (a m))
    (hstep : ∀ t, a 0 ≤ t → t < b (N - 1) → F (t + 1) ≤ F t + inc t)
    (hinc : ∀ t, 0 ≤ inc t) (hI : ∑ t ∈ Ico (a 0) (b (N - 1)), inc t ≤ I)
    (hF0 : ∀ m < N, 0 ≤ F (b m))
    (hamp : ∀ m₀, m₀ + 2 * r - 1 ≤ N → ¬ Dirty r a b Ex m₀ → F (b (m₀ + r - 1)) ≤ M) :
    (N : ℝ) ≤ (2 * r - 1 : ℕ) * Ex.card + 2 * r + (M + I) / c := by
  classical
  have hMIc : 0 ≤ (M + I) / c := div_nonneg (by linarith) hc.le
  by_cases hex : ∃ m₀, m₀ + 2 * r - 1 ≤ N ∧ ¬ Dirty r a b Ex m₀
  · -- the first clean window
    let m₀ := Nat.find hex
    have hm₀ : m₀ + 2 * r - 1 ≤ N ∧ ¬ Dirty r a b Ex m₀ := Nat.find_spec hex
    have hdirty : ∀ m < m₀, Dirty r a b Ex m := by
      intro m hm
      by_contra hd
      exact Nat.find_min hex hm ⟨by omega, hd⟩
    have hm₀E : m₀ ≤ (2 * r - 1) * Ex.card := dirty_card hr hab hba m₀ (by omega) hdirty
    have hFM := hamp m₀ hm₀.1 hm₀.2
    -- the potential with the increases removed
    set G : ℕ → ℝ := fun t => F t - ∑ s ∈ Ico (a 0) t, inc s with hG
    have hN : 0 < N := by omega
    have hGstep : ∀ t, a 0 ≤ t → t < b (N - 1) → G (t + 1) ≤ G t := by
      intro t h0 h1
      simp only [hG]
      rw [sum_Ico_succ_top h0]
      linarith [hstep t h0 h1]
    have hGmono : ∀ t t', a 0 ≤ t → t ≤ t' → t' ≤ b (N - 1) → G t' ≤ G t := by
      intro t t' h0 htt' h1
      induction t', htt' using Nat.le_induction with
      | base => exact le_rfl
      | succ s hs ih => exact (hGstep s (by omega) (by omega)).trans (ih (by omega))
    have ha0 : ∀ m < N, a 0 ≤ a m := fun m hm => a_mono hab hba 0 m (Nat.zero_le _) hm
    have hbN : ∀ m < N, b m ≤ b (N - 1) := by
      intro m hm
      rcases Nat.lt_or_ge m (N - 1) with h | h
      · have := a_mono hab hba (m + 1) (N - 1) (by omega) (by omega)
        have := hba m (by omega)
        have := hab (N - 1) (by omega)
        omega
      · rw [show m = N - 1 by omega]
    have hGreset : ∀ m < N, G (b m) + c ≤ G (a m) := by
      intro m hm
      simp only [hG]
      have hsplit : ∑ s ∈ Ico (a 0) (b m), inc s =
          ∑ s ∈ Ico (a 0) (a m), inc s + ∑ s ∈ Ico (a m) (b m), inc s :=
        (sum_Ico_consecutive _ (ha0 m hm) (hab m hm).le).symm
      have hnn : 0 ≤ ∑ s ∈ Ico (a m) (b m), inc s := sum_nonneg fun s _ => hinc s
      linarith [hcontr m hm]
    set k0 := m₀ + r - 1 with hk0
    have hk0N : k0 < N := by omega
    have hGk0 : G (b k0) ≤ M := by
      have : 0 ≤ ∑ s ∈ Ico (a 0) (b k0), inc s := sum_nonneg fun s _ => hinc s
      simp only [hG]; linarith
    have hdesc : ∀ j, k0 + j < N → G (b (k0 + j)) + c * j ≤ G (b k0) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hGreset (k0 + j + 1) hj
        have h3 : G (a (k0 + j + 1)) ≤ G (b (k0 + j)) :=
          hGmono _ _ (le_trans (ha0 (k0 + j) (by omega)) (hab _ (by omega)).le)
            (hba _ (by omega)) (le_trans (hab _ hj).le (hbN _ hj))
        show G (b (k0 + j + 1)) + c * ((j + 1 : ℕ) : ℝ) ≤ G (b k0)
        push_cast
        nlinarith
    have hlast := hdesc (N - 1 - k0) (by omega)
    rw [show k0 + (N - 1 - k0) = N - 1 by omega] at hlast
    have hGlast : -I ≤ G (b (N - 1)) := by
      simp only [hG]; linarith [hF0 (N - 1) (by omega)]
    have hcount : c * ((N - 1 - k0 : ℕ) : ℝ) ≤ M + I := by linarith
    have hcount' : ((N - 1 - k0 : ℕ) : ℝ) ≤ (M + I) / c := by
      rw [le_div_iff₀ hc]; linarith
    have hNk : (N : ℝ) = ((N - 1 - k0 : ℕ) : ℝ) + k0 + 1 := by
      have : N = (N - 1 - k0) + k0 + 1 := by omega
      exact_mod_cast this
    have hk0' : (k0 : ℝ) + 1 ≤ ((2 * r - 1 : ℕ) : ℝ) * Ex.card + r := by
      have : k0 + 1 ≤ (2 * r - 1) * Ex.card + r := by omega
      exact_mod_cast this
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  · -- every window is dirty
    push Not at hex
    by_cases hN : N + 1 ≤ 2 * r
    · have : (N : ℝ) ≤ 2 * r := by exact_mod_cast (by omega : N ≤ 2 * r)
      have : (0 : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) * Ex.card := by positivity
      linarith
    · have hd := dirty_card (Ex := Ex) hr hab hba (N + 2 - 2 * r) (by omega)
        (fun m hm => hex m (by omega))
      have : N ≤ (2 * r - 1) * Ex.card + 2 * r := by omega
      have : (N : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) * Ex.card + 2 * r := by exact_mod_cast this
      linarith

/-- **Reset count of one episode** with log 28's constants (`r ≤ 10`, contraction `1/7200`):
`N ≤ 20(E + 1) + 7200(M + I)`. -/
theorem episode_reset_bound' (hr : 1 ≤ r) (hr10 : r ≤ 10) (hM : 0 ≤ M) (hI0 : 0 ≤ I)
    (hab : ∀ m < N, a m < b m) (hba : ∀ m, m + 1 < N → b m ≤ a (m + 1))
    (hcontr : ∀ m < N, F (b m) + 1 / 7200 ≤ F (a m))
    (hstep : ∀ t, a 0 ≤ t → t < b (N - 1) → F (t + 1) ≤ F t + inc t)
    (hinc : ∀ t, 0 ≤ inc t) (hI : ∑ t ∈ Ico (a 0) (b (N - 1)), inc t ≤ I)
    (hF0 : ∀ m < N, 0 ≤ F (b m))
    (hamp : ∀ m₀, m₀ + 2 * r - 1 ≤ N → ¬ Dirty r a b Ex m₀ → F (b (m₀ + r - 1)) ≤ M) :
    (N : ℝ) ≤ 20 * (Ex.card + 1) + 7200 * (M + I) := by
  have h := episode_reset_bound hr (by norm_num : (0 : ℝ) < 1 / 7200) hM hI0 hab hba hcontr hstep hinc hI
    hF0 hamp
  have h1 : ((2 * r - 1 : ℕ) : ℝ) ≤ 19 := by exact_mod_cast (by omega : 2 * r - 1 ≤ 19)
  have h2 : (r : ℝ) ≤ 10 := by exact_mod_cast hr10
  have hE : (0 : ℝ) ≤ Ex.card := Nat.cast_nonneg _
  have h3 : (M + I) / (1 / 7200) = 7200 * (M + I) := by field_simp
  rw [h3] at h
  nlinarith

end Episode

/-! ### §8: the reset count of one pair `(ℓ, K)` -/

/-- **Reset count of one pair** (log 28 §8): from the per-episode bounds
`N_ε ≤ 20(E_ε + 1) + 7200(21 + ρ_ε + 12E_ε + C_ε)`, the episode-ratio lemma `Σ ρ_ε ≤ (n+1)X + (n+1)B`,
`B ≤ nX + 1`, `Σ E_ε ≤ nX + 1` and `Σ C_ε ≤ X`, the total is at most `10⁶(n+1)²(X+1)`. -/
theorem pair_reset_bound {Bn : ℕ} (Nε Eε ρ Cε : ℕ → ℝ) {n X : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (hN : ∀ ε < Bn, Nε ε ≤ 20 * (Eε ε + 1) + 7200 * (21 + ρ ε + 12 * Eε ε + Cε ε))
    (hρ : ∑ ε ∈ range Bn, ρ ε ≤ (n + 1) * X + (n + 1) * Bn)
    (hB : (Bn : ℝ) ≤ n * X + 1) (hE : ∑ ε ∈ range Bn, Eε ε ≤ n * X + 1)
    (hC : ∑ ε ∈ range Bn, Cε ε ≤ X) :
    ∑ ε ∈ range Bn, Nε ε ≤ 10 ^ 6 * (n + 1) ^ 2 * (X + 1) := by
  have hsum : ∑ ε ∈ range Bn, Nε ε ≤
      ∑ ε ∈ range Bn, (20 * (Eε ε + 1) + 7200 * (21 + ρ ε + 12 * Eε ε + Cε ε)) :=
    sum_le_sum fun ε hε => hN ε (mem_range.1 hε)
  have hexp : ∑ ε ∈ range Bn, (20 * (Eε ε + 1) + 7200 * (21 + ρ ε + 12 * Eε ε + Cε ε)) =
      86420 * ∑ ε ∈ range Bn, Eε ε + 151220 * Bn + 7200 * ∑ ε ∈ range Bn, ρ ε +
        7200 * ∑ ε ∈ range Bn, Cε ε := by
    simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hexp] at hsum
  have hQ : n * X + 1 ≤ (n + 1) * (X + 1) := by nlinarith
  have hQ2 : (n + 1) * (X + 1) ≤ (n + 1) ^ 2 * (X + 1) := by nlinarith
  have h1 : 86420 * ∑ ε ∈ range Bn, Eε ε ≤ 86420 * ((n + 1) ^ 2 * (X + 1)) := by nlinarith
  have h2 : 151220 * (Bn : ℝ) ≤ 151220 * ((n + 1) ^ 2 * (X + 1)) := by nlinarith
  have h3 : 7200 * ∑ ε ∈ range Bn, ρ ε ≤ 7200 * (2 * ((n + 1) ^ 2 * (X + 1))) := by
    have : (n + 1) * X + (n + 1) * Bn ≤ 2 * ((n + 1) ^ 2 * (X + 1)) := by
      have : (n + 1) * (Bn : ℝ) ≤ (n + 1) * (n * X + 1) := by gcongr
      nlinarith
    linarith
  have h4 : 7200 * ∑ ε ∈ range Bn, Cε ε ≤ 7200 * ((n + 1) ^ 2 * (X + 1)) := by nlinarith
  nlinarith

/-! ### §9: the global count -/

/-- At most `10 n¹⁰` sets of `1` to `10` positions. -/
theorem card_patterns_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ((univ : Finset (Finset ι)).filter fun K => 1 ≤ K.card ∧ K.card ≤ 10).card ≤
      10 * Fintype.card ι ^ 10 := by
  classical
  set n := Fintype.card ι
  have hsub : (univ : Finset (Finset ι)).filter (fun K => 1 ≤ K.card ∧ K.card ≤ 10) ⊆
      (Icc 1 10).biUnion fun r => powersetCard r (univ : Finset ι) := by
    intro K hK
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hK
    exact mem_biUnion.2 ⟨K.card, mem_Icc.2 ⟨h1, h2⟩, mem_powersetCard.2 ⟨subset_univ K, rfl⟩⟩
  calc _ ≤ ((Icc 1 10).biUnion fun r => powersetCard r (univ : Finset ι)).card := card_le_card hsub
    _ ≤ ∑ r ∈ Icc 1 10, (powersetCard r (univ : Finset ι)).card := card_biUnion_le
    _ ≤ ∑ _r ∈ Icc 1 10, n ^ 10 := by
        refine sum_le_sum fun r hr => ?_
        rw [card_powersetCard, card_univ]
        obtain ⟨h1, h2⟩ := mem_Icc.1 hr
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · rw [h0, Nat.choose_eq_zero_of_lt (by omega)]
          exact Nat.zero_le _
        · exact (Nat.choose_le_pow n r).trans (Nat.pow_le_pow_right h0 h2)
    _ = 10 * n ^ 10 := by simp

/-- The resets of all pairs: `n · 10n¹⁰ · 10⁶(n+1)²(X+1) ≤ 10⁷(n+1)¹³(X+1)`. -/
theorem reset_total_bound {n : ℕ} {X : ℝ} (hX : 0 ≤ X) :
    (n : ℝ) * (10 * n ^ 10) * (10 ^ 6 * (n + 1) ^ 2 * (X + 1)) ≤ 10 ^ 7 * (n + 1) ^ 13 * (X + 1) := by
  have hn : (n : ℝ) ≤ n + 1 := by linarith
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h11 : (n : ℝ) * (n : ℝ) ^ 10 ≤ ((n : ℝ) + 1) ^ 11 := by
    calc (n : ℝ) * (n : ℝ) ^ 10 = (n : ℝ) ^ 11 := by ring
      _ ≤ ((n : ℝ) + 1) ^ 11 := by gcongr
  have hX1 : 0 ≤ X + 1 := by linarith
  calc (n : ℝ) * (10 * n ^ 10) * (10 ^ 6 * (n + 1) ^ 2 * (X + 1))
      = 10 ^ 7 * ((n : ℝ) * n ^ 10) * (n + 1) ^ 2 * (X + 1) := by ring
    _ ≤ 10 ^ 7 * (n + 1) ^ 11 * (n + 1) ^ 2 * (X + 1) := by gcongr
    _ = 10 ^ 7 * (n + 1) ^ 13 * (X + 1) := by ring

/-- **The global macro-step count** (log 28 §9): from `N_reset ≤ 10⁷(n+1)¹³(X+1)`, `E₀ ≤ nX + 1` and
`N_macro ≤ 2(n+1)⁴(N_reset + nE₀) + E₀`, we get `N_macro ≤ 10¹³ n¹⁷ (X+1)`. -/
theorem macro_bound {n : ℕ} (hn : 1 ≤ n) {X Nr Nm E0 : ℝ} (hX : 0 ≤ X)
    (hNr : Nr ≤ 10 ^ 7 * (n + 1) ^ 13 * (X + 1)) (hE0 : E0 ≤ n * X + 1) (hE0' : 0 ≤ E0)
    (hNm : Nm ≤ 2 * (n + 1) ^ 4 * (Nr + n * E0) + E0) :
    Nm ≤ 10 ^ 13 * n ^ 17 * (X + 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX1 : 0 ≤ X + 1 := by linarith
  set m : ℝ := n + 1 with hm
  have hm1 : 2 ≤ m := by linarith
  have hm2 : m ≤ 2 * n := by linarith
  -- `nE₀ ≤ m¹³ (X+1)` and `E₀ ≤ m¹⁷ (X+1)`
  have hQ : (n : ℝ) * X + 1 ≤ m * (X + 1) := by nlinarith
  have hmpow : ∀ k : ℕ, 1 ≤ k → m ≤ m ^ k := fun k hk => by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ k := pow_le_pow_right₀ (by linarith) hk
  have hnE : (n : ℝ) * E0 ≤ m ^ 13 * (X + 1) := by
    have h1 : (n : ℝ) * E0 ≤ m * (m * (X + 1)) := by
      have : (n : ℝ) ≤ m := by linarith
      calc (n : ℝ) * E0 ≤ m * E0 := by gcongr
        _ ≤ m * (m * (X + 1)) := by gcongr; linarith
    have h2 : m * m ≤ m ^ 13 := by
      calc m * m = m ^ 2 := by ring
        _ ≤ m ^ 13 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hE017 : E0 ≤ m ^ 17 * (X + 1) := by
    have := hmpow 17 (by norm_num)
    nlinarith
  have hsum : Nr + n * E0 ≤ (10 ^ 7 + 1) * m ^ 13 * (X + 1) := by nlinarith
  have hm4 : 0 ≤ 2 * m ^ 4 := by positivity
  have hA : 2 * m ^ 4 * (Nr + n * E0) ≤ 2 * (10 ^ 7 + 1) * m ^ 17 * (X + 1) := by
    calc 2 * m ^ 4 * (Nr + n * E0) ≤ 2 * m ^ 4 * ((10 ^ 7 + 1) * m ^ 13 * (X + 1)) := by gcongr
      _ = 2 * (10 ^ 7 + 1) * m ^ 17 * (X + 1) := by ring
  have hB : Nm ≤ 3 * 10 ^ 7 * m ^ 17 * (X + 1) := by nlinarith
  have hC : m ^ 17 ≤ 2 ^ 17 * (n : ℝ) ^ 17 := by
    calc m ^ 17 ≤ (2 * n) ^ 17 := by gcongr
      _ = 2 ^ 17 * (n : ℝ) ^ 17 := by ring
  have hD : 3 * 10 ^ 7 * m ^ 17 * (X + 1) ≤ 3 * 10 ^ 7 * (2 ^ 17 * (n : ℝ) ^ 17) * (X + 1) := by
    gcongr
  have hn17 : (0 : ℝ) ≤ (n : ℝ) ^ 17 * (X + 1) := by positivity
  nlinarith

end QuiverMutation.Lin28
