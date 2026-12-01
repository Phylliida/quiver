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

/-! ### §8: all resets of one pair, episode by episode -/

section Pair

open Classical

/-- Episode starts among `Ntot` resets: the first reset, and every reset right after a break. -/
noncomputable def starts (Ntot : ℕ) (brk : ℕ → Prop) : Finset ℕ :=
  (range Ntot).filter fun m => m = 0 ∨ brk (m - 1)

/-- Every time of the span `[a 0, b (N−1))` lies in a phase `[a m, b m)` or in a gap `[b m, a (m+1))`. -/
lemma phase_or_gap {N : ℕ} {a b : ℕ → ℕ} (hN : 0 < N) {t : ℕ} (h0 : a 0 ≤ t)
    (h1 : t < b (N - 1)) :
    ∃ m < N, (a m ≤ t ∧ t < b m) ∨ (m + 1 < N ∧ b m ≤ t ∧ t < a (m + 1)) := by
  let m := Nat.findGreatest (fun m => a m ≤ t) (N - 1)
  have hm : a m ≤ t := Nat.findGreatest_spec (P := fun m => a m ≤ t) (Nat.zero_le _) h0
  have hmN : m ≤ N - 1 := Nat.findGreatest_le _
  refine ⟨m, by omega, ?_⟩
  by_cases ht : t < b m
  · exact Or.inl ⟨hm, ht⟩
  · push Not at ht
    right
    have hm1 : m + 1 < N := by
      by_contra hc
      have : m = N - 1 := by omega
      rw [this] at ht; omega
    refine ⟨hm1, ht, ?_⟩
    by_contra hc; push Not at hc
    have := Nat.le_findGreatest (P := fun m => a m ≤ t) (show m + 1 ≤ N - 1 by omega) hc
    omega

/-- One episode (no break): `N ≤ 20(E + 1) + 7200(21 + ρ₀ + I)`. -/
lemma single_episode {r : ℕ} (hr1 : 1 ≤ r) (hr10 : r ≤ 10) {F inc : ℕ → ℝ} {Ex : Finset ℕ}
    (hinc : ∀ t, 0 ≤ inc t) {N : ℕ} {a b : ℕ → ℕ} {ρ : ℕ → ℝ} {brk : ℕ → Prop}
    (hab : ∀ m < N, a m < b m) (hba : ∀ m, m + 1 < N → b m ≤ a (m + 1))
    (hcontr : ∀ m < N, F (b m) + 1 / 7200 ≤ F (a m))
    (hph : ∀ m < N, ∀ t, a m ≤ t → t < b m → F (t + 1) ≤ F t + inc t)
    (hgap : ∀ m, m + 1 < N → ¬ brk m → ∀ t, b m ≤ t → t < a (m + 1) → F (t + 1) ≤ F t + inc t)
    (hF0 : ∀ m < N, 0 ≤ F (b m))
    (hamp : ∀ m₀, m₀ + 2 * r - 1 ≤ N → (∀ m, m₀ ≤ m → m < m₀ + 2 * r - 2 → ¬ brk m) →
      ¬ Dirty r a b Ex m₀ → F (b (m₀ + r - 1)) ≤ 21 + ρ m₀)
    (hρm : ∀ m, m + 1 < N → ¬ brk m → ρ (m + 1) ≤ ρ m) (hρ0 : ∀ m < N, 0 ≤ ρ m)
    (hnb : ∀ m, m + 1 < N → ¬ brk m) (hN : 0 < N) :
    (N : ℝ) ≤ 20 * ((Ex.filter (· ∈ Ico (a 0) (b (N - 1)))).card + 1) +
      7200 * (21 + ρ 0 + ∑ t ∈ Ico (a 0) (b (N - 1)), inc t) := by
  have hI0 : 0 ≤ ∑ t ∈ Ico (a 0) (b (N - 1)), inc t := sum_nonneg fun t _ => hinc t
  have hρanti : ∀ m < N, ρ m ≤ ρ 0 := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hρm m hm (hnb m hm)).trans (ih (by omega))
  have hbmono : ∀ m < N, b m ≤ b (N - 1) := by
    intro m hm
    rcases Nat.lt_or_ge m (N - 1) with h | h
    · have := a_mono hab hba (m + 1) (N - 1) (by omega) (by omega)
      have := hba m (by omega); have := hab (N - 1) (by omega); omega
    · rw [show m = N - 1 by omega]
  have hM : 0 ≤ 21 + ρ 0 := by linarith [hρ0 0 hN]
  refine episode_reset_bound' (Ex := Ex.filter (· ∈ Ico (a 0) (b (N - 1)))) hr1 hr10 hM hI0 hab hba hcontr
    ?_ hinc le_rfl hF0 ?_
  · intro t h0 h1
    obtain ⟨m, hm, h | ⟨hm1, h2, h3⟩⟩ := phase_or_gap hN h0 h1
    · exact hph m hm t h.1 h.2
    · exact hgap m hm1 (hnb m hm1) t h2 h3
  · intro m₀ hm₀ hcl
    have hcl' : ¬ Dirty r a b Ex m₀ := by
      rintro ⟨t, htE, h1, h2⟩
      apply hcl
      refine ⟨t, mem_filter.2 ⟨htE, mem_Ico.2 ⟨?_, ?_⟩⟩, h1, h2⟩
      · exact (a_mono hab hba 0 m₀ (Nat.zero_le _) (by omega)).trans h1
      · exact lt_of_lt_of_le h2 (hbmono _ (by omega))
    have := hamp m₀ hm₀ (fun m _ h2 => hnb m (by omega)) hcl'
    linarith [hρanti m₀ (by omega)]

/-- **All resets of one pair** (log 28 §8 summed over episodes):
`N ≤ 20(E + B) + 7200(21B + Σ_{episode starts} ρ + Σ inc)`, where `B` is the number of episodes. -/
theorem pair_total {r : ℕ} (hr1 : 1 ≤ r) (hr10 : r ≤ 10) (F inc : ℕ → ℝ) (Ex : Finset ℕ)
    (hinc : ∀ t, 0 ≤ inc t) :
    ∀ (Ntot : ℕ) (a b : ℕ → ℕ) (ρ : ℕ → ℝ) (brk : ℕ → Prop),
      (∀ m < Ntot, a m < b m) → (∀ m, m + 1 < Ntot → b m ≤ a (m + 1)) →
      (∀ m < Ntot, F (b m) + 1 / 7200 ≤ F (a m)) →
      (∀ m < Ntot, ∀ t, a m ≤ t → t < b m → F (t + 1) ≤ F t + inc t) →
      (∀ m, m + 1 < Ntot → ¬ brk m → ∀ t, b m ≤ t → t < a (m + 1) → F (t + 1) ≤ F t + inc t) →
      (∀ m < Ntot, 0 ≤ F (b m)) →
      (∀ m₀, m₀ + 2 * r - 1 ≤ Ntot → (∀ m, m₀ ≤ m → m < m₀ + 2 * r - 2 → ¬ brk m) →
        ¬ Dirty r a b Ex m₀ → F (b (m₀ + r - 1)) ≤ 21 + ρ m₀) →
      (∀ m, m + 1 < Ntot → ¬ brk m → ρ (m + 1) ≤ ρ m) →
      (∀ m < Ntot, 0 ≤ ρ m) →
      (Ntot : ℝ) ≤ 20 * ((Ex.filter (· ∈ Ico (a 0) (b (Ntot - 1)))).card + (starts Ntot brk).card) +
        7200 * (21 * (starts Ntot brk).card + ∑ m ∈ starts Ntot brk, ρ m +
          ∑ t ∈ Ico (a 0) (b (Ntot - 1)), inc t) := by
  intro Ntot
  induction Ntot using Nat.strong_induction_on with
  | _ Ntot ih =>
  intro a b ρ brk hab hba hcontr hph hgap hF0 hamp hρm hρ0
  have hI0 : ∀ u v : ℕ, 0 ≤ ∑ t ∈ Ico u v, inc t := fun u v => sum_nonneg fun t _ => hinc t
  rcases Nat.eq_zero_or_pos Ntot with rfl | hN
  · have h1 := hI0 (a 0) (b (0 - 1))
    have h2 : starts 0 brk = ∅ := by simp [starts]
    rw [h2]
    simp only [card_empty, sum_empty, Nat.cast_zero]
    have h3 : (0 : ℝ) ≤ (Ex.filter (· ∈ Ico (a 0) (b (0 - 1)))).card := Nat.cast_nonneg _
    linarith
  by_cases hbrk : ∃ m, m + 1 < Ntot ∧ brk m
  · -- peel off the first episode `[0, k0]`
    let k0 := Nat.find hbrk
    have hk0 : k0 + 1 < Ntot ∧ brk k0 := Nat.find_spec hbrk
    have hk0min : ∀ m < k0, ¬ brk m := fun m hm h => Nat.find_min hbrk hm ⟨by omega, h⟩
    set k := k0 + 1 with hk
    -- the first episode
    have h1 := single_episode (N := k) (a := a) (b := b) (ρ := ρ) (brk := brk) (Ex := Ex) hr1 hr10 hinc
      (fun m hm => hab m (by omega)) (fun m hm => hba m (by omega)) (fun m hm => hcontr m (by omega))
      (fun m hm => hph m (by omega)) (fun m hm hb => hgap m (by omega) hb) (fun m hm => hF0 m (by omega))
      (fun m₀ hm₀ hnb hcl => hamp m₀ (by omega) hnb hcl) (fun m hm hb => hρm m (by omega) hb)
      (fun m hm => hρ0 m (by omega)) (fun m hm => hk0min m (by omega)) (by omega)
    -- the rest, shifted by `k`
    have h2 := ih (Ntot - k) (by omega) (fun m => a (m + k)) (fun m => b (m + k)) (fun m => ρ (m + k))
      (fun m => brk (m + k)) (fun m hm => hab _ (by omega))
      (fun m hm => by have := hba (m + k) (by omega); rwa [show m + k + 1 = m + 1 + k by ring] at this)
      (fun m hm => hcontr _ (by omega)) (fun m hm => hph _ (by omega))
      (fun m hm hb t ht1 ht2 => hgap (m + k) (by omega) hb t ht1 (by rwa [show m + k + 1 = m + 1 + k by ring]))
      (fun m hm => hF0 _ (by omega))
      (fun m₀ hm₀ hnb hcl => by
        have := hamp (m₀ + k) (by omega) (fun m h1 h2 => by
          have := hnb (m - k) (by omega) (by omega)
          simp only [Nat.sub_add_cancel (show k ≤ m by omega)] at this; exact this)
          (by
            rintro ⟨t, htE, h1, h2⟩
            exact hcl ⟨t, htE, h1, by
              show t < b (m₀ + 2 * r - 2 + k)
              rwa [show m₀ + 2 * r - 2 + k = m₀ + k + 2 * r - 2 by omega]⟩)
        rwa [show m₀ + k + r - 1 = m₀ + r - 1 + k by omega] at this)
      (fun m hm hb => by have := hρm (m + k) (by omega) hb; rwa [show m + k + 1 = m + 1 + k by ring] at this)
      (fun m hm => hρ0 _ (by omega))
    simp only [show Ntot - k - 1 + k = Ntot - 1 by omega, zero_add] at h2
    -- the episode starts
    have hstarts : starts Ntot brk =
        insert 0 ((starts (Ntot - k) fun m => brk (m + k)).map ⟨(· + k), add_left_injective k⟩) := by
      ext m
      simp only [starts, mem_insert, mem_map, mem_filter, mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hm, h0 | hb⟩
        · exact Or.inl h0
        · by_cases hm0 : m = 0
          · exact Or.inl hm0
          right
          have hmk : k ≤ m := by
            by_contra hc; push Not at hc
            exact hk0min (m - 1) (by omega) hb
          refine ⟨m - k, ⟨by omega, ?_⟩, by omega⟩
          by_cases hmk' : m = k
          · left; omega
          · right; rwa [show m - k - 1 + k = m - 1 by omega]
      · rintro (rfl | ⟨m', ⟨hm', h0 | hb⟩, rfl⟩)
        · exact ⟨hN, Or.inl rfl⟩
        · refine ⟨by omega, Or.inr ?_⟩
          rw [h0, zero_add, show k - 1 = k0 by omega]; exact hk0.2
        · refine ⟨by omega, Or.inr ?_⟩
          by_cases hm'0 : m' = 0
          · rw [hm'0, zero_add, show k - 1 = k0 by omega]; exact hk0.2
          · rwa [show m' + k - 1 = m' - 1 + k by omega]
    have h0notin : (0 : ℕ) ∉ (starts (Ntot - k) fun m => brk (m + k)).map ⟨(· + k), add_left_injective k⟩ := by
      simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hx; omega
    rw [hstarts, card_insert_of_notMem h0notin, sum_insert h0notin, card_map, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    -- the spans are disjoint
    have hspan_sub1 : Ico (a 0) (b (k - 1)) ⊆ Ico (a 0) (b (Ntot - 1)) := by
      apply Ico_subset_Ico le_rfl
      have := a_mono hab hba k (Ntot - 1) (by omega) (by omega)
      have := hba (k - 1) (by omega); have := hab (Ntot - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at *; omega
    have hspan_sub2 : Ico (a k) (b (Ntot - 1)) ⊆ Ico (a 0) (b (Ntot - 1)) :=
      Ico_subset_Ico (a_mono hab hba 0 k (Nat.zero_le _) (by omega)) le_rfl
    have hdisj : Disjoint (Ico (a 0) (b (k - 1))) (Ico (a k) (b (Ntot - 1))) := by
      rw [disjoint_left]
      intro t h1 h2
      have := hba (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      simp only [mem_Ico] at h1 h2; omega
    have hsumI : ∑ t ∈ Ico (a 0) (b (k - 1)), inc t + ∑ t ∈ Ico (a k) (b (Ntot - 1)), inc t ≤
        ∑ t ∈ Ico (a 0) (b (Ntot - 1)), inc t := by
      rw [← sum_union hdisj]
      exact sum_le_sum_of_subset_of_nonneg (union_subset hspan_sub1 hspan_sub2) fun t _ _ => hinc t
    have hcardE : (Ex.filter (· ∈ Ico (a 0) (b (k - 1)))).card + (Ex.filter (· ∈ Ico (a k) (b (Ntot - 1)))).card ≤
        (Ex.filter (· ∈ Ico (a 0) (b (Ntot - 1)))).card := by
      rw [← card_union_of_disjoint]
      · apply card_le_card
        intro t ht
        rcases mem_union.1 ht with h | h
        · exact mem_filter.2 ⟨(mem_filter.1 h).1, hspan_sub1 (mem_filter.1 h).2⟩
        · exact mem_filter.2 ⟨(mem_filter.1 h).1, hspan_sub2 (mem_filter.1 h).2⟩
      · rw [disjoint_left]
        intro t h1 h2
        exact disjoint_left.1 hdisj (mem_filter.1 h1).2 (mem_filter.1 h2).2
    have hcardE' : ((Ex.filter (· ∈ Ico (a 0) (b (k - 1)))).card : ℝ) +
        (Ex.filter (· ∈ Ico (a k) (b (Ntot - 1)))).card ≤ (Ex.filter (· ∈ Ico (a 0) (b (Ntot - 1)))).card := by
      exact_mod_cast hcardE
    have hNk : (Ntot : ℝ) = (k : ℝ) + ((Ntot - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; ring
    rw [hNk]
    push_cast
    nlinarith [h1, h2, hsumI, hcardE']
  · -- a single episode
    push Not at hbrk
    have h1 := single_episode hr1 hr10 hinc hab hba hcontr hph hgap hF0 hamp hρm hρ0
      (fun m hm => hbrk m hm) hN
    have hst : starts Ntot brk = {0} := by
      ext m
      simp only [starts, mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hm, h0 | hb⟩
        · exact h0
        · by_contra hm0
          exact hbrk (m - 1) (by omega) hb
      · rintro rfl; exact ⟨hN, Or.inl rfl⟩
    rw [hst, card_singleton, sum_singleton]
    push_cast
    linarith

/-- **The reset count of one pair** (log 28 §8): with the episode-ratio inputs (causal chain at every episode
start), `B ≤ nX + 1`, `E ≤ nX + 1` and `Σ inc ≤ 12E + C`, `C ≤ X`, the pair has at most `10⁶(n+1)²(X+1)`
resets. -/
theorem pair_final {Ntot : ℕ} {a b : ℕ → ℕ} {ρ : ℕ → ℝ} {brk : ℕ → Prop} {E I : ℝ} {L : ℕ → ℝ} {n X C : ℝ}
    (hn : 1 ≤ n) (hX : 0 ≤ X) (hab : ∀ m < Ntot, a m < b m) (hba : ∀ m, m + 1 < Ntot → b m ≤ a (m + 1))
    (hmain : (Ntot : ℝ) ≤ 20 * (E + (starts Ntot brk).card) +
        7200 * (21 * (starts Ntot brk).card + ∑ m ∈ starts Ntot brk, ρ m + I))
    (hρ0 : 0 < Ntot → ρ 0 ≤ X)
    (hρ : ∀ m, 0 < m → m < Ntot → brk (m - 1) → ρ m ≤ n + 1 + L (b (m - 1)) - L (a m))
    (hLmono : ∀ t t', t ≤ t' → L t' ≤ L t) (hL0 : L 0 ≤ n * X) (hLnn : ∀ t, 0 ≤ L t)
    (hB : ((starts Ntot brk).card : ℝ) ≤ n * X + 1) (hE : E ≤ n * X + 1) (hE0 : 0 ≤ E)
    (hI : I ≤ 12 * E + C) (hC : C ≤ X) :
    (Ntot : ℝ) ≤ 10 ^ 6 * (n + 1) ^ 2 * (X + 1) := by
  set Bn := (starts Ntot brk).card with hBn
  -- the episode-ratio sum
  have hρsum : ∑ m ∈ starts Ntot brk, ρ m ≤ (n + 1) * X + (n + 1) * Bn := by
    rcases Nat.eq_zero_or_pos Ntot with rfl | hN
    · simp only [starts, range_zero, filter_empty, sum_empty, card_empty, Nat.cast_zero, mul_zero, add_zero]
      nlinarith
    have h0mem : 0 ∈ starts Ntot brk := by simp [starts, hN]
    rw [← add_sum_erase _ _ h0mem]
    have hterm : ∀ m ∈ (starts Ntot brk).erase 0, ρ m ≤ n + 1 + (L (b (m - 1)) - L (a m)) := by
      intro m hm
      obtain ⟨hm0, hm'⟩ := mem_erase.1 hm
      obtain ⟨hmN, h0 | hb⟩ := (mem_filter.1 hm')
      · exact absurd h0 hm0
      · have := hρ m (Nat.pos_of_ne_zero hm0) (mem_range.1 hmN) hb; linarith
    have hsum1 := sum_le_sum hterm
    rw [sum_add_distrib, sum_const, card_erase_of_mem h0mem, nsmul_eq_mul] at hsum1
    -- the decreases of `L` over disjoint intervals
    have htel : ∑ m ∈ (starts Ntot brk).erase 0, (L (b (m - 1)) - L (a m)) ≤ n * X := by
      have hsub : (starts Ntot brk).erase 0 ⊆ Ico 1 Ntot := by
        intro m hm
        obtain ⟨hm0, hm'⟩ := mem_erase.1 hm
        exact mem_Ico.2 ⟨Nat.pos_of_ne_zero hm0, mem_range.1 (mem_filter.1 hm').1⟩
      have hnn : ∀ m ∈ Ico 1 Ntot, 0 ≤ L (b (m - 1)) - L (a m) := by
        intro m hm
        have := hba (m - 1) (by simp only [mem_Ico] at hm; omega)
        rw [show m - 1 + 1 = m by simp only [mem_Ico] at hm; omega] at this
        linarith [hLmono _ _ this]
      calc ∑ m ∈ (starts Ntot brk).erase 0, (L (b (m - 1)) - L (a m))
          ≤ ∑ m ∈ Ico 1 Ntot, (L (b (m - 1)) - L (a m)) :=
            sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => hnn m hm
        _ ≤ ∑ m ∈ Ico 1 Ntot, (L (a (m - 1)) - L (a m)) := by
            refine sum_le_sum fun m hm => ?_
            have := hab (m - 1) (by simp only [mem_Ico] at hm; omega)
            linarith [hLmono _ _ this.le]
        _ = L (a 0) - L (a (Ntot - 1)) := by
            have key : ∀ M, 1 ≤ M → ∑ m ∈ Ico 1 M, (L (a (m - 1)) - L (a m)) = L (a 0) - L (a (M - 1)) := by
              intro M hM
              induction M, hM using Nat.le_induction with
              | base => simp
              | succ M hM ih => rw [sum_Ico_succ_top hM, ih]; simp only [Nat.add_sub_cancel]; ring
            exact key Ntot hN
        _ ≤ n * X := by linarith [hLmono 0 (a 0) (Nat.zero_le _), hLnn (a (Ntot - 1))]
    have hB1 : (((starts Ntot brk).card - 1 : ℕ) : ℝ) = Bn - 1 := by
      rw [Nat.cast_sub (card_pos.2 ⟨0, h0mem⟩)]; simp [hBn]
    rw [hB1] at hsum1
    have := hρ0 hN
    nlinarith
  have hBn0 : (0 : ℝ) ≤ Bn := Nat.cast_nonneg _
  have hQ : n * X + 1 ≤ (n + 1) * (X + 1) := by nlinarith
  have hQ2 : (n + 1) * (X + 1) ≤ (n + 1) ^ 2 * (X + 1) := by nlinarith
  have h3 : (n + 1) * X + (n + 1) * Bn ≤ 2 * ((n + 1) ^ 2 * (X + 1)) := by
    have : (n + 1) * (Bn : ℝ) ≤ (n + 1) * (n * X + 1) := by gcongr
    nlinarith
  nlinarith

end Pair

end QuiverMutation.Lin28
