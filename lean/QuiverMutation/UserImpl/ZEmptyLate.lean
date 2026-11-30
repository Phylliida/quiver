import QuiverMutation.UserImpl.ZEmptyChain

/-!
# Late moves of a particle chain with heights bounded below (WP7, bounded Gram, part 2)

COMPLETENESS.md Lemma 2.1, Theorem 2.2 and Lemma 8.1, for a particle chain (`PChain`) whose heights are positive
and `≥ c > 0` from some time on, with Pair silent:
* each particle's height is nonincreasing (`pchain_anti`) with a limit `plim ψ Φ k ≥ c`;
* `pchain_late`: from some time on every move has `α = 1` (with `h_s < h_p` and `plim s < plim p`) or `α = 2`
  (with `h_s < 2 h_p`); in particular it is a flip (the new vector is `α p − s`);
* `pair_bound`: positive pairings are `< K := 2H²/c² + 1`.
-/

namespace QuiverMutation.UserImpl

open Matrix Filter Topology QuiverMutation.AdjDescent

variable {n : ℕ}

/-- The limit height of a particle. -/
noncomputable def plim (ψ : Fin n → ℝ) (Φ : ℕ → Fin n → Vec n) (k : Fin n) : ℝ := ⨅ t, ev ψ (Φ t k)

section Chain

variable {U : Mat n} {ψ : Fin n → ℝ} {Φ : ℕ → Fin n → Vec n} {s p : ℕ → Fin n}

lemma pchain_hgt_ne (hch : PChain U ψ Φ s p) {t : ℕ} {k : Fin n} (hk : k ≠ s t) :
    ev ψ (Φ (t + 1) k) = ev ψ (Φ t k) := by
  rw [hch.next t, Function.update_of_ne hk]

lemma pchain_hgt_s (hch : PChain U ψ Φ s p) (t : ℕ) :
    ev ψ (Φ (t + 1) (s t)) = |ev ψ (Φ t (s t)) - bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) * ev ψ (Φ t (p t))| := by
  rw [hch.next t, Function.update_self, ev_normalize, ev_sub_smul]

lemma pchain_hgt_le (hch : PChain U ψ Φ s p) (t : ℕ) (k : Fin n) : ev ψ (Φ (t + 1) k) ≤ ev ψ (Φ t k) := by
  by_cases hk : k = s t
  · subst hk; rw [pchain_hgt_s hch]; exact (hch.dec t).le
  · rw [pchain_hgt_ne hch hk]

lemma pchain_anti (hch : PChain U ψ Φ s p) (k : Fin n) : Antitone fun t => ev ψ (Φ t k) :=
  antitone_nat_of_succ_le fun t => pchain_hgt_le hch t k

lemma pchain_bdd (hnn : ∀ t k, 0 ≤ ev ψ (Φ t k)) (k : Fin n) : BddBelow (Set.range fun t => ev ψ (Φ t k)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn t k⟩

lemma plim_le (hnn : ∀ t k, 0 ≤ ev ψ (Φ t k)) (t : ℕ) (k : Fin n) : plim ψ Φ k ≤ ev ψ (Φ t k) :=
  ciInf_le (pchain_bdd hnn k) t

lemma le_plim (hch : PChain U ψ Φ s p) {c : ℝ} {T : ℕ} (hT : ∀ t, T ≤ t → ∀ k, c ≤ ev ψ (Φ t k)) (k : Fin n) :
    c ≤ plim ψ Φ k := by
  refine le_ciInf fun t => ?_
  rcases le_total T t with h | h
  · exact hT t h k
  · exact (hT T le_rfl k).trans (pchain_anti hch k h)

/-- From some time on, all heights are within `ε` of their limits. -/
lemma pchain_close (hch : PChain U ψ Φ s p) (hnn : ∀ t k, 0 ≤ ev ψ (Φ t k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T', ∀ t, T' ≤ t → ∀ k, ev ψ (Φ t k) < plim ψ Φ k + ε := by
  have h : ∀ k, ∀ᶠ t in atTop, ev ψ (Φ t k) < plim ψ Φ k + ε := fun k =>
    (tendsto_atTop_ciInf (pchain_anti hch k) (pchain_bdd hnn k)).eventually
      (gt_mem_nhds (show ⨅ t, ev ψ (Φ t k) < plim ψ Φ k + ε by unfold plim; linarith))
  obtain ⟨T', hT'⟩ := eventually_atTop.1 (eventually_all.2 h)
  exact ⟨T', hT'⟩

end Chain

/-- **One late move** (real arithmetic). A move with a small decrease and Pair silent has `α = 1` or `α = 2`
and overshoots. -/
lemma late_move {hs hp c : ℝ} {α : ℤ} (hc : 0 < c) (hsc : c ≤ hs) (hpc : c ≤ hp) (hα : 0 < α)
    (hmove : |hs - α * hp| < hs) (hδ : hs - |hs - α * hp| < c / 2)
    (hD : 0 < hs ^ 2 + hp ^ 2 - α * hs * hp) :
    (α = 1 ∧ hs < hp ∧ c / 2 < hp - hs) ∨ (α = 2 ∧ hs < 2 * hp) := by
  have hmv := abs_lt.1 hmove
  rcases lt_or_ge hs (α * hp) with hlt | hge
  · rw [abs_of_neg (by linarith)] at hδ
    -- here `δ = 2 hs − α hp`
    rcases (show α = 1 ∨ α = 2 ∨ 3 ≤ α by omega) with h1 | h2 | h3
    · subst h1; left; refine ⟨rfl, ?_, ?_⟩ <;> push_cast at hlt hδ <;> linarith
    · subst h2; right; refine ⟨rfl, ?_⟩; push_cast at hlt; linarith
    · exfalso
      have h3' : (3 : ℝ) ≤ α := by exact_mod_cast h3
      have e1 : 0 < 2 * hs - α * hp := by linarith
      have e2 : 2 * hs - α * hp < hp := by linarith
      have e3 : (2 * hs - α * hp) ^ 2 < hp ^ 2 := by nlinarith
      have e4' : (9 : ℝ) ≤ (α : ℝ) ^ 2 := by nlinarith
      have e4 : 9 * hp ^ 2 ≤ (α : ℝ) ^ 2 * hp ^ 2 := mul_le_mul_of_nonneg_right e4' (sq_nonneg hp)
      nlinarith
  · rw [abs_of_nonneg (by linarith)] at hδ
    exfalso
    have h1 : (1 : ℝ) ≤ α := by exact_mod_cast hα
    nlinarith

/-- **Late moves.** -/
theorem pchain_late {U : Mat n} {ψ : Fin n → ℝ} {Φ : ℕ → Fin n → Vec n} {s p : ℕ → Fin n}
    (hch : PChain U ψ Φ s p) (hnn : ∀ t k, 0 ≤ ev ψ (Φ t k)) {c : ℝ} (hc : 0 < c) {T : ℕ}
    (hT : ∀ t, T ≤ t → ∀ k, c ≤ ev ψ (Φ t k))
    (hpair : ∀ t a b, a ≠ b → 0 < ev ψ (Φ t a) ^ 2 + ev ψ (Φ t b) ^ 2 -
      bil (U + Uᵀ) (Φ t a) (Φ t b) * ev ψ (Φ t a) * ev ψ (Φ t b)) :
    ∃ T₁, T ≤ T₁ ∧ ∀ t, T₁ ≤ t →
      (bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) = 1 ∧ ev ψ (Φ t (s t)) < ev ψ (Φ t (p t)) ∧
        plim ψ Φ (s t) < plim ψ Φ (p t)) ∨
      (bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) = 2 ∧ ev ψ (Φ t (s t)) < 2 * ev ψ (Φ t (p t))) := by
  obtain ⟨T', hT'⟩ := pchain_close hch hnn (half_pos hc)
  refine ⟨max T T', le_max_left _ _, fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have htT' : T' ≤ t := le_trans (le_max_right _ _) ht
  have hδ : ev ψ (Φ t (s t)) - |ev ψ (Φ t (s t)) - bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) *
      ev ψ (Φ t (p t))| < c / 2 := by
    rw [← pchain_hgt_s hch]
    have h1 := hT' t htT' (s t)
    have h2 := plim_le hnn (t + 1) (s t)
    linarith
  rcases late_move hc (hT t htT (s t)) (hT t htT (p t)) (hch.apos t) (hch.dec t) hδ
      (hpair t (s t) (p t) (hch.ne t)) with ⟨h1, h2, h3⟩ | h
  · left
    refine ⟨h1, h2, ?_⟩
    have e1 := hT' t htT' (p t)
    have e2 := plim_le hnn t (s t)
    linarith
  · exact Or.inr h

/-- **Positive pairings are bounded** (Pair silent, heights in `[c, H]`). -/
lemma pair_bound {x y H c : ℝ} {A : ℤ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) (hxH : x ≤ H) (hyH : y ≤ H)
    (hD : 0 < x ^ 2 + y ^ 2 - A * x * y) : (A : ℝ) < 2 * H ^ 2 / c ^ 2 + 1 := by
  have hK : 0 ≤ 2 * H ^ 2 / c ^ 2 := by positivity
  rcases le_or_gt (A : ℝ) 0 with h | h
  · linarith
  · have hxy : c ^ 2 ≤ x * y := by nlinarith
    have h1 : (A : ℝ) * c ^ 2 < 2 * H ^ 2 := by nlinarith
    have : (A : ℝ) < 2 * H ^ 2 / c ^ 2 := by rw [lt_div_iff₀ (by positivity)]; exact h1
    linarith

end QuiverMutation.UserImpl
