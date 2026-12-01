import QuiverMutation.LinN.FinalN

/-!
# Theorem N for every run

`linN_main` produces one halting run. The reset bound `resets_le` and `counted_total` hold for every run, so any
deterministic implementation of the batched strategy (any choice of batch order and firing node) obeys the same
bound, from any start state.
-/

namespace QuiverMutation.LinN

open Classical

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

/-- **Every run** of the batched strategy from a fresh configuration makes at most `3·10⁷ n⁵ (X+1)` counted steps. -/
theorem linN_every_run (hs : Lin28.Setting B φ w0 hmin) (hn : 1 ≤ n) {g : ℕ → CfgN B φ} {T : ℕ}
    (hrun : RunN hmin g T) (h0 : (g 0).cur = none) {H0 : ℝ}
    (hH : ∀ k : Fin n, ev φ ((g 0).st.1 k) ≤ H0) :
    (({t ∈ Finset.range T | CountedN hmin (g t) (g (t + 1))}.card : ℕ) : ℝ) ≤
      3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 (H0 / hmin) + 1) :=
  counted_total hs hrun h0 hn hH (resets_le hs hrun h0 hH hn)

/-- The same, for runs starting at `initN Γ₀`. -/
theorem linN_every_run_init (hs : Lin28.Setting B φ w0 hmin) (hn : 1 ≤ n) (Γ₀ : Accel.St B φ) {H0 : ℝ}
    (hH : ∀ k : Fin n, ev φ (Γ₀.1 k) ≤ H0) {g : ℕ → CfgN B φ} {T : ℕ}
    (hg0 : g 0 = initN Γ₀) (hrun : RunN hmin g T) :
    (({t ∈ Finset.range T | CountedN hmin (g t) (g (t + 1))}.card : ℕ) : ℝ) ≤
      3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 (H0 / hmin) + 1) :=
  linN_every_run hs hn hrun (by rw [hg0]; rfl) (by rw [hg0]; exact hH)

end QuiverMutation.LinN

namespace QuiverMutation.LinN

open Classical Matrix

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ}

/-- Linearity of `ev` along a matrix (local copy, to keep the import closure small). -/
lemma ev_mulVec_expand' (ℓ : Fin n → ℝ) (L : Mat n) (v : Vec n) :
    ev ℓ (L *ᵥ v) = ∑ a, ev ℓ (L *ᵥ simple a) * v a := by
  have hs : ∀ a, ev ℓ (L *ᵥ simple a) = ∑ i, ℓ i * (L i a : ℝ) := fun a => by
    simp [ev, mulVec, dotProduct, simple, Pi.single_apply]
  simp only [hs]
  simp only [ev, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- **The setting is the standard Tits-cone condition.** For every skew `B` and every functional `φ` that is generic
with finite inversion set (i.e. lies in the interior of the Tits cone), there are a chamber `w₀` and a positive height
lower bound `h_min` with `Setting B φ w₀ h_min`. So the hypotheses of `linN_main` are never vacuous. -/
theorem setting_exists (hB : IsSkew B) (hn : 1 ≤ n) (hgen : Generic B φ) (hfin : (InvSet B φ).Finite) :
    ∃ w0 hmin, Lin28.Setting B φ w0 hmin := by
  obtain ⟨w, hw, hpos, hP⟩ := tits hB _ φ hgen hfin rfl
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set hmin := Finset.univ.inf' hne (fun i => ev φ (w *ᵥ simple i)) with hdef
  have hmin_le : ∀ i, hmin ≤ ev φ (w *ᵥ simple i) := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hmin_pos : 0 < hmin := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hne (fun i => ev φ (w *ᵥ simple i))
    rw [hdef, hi]; exact hpos i
  refine ⟨w, hmin, ⟨hB, hw, hP, hmin_pos, ?_⟩⟩
  intro β hβ
  rw [hP] at hβ
  obtain ⟨u, ⟨hur, hun⟩, rfl⟩ := hβ
  have hu0 : u ≠ 0 := realRoot_ne_zero hB hur
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; push_neg at h; exact hu0 (funext h)
  have huj : (1 : ℝ) ≤ u j := by
    have : 0 ≤ u j := hun j
    exact_mod_cast (show (1 : ℤ) ≤ u j by omega)
  rw [ev_mulVec_expand']
  calc hmin ≤ hmin * (u j : ℝ) := le_mul_of_one_le_right hmin_pos.le huj
    _ ≤ ev φ (w *ᵥ simple j) * (u j : ℝ) := mul_le_mul_of_nonneg_right (hmin_le j) (by exact_mod_cast hun j)
    _ ≤ ∑ a, ev φ (w *ᵥ simple a) * (u a : ℝ) :=
        Finset.single_le_sum (f := fun a => ev φ (w *ᵥ simple a) * (u a : ℝ))
          (fun a _ => mul_nonneg (hpos a).le (by exact_mod_cast hun a)) (Finset.mem_univ j)

end QuiverMutation.LinN
