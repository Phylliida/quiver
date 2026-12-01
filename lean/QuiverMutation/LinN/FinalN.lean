import QuiverMutation.LinN.WireBudEG

/-!
# Theorem N, n⁵ form: `linN_main`

`docs/lean-ug/LINN-BLUEPRINT.md`, assembly step G. For a run of the batched strategy from a configuration without
control:

* `runDataN`: the abstract run data (`RunDataN`, `TotalEG.lean`) built from the run (`coreN`, `resetsN`, `segN`,
  `budN`), with `E = #non-calm + 1`;
* `resets_le`: **at most `4·10⁶ n³ (X + 1)` completed resets** (n⁵ §7), from `RunDataN.total_resets`;
* `linN_main`: from every state the batched strategy halts at `Π_φ` (up to order) after at most
  `3·10⁷ n⁵ (X + 1)` counted steps (`EpochN.counted_total`), `X = log₂(H₀/h_min)`; `linN_main_simple` with `h_min`
  given by the target simple roots. Same shape as `Lin28.lin28_main` / `lin28_main_simple`.
-/

namespace QuiverMutation.LinN

open Finset Lin28 Matrix Kac Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

section Run

variable (hs : Setting B φ w0 hmin) {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) (h0 : (g 0).cur = none)
  {H0 : ℝ} (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0) (hn : 1 ≤ n)

include hs hrun hH0 in
lemma NCN_le : ((NCN hmin g T).card : ℝ) ≤ n * Real.logb 2 (H0 / hmin) := by
  classical
  have := noncalm_leN hs hrun hH0
  convert this using 3

/-- **The run data of a run of the batched strategy.** -/
noncomputable def runDataN : RunDataN (Fin n) (Vec n) where
  C := coreN hs hrun hH0 hn
  D := resetsN hs hrun h0 hH0 hn
  S := segN hs hrun h0 hH0 hn
  B := budN hs hrun h0 hH0 hn
  E := (NCN hmin g T).card + 1
  E_le := by
    have := NCN_le hs hrun hH0
    rw [Fintype.card_fin]; push_cast
    show _ ≤ (n : ℝ) * Real.logb 2 (H0 / hmin) + 1
    linarith
  Lst_le := by
    rw [Fintype.card_fin]
    calc ∑ ℓ, ((resetsN hs hrun h0 hH0 hn ℓ).Lst.card : ℝ) ≤ ∑ _ℓ : Fin n, (((NCN hmin g T).card + 1 : ℕ) : ℝ) :=
          sum_le_sum fun ℓ _ => by exact_mod_cast Lst_card_le hs hrun h0 hH0 hn ℓ
      _ = n * (((NCN hmin g T).card + 1 : ℕ) : ℝ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  Ex_le := by
    have h := sum_ExN_le hs hrun (g := g) (T := T)
    have : ((∑ ℓ, (ExN hmin g T ℓ).card : ℕ) : ℝ) ≤ 2 * ((NCN hmin g T).card : ℝ) := by exact_mod_cast h
    push_cast at this ⊢
    show ∑ ℓ, ((ExN hmin g T ℓ).card : ℝ) ≤ _
    linarith
  Q_le := by
    have h := sum_logQ hs hrun hH0 hn
    rw [Fintype.card_fin]; push_cast
    show ∑ ℓ, (Real.logb 2 (QN hmin g T ℓ T) - Real.logb 2 (QN hmin g T ℓ 0)) ≤ _
    linarith

include hs hrun h0 hH0 hn in
open Classical in
/-- **The reset bound** (n⁵ §7): a run of the batched strategy from a configuration without control has at most
`4·10⁶ n³ (X + 1)` completed resets. -/
theorem resets_le :
    ((((range T).filter fun t => ∃ ℓ, ResetDone hmin g ℓ t).card : ℕ) : ℝ) ≤
      4000000 * (n : ℝ) ^ 3 * (Real.logb 2 (H0 / hmin) + 1) := by
  classical
  set W := runDataN hs hrun h0 hH0 hn
  have htot := W.total_resets (by rw [Fintype.card_fin]; exact hn)
  rw [Fintype.card_fin] at htot
  have hcard : ((range T).filter fun t => ∃ ℓ, ResetDone hmin g ℓ t).card ≤ ∑ ℓ, (RsN hmin g T ℓ).card := by
    calc ((range T).filter fun t => ∃ ℓ, ResetDone hmin g ℓ t).card
        ≤ (univ.biUnion fun ℓ => (range T).filter fun t => ResetDone hmin g ℓ t).card := by
          refine card_le_card fun t ht => ?_
          obtain ⟨htT, ℓ, hR⟩ := mem_filter.1 ht
          exact mem_biUnion.2 ⟨ℓ, mem_univ _, mem_filter.2 ⟨htT, hR⟩⟩
      _ ≤ ∑ ℓ, ((range T).filter fun t => ResetDone hmin g ℓ t).card := card_biUnion_le
      _ = ∑ ℓ, (RsN hmin g T ℓ).card := by
          refine sum_congr rfl fun ℓ _ => ?_
          unfold RsN
          rw [card_image_of_injective _ (add_left_injective 1)]
  have : ((((range T).filter fun t => ∃ ℓ, ResetDone hmin g ℓ t).card : ℕ) : ℝ) ≤ ∑ ℓ, ((RsN hmin g T ℓ).card : ℝ) := by
    exact_mod_cast hcard
  exact this.trans htot

end Run

open Classical in
/-- **Theorem N, n⁵ form** (reduce-n-power, n⁵ part). In the descent setting (`B` skew, `φ` generic with positive
system `P_φ = w₀Δ⁺`, `0 < h_min ≤ h` on `P_φ`), from every state `Γ₀` with heights `≤ H₀` the batched witnessed
descent strategy runs to a halt; the halted state is `Π_φ` up to order; and the run makes at most
`3·10⁷ n⁵ (X + 1)` counted steps (batch firings, finite-component firings, one per affine block, Euclidean steps),
`X = log₂(H₀/h_min)`. -/
theorem linN_main (hs : Setting B φ w0 hmin) (hn : 1 ≤ n) (Γ₀ : St B φ) {H0 : ℝ} (hH0 : ∀ k, ev φ (Γ₀.1 k) ≤ H0) :
    ∃ (T : ℕ) (g : ℕ → CfgN B φ), g 0 = initN Γ₀ ∧ RunN hmin g T ∧ (∀ c', ¬ LStepN hmin (g T) c') ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, (g T).st.1 i = w0 *ᵥ simple (π i)) ∧
      ((((range T).filter fun t => CountedN hmin (g t) (g (t + 1))).card : ℕ) : ℝ) ≤
        3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 (H0 / hmin) + 1) := by
  obtain ⟨T, g, hg0, hrun, hstop⟩ := exists_haltN hs H0 _ (initN Γ₀) hH0 rfl
  have h0 : (g 0).cur = none := by rw [hg0]; rfl
  have hH0' : ∀ k, ev φ ((g 0).st.1 k) ≤ H0 := by rw [hg0]; exact hH0
  exact ⟨T, g, hg0, hrun, hstop, halt_piN hs (g T) hstop,
    counted_total hs hrun h0 hn hH0' (resets_le hs hrun h0 hH0' hn)⟩

open Classical in
/-- **Theorem N, n⁵ form**, with `h_min` given by the target simple roots: for `B` skew, a target chamber `w₀`
(`P_φ = w₀Δ⁺`) and `0 < h ≤ φ(w₀ e_i)` for all `i`, from every state `Γ₀` with heights `≤ H₀` the batched strategy
halts at `Π_φ` after at most `3·10⁷ n⁵ (log₂(H₀/h) + 1)` counted steps. -/
theorem linN_main_simple {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} (hB : IsSkew B) (hw0 : IsW (cartan B) w0)
    (hP : PosSys B φ = WPos B w0) {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i))
    (hn : 1 ≤ n) (Γ₀ : St B φ) {H0 : ℝ} (hH0 : ∀ k, ev φ (Γ₀.1 k) ≤ H0) :
    ∃ (T : ℕ) (g : ℕ → CfgN B φ), g 0 = initN Γ₀ ∧ RunN h g T ∧ (∀ c', ¬ LStepN h (g T) c') ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, (g T).st.1 i = w0 *ᵥ simple (π i)) ∧
      ((((range T).filter fun t => CountedN h (g t) (g (t + 1))).card : ℕ) : ℝ) ≤
        3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 (H0 / h) + 1) := by
  have hs : Setting B φ w0 h := ⟨hB, hw0, hP, hh, by rw [hP]; exact height_ge_of_simple hB hh.le hsimple⟩
  exact linN_main hs hn Γ₀ hH0

end QuiverMutation.LinN
