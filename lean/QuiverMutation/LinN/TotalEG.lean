import QuiverMutation.LinN.BudgetWire

/-!
# Theorem N, n⁵ form: the total reset count (abstract assembly, `TotalEG`)

`docs/lean-ug/LINN-BLUEPRINT.md`, assembly step G (abstract part). `RunDataN` bundles, for every tracked position,
the group data (`Resets`), the firing data (`SegData`) and the budget data (`BudData`) of `GroupsN.lean` and
`BudgetWire.lean`, plus the three global counts of the run: `Σ_ℓ |Lst_ℓ| ≤ |ι|·E` (one fold call per position and
epoch), `Σ_ℓ |Ex_ℓ| ≤ 2E` (an exceptional operation ends an epoch and modifies two positions),
`Σ_ℓ log₂(Q_ℓ(T)/Q_ℓ(0)) ≤ 2E + |ι|X` (reduce-n-power (4.1), with the discount doubled at every exceptional step), with `E ≤ |ι|X + 1` epochs.

* `total_resets`: `Σ_ℓ |Rs_ℓ| ≤ 4·10⁶ n³(X+1)` (n⁵ §7: groups `≤ 2n²(X+1)`, `Σ log₂ M_G ≤ 6n²(X+1)`,
  `Σ q_G ≤ 2n²(X+1)`, segments `≤ 4n²(X+1)`, then `reset_total_n5`).
-/

namespace QuiverMutation.LinN

open Finset Lin28

set_option linter.unusedSectionVars false

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- The run data of all tracked positions. -/
structure RunDataN (ι α : Type*) [Fintype ι] [DecidableEq ι] where
  C : RunCore ι α
  D : ∀ ℓ, Resets C ℓ
  S : ∀ ℓ, SegData C ℓ (D ℓ)
  B : ∀ ℓ, BudData C ℓ (D ℓ) (S ℓ)
  E : ℕ
  E_le : (E : ℝ) ≤ Fintype.card ι * C.X + 1
  Lst_le : ∑ ℓ, ((D ℓ).Lst.card : ℝ) ≤ Fintype.card ι * E
  Ex_le : ∑ ℓ, ((S ℓ).Ex.card : ℝ) ≤ 2 * E
  Q_le : ∑ ℓ, (Real.logb 2 ((B ℓ).Q C.T) - Real.logb 2 ((B ℓ).Q 0)) ≤ 2 * E + Fintype.card ι * C.X

namespace RunDataN

variable (W : RunDataN ι α)

/-- The number of groups. -/
noncomputable def ng : ℝ := ∑ ℓ, ((W.D ℓ).grps.card : ℝ)

lemma ng_le : W.ng ≤ (Fintype.card ι : ℝ) * W.E + (Fintype.card ι : ℝ) := by
  have h : ∀ ℓ, ((W.D ℓ).grps.card : ℝ) ≤ (W.D ℓ).Lst.card + 1 := fun ℓ => by
    exact_mod_cast (W.D ℓ).card_grps
  calc W.ng ≤ ∑ ℓ, (((W.D ℓ).Lst.card : ℝ) + 1) := sum_le_sum fun ℓ _ => h ℓ
    _ = ∑ ℓ, ((W.D ℓ).Lst.card : ℝ) + Fintype.card ι := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    _ ≤ (Fintype.card ι : ℝ) * W.E + (Fintype.card ι : ℝ) := by linarith [W.Lst_le]

/-- **The total number of completed resets** (n⁵ §7): `Σ_ℓ |Rs_ℓ| ≤ 4·10⁶ n³ (X + 1)`. -/
theorem total_resets (hn : 1 ≤ Fintype.card ι) :
    ∑ ℓ, ((W.D ℓ).Rs.card : ℝ) ≤ 4000000 * (Fintype.card ι : ℝ) ^ 3 * (W.C.X + 1) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set X := W.C.X
  have hn1 : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hX : 0 ≤ X := W.C.X_nonneg
  have hE : (W.E : ℝ) ≤ n * X + 1 := W.E_le
  have hE0 : (0 : ℝ) ≤ W.E := Nat.cast_nonneg _
  have hnX : n * X ≤ n ^ 2 * X := by
    have : n ≤ n ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hX
  -- the four sums
  set g := W.ng
  set sumM := ∑ ℓ, ∑ G ∈ (W.D ℓ).grps, (W.D ℓ).logM G
  set sumq := ∑ ℓ, ∑ G ∈ (W.D ℓ).grps, (W.B ℓ).qG G
  set s := ∑ ℓ, ∑ G ∈ (W.D ℓ).grps, (((W.D ℓ).segs (W.S ℓ).Ex G).card : ℝ)
  have hg : g ≤ 2 * n ^ 2 * (X + 1) := by
    have : g ≤ n * W.E + n := W.ng_le
    have : n * W.E ≤ n * (n * X + 1) := mul_le_mul_of_nonneg_left hE (by linarith)
    nlinarith
  have hL0 : W.C.L 0 ≤ n * X := W.C.L_zero_le
  have hLT : 0 ≤ W.C.L W.C.T := W.C.L_nonneg le_rfl
  have hM : sumM ≤ g + 3 * n ^ 2 * X + n * X := by
    have h1 : sumM ≤ ∑ ℓ, (((W.D ℓ).grps.card : ℝ) + n * (W.C.fpos ℓ 0 - W.C.fpos ℓ W.C.T) +
        2 * (W.C.L 0 - W.C.L W.C.T) + X) := sum_le_sum fun ℓ _ => (W.D ℓ).sum_logM
    have h2 : ∑ ℓ, (((W.D ℓ).grps.card : ℝ) + n * (W.C.fpos ℓ 0 - W.C.fpos ℓ W.C.T) +
        2 * (W.C.L 0 - W.C.L W.C.T) + X) = g + n * (W.C.L 0 - W.C.L W.C.T) +
        n * (2 * (W.C.L 0 - W.C.L W.C.T)) + n * X := by
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, W.C.sum_fpos]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rfl
    rw [h2] at h1
    have h3 : n * (W.C.L 0 - W.C.L W.C.T) ≤ n * (n * X) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hq : sumq ≤ 3 * n ^ 2 * X + 2 * n := by
    have h1 : sumq ≤ ∑ ℓ, n * (Real.logb 2 ((W.B ℓ).Q W.C.T) - Real.logb 2 ((W.B ℓ).Q 0)) :=
      sum_le_sum fun ℓ _ => (W.B ℓ).sum_qG
    rw [← mul_sum] at h1
    have h2 : n * ∑ ℓ, (Real.logb 2 ((W.B ℓ).Q W.C.T) - Real.logb 2 ((W.B ℓ).Q 0)) ≤ n * (2 * W.E + n * X) :=
      mul_le_mul_of_nonneg_left W.Q_le (by linarith)
    have : n * W.E ≤ n * (n * X + 1) := mul_le_mul_of_nonneg_left hE (by linarith)
    nlinarith
  have hs : s ≤ 4 * n ^ 2 * (X + 1) := by
    have h1 : s ≤ ∑ ℓ, (((W.D ℓ).grps.card : ℝ) + n * (W.S ℓ).Ex.card) := by
      refine sum_le_sum fun ℓ _ => ?_
      have := (W.D ℓ).sum_segs (W.S ℓ).Ex
      have : (∑ G ∈ (W.D ℓ).grps, (((W.D ℓ).segs (W.S ℓ).Ex G).card : ℝ)) ≤
          ((W.D ℓ).grps.card + Fintype.card ι * (W.S ℓ).Ex.card : ℕ) := by exact_mod_cast this
      push_cast at this; exact this
    rw [sum_add_distrib, ← mul_sum] at h1
    have hgd : ∑ ℓ, ((W.D ℓ).grps.card : ℝ) = g := rfl
    rw [hgd] at h1
    have h2 : n * ∑ ℓ, ((W.S ℓ).Ex.card : ℝ) ≤ n * (2 * W.E) := mul_le_mul_of_nonneg_left W.Ex_le (by linarith)
    have : g ≤ n * W.E + n := W.ng_le
    have : n * W.E ≤ n * (n * X + 1) := mul_le_mul_of_nonneg_left hE (by linarith)
    nlinarith
  -- per position, then summed
  have hpos : ∑ ℓ, ((W.D ℓ).Rs.card : ℝ) ≤ (10 * n + 10) * s + 300000 * n * (g + sumM + sumq) := by
    have h := sum_le_sum fun ℓ (_ : ℓ ∈ univ) => resets_pos (W.B ℓ)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib] at h
    exact h
  have hs0 : 0 ≤ s := sum_nonneg fun ℓ _ => sum_nonneg fun G _ => Nat.cast_nonneg _
  have hbad : (10 * n + 10) * s ≤ 20 * n * s := by nlinarith
  have hgl : g ≤ n ^ 2 * X + 2 * n := by
    have : g ≤ n * W.E + n := W.ng_le
    have : n * W.E ≤ n * (n * X + 1) := mul_le_mul_of_nonneg_left hE (by linarith)
    nlinarith
  have htot : g + sumM + sumq ≤ 10 * n ^ 2 * (X + 1) := by nlinarith
  have hX1 : 0 ≤ X + 1 := by linarith
  have h1 : 300000 * n * (g + sumM + sumq) ≤ 3000000 * n ^ 3 * (X + 1) := by
    calc 300000 * n * (g + sumM + sumq) ≤ 300000 * n * (10 * n ^ 2 * (X + 1)) := by gcongr
      _ = 3000000 * n ^ 3 * (X + 1) := by ring
  have h2 : 20 * n * s ≤ 80 * n ^ 3 * (X + 1) := by
    calc 20 * n * s ≤ 20 * n * (4 * n ^ 2 * (X + 1)) := by gcongr
      _ = 80 * n ^ 3 * (X + 1) := by ring
  have : (0 : ℝ) ≤ n ^ 3 * (X + 1) := by positivity
  linarith

end RunDataN

end QuiverMutation.LinN
