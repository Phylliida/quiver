import QuiverMutation.Positivity.RayU

/-!
# The pentagon identity

For `B ∈ Mat 2` skew with `B 0 1 = 1` and `Ψ_v = exp{Li_v, ·}`:
`Ψ_{e₀} Ψ_{e₁} = Ψ_{e₁} Ψ_{e₀+e₁} Ψ_{e₀}` (`pentagon`), verified on `U_m = Φ_m(1)` through
`log U_m(ΦΨ) = log U_m(Φ) + Φ_0(log U_m(Ψ))`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ} {B : Mat n}

lemma gzero_one {S : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B S Φ) : Φ 0 1 = 1 := by
  have e := h.mult 0 0 1 1
  rw [add_zero, one_mul] at e
  have hu := isUnit_of_coeff_zero_one (h.coeff_one_zero 0)
  exact hu.mul_left_cancel (by rw [mul_one]; exact e.symm)

lemma gapply_eq_mul {S : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B S Φ) (m : Wt n) (F : PS n) :
    Φ m F = Φ m 1 * Φ 0 F := by
  have := h.mult m 0 1 F; rwa [add_zero, one_mul] at this

lemma gzero_ym {S : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B S Φ) (b : Fin n →₀ ℕ) :
    Φ 0 (ym b) = ym b * Φ (bsh B b) 1 := by
  have := h.tfix 0 b 1; rwa [mul_one, zero_add] at this

lemma glogS_zero {S : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B S Φ) {U : PS n}
    (hU : DegGe tdeg 1 (U - 1)) : logS (Φ 0 U) = Φ 0 (logS U) :=
  logS_map (h.cont 0) (fun F G => by have := h.mult 0 0 F G; rwa [add_zero] at this) (gzero_one h) hU

lemma gdegGe_zero_apply {S : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B S Φ) {U : PS n}
    (hU : DegGe tdeg 1 (U - 1)) : DegGe tdeg 1 (Φ 0 U - 1) := by
  have : Φ 0 U - 1 = Φ 0 (U - 1) := by rw [map_sub, gzero_one h]
  rw [this]; exact h.cont 0 _ _ hU

/-- `log U_m(ΦΨ) = log U_m(Φ) + Φ_0(log U_m(Ψ))`. -/
lemma logS_mul_units {Φ Ψ : (OpFam n)ˣ} (hΦ : Φ ∈ G B (Sall n) AddClosed.sall)
    (hΨ : Ψ ∈ G B (Sall n) AddClosed.sall) (m : Wt n) :
    logS ((Φ * Ψ).val m 1) = logS (Φ.val m 1) + Φ.val 0 (logS (Ψ.val m 1)) := by
  have hΦ' : IsGElt B (Sall n) Φ.val := hΦ
  have hΨ' : IsGElt B (Sall n) Ψ.val := hΨ
  have hS1 : ∀ a ∈ Sall n, 1 ≤ tdeg a := fun a ha => one_le_tdeg ha
  have hU := hΦ'.degGe_U hS1 m
  have hV := hΨ'.degGe_U hS1 m
  rw [units_mul_val_apply, gapply_eq_mul hΦ', logS_mul hU (gdegGe_zero_apply hΦ' hV), glogS_zero hΦ' hV]

lemma pair_bsh (B : Mat n) (b v : Fin n →₀ ℕ) : pair (bsh B b) v = om B v b := by
  simp only [pair, bsh, om, Matrix.mulVec, dotProduct, toL]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma pair_eb (m : Wt n) (i : Fin n) : pair m (eb i) = m i := by
  classical
  simp [pair, eb, Finsupp.single_apply]

lemma om_eb (B : Mat n) (i j : Fin n) : om B (eb i) (eb j) = B i j := by
  classical
  simp [om, eb, Finsupp.single_apply]

/-! ### `exp`/`log` of `1 + X` -/

lemma expS_zero' : expS (0 : PS n) = 1 := by
  classical
  ext c
  rw [expS, coeff_dsum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; rw [zero_pow hk, smul_zero, map_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

lemma degGe_ym {b : Fin n →₀ ℕ} (hb : b ≠ 0) : DegGe tdeg 1 (ym b : PS n) := by
  intro a ha
  rw [ym, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h; exact one_le_tdeg hb
  · exact absurd rfl ha

lemma expS_logS_one_add {X : PS n} (hX : DegGe tdeg 1 X) : expS (logS (1 + X)) = 1 + X :=
  expS_logS (by rwa [add_sub_cancel_left])

lemma one_add_mul_expS_neg {X : PS n} (hX : DegGe tdeg 1 X) : (1 + X) * expS (-logS (1 + X)) = 1 := by
  have h1 : expS (logS (1 + X)) * expS (-logS (1 + X)) = 1 := by
    rw [expS_add (degGe_logS _) (degGe_logS _).neg, add_neg_cancel, expS_zero']
  rwa [expS_logS_one_add hX] at h1

lemma one_add_mul_expS_neg' {X A : PS n} (hX : DegGe tdeg 1 X) :
    1 + A * expS (-logS (1 + X)) = (1 + A + X) * expS (-logS (1 + X)) := by
  linear_combination (-1 : PS n) * one_add_mul_expS_neg hX

lemma logS_mul_expS_neg {X C : PS n} (hX : DegGe tdeg 1 X) (hC : DegGe tdeg 1 (C - 1)) :
    logS (C * expS (-logS (1 + X))) = logS C - logS (1 + X) := by
  rw [logS_mul hC (degGe_expS_sub (degGe_logS _).neg), logS_expS (degGe_logS _).neg, sub_eq_add_neg]

lemma degGe_one_add_sub {X : PS n} (hX : DegGe tdeg 1 X) : DegGe tdeg 1 ((1 + X) - 1) := by
  rwa [add_sub_cancel_left]

/-! ### The rank-2 computation -/

section Rank2

variable {B : Mat 2} (hB : IsSkew B)

lemma psi0_one_add {v : Fin 2 →₀ ℕ} (hv : v ≠ 0) (b : Fin 2 →₀ ℕ) :
    (liU hB v 1).val 0 (1 + ym b) = 1 + ym b * expS (((om B v b : ℤ) : ℚ) • logS (1 + ym v)) := by
  have h : IsGElt B (Sall 2) (liU hB v 1).val := liU_mem hB v 1
  rw [map_add, gzero_one h, gzero_ym h, liU_one hB hv, pair_bsh, one_mul]

lemma psi0_one_add₂ {v : Fin 2 →₀ ℕ} (hv : v ≠ 0) (a b : Fin 2 →₀ ℕ) :
    (liU hB v 1).val 0 (1 + ym a + ym b) = 1 + ym a * expS (((om B v a : ℤ) : ℚ) • logS (1 + ym v)) +
      ym b * expS (((om B v b : ℤ) : ℚ) • logS (1 + ym v)) := by
  have h : IsGElt B (Sall 2) (liU hB v 1).val := liU_mem hB v 1
  rw [map_add, map_add, gzero_one h, gzero_ym h, gzero_ym h, liU_one hB hv, liU_one hB hv, pair_bsh,
    pair_bsh, one_mul, one_mul]

variable (h01 : B 0 1 = 1)

include hB h01 in
lemma B_vals : B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 1 0 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := hB 0 0; linarith
  · have := hB 1 1; linarith
  · have := hB 0 1; rw [h01] at this; exact this

include h01 in
/-- **The pentagon identity.** -/
theorem pentagon :
    liU hB (eb 0) 1 * liU hB (eb 1) 1 = liU hB (eb 1) 1 * liU hB (eb 0 + eb 1) 1 * liU hB (eb 0) 1 := by
  obtain ⟨b00, b11, b10⟩ := B_vals hB h01
  have m0 := liU_mem hB (eb 0) 1
  have m1 := liU_mem hB (eb 1) 1
  have m01 := liU_mem hB (eb 0 + eb 1) 1
  have g0 : IsGElt B (Sall 2) (liU hB (eb 0) 1).val := m0
  have g1 : IsGElt B (Sall 2) (liU hB (eb 1) 1).val := m1
  have g01 : IsGElt B (Sall 2) (liU hB (eb 0 + eb 1) 1).val := m01
  have he0 : (eb 0 : Fin 2 →₀ ℕ) ≠ 0 := eb_ne_zero 0
  have he1 : (eb 1 : Fin 2 →₀ ℕ) ≠ 0 := eb_ne_zero 1
  have he01 : (eb 0 + eb 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun x => x 0) h; simp [eb] at this
  have d0 := degGe_ym (n := 2) he0
  have d1 := degGe_ym (n := 2) he1
  have d01 := degGe_ym (n := 2) he01
  have hy01 : (ym (eb 0 + eb 1) : PS 2) = ym (eb 0) * ym (eb 1) := (ym_mul_ym _ _).symm
  have om01 : ((om B (eb 0) (eb 1) : ℤ) : ℚ) = 1 := by rw [om_eb, h01]; simp
  have om_s0 : ((om B (eb 0 + eb 1) (eb 0) : ℤ) : ℚ) = -1 := by
    rw [om_add_left, om_eb, om_eb, b00, b10]; simp
  have om_1s : ((om B (eb 1) (eb 0 + eb 1) : ℤ) : ℚ) = -1 := by
    rw [om_add_right, om_eb, om_eb, b10, b11]; simp
  have om10 : ((om B (eb 1) (eb 0) : ℤ) : ℚ) = -1 := by rw [om_eb, b10]; simp
  -- the four evaluations
  have c1 : (liU hB (eb 0) 1).val 0 (logS (1 + ym (eb 1))) = logS (1 + ym (eb 1) + ym (eb 0 + eb 1)) := by
    rw [← glogS_zero g0 (degGe_one_add_sub d1), psi0_one_add hB he0, om01, one_smul,
      expS_logS_one_add d0, hy01]
    congr 1; ring
  have c2 : (liU hB (eb 0 + eb 1) 1).val 0 (logS (1 + ym (eb 0))) =
      logS (1 + ym (eb 0) + ym (eb 0 + eb 1)) - logS (1 + ym (eb 0 + eb 1)) := by
    rw [← glogS_zero g01 (degGe_one_add_sub d0), psi0_one_add hB he01, om_s0, neg_one_smul,
      one_add_mul_expS_neg' d01, logS_mul_expS_neg d01]
    rw [add_assoc, add_sub_cancel_left]; exact d0.add d01
  have c3 : (liU hB (eb 1) 1).val 0 (logS (1 + ym (eb 0 + eb 1))) =
      logS (1 + ym (eb 1) + ym (eb 0 + eb 1)) - logS (1 + ym (eb 1)) := by
    rw [← glogS_zero g1 (degGe_one_add_sub d01), psi0_one_add hB he1, om_1s, neg_one_smul,
      one_add_mul_expS_neg' d1, logS_mul_expS_neg d1]
    · congr 2; ring
    · rw [add_assoc, add_sub_cancel_left]; exact d01.add d1
  have c4 : (liU hB (eb 1) 1).val 0 (logS (1 + ym (eb 0) + ym (eb 0 + eb 1))) = logS (1 + ym (eb 0)) := by
    rw [← glogS_zero g1 (by rw [add_assoc, add_sub_cancel_left]; exact d0.add d01), psi0_one_add₂ hB he1,
      om10, om_1s, neg_one_smul]
    congr 1
    have := one_add_mul_expS_neg d1
    rw [hy01]
    linear_combination (ym (eb 0) : PS 2) * this
  apply Units.ext
  refine IsGElt.ext ((G _ _ _).mul_mem m0 m1) ((G _ _ _).mul_mem ((G _ _ _).mul_mem m1 m01) m0) fun m => ?_
  have hS1 : ∀ a ∈ Sall 2, 1 ≤ tdeg a := fun a ha => one_le_tdeg ha
  refine logS_inj ((show IsGElt _ _ _ from (G _ _ _).mul_mem m0 m1).degGe_U hS1 m)
    ((show IsGElt _ _ _ from (G _ _ _).mul_mem ((G _ _ _).mul_mem m1 m01) m0).degGe_U hS1 m) ?_
  rw [logS_mul_units m0 m1, mul_assoc, logS_mul_units m1 ((G _ _ _).mul_mem m01 m0), logS_mul_units m01 m0,
    logS_liU hB he0, logS_liU hB he1, logS_liU hB he01, map_smul, map_add, map_smul, map_smul, c1, c2]
  simp only [map_smul, map_sub]
  rw [c3, c4, pair_add_right, pair_eb, pair_eb]
  push_cast
  module


end Rank2

end QuiverMutation.Positivity
