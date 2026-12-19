import QuiverMutation.Paper.Time.Num

/-!
# The simplicity test isolates a simple largest root (completeness side)

For `f = f_U` (`U` unitriangular, off-diagonal entries at most `β`): the coefficients satisfy
`‖f‖₁ ≤ n!(2β)ⁿ` (`norm1_fU_le`, from the majorant `n!(β + βX)ⁿ`), so `|f'(z)| ≤ 𝓗` for every complex root `z`
and `f'` is `𝓗`-Lipschitz on `[-D, D]`. With Lemma 6.2(b) this gives `|f'(ρ)| ≥ 𝓗^{1-n}` at a simple root, and the
mean value theorem keeps every other root at distance more than the bisection width (`sep_multiple`).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

lemma maj_pencilP {U : Mat n} {β : ℕ} (hβ : ∀ i j, |U i j| ≤ β) (i j : Fin n) :
    LinAlg.Maj (((Polynomial.C : ℤ →+* ℤ[X]).mapMatrix U + (X : ℤ[X]) • (Polynomial.C : ℤ →+* ℤ[X]).mapMatrix Uᵀ) i j)
      (C (β : ℤ) + C (β : ℤ) * X) := by
  intro k
  simp only [add_apply, RingHom.mapMatrix_apply, map_apply, smul_apply, transpose_apply, smul_eq_mul,
    coeff_add, coeff_C, coeff_C_mul, coeff_X]
  rcases k with _ | _ | k <;> simp [hβ, coeff_X]

/-- The off-diagonal bound extends to all entries for unitriangular `U` and `β ≥ 1`. -/
lemma abs_le_of_unitri {U : Mat n} (hU : IsUnitri U) {β : ℕ} (hβ1 : 1 ≤ β) (hβ : ∀ i j, i ≠ j → |U i j| ≤ β)
    (i j : Fin n) : |U i j| ≤ β := by
  by_cases h : i = j
  · subst h; rw [hU.diag]; simpa using hβ1
  · exact hβ i j h

/-- The majorant of `f_U`. -/
lemma maj_fU {U : Mat n} (hU : IsUnitri U) {β : ℕ} (hβ1 : 1 ≤ β) (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) :
    LinAlg.Maj (fU U) (C (n.factorial : ℤ) * (C (β : ℤ) + C (β : ℤ) * X) ^ n) := by
  have := LinAlg.maj_det _ _ (maj_pencilP (abs_le_of_unitri hU hβ1 hβ))
  simpa [fU] using this

lemma natDegree_le_of_maj {p q : ℤ[X]} (h : LinAlg.Maj p q) : p.natDegree ≤ q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have := h N
  rw [coeff_eq_zero_of_natDegree_lt hN] at this
  exact abs_nonpos_iff.1 this

lemma natDegree_majFU_le (β : ℕ) : (C (n.factorial : ℤ) * (C (β : ℤ) + C (β : ℤ) * X) ^ n).natDegree ≤ n := by
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_pow_le).trans ?_
  have : (C (β : ℤ) + C (β : ℤ) * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  nlinarith

lemma norm1_le_of_maj {p q : ℤ[X]} (h : LinAlg.Maj p q) {N : ℕ} (hq : q.natDegree ≤ N) :
    Exact.norm1 p ≤ ((q.eval 1 : ℤ) : ℝ) := by
  have hp : p.natDegree ≤ N := (natDegree_le_of_maj h).trans hq
  unfold Exact.norm1
  rw [eval_eq_sum_range' (n := N + 1) (by omega)]
  push_cast
  calc ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|
      ≤ ∑ i ∈ Finset.range (N + 1), |(p.coeff i : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun _ _ _ => abs_nonneg _
    _ ≤ ∑ i ∈ Finset.range (N + 1), (q.coeff i : ℝ) * 1 ^ i := Finset.sum_le_sum fun i _ => by
        rw [one_pow, mul_one, ← Int.cast_abs]; exact_mod_cast h i

/-- **`‖f_U‖₁ ≤ n!(2β)ⁿ`.** -/
theorem norm1_fU_le {U : Mat n} (hU : IsUnitri U) {β : ℕ} (hβ1 : 1 ≤ β) (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) :
    Exact.norm1 (fU U) ≤ n.factorial * (2 * β) ^ n := by
  refine (norm1_le_of_maj (maj_fU hU hβ1 hβ) (natDegree_majFU_le β)).trans (le_of_eq ?_)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  push_cast; ring

lemma natDegree_fU_le {U : Mat n} (hU : IsUnitri U) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) : (fU U).natDegree ≤ n :=
  (natDegree_le_of_maj (maj_fU hU hβ1 hβ)).trans (natDegree_majFU_le β)

/-- `‖G'‖₁ ≤ deg G · ‖G‖₁`. -/
lemma norm1_derivative_le (G : ℤ[X]) : Exact.norm1 (derivative G) ≤ G.natDegree * Exact.norm1 G := by
  unfold Exact.norm1
  set N := G.natDegree
  have hd : (derivative G).natDegree ≤ N - 1 := natDegree_derivative_le G
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · have : derivative G = 0 := derivative_of_natDegree_zero h0
    rw [this]; simp [h0]
  calc ∑ i ∈ Finset.range ((derivative G).natDegree + 1), |((derivative G).coeff i : ℝ)|
      ≤ ∑ i ∈ Finset.range N, |((derivative G).coeff i : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun _ _ _ => abs_nonneg _
    _ ≤ ∑ i ∈ Finset.range N, (N : ℝ) * |(G.coeff (i + 1) : ℝ)| := Finset.sum_le_sum fun i hi => by
        rw [coeff_derivative]; push_cast
        rw [abs_mul]
        have : |((i : ℝ) + 1)| ≤ N := by
          rw [abs_of_pos (by positivity)]
          simp at hi; exact_mod_cast hi
        nlinarith [abs_nonneg (G.coeff (i + 1) : ℝ)]
    _ = N * ∑ i ∈ Finset.range N, |(G.coeff (i + 1) : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ N * ∑ i ∈ Finset.range (N + 1), |(G.coeff i : ℝ)| := by
        gcongr
        rw [Finset.sum_range_succ']
        linarith [abs_nonneg (G.coeff 0 : ℝ)]

/-- The size inequality `n² · n!(2β)ⁿ · Dⁿ ≤ 𝓗`. -/
lemma fprime_bound_le {n β : ℕ} (hn : 2 ≤ n) (hβ : 1 ≤ β) :
    (n : ℝ) ^ 2 * (n.factorial * (2 * β) ^ n) * (Dn n β : ℝ) ^ n ≤ Hn n β := by
  have hD := Dn_ge n β (by omega)
  set K : ℝ := (n : ℝ)
  set D : ℝ := (Dn n β : ℝ)
  have hK : 1 ≤ K := by simp only [K]; exact_mod_cast (by omega : 1 ≤ n)
  have hb : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  have hD2 : 2 ≤ D := by linarith
  have hKD : 1 ≤ K * D := by nlinarith
  -- `n!(2β)ⁿ ≤ 2ⁿ (D - 1) ≤ Dⁿ · D`
  have h1 : ((n.factorial : ℕ) : ℝ) * (β : ℝ) ^ n ≤ D := by
    have : n.factorial * β ^ n ≤ n.factorial * (β + 2) ^ n := by gcongr; omega
    have : n.factorial * β ^ n < Dn n β := by unfold Dn; omega
    simp only [D]; exact_mod_cast this.le
  have h2 : (n.factorial : ℝ) * (2 * β) ^ n ≤ D ^ n * D := by
    rw [mul_pow, mul_comm (2 ^ n : ℝ), ← mul_assoc]
    have : (2 : ℝ) ^ n ≤ D ^ n := pow_le_pow_left₀ (by norm_num) hD2 n
    calc (n.factorial : ℝ) * (β : ℝ) ^ n * 2 ^ n ≤ D * D ^ n := mul_le_mul h1 this (by positivity) (by linarith)
      _ = D ^ n * D := by ring
  calc K ^ 2 * ((n.factorial : ℝ) * (2 * β) ^ n) * D ^ n ≤ K ^ 2 * (D ^ n * D) * D ^ n := by gcongr
    _ = K ^ 2 * D ^ (2 * n + 1) := by ring
    _ ≤ (K * D) ^ 2 * (K * D) ^ (2 * n + 1) := by
        gcongr
        · exact le_mul_of_one_le_right (by linarith) (by linarith)
        · exact le_mul_of_one_le_left (by linarith) hK
    _ = (K * D) ^ (2 * n + 3) := by rw [← pow_add]; ring_nf
    _ ≤ (K * D) ^ (2 * n ^ 2) := pow_mono' hKD (by nlinarith)
    _ = Hn n β := by rw [Hn_real]

/-- **`f'(ρ)` satisfies the hypothesis of Lemma 6.2(b).** -/
lemma isSmall_deriv {U : Mat n} (hU : IsUnitri U) (hn : 2 ≤ n) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) (ρ : ℝ) :
    IsSmallExpr (fU U) (Hn n β) ρ ((derivative (realP (fU U))).eval ρ) := by
  refine ⟨derivative (fU U), ?_, fun z hz => ?_⟩
  · rw [realP, derivative_map, eval_map, aeval_def, algebraMap_int_eq]
  · have hzD : ‖z‖ ≤ Dn n β := roots_le_D hU hβ hz
    have hD1 : (1 : ℝ) ≤ Dn n β := by have := two_le_Dn n β; exact_mod_cast (by omega : 1 ≤ Dn n β)
    have h1 := Exact.norm_aeval_le (derivative (fU U)) hD1 hzD
    rw [eval_map, ← aeval_def] at h1
    refine h1.trans ?_
    have hdeg : (derivative (fU U)).natDegree ≤ n :=
      (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (natDegree_fU_le hU hβ1 hβ))
    have hn1 := norm1_derivative_le (fU U)
    have hn2 := norm1_fU_le hU hβ1 hβ
    have hdegF : ((fU U).natDegree : ℝ) ≤ n := by exact_mod_cast natDegree_fU_le hU hβ1 hβ
    have hN0 : 0 ≤ Exact.norm1 (fU U) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hN1 : 0 ≤ Exact.norm1 (derivative (fU U)) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc Exact.norm1 (derivative (fU U)) * (Dn n β : ℝ) ^ (derivative (fU U)).natDegree
        ≤ ((n : ℝ) * (n.factorial * (2 * β) ^ n)) * (Dn n β : ℝ) ^ n :=
          mul_le_mul (hn1.trans (mul_le_mul hdegF hn2 hN0 (by positivity))) (pow_mono' hD1 hdeg)
            (by positivity) (by positivity)
      _ ≤ (n : ℝ) ^ 2 * (n.factorial * (2 * β) ^ n) * (Dn n β : ℝ) ^ n := by
          have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
            nlinarith
          gcongr
      _ ≤ Hn n β := fprime_bound_le hn hβ1

/-- **`f'` is `𝓗`-Lipschitz on `[-D, D]`.** -/
lemma deriv_lip {U : Mat n} (hU : IsUnitri U) (hn : 2 ≤ n) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) {a t : ℝ} (ha : |a| ≤ Dn n β) (ht : |t| ≤ Dn n β) :
    |(derivative (realP (fU U))).eval a - (derivative (realP (fU U))).eval t| ≤ (Hn n β : ℝ) * |a - t| := by
  have hD1 : (1 : ℝ) ≤ Dn n β := by have := two_le_Dn n β; exact_mod_cast (by omega : 1 ≤ Dn n β)
  have h1 := Exact.eval_sub_le (derivative (fU U)) hD1 ha ht
  have e : ∀ x : ℝ, (derivative (realP (fU U))).eval x = aeval x (derivative (fU U)) := fun x => by
    rw [realP, derivative_map, eval_map, aeval_def, algebraMap_int_eq]
  rw [e, e]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hdeg : (derivative (fU U)).natDegree ≤ n :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (natDegree_fU_le hU hβ1 hβ))
  have hn1 := norm1_derivative_le (fU U)
  have hn2 := norm1_fU_le hU hβ1 hβ
  have hdegF : ((fU U).natDegree : ℝ) ≤ n := by exact_mod_cast natDegree_fU_le hU hβ1 hβ
  have hN0 : 0 ≤ Exact.norm1 (fU U) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdeg' : ((derivative (fU U)).natDegree : ℝ) ≤ n := by exact_mod_cast hdeg
  calc ((derivative (fU U)).natDegree : ℝ) * Exact.norm1 (derivative (fU U)) *
        (Dn n β : ℝ) ^ (derivative (fU U)).natDegree
      ≤ (n : ℝ) * ((n : ℝ) * (n.factorial * (2 * β) ^ n)) * (Dn n β : ℝ) ^ n := by
        have hN1 : 0 ≤ Exact.norm1 (derivative (fU U)) := Finset.sum_nonneg fun _ _ => abs_nonneg _
        exact mul_le_mul (mul_le_mul hdeg' (hn1.trans (mul_le_mul hdegF hn2 hN0 (by positivity))) hN1
          (by positivity)) (pow_mono' hD1 hdeg) (by positivity) (by positivity)
    _ = (n : ℝ) ^ 2 * (n.factorial * (2 * β) ^ n) * (Dn n β : ℝ) ^ n := by ring
    _ ≤ Hn n β := fprime_bound_le hn hβ1

/-- **Separation**: a simple largest root `ρ > 1` of `f_U` has no multiple root within the bisection width below
it. -/
theorem sep_multiple {U : Mat n} (hU : IsUnitri U) (hn : 2 ≤ n) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) (hρD : ρ ≤ Dn n β)
    (h1 : (Hn n β : ℝ) ^ (1 - (n : ℤ)) ≤ ρ - 1) (hsimple : (derivative (realP (fU U))).eval ρ ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 2 / 2 ^ (gridP n β)) :
    ∀ y, (realP (fU U)).eval y = 0 → (derivative (realP (fU U))).eval y = 0 → y ≤ ρ - δ := by
  intro y hy hdy
  by_contra hlt
  push Not at hlt
  have hH := two_le_Hn (β := β) hn
  have hH0 : (0 : ℝ) < Hn n β := by linarith
  have hgap := margin_gap (β := β) hn
  have hsmall := small_of_lip (β := β) hn (L := (Hn n β : ℝ))
    (by nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ Hn n β by linarith) (show 1 ≤ 3 by norm_num)]) hδ0 hδ
  have hpos : (0 : ℝ) < (Hn n β : ℝ) ^ (1 - (n : ℤ)) := zpow_pos hH0 _
  have hyρ : y ≤ ρ := hρ.2 y hy
  have hne : y ≠ ρ := fun e => hsimple (e ▸ hdy)
  have hyρ' : y < ρ := lt_of_le_of_ne hyρ hne
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope (fun x => (realP (fU U)).eval x) hyρ'
    (realP (fU U)).continuousOn (realP (fU U)).differentiableOn
  rw [Polynomial.deriv, hρ.1.eq_zero, hy, sub_zero, zero_div] at hξd
  have hmargin := lemma_6_2_b hU hρ.1 hsimple (isSmall_deriv hU hn hβ1 hβ ρ)
  have hδ' : δ < (Hn n β : ℝ) ^ (1 - (n : ℤ)) / 2 := by
    have : (Hn n β : ℝ) * δ ≤ ((Hn n β : ℝ) ^ (4 * n + 5))⁻¹ := hsmall
    nlinarith
  have hξ0 : 0 ≤ ξ := by linarith [hξ.1]
  have hlip := deriv_lip hU hn hβ1 hβ (a := ρ) (t := ξ) (by rw [abs_of_nonneg (by linarith)]; exact hρD)
    (by rw [abs_of_nonneg hξ0]; linarith [hξ.2])
  rw [hξd, sub_zero] at hlip
  have hρξ : |ρ - ξ| ≤ δ := by rw [abs_of_pos (by linarith [hξ.2])]; linarith [hξ.1]
  have : |(derivative (realP (fU U))).eval ρ| ≤ (Hn n β : ℝ) * δ :=
    hlip.trans (mul_le_mul_of_nonneg_left hρξ hH0.le)
  linarith

end QuiverMutation.Paper
