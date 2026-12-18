import QuiverMutation.Paper.Heights.Thm63Final
import QuiverMutation.Paper.Cert.Example
import QuiverMutation.Paper.Spectral.Example35

namespace QuiverMutation.Paper

open Matrix Polynomial

lemma sq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)

/-- For a `3 × 3` unitriangular `U`, `K(U)₁₁ = -adj(U + ρUᵀ)₁₁` (the first column of `U` is `e₁`). -/
lemma KU_00_three {U : Mat 3} (hU : IsUnitri U) (ρ : ℝ) :
    KU U ρ 0 0 = -(pen U ρ 1 1 * pen U ρ 2 2 - pen U ρ 1 2 * pen U ρ 2 1) := by
  have h10 : toReal U 1 0 = 0 := by simp [toReal, hU.lower 1 0 (by decide)]
  have h20 : toReal U 2 0 = 0 := by simp [toReal, hU.lower 2 0 (by decide)]
  have h00 : toReal U 0 0 = 1 := by simp [toReal, hU.diag 0]
  rw [KU, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h00]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, neg_apply, transpose_apply, h10, h20, h00,
    adjugate_fin_three, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    head_cons]
  ring

end QuiverMutation.Paper

namespace QuiverMutation.Paper

open Matrix Polynomial

/-- A Paper frame `(companion Q, L)` gives the §6 setting. -/
lemma setting6_of_isFrame {n : ℕ} {U Q L : Mat n} (hU : IsUnitri U) (hS : Standing Q)
    (h : IsFrame U (companion Q) L) : Setting6 U Q L :=
  ⟨hU, hS, ⟨h.2.1.symm, fun k => by
    rw [cartan_eq_companion_add hS.skew hS.up, ← col_eq_mulVec]; exact h.2.2 k⟩⟩

lemma E3_eq_companion : E3 = companion chainQ := by rw [chainQ_companion]; rfl

/-- The §6 setting for `U_m` with the frame `(E, L_m)` of Example 2.8 (`m ≥ 0`). -/
lemma setting6_Um (m : ℕ) : Setting6 (Um m) chainQ (Lm m) :=
  setting6_of_isFrame (Um_isUnitri m) chainQ_standing (E3_eq_companion ▸ Lm_frame m)

lemma rho_largest_Um (m : ℕ) : IsLargestRealRoot (fU (Um m)) ex35ρ := by
  rw [eq_3_1_frame (Um_isUnitri m) (setting6_Um m).frame]; exact ex35_perron.largest

lemma aLm_zero (m : ℕ) : (rowA chainQ ex35η ᵥ* toReal (Lm m)) 0 = -1 := by
  rw [ex35_rowA]; simp [vecMul, dotProduct, Fin.sum_univ_three, Lm, toReal]

lemma bLm_zero (m : ℕ) : (rowB chainQ ex35ξ ᵥ* toReal (Lm m)) 0 = -1 := by
  rw [ex35_rowB]; simp [vecMul, dotProduct, Fin.sum_univ_three, Lm, toReal]

lemma ex35ρ_eq : ex35ρ = 3 + 2 * √2 := rfl

lemma pen_apply {n : ℕ} (U : Mat n) (ρ : ℝ) (i j : Fin n) : pen U ρ i j = (U i j : ℝ) + ρ * (U j i : ℝ) := by
  simp [pen, toReal]

/-- `K(U_m)₁₁ = -4ρ`. -/
lemma KUm_00 (m : ℤ) : KU (Um m) ex35ρ 0 0 = -4 * ex35ρ := by
  rw [KU_00_three (Um_isUnitri m), pen_apply, pen_apply, pen_apply, pen_apply]
  have e11 : Um m 1 1 = 1 := by simp [Um]
  have e22 : Um m 2 2 = 1 := by simp [Um]
  have e12 : Um m 1 2 = -2 := by simp [Um]
  have e21 : Um m 2 1 = 0 := by simp [Um]
  rw [e11, e22, e12, e21, ex35ρ_eq]
  push_cast
  ring_nf
  rw [sq2]
  ring

/-- The residue `α` of the proof of Lemma 6.1 is `4ρ` for `U_m`. -/
lemma alpha_Um (m : ℕ) : Plane.residue (ex35_perron.toSD (setting6_Um m).stand) = 4 * ex35ρ := by
  have h := KU_formula (setting6_Um m) ex35_perron 0 0
  rw [KUm_00, aLm_zero, bLm_zero] at h
  linarith

lemma xRow_Um (m : ℕ) : xRow (Um m) ex35ρ = (4 * ex35ρ) • (rowA chainQ ex35η ᵥ* toReal (Lm m)) := by
  have h := (rows_explicit (setting6_Um m) ex35_perron).1
  rw [alpha_Um m, bLm_zero] at h
  rw [h]; congr 1; ring

lemma yRow_Um (m : ℕ) : yRow (Um m) ex35ρ = (4 * ex35ρ) • (rowB chainQ ex35ξ ᵥ* toReal (Lm m)) := by
  have h := (rows_explicit (setting6_Um m) ex35_perron).2
  rw [alpha_Um m, bLm_zero, aLm_zero] at h
  rw [h]; congr 1; norm_num

lemma Lm_mul_Wm_real (m : ℤ) : toReal (Lm m) * toReal (Wm m) = 1 := by
  rw [← toReal_mul, Lm_mul_Wm, toReal_one]

lemma ex35ρ_gt : 5 < ex35ρ := by rw [ex35ρ_eq]; linarith [sqrt2_gt]

lemma one_lt_ex35ρ : 1 < ex35ρ := by linarith [ex35ρ_gt]

/-- The walls in the variable `t` (for `q = 1`): the integer powers of `ρ`. -/
lemma walls_t_Um : {t : ℝ | IsWall chainQ ex35η ex35ξ (t * 1)} = {t | ∃ k : ℤ, t = ex35ρ ^ k} := by
  ext t
  have := congrArg (fun s : Set ℝ => t ∈ s) ex35_walls
  simpa using this

/-- The only wall in `(1, ρ²)` is `ρ`. -/
lemma walls_t_Um_window :
    {t : ℝ | 1 < t ∧ t < ex35ρ ^ 2 ∧ IsWall chainQ ex35η ex35ξ (t * 1)} = {ex35ρ} := by
  have hρ := one_lt_ex35ρ
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, hw⟩
    have : t ∈ {t : ℝ | IsWall chainQ ex35η ex35ξ (t * 1)} := hw
    rw [walls_t_Um] at this
    obtain ⟨k, rfl⟩ := this
    have hk1 : 0 < k := by
      rw [← zpow_zero ex35ρ] at h1
      exact (zpow_lt_zpow_iff_right₀ hρ).1 h1
    have hk2 : k < 2 := by
      rw [show ex35ρ ^ 2 = ex35ρ ^ (2 : ℤ) by norm_cast] at h2
      exact (zpow_lt_zpow_iff_right₀ hρ).1 h2
    have : k = 1 := by omega
    rw [this, zpow_one]
  · rintro rfl
    refine ⟨hρ, by nlinarith, ?_⟩
    have : ex35ρ ∈ {t : ℝ | IsWall chainQ ex35η ex35ξ (t * 1)} := by
      rw [walls_t_Um]; exact ⟨1, by rw [zpow_one]⟩
    exact this

end QuiverMutation.Paper

namespace QuiverMutation.Paper

open Matrix Polynomial

lemma adm_small (n β : ℕ) : (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β) ≤ 1 / 4 := by
  have h1 : (Hn n β : ℝ) ^ (-(n : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by exact_mod_cast one_le_Hn n β) (by omega)
  have hD : (2 : ℝ) ≤ Dn n β := by exact_mod_cast two_le_Dn n β
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma ex35ρ_lt : ex35ρ < 6 := by rw [ex35ρ_eq]; linarith [sqrt2_lt]

/-- The trial intervals for `U_m` (`n = 3`): `ρ` lies in the first one, and the intervals `j = 2, 3, 4` contain no
wall in the variable `t`. -/
lemma trial_Um (m : ℕ) {β : ℕ} (hβ : ∀ i j, i ≠ j → |Um m i j| ≤ β) {ρh : ℚ} (hρh : (ρh : ℝ) ≤ ex35ρ)
    (hρh' : ex35ρ - ρh ≤ (Hn 3 β : ℝ) ^ (-(3 : ℤ)) / (2 * Dn 3 β)) :
    ex35ρ ∈ Set.Ioo ((tj 3 ρh 1 : ℝ) - dhat 3 ρh) ((tj 3 ρh 1 : ℝ) + dhat 3 ρh) ∧
    ∀ j, 2 ≤ j → j ≤ 4 → ∀ t ∈ Set.Ioo ((tj 3 ρh j : ℝ) - dhat 3 ρh) ((tj 3 ρh j : ℝ) + dhat 3 ρh),
      ¬ IsWall chainQ ex35η ex35ξ (t * 1) := by
  have h6 := setting6_Um m
  have hρ := rho_largest_Um m
  have hsm := adm_small 3 β
  have hclose : ex35ρ - 1 / 4 ≤ ρh := by linarith
  have h5 := ex35ρ_gt
  have h6' := ex35ρ_lt
  have hd : (dhat 3 ρh : ℝ) = ((ρh : ℝ) ^ 2 - 1) / 8 := by rw [cast_dhat]; norm_num
  have h2d : ex35ρ < 1 + 2 * (dhat 3 ρh : ℝ) := by
    rw [hd]; nlinarith
  refine ⟨⟨by rw [cast_tj]; push_cast; linarith, by rw [cast_tj]; push_cast; linarith⟩, fun j hj2 hj4 t ht => ?_⟩
  have hsub := trial_sub h6 hβ hρ hρh hρh' j (by omega) (by omega) ht
  intro hw
  have hmem : t ∈ {t : ℝ | 1 < t ∧ t < ex35ρ ^ 2 ∧ IsWall chainQ ex35η ex35ξ (t * 1)} :=
    ⟨hsub.1, hsub.2, hw⟩
  rw [walls_t_Um_window] at hmem
  have ht1 := ht.1
  rw [cast_tj] at ht1
  have hj : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hdpos : 0 < (dhat 3 ρh : ℝ) := by rw [hd]; nlinarith
  rw [Set.mem_singleton_iff.1 hmem] at ht1
  nlinarith

/-- **Example 6.4 (ex:heights)**, for every `m` (in particular every `m ≥ 1`). For `Q_m` (companion `U_m`, frame
`(E, L_m)` of Example 2.8, eigenrows `a = (1, √2, -1)`, `b = (1, -√2, -1)` of Example 3.5, `ρ = 3 + 2√2`):
`K(U)₁₁ = -4ρ`; (6.2) holds with `κ = 4ρ` and `q = 1`, indeed `xW_m = 4ρa` and `yW_m = 4ρb`; the walls in the
variable `t` are the integer powers of `ρ`, and the only one in `(1, ρ²)` is `ρ`. For every admissible `ρ̂`
(`β` bounding the off-diagonal entries of `U_m`, `ρ̂ ≤ ρ` rational, `ρ - ρ̂ ≤ 𝓗^{-n}/(2D)`, `n = 3`), `ρ` lies in the
first trial interval, while the trial intervals `j = 2, 3, 4` contain no wall, so (proof of Theorem 6.3) for these
`j` every integer row `w_j` with `|w_j - 𝓜(x - t_j y)| ≤ 1` satisfies Hypothesis (H). -/
theorem ex_6_4 (m : ℕ) :
    KU (Um m) ex35ρ 0 0 = -4 * ex35ρ ∧
    (∀ t : ℝ, xRow (Um m) ex35ρ - t • yRow (Um m) ex35ρ =
      (4 * ex35ρ) • (rowA chainQ ex35η ᵥ* toReal (Lm m) - (t * 1) • (rowB chainQ ex35ξ ᵥ* toReal (Lm m)))) ∧
    rowA chainQ ex35η = ![1, √2, -1] ∧ rowB chainQ ex35ξ = ![1, -√2, -1] ∧
    xRow (Um m) ex35ρ ᵥ* toReal (Wm m) = (4 * ex35ρ) • ![1, √2, -1] ∧
    yRow (Um m) ex35ρ ᵥ* toReal (Wm m) = (4 * ex35ρ) • ![1, -√2, -1] ∧
    {t : ℝ | IsWall chainQ ex35η ex35ξ (t * 1)} = {t | ∃ k : ℤ, t = ex35ρ ^ k} ∧
    {t : ℝ | 1 < t ∧ t < ex35ρ ^ 2 ∧ IsWall chainQ ex35η ex35ξ (t * 1)} = {ex35ρ} ∧
    ∀ (β : ℕ), (∀ i j, i ≠ j → |Um m i j| ≤ β) → ∀ ρh : ℚ, (ρh : ℝ) ≤ ex35ρ →
      ex35ρ - ρh ≤ (Hn 3 β : ℝ) ^ (-(3 : ℤ)) / (2 * Dn 3 β) →
      ex35ρ ∈ Set.Ioo ((tj 3 ρh 1 : ℝ) - dhat 3 ρh) ((tj 3 ρh 1 : ℝ) + dhat 3 ρh) ∧
      (∀ j, 2 ≤ j → j ≤ 4 → ∀ t ∈ Set.Ioo ((tj 3 ρh j : ℝ) - dhat 3 ρh) ((tj 3 ρh j : ℝ) + dhat 3 ρh),
        ¬ IsWall chainQ ex35η ex35ξ (t * 1)) ∧
      (∀ j, 2 ≤ j → j ≤ 4 → ∀ w : Vec 3,
        (∀ i, |(w i : ℝ) - Mn 3 β * (xRow (Um m) ex35ρ i - tj 3 ρh j * yRow (Um m) ex35ρ i)| ≤ 1) →
        HypH (Um m) w) := by
  have hLW := Lm_mul_Wm_real m
  refine ⟨KUm_00 m, fun t => ?_, ex35_rowA, ex35_rowB, ?_, ?_, walls_t_Um, walls_t_Um_window,
    fun β hβ ρh hρh hρh' => ⟨(trial_Um m hβ hρh hρh').1, (trial_Um m hβ hρh hρh').2, ?_⟩⟩
  · rw [xRow_Um, yRow_Um, mul_one, smul_sub, smul_smul, smul_smul, mul_comm t]
  · rw [xRow_Um, smul_vecMul, vecMul_vecMul, hLW, vecMul_one, ex35_rowA]
  · rw [yRow_Um, smul_vecMul, vecMul_vecMul, hLW, vecMul_one, ex35_rowB]
  · intro j hj2 hj4 w hw
    have hq : |(rowA chainQ ex35η ᵥ* toReal (Lm m)) 0 / (rowB chainQ ex35ξ ᵥ* toReal (Lm m)) 0| = 1 := by
      rw [aLm_zero, bLm_zero]; norm_num
    refine hypH_of_free (setting6_Um m) hβ (rho_largest_Um m) hρh hρh' ex35_perron (j := j) (by omega)
      (by omega) (fun t ht => ?_) hw
    rw [hq]
    exact (trial_Um m hβ hρh hρh').2 j hj2 hj4 t ht

end QuiverMutation.Paper

namespace QuiverMutation.Paper

open Matrix Polynomial

lemma xRow_U2 : xRow (Um 2) ex35ρ = ![-12 - 8 * √2, -24 - 20 * √2, 20 + 16 * √2] := by
  have h := xRow_Um 2
  push_cast at h
  rw [h, ex35_rowA, ex35ρ_eq]
  ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_three, Lm, toReal] <;> ring_nf <;>
    rw [sq2] <;> ring

lemma yRow_U2 : yRow (Um 2) ex35ρ = ![-12 - 8 * √2, 72 + 52 * √2, -44 - 32 * √2] := by
  have h := yRow_Um 2
  push_cast at h
  rw [h, ex35_rowB, ex35ρ_eq]
  ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_three, Lm, toReal] <;> ring_nf <;>
    rw [sq2] <;> ring

/-- The four trial rows of Example 6.4 for `m = 2`. -/
def ex64w (j : ℕ) : Vec 3 :=
  if j = 1 then ![96, -798, 500] else if j = 2 then ![288, -1997, 1235]
  else if j = 3 then ![480, -3197, 1971] else ![673, -4397, 2707]

lemma Dn_three_ge (β : ℕ) : 49 ≤ Dn 3 β := by
  unfold Dn
  have : 8 ≤ (β + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (β + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  rw [show Nat.factorial 3 = 6 from rfl]
  omega

lemma adm_tiny_aux {H D : ℝ} (hH : 1000 ≤ H) (hD : 1 ≤ 2 * D) : H ^ (-(3 : ℤ)) / (2 * D) ≤ 1 / 1000000 := by
  have hH0 : 0 < H := by linarith
  have h1 : H ^ (-(3 : ℤ)) ≤ 1 / 1000000 := by
    rw [_root_.zpow_neg, zpow_ofNat, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
    have : (1000 : ℝ) ^ 3 ≤ H ^ 3 := pow_le_pow_left₀ (by norm_num) hH 3
    norm_num at this
    linarith
  exact (div_le_self (zpow_pos hH0 _).le hD).trans h1

lemma Hn_three_ge (β : ℕ) : 1000 ≤ Hn 3 β := by
  have h1 : (3 * Dn 3 β) ^ 2 ≤ Hn 3 β := sq_le_Hn (by norm_num)
  have h2 : (3 * 49) ^ 2 ≤ (3 * Dn 3 β) ^ 2 := Nat.pow_le_pow_left (by have := Dn_three_ge β; omega) 2
  have h3 : 1000 ≤ (3 * 49) ^ 2 := by norm_num
  omega

lemma adm_tiny (β : ℕ) : (Hn 3 β : ℝ) ^ (-(3 : ℤ)) / (2 * Dn 3 β) ≤ 1 / 1000000 := by
  have hH : (1000 : ℝ) ≤ Hn 3 β := by exact_mod_cast Hn_three_ge β
  have hD : (1 : ℝ) ≤ 2 * Dn 3 β := by
    have : (49 : ℝ) ≤ Dn 3 β := by exact_mod_cast Dn_three_ge β
    linarith
  exact adm_tiny_aux hH hD

lemma sqrt2_lo : (1.4142135 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt2_hi : √2 < (1.4142136 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The numerical check behind `ex_6_4_rows`, with `s = √2` and `e = ρ² - ρ̂²`. -/
lemma rows_check {s e : ℝ} (hs2 : s ^ 2 = 2) (hslo : (1.4142135 : ℝ) < s) (hshi : s < 1.4142136)
    (he0 : 0 ≤ e) (he1 : e ≤ 2 / 100000) (hes0 : 0 ≤ e * s) (hes1 : e * s ≤ 3 / 100000) (j : ℕ)
    (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (i : Fin 3) :
    |(ex64w j i : ℝ) - 1 * (![-12 - 8 * s, -24 - 20 * s, 20 + 16 * s] i -
      (1 + (2 * (j : ℝ) - 1) * ((17 + 12 * s - e - 1) / (2 * (3 : ℕ) + 2))) *
        ![-12 - 8 * s, 72 + 52 * s, -44 - 32 * s] i)| ≤ 1 := by
  interval_cases j <;> fin_cases i <;> simp [ex64w] <;> rw [abs_le] <;> constructor <;> nlinarith

/-- **Example 6.4, the trial rows for `m = 2`.** With the scale `𝓜 = 1` in place of `𝓗^{4n+4}`, for every admissible
`ρ̂` (`β` bounding the off-diagonal entries of `U_2`, `ρ̂ ≤ ρ`, `ρ - ρ̂ ≤ 𝓗^{-n}/(2D)`, `n = 3`) the integer rows
`(96,-798,500), (288,-1997,1235), (480,-3197,1971), (673,-4397,2707)` satisfy (6.3) for `j = 1, 2, 3, 4`:
`|w_j - (x - t_j y)| ≤ 1` entrywise. -/
theorem ex_6_4_rows {β : ℕ} {ρh : ℚ} (hρh : (ρh : ℝ) ≤ ex35ρ)
    (hρh' : ex35ρ - ρh ≤ (Hn 3 β : ℝ) ^ (-(3 : ℤ)) / (2 * Dn 3 β)) :
    ∀ j, 1 ≤ j → j ≤ 4 → ∀ i,
      |(ex64w j i : ℝ) - 1 * (xRow (Um 2) ex35ρ i - tj 3 ρh j * yRow (Um 2) ex35ρ i)| ≤ 1 := by
  have hcl : ex35ρ - ρh ≤ 1 / 1000000 := hρh'.trans (adm_tiny β)
  have hs2 : √2 ^ 2 = 2 := sq2
  have hslo := sqrt2_lo
  have hshi := sqrt2_hi
  rw [ex35ρ_eq] at hρh hcl
  have he0 : 0 ≤ 17 + 12 * √2 - (ρh : ℝ) ^ 2 := by nlinarith
  have he1 : 17 + 12 * √2 - (ρh : ℝ) ^ 2 ≤ 2 / 100000 := by nlinarith
  have hes0 : 0 ≤ (17 + 12 * √2 - (ρh : ℝ) ^ 2) * √2 := mul_nonneg he0 (by positivity)
  have hes1 : (17 + 12 * √2 - (ρh : ℝ) ^ 2) * √2 ≤ 3 / 100000 := by nlinarith
  intro j hj1 hj4 i
  have h := rows_check hs2 hslo hshi he0 he1 hes0 hes1 j hj1 hj4 i
  rw [xRow_U2, yRow_U2, cast_tj, cast_dhat]
  convert h using 4
  ring

end QuiverMutation.Paper
