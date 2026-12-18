import QuiverMutation.Paper.Heights.Thm63
import QuiverMutation.Paper.Descent.Complete

/-!
# Paper Theorem 6.3 (thm:heights): the main argument

`hypH_of_free`: if the `j`-th trial interval contains no `t` with `tq` a wall, then every integer row `w_j` with
`|w_j - 𝓜(x - t_j y)| ≤ 1` satisfies Hypothesis (H) (proof of Theorem 6.3 in the appendix: simple basis of Theorem
3.4(b), margin `p_i ≥ 𝓗^{-2n}`, bound on `L'⁻¹ = U⁻¹L'ᵀE'`, rounding error `≤ nΛ`).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

lemma abs_KU_le {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ} (hβ : ∀ i j, i ≠ j → |U i j| ≤ β)
    {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) (i j : Fin n) : |KU U ρ i j| ≤ Hn n β := by
  obtain ⟨P, hPρ, hPz⟩ := (lemma_6_2_c_frame h6 hβ hρ).2.1 i j
  have hz : ((fU U).map (algebraMap ℤ ℂ)).IsRoot (ρ : ℂ) := by
    rw [isRoot_map_iff_aeval, aeval_ofReal, (realP_isRoot_iff _ _).1 hρ.1, Complex.ofReal_zero]
  have := hPz _ hz
  rwa [aeval_ofReal, hPρ, Complex.norm_real, Real.norm_eq_abs] at this

lemma abs_sign_le (r : ℝ) : |(SignType.sign r : ℝ)| ≤ 1 := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [sign_neg h]; simp
  · rw [h]; simp
  · rw [sign_pos h]; simp

lemma two_le_Hn {n β : ℕ} (hn : 2 ≤ n) : (2 : ℝ) ≤ Hn n β := by
  have h1 := D_add_one_le_Hn (β := β) hn
  have h2 := two_le_Dn n β
  exact_mod_cast (by omega : 2 ≤ Hn n β)

lemma gram_comp_eq_secP {Q : Mat n} (k : Fin n → ℤ) (W : Mat n) :
    gram (companion Q) (fb W ∘ Tuple.sort (secKey k)) = (secP k W)ᵀ * companion Q * secP k W := by
  ext a b
  rw [secP, transpose_colMat_mul_mul_apply]
  rfl

lemma gram_eq_W {Q W : Mat n} (m i : Fin n) :
    (Wᵀ * companion Q * W) m i = bil (companion Q) (fb W m) (fb W i) := by
  have : W = colMat (fb W) := by ext r c; simp [colMat, fb, mulVec_simple_apply]
  conv_lhs => rw [this]
  rw [transpose_colMat_mul_mul_apply]

/-- **Proof of Theorem 6.3**, for a trial interval without walls. -/
theorem hypH_of_free [NeZero n] {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ}
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) {ρh : ℚ}
    (hρh : (ρh : ℝ) ≤ ρ) (hρh' : ρ - ρh ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β)) {η ξ : Fin n → ℝ}
    (hP : PerronData Q ρ η ξ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1)
    (hfree : ∀ t ∈ Set.Ioo ((tj n ρh j : ℝ) - dhat n ρh) ((tj n ρh j : ℝ) + dhat n ρh),
      ¬ IsWall Q η ξ (t * |(rowA Q η ᵥ* toReal L) 0 / (rowB Q ξ ᵥ* toReal L) 0|))
    {wj : Vec n} (hwj : ∀ i, |(wj i : ℝ) - Mn n β * (xRow U ρ i - tj n ρh j * yRow U ρ i)| ≤ 1) :
    HypH U wj := by
  have hS := h6.stand
  have hn := hS.two_le
  have hn1 : 1 ≤ n := by omega
  set H : ℝ := (Hn n β : ℝ) with hHdef
  set Dr : ℝ := (Dn n β : ℝ) with hDdef
  have hH2 : (2 : ℝ) ≤ H := two_le_Hn hn
  have hH0 : 0 < H := by linarith
  have hD2 : (2 : ℝ) ≤ Dr := by rw [hDdef]; exact_mod_cast two_le_Dn n β
  set α := Plane.residue (hP.toSD h6.stand) with hαdef
  have hα : 0 < α := alpha_pos h6 hP
  set A := rowA Q η ᵥ* toReal L
  set Bv := rowB Q ξ ᵥ* toReal L
  set κ := -α * Bv 0 with hκdef
  set q := |A 0 / Bv 0| with hqdef
  have hq : 0 < q := abs_pos.2 (div_ne_zero (aL_ne_zero h6 hP 0) (bL_ne_zero h6 hP 0))
  have hκ : κ ≠ 0 := mul_ne_zero (neg_ne_zero.2 hα.ne') (bL_ne_zero h6 hP 0)
  set t0 : ℝ := ((tj n ρh j : ℚ) : ℝ) with ht0def
  set δ : ℝ := ((dhat n ρh : ℚ) : ℝ) with hδdef
  have hδ : 0 < δ := dhat_pos h6 hβ hρ hρh hρh'
  have hδge := dhat_ge h6 hβ hρ hρh hρh'
  have hsub := trial_sub h6 hβ hρ hρh hρh' j hj1 hj2
  have ht0mem : t0 ∈ Set.Ioo (t0 - δ) (t0 + δ) := ⟨by linarith, by linarith⟩
  have ht0 := hsub ht0mem
  have hρH := rho_sq_le_H h6 hβ hρ
  have ht0H : t0 ≤ H := by linarith [ht0.2]
  have ht0pos : 0 < t0 := by linarith [ht0.1]
  have hδH : δ ≤ H := by
    have hsq := rhoh_sq_le h6 hβ hρ hρh hρh'
    have hdd : (2 * n + 2) * δ = (ρh : ℝ) ^ 2 - 1 := by rw [hδdef, cast_dhat]; field_simp
    have : δ ≤ (2 * n + 2) * δ :=
      le_mul_of_one_le_left hδ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith
  have hrow : ∀ (t : ℝ) (v : Vec n), ev (xRow U ρ - t • yRow U ρ) v = κ * ev (hgt Q η ξ (t * q)) (L *ᵥ v) :=
    rows_ev_explicit h6 hP
  -- the simple basis of Theorem 3.4(b)
  have hu0 : 0 < t0 * q := mul_pos ht0pos hq
  obtain ⟨wl, wr, hwlW, hwrW, hwlu, hwru, -, f, hf, hfpos⟩ := thm_3_4_b hS hP hu0 (hfree t0 ht0mem)
  have hwl : wl ≤ (t0 - δ) * q := by
    by_contra hc; push Not at hc
    refine hfree (wl / q) ⟨by rw [lt_div_iff₀ hq]; linarith, ?_⟩
      (by rw [div_mul_cancel₀ _ hq.ne']; exact hwlW)
    rw [div_lt_iff₀ hq]
    exact hwlu.trans (mul_lt_mul_of_pos_right (by linarith) hq)
  have hwr : (t0 + δ) * q ≤ wr := by
    by_contra hc; push Not at hc
    refine hfree (wr / q) ⟨?_, by rw [div_lt_iff₀ hq]; linarith⟩
      (by rw [div_mul_cancel₀ _ hq.ne']; exact hwrW)
    rw [lt_div_iff₀ hq]
    exact (mul_lt_mul_of_pos_right (by linarith) hq).trans hwru
  have hint : ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), t * q ∈ Set.Ioo wl wr := fun t ht =>
    ⟨hwl.trans_lt (mul_lt_mul_of_pos_right ht.1 hq), (mul_lt_mul_of_pos_right ht.2 hq).trans_le hwr⟩
  obtain ⟨k, W, hk, hW, rfl⟩ := simpleBasis_section hS.skew hS.up hf
  have hfpos' : ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), ∀ i, 0 < ev (hgt Q η ξ (t * q)) (fb W i) :=
    fun t ht i => hfpos _ (hint t ht) i
  obtain ⟨hfr, hdetP⟩ := frame_of_secFrame h6 hk hW
  set τ := Tuple.sort (secKey k)
  set P := secP k W with hPdef
  -- the sign `σ = sgn κ`
  set σ : ℝ := if 0 < κ then 1 else -1 with hσdef
  have hσκ : σ * κ = |κ| := by
    simp only [hσdef]; split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hκ)]; ring
  have hσabs : |σ| = 1 := by simp only [hσdef]; split_ifs <;> simp
  -- the margins `p_i`
  set p : Fin n → ℝ := fun i => |κ| * ev (hgt Q η ξ (t0 * q)) (fb W i) with hpdef
  have hp_pos : ∀ i, 0 < p i := fun i => mul_pos (abs_pos.2 hκ) (hfpos' t0 ht0mem i)
  set Xv : Fin n → ℝ := fun i => κ * ev (rowA Q η) (fb W i) with hXdef
  set Yv : Fin n → ℝ := fun i => κ * q * ev (rowB Q ξ) (fb W i) with hYdef
  have hpXY : ∀ t i, σ * Xv i - t * (σ * Yv i) = |κ| * ev (hgt Q η ξ (t * q)) (fb W i) := by
    intro t i; rw [ev_hgt_eq, ← hσκ]; simp only [hXdef, hYdef]; ring
  have hY : ∀ i, δ * |Yv i| ≤ p i := by
    intro i
    have := endpoint_ge (c := σ * Xv i) (d := σ * Yv i) hδ (fun t ht => by
      rw [hpXY]; exact mul_pos (abs_pos.2 hκ) (hfpos' t ht i))
    rwa [hpXY, abs_mul σ (Yv i), hσabs, one_mul] at this
  have hX : ∀ i, |Xv i| ≤ p i + t0 * |Yv i| := by
    intro i
    have e : σ * Xv i = p i + t0 * (σ * Yv i) := by have := hpXY t0 i; simp only [hpdef]; linarith
    calc |Xv i| = |σ * Xv i| := by rw [abs_mul σ (Xv i), hσabs, one_mul]
      _ = |p i + t0 * (σ * Yv i)| := by rw [e]
      _ ≤ |p i| + |t0 * (σ * Yv i)| := abs_add_le _ _
      _ = p i + t0 * |Yv i| := by
          rw [abs_of_pos (hp_pos i), abs_mul t0, abs_mul σ (Yv i), hσabs, one_mul, abs_of_pos ht0pos]
  -- `|X_i Y_i| ≥ 𝓗^{2-2n}`
  set Aw : ℝ := H ^ (2 * n - 2) with hAwdef
  have hAw : 0 < Aw := by positivity
  have hpow : H ^ (n - 1) * H ^ (n - 1) = Aw := by rw [← pow_add]; congr 1; omega
  have hK00 : 1 ≤ |KU U ρ 0 0| * H ^ (n - 1) :=
    one_le_mul_pow_of_zpow_le hH0 hn1
      (lemma_6_2_b h6.unitri hρ.1 (lemma_6_1 h6 hP).2.1 ((lemma_6_2_c_frame h6 hβ hρ).2.1 0 0))
  have hreal : ∀ i, IsRealRoot (cartan Q) (fb W i) := fun i => hW.1.isRealRoot (.simple i)
  have hXY : ∀ i, 1 ≤ |Xv i * Yv i| * Aw := by
    intro i
    set a := τ.symm i
    have hai : τ a = i := τ.apply_symm_apply i
    have hKG := KG_diag h6 hP hk hW a
    rw [hai] at hKG
    have haf := (thm_3_4_c hS hP (hreal i)).1
    have hbf := (thm_3_4_c hS hP (hreal i)).2.1
    have hKGne : KU ((secP k W)ᵀ * companion Q * secP k W) ρ a a ≠ 0 := by
      rw [hKG]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hα.ne') haf) hbf
    have hsm := (lemma_6_2_c_frame h6 hβ hρ).2.2 (fb W) hf τ a a
    rw [gram_comp_eq_secP] at hsm
    have hKGb := one_le_mul_pow_of_zpow_le hH0 hn1 (lemma_6_2_b h6.unitri hρ.1 hKGne hsm)
    have hXYe : |Xv i * Yv i| = |KU U ρ 0 0| * |KU ((secP k W)ᵀ * companion Q * secP k W) ρ a a| := by
      rw [hKG]
      have hk2 := kappa_sq_q h6 hP
      have e1 : Xv i * Yv i = (κ ^ 2 * q) * (ev (rowA Q η) (fb W i) * ev (rowB Q ξ) (fb W i)) := by
        simp only [hXdef, hYdef]; ring
      have e2 : -α * ev (rowA Q η) (W *ᵥ simple i) * ev (rowB Q ξ) (W *ᵥ simple i) =
          -(α * (ev (rowA Q η) (fb W i) * ev (rowB Q ξ) (fb W i))) := by simp only [fb]; ring
      rw [e1, hk2, e2, abs_neg, abs_mul (α * |KU U ρ 0 0|),
        abs_of_nonneg (mul_nonneg hα.le (abs_nonneg _)), abs_mul α, abs_of_pos hα]
      ring
    rw [hXYe, ← hpow]
    have := one_le_mul_of_one_le_of_one_le hK00 hKGb
    calc (1 : ℝ) ≤ |KU U ρ 0 0| * H ^ (n - 1) *
          (|KU ((secP k W)ᵀ * companion Q * secP k W) ρ a a| * H ^ (n - 1)) := this
      _ = _ := by ring
  -- `δ̂ ≥ 𝓗^{-n}` in multiplicative form
  have hδA : 1 ≤ δ ^ 2 * Aw * H ^ 2 := by
    have h1 : 1 ≤ δ * H ^ n := by
      have : H ^ (-(n : ℤ)) = (H ^ n)⁻¹ := by rw [_root_.zpow_neg, zpow_natCast]
      rw [this, inv_le_iff_one_le_mul₀ (by positivity)] at hδge
      linarith [mul_comm (H ^ n) δ]
    have h2 : Aw * H ^ 2 = H ^ n * H ^ n := by
      rw [hAwdef, ← pow_add, ← pow_add]; congr 1; omega
    have : δ ^ 2 * Aw * H ^ 2 = (δ * H ^ n) ^ 2 := by rw [mul_assoc, h2]; ring
    rw [this]; exact one_le_pow₀ h1
  -- `p_i ≥ 𝓗^{-2n}`
  have hpl : ∀ i, 1 ≤ p i * Aw * H ^ 2 := fun i =>
    p_lower hH2 hAw hδ hδH ht0pos.le ht0H (hXY i) hδA (hY i) (hX i)
  -- the columns of `L' = W⁻¹L`
  obtain ⟨N, hN, hNW, hWN⟩ := SkewUG.AccS.isW_inv (B := Q) hW.1
  set r : Fin n → Vec n := fun ℓ => N *ᵥ (L *ᵥ simple ℓ) with hrdef
  have hr_root : ∀ ℓ, IsRealRoot (cartan Q) (r ℓ) := fun ℓ => hN.isRealRoot (h6.frame.2 ℓ)
  have hLr : ∀ ℓ, L *ᵥ simple ℓ = W *ᵥ r ℓ := fun ℓ => by
    simp only [hrdef]; rw [mulVec_mulVec, hWN, one_mulVec]
  have hxr : ∀ ℓ, σ * (xRow U ρ ℓ - t0 * yRow U ρ ℓ) = ∑ m, (r ℓ m : ℝ) * p m := by
    intro ℓ
    have h1 := hrow t0 (simple ℓ)
    rw [ev_simple, hLr, ev_mulVec_eq_sum] at h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, ← mul_assoc, hσκ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hpdef, fb]; ring
  have hx_le : ∀ ℓ, |xRow U ρ ℓ| ≤ H := fun ℓ => abs_KU_le h6 hβ hρ ℓ 0
  have hy_le : ∀ ℓ, |yRow U ρ ℓ| ≤ H := fun ℓ => by
    simp only [yRow, abs_mul, abs_neg]
    calc |(SignType.sign (KU U ρ 0 0) : ℝ)| * |KU U ρ 0 ℓ| ≤ 1 * H :=
          mul_le_mul (abs_sign_le _) (abs_KU_le h6 hβ hρ 0 ℓ) (abs_nonneg _) zero_le_one
      _ = H := one_mul H
  have hxy_le : ∀ ℓ, |xRow U ρ ℓ - t0 * yRow U ρ ℓ| ≤ 2 * H ^ 2 := fun ℓ => by
    calc |xRow U ρ ℓ - t0 * yRow U ρ ℓ| ≤ |xRow U ρ ℓ| + |t0 * yRow U ρ ℓ| := abs_sub _ _
      _ = |xRow U ρ ℓ| + t0 * |yRow U ρ ℓ| := by rw [abs_mul, abs_of_pos ht0pos]
      _ ≤ H + H * H := by gcongr; exact hx_le ℓ; exact hy_le ℓ
      _ ≤ 2 * H ^ 2 := by
          have : H ≤ H ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          linarith [show H * H = H ^ 2 by ring]
  set R : ℝ := 2 * H ^ 2 * (Aw * H ^ 2) with hRdef
  have hr_sum : ∀ ℓ, ∑ m, |(r ℓ m : ℝ)| ≤ R := by
    intro ℓ
    have hsgn := (realRoot_nonneg_xor hS.skew (hr_root ℓ)).1
    have hsame : ∑ m, |(r ℓ m : ℝ)| * p m = |∑ m, (r ℓ m : ℝ) * p m| := by
      rcases hsgn with h | h
      · rw [abs_of_nonneg (Finset.sum_nonneg fun m _ => mul_nonneg (by exact_mod_cast h m) (hp_pos m).le)]
        exact Finset.sum_congr rfl fun m _ => by rw [abs_of_nonneg (by exact_mod_cast h m)]
      · rw [abs_of_nonpos (Finset.sum_nonpos fun m _ =>
          mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h m) (hp_pos m).le), ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ => by rw [abs_of_nonpos (by exact_mod_cast h m)]; ring
    calc ∑ m, |(r ℓ m : ℝ)| ≤ ∑ m, |(r ℓ m : ℝ)| * (p m * Aw * H ^ 2) :=
          Finset.sum_le_sum fun m _ => le_mul_of_one_le_right (abs_nonneg _) (hpl m)
      _ = (∑ m, |(r ℓ m : ℝ)| * p m) * (Aw * H ^ 2) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = |σ * (xRow U ρ ℓ - t0 * yRow U ρ ℓ)| * (Aw * H ^ 2) := by rw [hsame, hxr]
      _ ≤ 2 * H ^ 2 * (Aw * H ^ 2) := by
          rw [abs_mul, hσabs, one_mul]; gcongr; exact hxy_le ℓ
  -- the matrix `V = L⁻¹W = U⁻¹ (NL)ᵀ E'`
  have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri Q) h6.unitri h6.frame.1
  set V : Mat n := L⁻¹ * W with hVdef
  have hUV : U * V = (N * L)ᵀ * (Wᵀ * companion Q * W) := by
    rw [← h6.frame.1, hVdef]
    calc Lᵀ * companion Q * L * (L⁻¹ * W) = Lᵀ * companion Q * (L * L⁻¹) * W := by
          simp only [Matrix.mul_assoc]
      _ = Lᵀ * (W * N)ᵀ * companion Q * W := by
          rw [mul_nonsing_inv _ hdetL, hWN, transpose_one, Matrix.mul_one, Matrix.mul_one]
      _ = (N * L)ᵀ * (Wᵀ * companion Q * W) := by
          rw [transpose_mul, transpose_mul]; simp only [Matrix.mul_assoc]
  have hV : V = U⁻¹ * ((N * L)ᵀ * (Wᵀ * companion Q * W)) := by
    rw [← hUV, ← Matrix.mul_assoc, inv_mul_unitri h6.unitri, Matrix.one_mul]
  have hNL : ∀ m c, (N * L) m c = r c m := fun m c => by
    simp only [hrdef]; rw [mulVec_mulVec, mulVec_simple_apply]
  have hE' : ∀ m i, |((Wᵀ * companion Q * W) m i : ℝ)| ≤ Dr := fun m i => by
    rw [gram_eq_W, hDdef]; exact_mod_cast simpleBasis_arrows_le_D h6 hβ hf m i
  have hUinv : ∀ ℓ, ∑ c, |((U⁻¹ ℓ c : ℤ) : ℝ)| ≤ Dr := fun ℓ => by
    have := rowsum_inv_le_D h6.unitri hβ ℓ
    have h' : ((∑ c, |U⁻¹ ℓ c| : ℤ) : ℝ) ≤ Dr := by rw [hDdef]; exact_mod_cast this
    simpa [Int.cast_sum, Int.cast_abs] using h'
  have hVle : ∀ ℓ i, |((V ℓ i : ℤ) : ℝ)| ≤ Dr * R * Dr := by
    intro ℓ i
    have hcol : ∀ c, |(((N * L)ᵀ * (Wᵀ * companion Q * W)) c i : ℝ)| ≤ R * Dr := by
      intro c
      rw [Matrix.mul_apply, Int.cast_sum]
      calc |∑ m, (((N * L)ᵀ c m * (Wᵀ * companion Q * W) m i : ℤ) : ℝ)|
          ≤ ∑ m, |(((N * L)ᵀ c m * (Wᵀ * companion Q * W) m i : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m, |(r c m : ℝ)| * Dr := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [Int.cast_mul, abs_mul, transpose_apply, hNL]
            exact mul_le_mul_of_nonneg_left (hE' m i) (abs_nonneg _)
        _ = (∑ m, |(r c m : ℝ)|) * Dr := by rw [Finset.sum_mul]
        _ ≤ R * Dr := mul_le_mul_of_nonneg_right (hr_sum c) (by linarith)
    rw [hV, Matrix.mul_apply, Int.cast_sum]
    calc |∑ c, ((U⁻¹ ℓ c * ((N * L)ᵀ * (Wᵀ * companion Q * W)) c i : ℤ) : ℝ)|
        ≤ ∑ c, |((U⁻¹ ℓ c * ((N * L)ᵀ * (Wᵀ * companion Q * W)) c i : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, |((U⁻¹ ℓ c : ℤ) : ℝ)| * (R * Dr) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Int.cast_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hcol c) (abs_nonneg _)
      _ = (∑ c, |((U⁻¹ ℓ c : ℤ) : ℝ)|) * (R * Dr) := by rw [Finset.sum_mul]
      _ ≤ Dr * (R * Dr) := mul_le_mul_of_nonneg_right (hUinv ℓ) (by positivity)
      _ = Dr * R * Dr := by ring
  -- the row `ψ = σ w_j L'⁻¹` in the frame `(PᵀEP, P⁻¹L)`
  have hLP : ∀ ℓ a, (L⁻¹ * P) ℓ a = V ℓ (τ a) := fun ℓ a => by
    simp only [hPdef, secP, hVdef, Matrix.mul_apply, colMat, of_apply, mulVec_simple_apply]
    rfl
  set ψ : Fin n → ℝ := σ • (rowR wj ᵥ* toReal (L⁻¹ * P)) with hψdef
  have hLV : ∀ i, L *ᵥ (V *ᵥ simple i) = W *ᵥ simple i := fun i => by
    rw [hVdef, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdetL, Matrix.one_mul]
  have hxV : ∀ i, σ * ∑ ℓ, (xRow U ρ ℓ - t0 * yRow U ρ ℓ) * (V ℓ i : ℝ) = p i := by
    intro i
    have h1 := hrow t0 (V *ᵥ simple i)
    rw [hLV] at h1
    have h2 : ev (xRow U ρ - t0 • yRow U ρ) (V *ᵥ simple i) =
        ∑ ℓ, (xRow U ρ ℓ - t0 * yRow U ρ ℓ) * (V ℓ i : ℝ) := by
      simp only [ev, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_simple_apply]
    rw [← h2, h1, ← mul_assoc, hσκ]
    rfl
  have hψ_entry : ∀ a, ψ a = Mn n β * p (τ a) +
      σ * ∑ ℓ, ((wj ℓ : ℝ) - Mn n β * (xRow U ρ ℓ - t0 * yRow U ρ ℓ)) * (V ℓ (τ a) : ℝ) := by
    intro a
    have e1 : ψ a = σ * ∑ ℓ, (wj ℓ : ℝ) * (V ℓ (τ a) : ℝ) := by
      simp only [hψdef, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, rowR, toReal, map_apply,
        hLP, Int.coe_castRingHom]
    rw [e1, ← hxV (τ a)]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  have hMn : (Mn n β : ℝ) = H ^ 4 * (Aw * H ^ 2) ^ 2 := by
    simp only [Mn, Nat.cast_pow, hHdef, hAwdef]
    rw [← pow_add, ← pow_mul, ← pow_add]; congr 1
    have : 2 * n - 2 + 2 = 2 * n := by omega
    rw [this]; ring
  have hH2D : 2 * n * Dr ^ 2 < H ^ 2 := by
    have h1 : ((n * Dn n β) ^ 2 : ℕ) ≤ Hn n β := sq_le_Hn hn1
    have h1' : ((n : ℝ) * Dr) ^ 2 ≤ H := by rw [hDdef, hHdef]; exact_mod_cast h1
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hDr2 : 0 < Dr ^ 2 := by positivity
    have e1 : 2 * n * Dr ^ 2 < (n * Dr) ^ 2 * 2 := by
      have : (n : ℝ) < n * n := by nlinarith
      have := mul_lt_mul_of_pos_right this (by positivity : (0 : ℝ) < 2 * Dr ^ 2)
      linarith [show ((n : ℝ) * Dr) ^ 2 * 2 = n * n * (2 * Dr ^ 2) by ring]
    have e2 : ((n : ℝ) * Dr) ^ 2 * 2 ≤ H * H := mul_le_mul h1' hH2 (by norm_num) hH0.le
    linarith [show H * H = H ^ 2 by ring]
  have hψ_pos : ∀ a, 0 < ψ a := by
    intro a
    rw [hψ_entry a]
    have herr : |σ * ∑ ℓ, ((wj ℓ : ℝ) - Mn n β * (xRow U ρ ℓ - t0 * yRow U ρ ℓ)) * (V ℓ (τ a) : ℝ)| ≤
        n * (Dr * R * Dr) := by
      rw [abs_mul, hσabs, one_mul]
      calc |∑ ℓ, ((wj ℓ : ℝ) - Mn n β * (xRow U ρ ℓ - t0 * yRow U ρ ℓ)) * (V ℓ (τ a) : ℝ)|
          ≤ ∑ ℓ, |((wj ℓ : ℝ) - Mn n β * (xRow U ρ ℓ - t0 * yRow U ρ ℓ)) * (V ℓ (τ a) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ℓ : Fin n, 1 * (Dr * R * Dr) := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hwj ℓ) (hVle ℓ (τ a)) (abs_nonneg _) zero_le_one
        _ = n * (Dr * R * Dr) := by simp
    have hMp : H ^ 4 * (Aw * H ^ 2) ≤ Mn n β * p (τ a) := by
      rw [hMn]
      have h1 := hpl (τ a)
      have hAH : 0 < H ^ 4 * (Aw * H ^ 2) := by positivity
      calc H ^ 4 * (Aw * H ^ 2) = H ^ 4 * (Aw * H ^ 2) * 1 := (mul_one _).symm
        _ ≤ H ^ 4 * (Aw * H ^ 2) * (p (τ a) * Aw * H ^ 2) := mul_le_mul_of_nonneg_left h1 hAH.le
        _ = H ^ 4 * (Aw * H ^ 2) ^ 2 * p (τ a) := by ring
    have hgap : n * (Dr * R * Dr) < H ^ 4 * (Aw * H ^ 2) := by
      have hAH : 0 < Aw * H ^ 2 := by positivity
      have : n * (Dr * R * Dr) = (2 * n * Dr ^ 2) * H ^ 2 * (Aw * H ^ 2) := by rw [hRdef]; ring
      rw [this]
      have : H ^ 4 * (Aw * H ^ 2) = H ^ 2 * H ^ 2 * (Aw * H ^ 2) := by ring
      rw [this]
      have hH2' : 0 < H ^ 2 := by positivity
      apply mul_lt_mul_of_pos_right _ hAH
      exact mul_lt_mul_of_pos_right hH2D hH2'
    have := neg_abs_le (σ * ∑ ℓ, ((wj ℓ : ℝ) - Mn n β * (xRow U ρ ℓ - t0 * yRow U ρ ℓ)) * (V ℓ (τ a) : ℝ))
    linarith
  -- Hypothesis (H) for the frame `(PᵀEP, P⁻¹L)`
  refine ⟨_, _, ψ, hfr, hψ_pos, ?_⟩
  have hPP : L⁻¹ * P * (P⁻¹ * L) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, mul_nonsing_inv _ hdetP, Matrix.one_mul,
      nonsing_inv_mul _ hdetL]
  have hψL : ψ ᵥ* toReal (P⁻¹ * L) = σ • rowR wj := by
    rw [hψdef, smul_vecMul, vecMul_vecMul, ← toReal_mul, hPP, toReal_one, vecMul_one]
  have hcolψ : ∀ c, ev ψ (col (P⁻¹ * L) c) = σ * (wj c : ℝ) := fun c => by
    rw [col_eq_mulVec, ev_col_toReal, hψL]; rfl
  by_cases hκ0 : 0 < κ
  · left
    have : σ = 1 := by simp [hσdef, hκ0]
    intro c; rw [hcolψ, this, one_mul]
  · right
    have : σ = -1 := by simp [hσdef, hκ0]
    intro c; rw [hcolψ, this]; ring

end QuiverMutation.Paper
