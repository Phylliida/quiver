import QuiverMutation.SkewSel.AxisClassesS

/-! # The Perron axis for a connected wild species -/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The weighted Perron functionals are nonzero on real roots and distinguish regular signs. -/
structure AxisFactsS (d : Fin n → ℤ) (sd : SpectralData B) : Prop where
  ellP_yp : 0 < ellPS d sd ⬝ᵥ sd.yp
  pq_ne : ∀ {v : Vec n}, IsRealRoot (cartan B) v → ev (pFS d sd) v ≠ 0 ∧ ev (qFS d sd) v ≠ 0
  perron : ∀ {v : Vec n}, PosRoot B v → (∀ j a, v ≠ tclassS B j a) →
    (∀ j a, v ≠ -tclassS B j a) → ev (pFS d sd) v < 0 ∧ 0 < ev (qFS d sd) v

private lemma exists_primitive_scaledS (h : IsSymz d B) (hn : 0 < n) :
    ∃ (g : ℤ) (e : Fin n → ℤ), 0 < g ∧ d = g • e ∧ IsSymz e B ∧ Finset.univ.gcd e = 1 := by
  obtain ⟨e, he, heG⟩ := Finset.extract_gcd d (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
  let g := Finset.univ.gcd d
  have hge : 0 ≤ g := by
    change 0 ≤ Finset.univ.gcd d
    rw [← Finset.normalize_gcd, ← Int.abs_eq_normalize]
    exact abs_nonneg _
  have hg : 0 < g := by
    by_contra hg
    have hg0 : g = 0 := by omega
    have hd := he ⟨0, hn⟩ (Finset.mem_univ _)
    change d ⟨0, hn⟩ = g * e ⟨0, hn⟩ at hd
    rw [hg0, zero_mul] at hd
    exact (h.pos _).ne' hd
  have hd : d = g • e := funext fun i => he i (Finset.mem_univ _)
  refine ⟨g, e, hg, hd, ⟨?_, ?_⟩, heG⟩
  · intro i
    exact (mul_pos_iff_of_pos_left hg).1 (by simpa only [hd, Pi.smul_apply, smul_eq_mul] using h.pos i)
  · intro i j
    have hij := h.2 i j
    simp only [hd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_neg] at hij
    apply mul_left_cancel₀ hg.ne'
    simpa only [mul_neg] using hij

lemma companionS_scale (d : Fin n → ℤ) (g : ℤ) (B : Mat n) :
    companionS (g • d) B = g • companionS d B := by
  ext i j
  by_cases hi : i = j <;> by_cases hj : i < j <;>
    simp [companionS, hi, hj, Matrix.smul_apply, mul_assoc]

private lemma axisFactsS_scale (sd : SpectralData B) (g : ℤ) (hg : 0 < g) (hF : AxisFactsS d sd) :
    AxisFactsS (g • d) sd := by
  have hℓ : ellPS (g • d) sd = (g : ℝ) • ellPS d sd := by
    rw [ellPS, companionS_scale]
    have ht : toReal (g • companionS d B) = (g : ℝ) • toReal (companionS d B) := by
      ext i j
      change ((g * companionS d B i j : ℤ) : ℝ) = _
      rw [Int.cast_mul]
      rfl
    rw [ht, vecMul_smul, ellPS]
  have hℓ' : ellMS (g • d) sd = (g : ℝ) • ellMS d sd := by
    rw [ellMS, companionS_scale]
    have ht : toReal (g • companionS d B) = (g : ℝ) • toReal (companionS d B) := by
      ext i j
      change ((g * companionS d B i j : ℤ) : ℝ) = _
      rw [Int.cast_mul]
      rfl
    rw [ht, vecMul_smul, ellMS]
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hev (φ : Fin n → ℝ) (v : Vec n) : ev ((g : ℝ) • φ) v = (g : ℝ) * ev φ v := by
    simp only [ev_eq_dotProduct, smul_dotProduct, smul_eq_mul]
  have hp (v : Vec n) : ev (pFS (g • d) sd) v = (g : ℝ) * ev (pFS d sd) v := by
    rw [pFS, hℓ, ← smul_neg, hev, pFS]
  have hq (v : Vec n) : ev (qFS (g • d) sd) v = (g : ℝ) * ev (qFS d sd) v := by
    rw [qFS, hℓ', ← smul_neg, hev, qFS]
  refine ⟨?_, ?_, ?_⟩
  · rw [hℓ, smul_dotProduct, smul_eq_mul]
    exact mul_pos hgR hF.ellP_yp
  · intro v hv
    rw [hp, hq]
    exact ⟨mul_ne_zero hgR.ne' (hF.pq_ne hv).1, mul_ne_zero hgR.ne' (hF.pq_ne hv).2⟩
  · intro v hv h1 h2
    rw [hp, hq]
    exact ⟨mul_neg_of_pos_of_neg hgR (hF.perron hv h1 h2).1, mul_pos hgR (hF.perron hv h1 h2).2⟩

private lemma unfolded_isWildS (h : IsSymz d B) (hw : IsWild B) : IsWild (Bt d B) := by
  obtain ⟨μ, hμ, hgt⟩ := hw
  exact ⟨μ, isRoot_coxPoly_Bt h hμ, hgt⟩

private lemma scaled_eq_of_project_eqS (h : IsSymz d B) {i j : Fin n} {v w : Vec n} {z : Vec (NL d)}
    (hv : diagonal d *ᵥ v = d i • Sv z) (hw : diagonal d *ᵥ w = d j • Sv z) :
    d j • v = d i • w := by
  ext k
  have ev := congrFun hv k
  have ew := congrFun hw k
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at ev ew ⊢
  apply mul_left_cancel₀ (h.pos k).ne'
  linear_combination d j * ev - d i * ew

private theorem axisFacts_primitiveS (h : IsSymz d B) (hup : UpperLabelled B)
    (hc : IsConnected B) (hw : IsWild B) (hd : Finset.univ.gcd d = 1) (sd : SpectralData B) :
    AxisFactsS d sd := by
  obtain ⟨st, -, hYp, hYm⟩ := spectralData_liftS h hc hd sd
  have hBt := Bt_skew h
  have hF := axisFacts hBt Bt_upper (isConnected_Bt h hc hd) (unfolded_isWildS h hw) st
  have hPair : ellP st ⬝ᵥ st.yp = ellPS d sd ⬝ᵥ sd.yp := by
    let c := Int.castRingHom ℝ
    have hU : (Sm d).map c * toReal (companion (Bt d B)) =
        toReal (companion (dualExchangeS B)) * (Sm d).map c := by
      simp only [toReal, c]
      rw [← Matrix.map_mul, Sm_mul_companionBtS h hup, Matrix.map_mul]
    rw [ellP, hYm, hYp, liftRS_eq, liftRS_eq, ← vecMul_transpose, vecMul_vecMul,
      ← Matrix.transpose_map, transpose_Pm_eq_SmS, hU, ← vecMul_vecMul,
      ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.map_mul, Sm_mul_PmS h]
    change (sd.ym ᵥ* toReal (companion (dualExchangeS B))) ⬝ᵥ (toReal (diagonal d) *ᵥ sd.yp) = _
    rw [dotProduct_mulVec, vecMul_vecMul, ← toReal_mul, companion_dual_mul_diagonalS h,
      ← companionS_eq_diagonal_mul, ellPS]
  refine ⟨hPair ▸ hF.ellP_yp, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, z, hz, hproj⟩ := exists_unfolded_realRootS h hv
    have hp : ev (pFS d sd) v = (d i : ℝ) * ev (pF st) z := by
      rw [pFS, pF, ev_neg_fun, ev_neg_fun, mul_neg, ellP, hYm, ev_euler_unfoldS h hup _ hproj, ellPS]
    have hq : ev (qFS d sd) v = (d i : ℝ) * ev (qF st) z := by
      rw [qFS, qF, ev_neg_fun, ev_neg_fun, mul_neg, ellM, hYp, ev_euler_unfoldS h hup _ hproj, ellMS]
    have hdi : (0 : ℝ) < d i := by exact_mod_cast h.pos i
    rw [hp, hq]
    exact ⟨mul_ne_zero hdi.ne' (hF.pq_ne hz).1, mul_ne_zero hdi.ne' (hF.pq_ne hz).2⟩
  · intro v hv hn₁ hn₂
    obtain ⟨i, z, hz, hproj⟩ := exists_unfolded_realRootS h hv.1
    have hzpos : Nonneg z := by
      rcases realRoot_nonneg_or_nonpos (Bt d B) hBt hz with hpos | hneg
      · exact hpos
      · exfalso
        apply Skew.realRoot_ne_zero h hv.1
        ext j
        have hj := congrFun hproj j
        simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
        have hs : Sv z j ≤ 0 := Finset.sum_nonpos fun a _ => hneg a
        have hmul : d j * v j ≤ 0 := hj.symm ▸ mul_nonpos_of_nonneg_of_nonpos (h.pos i).le hs
        exact le_antisymm (le_of_not_gt (fun hp => (not_lt_of_ge hmul) (mul_pos (h.pos j) hp))) (hv.2 j)
    have hz₁ (x : ℤ × Fin (NL d)) : z ≠ tclass (Bt d B) x.1 x.2 := by
      intro he
      have ht := diagonal_mulVec_tclassS h hup x.1 x.2
      rw [he] at hproj
      have hs := scaled_eq_of_project_eqS h hproj ht
      exact hn₁ x.1 (ob x.2) (realRoot_eq_of_scaled_eqS hv.1 (tclassS_isRealRoot h hup _ _)
        (h.pos _) (h.pos _) hs)
    have hz₂ (x : ℤ × Fin (NL d)) : z ≠ -tclass (Bt d B) x.1 x.2 := by
      intro he
      have ht := diagonal_mulVec_tclassS h hup x.1 x.2
      have ht' : diagonal d *ᵥ (-tclassS B x.1 (ob x.2)) = d (ob x.2) • Sv z := by
        rw [he, show Sv (-tclass (Bt d B) x.1 x.2) = -Sv (tclass (Bt d B) x.1 x.2) by
          ext a; simp [Sv, Finset.sum_neg_distrib], mulVec_neg, ht, smul_neg]
      have hs := scaled_eq_of_project_eqS h hproj ht'
      exact hn₂ x.1 (ob x.2) (realRoot_eq_of_scaled_eqS hv.1 (Skew.realRoot_neg h (tclassS_isRealRoot h hup _ _))
        (h.pos _) (h.pos _) hs)
    have hpq := hF.perron ⟨hz, hzpos⟩ hz₁ hz₂
    have hp : ev (pFS d sd) v = (d i : ℝ) * ev (pF st) z := by
      rw [pFS, pF, ev_neg_fun, ev_neg_fun, mul_neg, ellP, hYm, ev_euler_unfoldS h hup _ hproj, ellPS]
    have hq : ev (qFS d sd) v = (d i : ℝ) * ev (qF st) z := by
      rw [qFS, qF, ev_neg_fun, ev_neg_fun, mul_neg, ellM, hYp, ev_euler_unfoldS h hup _ hproj, ellMS]
    have hdi : (0 : ℝ) < d i := by exact_mod_cast h.pos i
    rw [hp, hq]
    exact ⟨mul_neg_of_pos_of_neg hdi hpq.1, mul_pos hdi hpq.2⟩

/-- The axis facts hold for every connected wild upper-labelled skew-symmetrizable matrix. -/
theorem axisFactsS (h : IsSymz d B) (hup : UpperLabelled B) (hc : IsConnected B) (hw : IsWild B)
    (sd : SpectralData B) : AxisFactsS d sd := by
  obtain ⟨g, e, hg, he, hE, hd⟩ := exists_primitive_scaledS h (pos_of_spectralData sd)
  rw [he]
  exact axisFactsS_scale sd g hg (axisFacts_primitiveS hE hup hc hw hd sd)

end QuiverMutation.SkewSel
