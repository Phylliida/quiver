import QuiverMutation.SkewSel.AxisUnfoldS
import QuiverMutation.AxisFactsProof

/-! # Transferring spectral data and Euler evaluations through the unfolding -/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- Lift a real vector by repeating a coordinate on its orbit. -/
def liftRS (d : Fin n → ℤ) (x : Fin n → ℝ) : Fin (NL d) → ℝ := fun a => x (ob a)

lemma liftRS_eq (d : Fin n → ℤ) (x : Fin n → ℝ) :
    liftRS d x = (Pm d).map (Int.castRingHom ℝ) *ᵥ x := by
  ext a
  simp [liftRS, Pm, mulVec, dotProduct, ite_mul, Finset.sum_ite_eq]

/-- Orbit averaging takes eigenvectors of the unfolding to eigenvectors of the species. -/
lemma exists_pos_eigvec_of_unfoldS (h : IsSymz d B) {μ : ℝ} {x : Fin (NL d) → ℝ}
    (hx : ∀ a, 0 < x a) (heig : toReal (coxeter (Bt d B)) *ᵥ x = μ • x) :
    ∃ y : Fin n → ℝ, (∀ i, 0 < y i) ∧ toReal (coxeter B) *ᵥ y = μ • y := by
  set c := Int.castRingHom ℝ
  have hS : (Sm d).map c * toReal (coxeter (Bt d B)) = (coxT B).map c * (Sm d).map c := by
    simp only [toReal, c]
    rw [← Matrix.map_mul, Sm_mul_coxeter_Bt h, Matrix.map_mul]
  have hD : (coxT B).map c * (diagonal d).map c = (diagonal d).map c * toReal (coxeter B) := by
    simp only [toReal, c]
    rw [← Matrix.map_mul, coxT_mul_diag h, Matrix.map_mul]
  have hdiag : (diagonal d).map c = diagonal fun i => (d i : ℝ) := by
    rw [Matrix.diagonal_map (map_zero c)]
    rfl
  have hd₀ (i : Fin n) : (d i : ℝ) ≠ 0 := by exact_mod_cast (h.pos i).ne'
  let y : Fin n → ℝ := fun i => ((Sm d).map c *ᵥ x) i / d i
  refine ⟨y, Sm_map_mulVec_pos h hx, ?_⟩
  have hy : (diagonal d).map c *ᵥ y = (Sm d).map c *ᵥ x := by
    ext i
    rw [hdiag, mulVec_diagonal]
    dsimp only [y]
    field_simp [hd₀ i]
  have he : (diagonal d).map c *ᵥ (toReal (coxeter B) *ᵥ y) = (diagonal d).map c *ᵥ (μ • y) := by
    rw [mulVec_mulVec, ← hD, ← mulVec_mulVec, hy, mulVec_mulVec, ← hS, ← mulVec_mulVec, heig,
      mulVec_smul, mulVec_smul, hy]
  ext i
  have hi := congrFun he i
  rw [hdiag, mulVec_diagonal, mulVec_diagonal] at hi
  exact mul_left_cancel₀ (hd₀ i) hi

/-- For a primitive symmetrizer the connected unfolding has spectral data with the same radius
and the orbit-constant Perron vectors. -/
theorem spectralData_liftS (h : IsSymz d B) (hconn : IsConnected B) (hgcd : Finset.univ.gcd d = 1)
    (sd : SpectralData B) :
    ∃ st : SpectralData (Bt d B), st.ρ = sd.ρ ∧ st.yp = liftRS d sd.yp ∧ st.ym = liftRS d sd.ym := by
  have hroot : (coxPoly ℂ B).IsRoot (sd.ρ : ℂ) := by
    rw [← coxPoly_map_complex]
    exact sd.isRoot.map
  have hT : IsWild (Bt d B) := ⟨(sd.ρ : ℂ), isRoot_coxPoly_Bt h hroot, by
    simpa [abs_of_pos (lt_trans zero_lt_one sd.one_lt)] using sd.one_lt⟩
  obtain ⟨t⟩ := spectralData_nonempty (Bt_skew h) Bt_upper (isConnected_Bt h hconn hgcd) hT
  have hle : sd.ρ ≤ t.ρ := by
    simpa [abs_of_pos (lt_trans zero_lt_one sd.one_lt)] using t.maximal _ (isRoot_coxPoly_Bt h hroot)
  obtain ⟨z, hz, hzEig⟩ := exists_pos_eigvec_of_unfoldS h t.yp_pos t.yp_eig
  have hz₀ := vec_ne_zero_of_pos (pos_of_spectralData sd) hz
  have htR : (coxPoly ℝ B).IsRoot t.ρ := by
    rw [← charpoly_toReal_coxeter]
    exact SkewP.isRoot_of_eigvec (M := toReal (coxeter B)) (μ := t.ρ) (v := z) hz₀ hzEig
  have htC : (coxPoly ℂ B).IsRoot (t.ρ : ℂ) := by
    rw [← coxPoly_map_complex]
    exact htR.map
  have hρ : t.ρ = sd.ρ := le_antisymm (by
    simpa [abs_of_pos (lt_trans zero_lt_one t.one_lt)] using sd.maximal _ htC) hle
  have hP : toReal (coxeter (Bt d B)) * (Pm d).map (Int.castRingHom ℝ) =
      (Pm d).map (Int.castRingHom ℝ) * toReal (coxeter B) := by
    simp only [toReal]
    rw [← Matrix.map_mul, coxeter_Bt_mul_Pm h, Matrix.map_mul]
  have hLift (r : ℝ) (u : Fin n → ℝ) (hu : toReal (coxeter B) *ᵥ u = r • u) :
      toReal (coxeter (Bt d B)) *ᵥ liftRS d u = r • liftRS d u := by
    rw [liftRS_eq, mulVec_mulVec, hP, ← mulVec_mulVec, hu, mulVec_smul]
  refine ⟨⟨sd.ρ, sd.one_lt, hρ ▸ t.isRoot, hρ ▸ t.simple, hρ ▸ t.maximal,
    liftRS d sd.yp, liftRS d sd.ym, fun a => sd.yp_pos (ob a), fun a => sd.ym_pos (ob a),
    hLift _ _ sd.yp_eig, hLift _ _ sd.ym_eig⟩, rfl, rfl, rfl⟩

/-- Evaluating an unfolded Euler row is the weighted Euler evaluation on a projected vector,
scaled by the weight of the chosen orbit. -/
lemma ev_euler_unfoldS (h : IsSymz d B) (hup : UpperLabelled B) (x : Fin n → ℝ)
    {i : Fin n} {v : Vec n} {z : Vec (NL d)} (hproj : diagonal d *ᵥ v = d i • Sv z) :
    (d i : ℝ) * ev (liftRS d x ᵥ* toReal (companion (Bt d B))) z =
      ev (x ᵥ* toReal (companionS d B)) v := by
  let c := Int.castRingHom ℝ
  have hPV : ((Pm d).map c)ᵀ = (Sm d).map c := rfl
  have hU : (Sm d).map c * toReal (companion (Bt d B)) =
      toReal (companion (dualExchangeS B)) * (Sm d).map c := by
    simp only [toReal, c]
    rw [← Matrix.map_mul, Sm_mul_companionBtS h hup, Matrix.map_mul]
  have hS : (Sm d).map c *ᵥ vR z = vR (Sv z) := by
    rw [← Sm_mulVec]
    ext j
    simp [c, mulVec, dotProduct, vR]
  have hdiag : toReal (diagonal d) *ᵥ vR v = (d i : ℝ) • vR (Sv z) := by
    rw [toReal_mulVec, hproj]
    ext j
    simp [vR]
  have he : ev (liftRS d x ᵥ* toReal (companion (Bt d B))) z =
      (x ᵥ* toReal (companion (dualExchangeS B))) ⬝ᵥ vR (Sv z) := by
    rw [ev_eq_dotProduct, liftRS_eq, ← vecMul_transpose, vecMul_vecMul, hPV, hU, ← vecMul_vecMul,
      ← hS, dotProduct_mulVec]
  rw [he]
  change (d i : ℝ) • ((x ᵥ* toReal (companion (dualExchangeS B))) ⬝ᵥ vR (Sv z)) = _
  rw [← dotProduct_smul, ← hdiag, dotProduct_mulVec, vecMul_vecMul, ← toReal_mul,
    companion_dual_mul_diagonalS h, ← companionS_eq_diagonal_mul, ev_eq_dotProduct]

end QuiverMutation.SkewSel
