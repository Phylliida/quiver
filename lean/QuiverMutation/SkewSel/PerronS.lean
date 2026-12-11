import QuiverMutation.SkewSel.ProjRootsS

/-! # Perron functionals of the symmetrized Euler form -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

lemma chiR_mulVec_coxeterS (hB : IsSymz d B) (hup : UpperLabelled B)
    (x y : Fin n → ℝ) : chiR (companionS d B) x y = -chiR (companionS d B) y (toReal (coxeter B) *ᵥ x) := by
  have h : toReal (companionS d B) * toReal (coxeter B) = -(toReal (companionS d B))ᵀ := by
    rw [← toReal_mul, companionS_mul_coxeter hB hup, toReal_neg, toReal_transpose]
  simp only [chiR]
  conv_rhs => rw [mulVec_mulVec, h, neg_mulVec, dotProduct_neg, neg_neg, dotProduct_mulVec,
    vecMul_transpose, dotProduct_comm]

/-- `Φ` preserves `χ₀`. -/
lemma chiR_coxeter_coxeterS (hB : IsSymz d B) (hup : UpperLabelled B)
    (x y : Fin n → ℝ) :
    chiR (companionS d B) (toReal (coxeter B) *ᵥ x) (toReal (coxeter B) *ᵥ y) =
      chiR (companionS d B) x y := by
  have h : (toReal (coxeter B))ᵀ * toReal (companionS d B) * toReal (coxeter B) =
      toReal (companionS d B) := by
    rw [← toReal_transpose, ← toReal_mul, ← toReal_mul,
      coxeter_preserves (companionS_mul_coxeter hB hup)]
  simp only [chiR]
  rw [← vecMul_transpose (toReal (coxeter B)) x, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, h]

/-- The forward left Perron eigenvector obtained from the weighted Euler form. -/
def ellPS (d : Fin n → ℤ) (sd : SpectralData B) : Fin n → ℝ := sd.ym ᵥ* toReal (companionS d B)

/-- The backward left Perron eigenvector obtained from the weighted Euler form. -/
def ellMS (d : Fin n → ℤ) (sd : SpectralData B) : Fin n → ℝ := sd.yp ᵥ* toReal (companionS d B)

def pFS (d : Fin n → ℤ) (sd : SpectralData B) : Fin n → ℝ := -ellPS d sd

def qFS (d : Fin n → ℤ) (sd : SpectralData B) : Fin n → ℝ := -ellMS d sd

lemma ellPS_dot (d : Fin n → ℤ) (sd : SpectralData B) (x : Fin n → ℝ) :
    ellPS d sd ⬝ᵥ x = chiR (companionS d B) sd.ym x := by
  simp [ellPS, chiR, dotProduct_mulVec]

lemma ellMS_dot (d : Fin n → ℤ) (sd : SpectralData B) (x : Fin n → ℝ) :
    ellMS d sd ⬝ᵥ x = chiR (companionS d B) sd.yp x := by
  simp [ellMS, chiR, dotProduct_mulVec]

/-- **Lemma `perron`(a)**: `ℓ⁺ ∘ Φ = ρ ℓ⁺`, `ℓ⁻ ∘ Φ = ρ⁻¹ ℓ⁻`. -/
lemma ellPS_coxeter (hB : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B)
    (x : Fin n → ℝ) : ellPS d sd ⬝ᵥ (toReal (coxeter B) *ᵥ x) = sd.ρ * (ellPS d sd ⬝ᵥ x) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hy : toReal (coxeter B) *ᵥ (sd.ρ • sd.ym) = sd.ym := by
    rw [mulVec_smul, sd.ym_eig, smul_smul, mul_inv_cancel₀ hρ, one_smul]
  rw [ellPS_dot, ellPS_dot]
  conv_lhs => rw [← hy]
  rw [chiR_coxeter_coxeterS hB hup]
  simp [chiR, smul_dotProduct]

lemma ellMS_coxeter (hB : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B)
    (x : Fin n → ℝ) : ellMS d sd ⬝ᵥ (toReal (coxeter B) *ᵥ x) = sd.ρ⁻¹ * (ellMS d sd ⬝ᵥ x) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hy : toReal (coxeter B) *ᵥ (sd.ρ⁻¹ • sd.yp) = sd.yp := by
    rw [mulVec_smul, sd.yp_eig, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  rw [ellMS_dot, ellMS_dot]
  conv_lhs => rw [← hy]
  rw [chiR_coxeter_coxeterS hB hup]
  simp [chiR, smul_dotProduct]

/-- Normalized projectives pair positively with the forward Perron functional. -/
lemma pFS_projClassS (hB : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) (i : Fin n) :
    ev (pFS d sd) (projClassS B i) = sd.ρ⁻¹ * ((d i : ℝ) * sd.ym i) := by
  rw [ev_eq_dotProduct, pFS, neg_dotProduct, ellPS_dot, chiR_mulVec_coxeterS hB hup, sd.ym_eig,
    neg_neg]
  have : chiR (companionS d B) (vR (projClassS B i)) (sd.ρ⁻¹ • sd.ym) =
      sd.ρ⁻¹ * chiR (companionS d B) (vR (projClassS B i)) sd.ym := by
    simp [chiR, mulVec_smul, dotProduct_smul]
  rw [this]
  congr 1
  have h := companionS_transpose_mulVec_projClassS hB i
  simp only [chiR]
  rw [dotProduct_mulVec, ← mulVec_transpose, ← toReal_transpose, toReal_mulVec, h]
  simp [vR, simple, dotProduct, Pi.single_apply]

/-- Normalized projectives pair positively with the backward Perron functional. -/
lemma qFS_projClassS (hB : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) (i : Fin n) :
    ev (qFS d sd) (projClassS B i) = sd.ρ * ((d i : ℝ) * sd.yp i) := by
  rw [ev_eq_dotProduct, qFS, neg_dotProduct, ellMS_dot, chiR_mulVec_coxeterS hB hup, sd.yp_eig,
    neg_neg]
  have : chiR (companionS d B) (vR (projClassS B i)) (sd.ρ • sd.yp) =
      sd.ρ * chiR (companionS d B) (vR (projClassS B i)) sd.yp := by
    simp [chiR, mulVec_smul, dotProduct_smul]
  rw [this]
  congr 1
  have h := companionS_transpose_mulVec_projClassS hB i
  simp only [chiR]
  rw [dotProduct_mulVec, ← mulVec_transpose, ← toReal_transpose, toReal_mulVec, h]
  simp [vR, simple, dotProduct, Pi.single_apply]

/-- Evaluation along all integral powers of a matrix unit from the single-step eigenvalue. -/
lemma ev_unit_zpowS (C : (Mat n)ˣ) {φ : Fin n → ℝ} {r₀ : ℝ} (hr₀ : r₀ ≠ 0)
    (hC : ∀ v, ev φ (C.val *ᵥ v) = r₀ * ev φ v) (m : ℤ) (v : Vec n) :
    ev φ (((C ^ m : (Mat n)ˣ).val) *ᵥ v) = r₀ ^ m * ev φ v := by
  have hCi (w : Vec n) : ev φ (((C⁻¹ : (Mat n)ˣ).val) *ᵥ w) = r₀⁻¹ * ev φ w := by
    have he := hC (((C⁻¹ : (Mat n)ˣ).val) *ᵥ w)
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at he
    rw [he, ← mul_assoc, inv_mul_cancel₀ hr₀, one_mul]
  have hpow (A : (Mat n)ˣ) (r : ℝ) (hA : ∀ w, ev φ (A.val *ᵥ w) = r * ev φ w)
      (k : ℕ) (w : Vec n) : ev φ (((A ^ k : (Mat n)ˣ).val) *ᵥ w) = r ^ k * ev φ w := by
    induction k generalizing w with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, ← mulVec_mulVec, ih, hA, mul_assoc]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa only [zpow_natCast] using hpow C r₀ hC k v
  · simpa only [_root_.zpow_neg, zpow_natCast, ← inv_pow] using hpow C⁻¹ r₀⁻¹ hCi k v

lemma ev_pFS_coxPowS (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ) (v : Vec n) :
    ev (pFS d sd) (coxPowS B m *ᵥ v) = sd.ρ ^ m * ev (pFS d sd) v := by
  refine ev_unit_zpowS (coxUnitS B) (by linarith [sd.one_lt]) (fun w => ?_) m v
  rw [coxUnitS_val_eq h hup, ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec, pFS,
    neg_dotProduct, neg_dotProduct, ellPS_coxeter h hup]
  ring

lemma ev_qFS_coxPowS (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ) (v : Vec n) :
    ev (qFS d sd) (coxPowS B m *ᵥ v) = sd.ρ ^ (-m) * ev (qFS d sd) v := by
  rw [_root_.zpow_neg, ← _root_.inv_zpow]
  refine ev_unit_zpowS (coxUnitS B) (inv_ne_zero (by linarith [sd.one_lt])) (fun w => ?_) m v
  rw [coxUnitS_val_eq h hup, ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec, qFS,
    neg_dotProduct, neg_dotProduct, ellMS_coxeter h hup]
  ring

lemma pFS_tclassS (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ) (i : Fin n) :
    ev (pFS d sd) (tclassS B m i) = sd.ρ ^ m * (sd.ρ⁻¹ * ((d i : ℝ) * sd.ym i)) := by
  rw [tclassS, ev_pFS_coxPowS h hup, pFS_projClassS h hup]

lemma qFS_tclassS (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ) (i : Fin n) :
    ev (qFS d sd) (tclassS B m i) = sd.ρ ^ (-m) * (sd.ρ * ((d i : ℝ) * sd.yp i)) := by
  rw [tclassS, ev_qFS_coxPowS h hup, qFS_projClassS h hup]

lemma pFS_tclassS_pos (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ) (i : Fin n) :
    0 < ev (pFS d sd) (tclassS B m i) := by
  rw [pFS_tclassS h hup]
  have hρ : 0 < sd.ρ := lt_trans zero_lt_one sd.one_lt
  have hd : 0 < (d i : ℝ) := by exact_mod_cast h.pos i
  exact mul_pos (zpow_pos hρ _) (mul_pos (inv_pos.2 hρ) (mul_pos hd (sd.ym_pos i)))

lemma qFS_tclassS_pos (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) (m : ℤ) (i : Fin n) :
    0 < ev (qFS d sd) (tclassS B m i) := by
  rw [qFS_tclassS h hup]
  have hρ : 0 < sd.ρ := lt_trans zero_lt_one sd.one_lt
  have hd : 0 < (d i : ℝ) := by exact_mod_cast h.pos i
  exact mul_pos (zpow_pos hρ _) (mul_pos hρ (mul_pos hd (sd.yp_pos i)))

/-- The axis value `p/q` of a transjective class. -/
noncomputable def tuS (d : Fin n → ℤ) (sd : SpectralData B) (x : ℤ × Fin n) : ℝ :=
  ev (pFS d sd) (tclassS B x.1 x.2) / ev (qFS d sd) (tclassS B x.1 x.2)

end QuiverMutation.SkewSel
