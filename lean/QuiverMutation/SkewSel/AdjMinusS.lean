import QuiverMutation.PsiLink
import QuiverMutation.SkewSel.AdjBoundsS

/-!
# Adjugate rows at `ρ⁻¹` for a species seed order (`rows_facts`, `λ₋` part)

`IsSymz d B`, `B` upper labelled, connected and wild, `Φ = coxeter B`, `Ψ = Φ⁻¹ = coxInvRS B` (the real form of
the integral inverse `(coxUnitS B).inv`), `ℓ⁻ = ellMS d sd`.

* `charpoly_coxInvRS`: `χ_Ψ = χ_Φ`. Over `ℝ` the weighted companion `U = D·companion B` is invertible,
  `Φ = −U⁻¹Uᵀ` and `Ψ = −U⁻ᵀU`, so `χ_Ψ = χ_{U(−U⁻ᵀ)} = χ_{(U(−U⁻ᵀ))ᵀ} = χ_Φ`.
* `ellMS_ym_eq`: `ℓ⁻·y⁻ = −ρ (ℓ⁺·y⁺)`, hence nonzero.
* `adj_coxeter_invS`: `adj(ρ⁻¹I − Φ)` is the rank-one matrix `c · y⁻ ℓ⁻ᵀ`, `c ≠ 0`.
* `adj_rows_minusS`: for `Φ L = L A` (`det L = ±1`) every row of `adj(ρ⁻¹I − A)` is a multiple of `ℓ⁻ ∘ L`.
* `exists_nonzero_rowsS`: both adjugates `adj(ρ^{±1}I − A)` have a nonzero entry.
* `rows_facts_minusS`: the `λ₋` part of `CertStage.rows_facts` in the `SeedHypsS` setting:
  `det(ρ⁻¹I − Φ_in) = 0` and `cC^{1−n} ≤ |adj(ρ⁻¹I − Φ_in)_{r₋ a}| ≤ cC` for a row with a nonzero entry.
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- `Φ⁻¹` as a real matrix (species). -/
noncomputable def coxInvRS (B : Mat n) : Matrix (Fin n) (Fin n) ℝ := toReal (coxUnitS B).inv

lemma coxeter_mul_coxInvRS (h : IsSymz d B) (hup : UpperLabelled B) :
    toReal (coxeter B) * coxInvRS B = 1 := by
  rw [coxInvRS, ← toReal_mul, ← coxUnitS_val_eq h hup, (coxUnitS B).val_inv, toReal_one]

lemma coxInvRS_mul_coxeter (h : IsSymz d B) (hup : UpperLabelled B) :
    coxInvRS B * toReal (coxeter B) = 1 := by
  rw [coxInvRS, ← toReal_mul, ← coxUnitS_val_eq h hup, (coxUnitS B).inv_val, toReal_one]

/-- The real weighted companion is invertible. -/
lemma isUnit_det_companionS_real (h : IsSymz d B) : IsUnit (toReal (companionS d B)).det := by
  rw [show (toReal (companionS d B)).det = (((companionS d B).det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
  exact isUnit_iff_ne_zero.2 (by exact_mod_cast det_companionS_ne_zero h)

/-- **`Φ⁻¹` and `Φ` have the same characteristic polynomial** (species). -/
lemma charpoly_coxInvRS (h : IsSymz d B) (hup : UpperLabelled B) :
    (coxInvRS B).charpoly = (toReal (coxeter B)).charpoly := by
  set U := toReal (companionS d B)
  set Φ := toReal (coxeter B)
  set Ψ := coxInvRS B
  set W := U⁻¹
  have hU := isUnit_det_companionS_real h
  have hWU : W * U = 1 := nonsing_inv_mul U hU
  have hUW : U * W = 1 := mul_nonsing_inv U hU
  have hUΦ : U * Φ = -Uᵀ := by
    rw [← toReal_mul, companionS_mul_coxeter h hup, toReal_neg, toReal_transpose]
  have hΦΨ := coxeter_mul_coxInvRS h hup
  have hΦ : Φ = -(W * Uᵀ) := by
    calc Φ = W * (U * Φ) := by rw [← Matrix.mul_assoc, hWU, Matrix.one_mul]
      _ = -(W * Uᵀ) := by rw [hUΦ, Matrix.mul_neg]
  have hUtΨ : Uᵀ * Ψ = -U := by
    have : U = -Uᵀ * Ψ := by
      calc U = U * (Φ * Ψ) := by rw [hΦΨ, Matrix.mul_one]
        _ = (U * Φ) * Ψ := by rw [Matrix.mul_assoc]
        _ = -Uᵀ * Ψ := by rw [hUΦ]
    calc Uᵀ * Ψ = -(-Uᵀ * Ψ) := by rw [Matrix.neg_mul, neg_neg]
      _ = -U := by rw [← this]
  have hWt : Wᵀ * Uᵀ = 1 := by rw [← transpose_mul, hUW, transpose_one]
  have hΨ : Ψ = -Wᵀ * U := by
    calc Ψ = Wᵀ * (Uᵀ * Ψ) := by rw [← Matrix.mul_assoc, hWt, Matrix.one_mul]
      _ = -Wᵀ * U := by rw [hUtΨ, Matrix.mul_neg, Matrix.neg_mul]
  rw [hΨ, Matrix.charpoly_mul_comm, ← Matrix.charpoly_transpose, hΦ]
  congr 1
  rw [transpose_mul, transpose_neg, transpose_transpose, Matrix.neg_mul]

variable (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B)
include h hup

lemma coxInvRS_ym : coxInvRS B *ᵥ sd.ym = sd.ρ • sd.ym := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have h1 : coxInvRS B *ᵥ (toReal (coxeter B) *ᵥ sd.ym) = sd.ym := by
    rw [mulVec_mulVec, coxInvRS_mul_coxeter h hup, one_mulVec]
  rw [sd.ym_eig, mulVec_smul] at h1
  calc coxInvRS B *ᵥ sd.ym = sd.ρ • (sd.ρ⁻¹ • (coxInvRS B *ᵥ sd.ym)) := by
        rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]
    _ = sd.ρ • sd.ym := by rw [h1]

/-- `ℓ⁻ ∘ Φ⁻¹ = ρ ℓ⁻`. -/
lemma ellMS_coxInvS (x : Fin n → ℝ) : ellMS d sd ⬝ᵥ (coxInvRS B *ᵥ x) = sd.ρ * (ellMS d sd ⬝ᵥ x) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have := ellMS_coxeter h hup sd (coxInvRS B *ᵥ x)
  rw [mulVec_mulVec, coxeter_mul_coxInvRS h hup, one_mulVec] at this
  rw [this, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]

omit hup in
lemma ellMS_ne_zero : ellMS d sd ≠ 0 := by
  intro h0
  have hU := isUnit_det_companionS_real h
  have hv := vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos
  apply hv
  rw [← vecMul_one sd.yp, ← mul_nonsing_inv _ hU, ← vecMul_vecMul]
  change ellMS d sd ᵥ* _ = 0
  rw [h0, zero_vecMul]

/-- `ℓ⁻(y⁻) = −ρ ℓ⁺(y⁺)`. -/
lemma ellMS_ym_eq : ellMS d sd ⬝ᵥ sd.ym = -sd.ρ * (ellPS d sd ⬝ᵥ sd.yp) := by
  rw [ellMS_dot, ellPS_dot, chiR_mulVec_coxeterS h hup, sd.yp_eig]
  simp [chiR, mulVec_smul, dotProduct_smul]

lemma ellMS_ym_ne_zero (hconn : IsConnected B) (hwild : IsWild B) : ellMS d sd ⬝ᵥ sd.ym ≠ 0 := by
  rw [ellMS_ym_eq h hup]
  have h1 := (axisFactsS h hup hconn hwild sd).ellP_yp
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  nlinarith

/-- The adjugate of `ρI − Φ⁻¹` is rank one along `y⁻ ℓ⁻ᵀ`. -/
theorem adj_coxInvS (hconn : IsConnected B) (hwild : IsWild B) (i j : Fin n) :
    adjugate (scalar (Fin n) sd.ρ - coxInvRS B) i j =
      eval sd.ρ (derivative (coxInvRS B).charpoly) / (ellMS d sd ⬝ᵥ sd.ym) * sd.ym i * ellMS d sd j :=
  adjugate_simple_eig _ (by rw [charpoly_coxInvRS h hup, charpoly_toReal_coxeter]; exact sd.simple)
    (coxInvRS_ym h hup sd) (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.ym_pos)
    (transpose_mulVec_eq_of_left (ellMS_coxInvS h hup sd)) (ellMS_ne_zero h sd)
    (ellMS_ym_ne_zero h hup sd hconn hwild) i j

/-- **The adjugate of `ρ⁻¹I − Φ` is rank one along `y⁻ ℓ⁻ᵀ`** (species `adj_coxeter_inv`). -/
theorem adj_coxeter_invS (hconn : IsConnected B) (hwild : IsWild B) : ∃ c : ℝ, c ≠ 0 ∧ ∀ i j,
    adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeter B)) i j = c * sd.ym i * ellMS d sd j := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hPhiPsi := coxeter_mul_coxInvRS h hup
  have hPsiPhi := coxInvRS_mul_coxeter h hup
  set M := (-sd.ρ⁻¹) • toReal (coxeter B)
  set N := (-sd.ρ) • coxInvRS B
  have hMN : M * N = 1 := by
    simp only [M, N, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPhiPsi]
    rw [show -sd.ρ * -sd.ρ⁻¹ = (1 : ℝ) by field_simp, one_smul]
  have hNM : N * M = 1 := by
    simp only [M, N, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPsiPhi]
    rw [show -sd.ρ⁻¹ * -sd.ρ = (1 : ℝ) by field_simp, one_smul]
  have hadjM : adjugate M = M.det • N := by
    have h1 : M * adjugate M = M.det • (1 : Matrix (Fin n) (Fin n) ℝ) := mul_adjugate M
    calc adjugate M = (N * M) * adjugate M := by rw [hNM, Matrix.one_mul]
      _ = N * (M.det • 1) := by rw [Matrix.mul_assoc, h1]
      _ = M.det • N := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hid : scalar (Fin n) sd.ρ⁻¹ - toReal (coxeter B) = M * (scalar (Fin n) sd.ρ - coxInvRS B) := by
    rw [Matrix.mul_sub, scalar_eq_smul_one, scalar_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
    simp only [M, Matrix.smul_mul, hPhiPsi, smul_smul]
    rw [show sd.ρ * -sd.ρ⁻¹ = (-1 : ℝ) by field_simp]
    simp only [neg_smul, one_smul]
    abel
  have hPsiEll : (coxInvRS B)ᵀ *ᵥ ellMS d sd = sd.ρ • ellMS d sd :=
    transpose_mulVec_eq_of_left (ellMS_coxInvS h hup sd)
  have hC : eval sd.ρ (derivative (coxInvRS B).charpoly) / (ellMS d sd ⬝ᵥ sd.ym) ≠ 0 :=
    div_ne_zero (eval_derivative_ne_zero_of_simple
      (by rw [charpoly_coxInvRS h hup, charpoly_toReal_coxeter]; exact sd.simple))
      (ellMS_ym_ne_zero h hup sd hconn hwild)
  have hdetM : M.det ≠ 0 := by
    intro h0
    have := congrArg det hMN
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  refine ⟨eval sd.ρ (derivative (coxInvRS B).charpoly) / (ellMS d sd ⬝ᵥ sd.ym) * M.det * (-sd.ρ * sd.ρ),
    mul_ne_zero (mul_ne_zero hC hdetM) (by nlinarith [hρ, mul_self_pos.2 hρ]), fun i j => ?_⟩
  rw [hid, adjugate_mul_distrib, hadjM, Matrix.mul_smul, Matrix.smul_apply, mul_apply]
  simp only [adj_coxInvS h hup sd hconn hwild, N, Matrix.smul_apply, smul_eq_mul]
  have hrow : ∑ k, ellMS d sd k * coxInvRS B k j = sd.ρ * ellMS d sd j := by
    have := congrFun hPsiEll j
    simpa [mulVec, dotProduct, transpose_apply, mul_comm] using this
  set C := eval sd.ρ (derivative (coxInvRS B).charpoly) / ellMS d sd ⬝ᵥ sd.ym
  have hsum : ∑ x, C * sd.ym i * ellMS d sd x * (-sd.ρ * coxInvRS B x j) =
      C * sd.ym i * (-sd.ρ) * ∑ k, ellMS d sd k * coxInvRS B k j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hrow]; ring

variable (hconn : IsConnected B) (hwild : IsWild B) {L A : Mat n} (hdetL : IsUnit L.det)
  (hcox : coxeter B * L = L * A)
include hconn hwild hdetL hcox

/-- **The `ρ⁻¹` adjugate rows are multiples of `ℓ⁻ ∘ L`.** -/
theorem adj_rows_minusS (r : Fin n) : ∃ bm : ℝ, ∀ a,
    adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal A) r a = bm * ev (ellMS d sd) (L *ᵥ simple a) := by
  have hdetP : IsUnit (toReal L).det := by
    rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  have hPQ : toReal L * (toReal L)⁻¹ = 1 := mul_nonsing_inv _ hdetP
  have hQP : (toReal L)⁻¹ * toReal L = 1 := nonsing_inv_mul _ hdetP
  obtain ⟨cm, -, hadjm⟩ := adj_coxeter_invS h hup sd hconn hwild
  refine ⟨cm * ((toReal L)⁻¹ *ᵥ sd.ym) r, fun a => ?_⟩
  rw [scalar_sub_conj h hup hconn hwild hdetL hcox, adjugate_conj hPQ hQP,
    conj_rank_one_apply hadjm r a, mulVec_transpose, Accel.vecMul_toReal_apply]

/-- **Both adjugates `adj(ρ^{±1}I − A)` have a nonzero entry.** -/
theorem exists_nonzero_rowsS :
    (∃ rp a, adjugate (scalar (Fin n) sd.ρ - toReal A) rp a ≠ 0) ∧
      (∃ rm a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal A) rm a ≠ 0) := by
  refine ⟨exists_nonzero_rowS h hup hconn hwild sd hdetL hcox, ?_⟩
  have hdetP : IsUnit (toReal L).det := by
    rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  have hPQ : toReal L * (toReal L)⁻¹ = 1 := mul_nonsing_inv _ hdetP
  have hQP : (toReal L)⁻¹ * toReal L = 1 := nonsing_inv_mul _ hdetP
  have hQv : ∀ v : Fin n → ℝ, v ≠ 0 → (toReal L)⁻¹ *ᵥ v ≠ 0 := fun v hv h' =>
    hv (by rw [← one_mulVec v, ← hPQ, ← mulVec_mulVec, h', mulVec_zero])
  have hQPt : ((toReal L)⁻¹)ᵀ * (toReal L)ᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  have hPv : ∀ v : Fin n → ℝ, v ≠ 0 → (toReal L)ᵀ *ᵥ v ≠ 0 := fun v hv h' =>
    hv (by rw [← one_mulVec v, ← hQPt, ← mulVec_mulVec, h', mulVec_zero])
  have hex : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i, v i ≠ 0 := fun v hv => by
    by_contra h'; push Not at h'; exact hv (funext h')
  obtain ⟨cm, hcm, hadjm⟩ := adj_coxeter_invS h hup sd hconn hwild
  obtain ⟨r2, hr2⟩ := hex _ (hQv _ (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.ym_pos))
  obtain ⟨a2, ha2⟩ := hex _ (hPv _ (ellMS_ne_zero h sd))
  refine ⟨r2, a2, ?_⟩
  rw [scalar_sub_conj h hup hconn hwild hdetL hcox, adjugate_conj hPQ hQP, conj_rank_one_apply hadjm]
  exact mul_ne_zero (mul_ne_zero hcm hr2) ha2

end QuiverMutation.SkewSel

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ}

/-- `ℓ⁻` does not vanish on real roots. -/
lemma ellM_neS {d : Fin n → ℤ} {B : Mat n} (h : IsSymz d B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    ev (ellMS d sd) v ≠ 0 := by
  have := ((axisFactsS h hup hconn hwild sd).pq_ne hv).2
  rwa [qFS, ev_negS, neg_ne_zero] at this

/-- **The `λ₋` adjugate row facts at a species seed order** (the `ρ⁻¹` part of `CertStage.rows_facts`). -/
theorem rows_facts_minusS {d0 d : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (hS : SeedHypsS d0 d B0 B' σ L) {β : ℕ} (hβ : ∀ i j, |B' i j| ≤ β) {rm : Fin n}
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeterAtS B' σ)) rm a ≠ 0) :
    (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeterAtS B' σ)).det = 0 ∧
    ∀ a, 1 ≤ |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeterAtS B' σ)) rm a| * cC n β ^ (n - 1) ∧
      |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeterAtS B' σ)) rm a| ≤ cC n β := by
  have hn : 0 < n := pos_of_spectralData sd
  have hβ' : ∀ i j, |relabel σ B' i j| ≤ β := fun i j => by simpa [relabel_apply] using hβ (σ i) (σ j)
  set c := coxeterAtS B' σ with hc
  have hcharp : (coxeter B0).charpoly = c.charpoly := charpoly_eq_of_conj hS.det hS.coxeter
  have hρiroot : (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot ((sd.ρ⁻¹ : ℝ) : ℂ) := by
    rw [← hcharp]; exact Caps.isRoot_of_eig sd.ym_eig (vec_ne_zero_of_pos hn sd.ym_pos)
  have hcpR : (toReal (coxeter B0)).charpoly = (toReal c).charpoly := by
    rw [show toReal (coxeter B0) = (coxeter B0).map (Int.castRingHom ℝ) from rfl,
      show toReal c = c.map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map, Matrix.charpoly_map, hcharp]
  have hdet2 : (scalar (Fin n) sd.ρ⁻¹ - toReal c).det = 0 := by
    rw [← Matrix.eval_charpoly, ← hcpR, Matrix.eval_charpoly]
    exact CertStage.det_eq_zero_of_eig sd.ym_eig (vec_ne_zero_of_pos hn sd.ym_pos)
  obtain ⟨bm, hbm⟩ := adj_rows_minusS h0 hup sd hconn hwild hS.det hS.coxeter rm
  have hbm0 : bm ≠ 0 := by
    obtain ⟨a, ha⟩ := hm0; rw [hbm] at ha; intro h; exact ha (by rw [h, zero_mul])
  refine ⟨hdet2, fun a => ?_⟩
  have hne0 : adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal c) rm a ≠ 0 := by
    rw [hbm]; exact mul_ne_zero hbm0 (ellM_neS h0 hup hconn hwild sd (hS.frame.2.1 a))
  have := adj_entry_boundsS hβ' (μ := sd.ρ⁻¹) hρiroot rm a
  exact ⟨this.2 hne0, this.1⟩

end QuiverMutation.SkewSel
