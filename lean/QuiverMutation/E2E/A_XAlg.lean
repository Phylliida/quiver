import QuiverMutation.E2E.A_XBase

/-!
# E2E (A9): Theorem X′, the algebra of the balanced rows

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A9). At a connected wild acyclic seed `B` with frame `L`
(`Lᵀ U₀ L = U`, `U₀ = companion B`, `Φ L = L c`, `c = reflProd (U + Uᵀ) simple`):

* `adjM0`: `M₀ = ρ⁻¹U₀ + U₀ᵀ` has `adj M₀ = D · y⁻ (y⁺)ᵀ` with `D ≠ 0` (`adj_coxeter_inv`, `U₀Φ = −U₀ᵀ`);
* `adjMU`: `M = ρ⁻¹U + Uᵀ = Lᵀ M₀ L` has `adj M = D · w xᵀ`, `x = L⁻¹y⁺`, `w = L⁻¹y⁻`;
* `adj_rho_input`, `adj_rhoinv_input`: `adj(ρI − c) = ρ^{n−1} D · x (wᵀU)` and `adj(ρ⁻¹I − c) = D · w (xᵀU)` (the
  balanced row `ρ^{n−1} adj(ρ⁻¹I − c)` carries the same scalar `ρ^{n−1} D`);
* `ellP_L`, `ellM_L`: `ℓ⁺ ∘ L = wᵀU`, `ℓ⁻ ∘ L = xᵀU`;
* `psiB_split`: `psiB(e_a) = s·adj(ρI − c)_{r₊a} + ε s⁻¹ ρ^{n−1} adj(ρ⁻¹I − c)_{r₋a}`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- `M₀ = ρ⁻¹U₀ + U₀ᵀ` (`U₀ = companion B`). -/
noncomputable def M0X {B : Mat n} (sd : SpectralData B) : Matrix (Fin n) (Fin n) ℝ :=
  sd.ρ⁻¹ • toReal (companion B) + (toReal (companion B))ᵀ

/-- `M = ρ⁻¹U + Uᵀ`. -/
noncomputable def MUX (ρ : ℝ) (U : Mat n) : Matrix (Fin n) (Fin n) ℝ := ρ⁻¹ • toReal U + (toReal U)ᵀ

lemma toReal_det (M : Mat n) : (toReal M).det = ((M.det : ℤ) : ℝ) := (RingHom.map_det _ _).symm

lemma adjugate_eq_inv_of_det_one {A : Matrix (Fin n) (Fin n) ℝ} (h : A.det = 1) : adjugate A = A⁻¹ := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]

lemma toReal_unitri_det {V : Mat n} (hV : IsUnitri V) : (toReal V).det = 1 := by
  rw [toReal_det, det_eq_one_of_unitri hV]; simp

lemma toReal_unitri_isUnit {V : Mat n} (hV : IsUnitri V) : IsUnit (toReal V).det := by
  rw [toReal_unitri_det hV]; exact isUnit_one

section Seed

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

/-- **`adj M₀` is rank one along `y⁻ (y⁺)ᵀ`.** -/
theorem adjM0 : ∃ D : ℝ, D ≠ 0 ∧ ∀ i j, adjugate (M0X sd) i j = D * sd.ym i * sd.yp j := by
  obtain ⟨cm, hcm, hadj⟩ := adj_coxeter_inv hskew hup hconn hwild sd
  set U0 := toReal (companion B) with hU0
  have hM0 : M0X sd = U0 * (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeter B)) := by
    rw [Matrix.mul_sub, scalar_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, hU0, ← toReal_mul,
      companion_mul_coxeter hskew hup, toReal_neg, toReal_transpose, M0X, sub_neg_eq_add]
  have hdet : U0.det = 1 := toReal_unitri_det (companion_isUnitri B)
  have hinv : U0 * U0⁻¹ = 1 := mul_nonsing_inv U0 (by rw [hdet]; exact isUnit_one)
  refine ⟨cm, hcm, fun i j => ?_⟩
  rw [hM0, adjugate_mul_distrib, adjugate_eq_inv_of_det_one hdet, mul_apply]
  simp only [hadj]
  have hrow : ∑ k, ellM sd k * U0⁻¹ k j = sd.yp j := by
    have : ellM sd ᵥ* U0⁻¹ = sd.yp := by
      rw [ellM, vecMul_vecMul, ← hU0, hinv, vecMul_one]
    have h := congrFun this j
    simpa [vecMul, dotProduct] using h
  calc ∑ k, cm * sd.ym i * ellM sd k * U0⁻¹ k j = cm * sd.ym i * ∑ k, ellM sd k * U0⁻¹ k j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = cm * sd.ym i * sd.yp j := by rw [hrow]

end Seed

section Frame

variable {B L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)

/-- `x = L⁻¹ y⁺`. -/
noncomputable def xX (sd : SpectralData B) (L : Mat n) : Fin n → ℝ := (toReal L)⁻¹ *ᵥ sd.yp

/-- `w = L⁻¹ y⁻`. -/
noncomputable def wX (sd : SpectralData B) (L : Mat n) : Fin n → ℝ := (toReal L)⁻¹ *ᵥ sd.ym

include hgram hU

lemma detL_isUnit : IsUnit (toReal L).det := by
  have h := det_isUnit_of_gram (companion_isUnitri B) hU hgram
  rw [toReal_det]; exact h.map (Int.castRingHom ℝ)

lemma detL_sq : (toReal L).det * (toReal L).det = 1 := by
  have h := det_isUnit_of_gram (companion_isUnitri B) hU hgram
  rw [toReal_det]
  rcases Int.isUnit_iff.1 h with h1 | h1 <;> rw [h1] <;> norm_num

lemma gramR : (toReal L)ᵀ * toReal (companion B) * toReal L = toReal U := by
  rw [← toReal_transpose, ← toReal_mul, ← toReal_mul, hgram]

/-- `M = Lᵀ M₀ L`. -/
lemma MUX_eq (sd : SpectralData B) : MUX sd.ρ U = (toReal L)ᵀ * M0X sd * toReal L := by
  rw [MUX, M0X, ← gramR hgram hU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- **`adj M = D · w xᵀ`.** -/
lemma adjMU (sd : SpectralData B) {D : ℝ} (hD : ∀ i j, adjugate (M0X sd) i j = D * sd.ym i * sd.yp j)
    (i j : Fin n) : adjugate (MUX sd.ρ U) i j = D * wX sd L i * xX sd L j := by
  set LR := toReal L with hLR
  have hu := detL_isUnit hgram hU
  have hsq : LR.det * LR.det = 1 := detL_sq hgram hU
  have hadjL : adjugate LR = LR.det • LR⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hu.ne_zero, one_smul]
  have hadjLT : adjugate LRᵀ = LR.det • (LR⁻¹)ᵀ := by
    rw [← adjugate_transpose, hadjL, transpose_smul]
  rw [MUX_eq hgram hU sd, adjugate_mul_distrib, adjugate_mul_distrib, hadjL, hadjLT]
  have e : LR.det • LR⁻¹ * (adjugate (M0X sd) * LR.det • (LR⁻¹)ᵀ) =
      LR⁻¹ * adjugate (M0X sd) * (LR⁻¹)ᵀ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [hsq, one_smul]
  rw [e, conj_rank_one_apply (c := D) (y := sd.ym) (ℓ := sd.yp) hD, transpose_transpose]
  rfl

omit hgram in
/-- `M = U (ρ⁻¹I − c)`. -/
lemma MUX_eq_inv (ρ : ℝ) :
    MUX ρ U = toReal U * (scalar (Fin n) ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) := by
  rw [Matrix.mul_sub, scalar_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, ← toReal_mul,
    mul_reflProd_simple hU, toReal_neg, toReal_transpose, MUX, sub_neg_eq_add]

omit hgram in
/-- `ρ Mᵀ = U (ρI − c)`. -/
lemma MUX_eq_rho {ρ : ℝ} (hρ : ρ ≠ 0) :
    ρ • (MUX ρ U)ᵀ = toReal U * (scalar (Fin n) ρ - toReal (reflProd (U + Uᵀ) simple)) := by
  rw [Matrix.mul_sub, scalar_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, ← toReal_mul,
    mul_reflProd_simple hU, toReal_neg, toReal_transpose, MUX, sub_neg_eq_add, transpose_add,
    transpose_smul, transpose_transpose, smul_add, smul_smul, mul_inv_cancel₀ hρ, one_smul, add_comm]

/-- **`adj(ρ⁻¹I − c) = D · w (xᵀU)`.** -/
lemma adj_rhoinv_input (sd : SpectralData B) {D : ℝ}
    (hD : ∀ i j, adjugate (M0X sd) i j = D * sd.ym i * sd.yp j) (r e : Fin n) :
    adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) r e =
      D * wX sd L r * (xX sd L ᵥ* toReal U) e := by
  set A := scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple) with hA
  have hdet := toReal_unitri_det hU
  have h1 : adjugate (MUX sd.ρ U) = adjugate A * (toReal U)⁻¹ := by
    rw [MUX_eq_inv hU, adjugate_mul_distrib, adjugate_eq_inv_of_det_one hdet]
  have h2 : adjugate A = adjugate (MUX sd.ρ U) * toReal U := by
    rw [h1, Matrix.mul_assoc, nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one), Matrix.mul_one]
  rw [h2, mul_apply]
  simp only [adjMU hgram hU sd hD]
  simp only [vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **`adj(ρI − c) = ρ^{n−1} D · x (wᵀU)`.** -/
lemma adj_rho_input (sd : SpectralData B) {D : ℝ}
    (hD : ∀ i j, adjugate (M0X sd) i j = D * sd.ym i * sd.yp j) (r e : Fin n) :
    adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) r e =
      sd.ρ ^ (n - 1) * D * xX sd L r * (wX sd L ᵥ* toReal U) e := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  set A := scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple) with hA
  have hdet := toReal_unitri_det hU
  have h1 : adjugate (sd.ρ • (MUX sd.ρ U)ᵀ) = adjugate A * (toReal U)⁻¹ := by
    rw [MUX_eq_rho hU hρ, adjugate_mul_distrib, adjugate_eq_inv_of_det_one hdet]
  have h2 : adjugate A = adjugate (sd.ρ • (MUX sd.ρ U)ᵀ) * toReal U := by
    rw [h1, Matrix.mul_assoc, nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one), Matrix.mul_one]
  rw [h2, adjugate_smul, ← adjugate_transpose, Fintype.card_fin, Matrix.smul_mul, Matrix.smul_apply,
    mul_apply, smul_eq_mul]
  simp only [transpose_apply, adjMU hgram hU sd hD]
  simp only [vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **`ℓ⁺ ∘ L = wᵀU`.** -/
lemma ellP_L (sd : SpectralData B) (v : Vec n) :
    ev (ellP sd) (L *ᵥ v) = (wX sd L ᵥ* toReal U) ⬝ᵥ vR v := by
  have hu := detL_isUnit hgram hU
  have hU0L : toReal (companion B) * toReal L = ((toReal L)⁻¹)ᵀ * toReal U := by
    rw [← gramR hgram hU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
      mul_nonsing_inv _ hu, transpose_one, Matrix.one_mul]
  rw [ev_eq_dotProduct, ← toReal_mulVec, dotProduct_mulVec, ellP, vecMul_vecMul, hU0L,
    ← vecMul_vecMul, vecMul_transpose]
  rfl

/-- **`ℓ⁻ ∘ L = xᵀU`.** -/
lemma ellM_L (sd : SpectralData B) (v : Vec n) :
    ev (ellM sd) (L *ᵥ v) = (xX sd L ᵥ* toReal U) ⬝ᵥ vR v := by
  have hu := detL_isUnit hgram hU
  have hU0L : toReal (companion B) * toReal L = ((toReal L)⁻¹)ᵀ * toReal U := by
    rw [← gramR hgram hU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
      mul_nonsing_inv _ hu, transpose_one, Matrix.one_mul]
  rw [ev_eq_dotProduct, ← toReal_mulVec, dotProduct_mulVec, ellM, vecMul_vecMul, hU0L,
    ← vecMul_vecMul, vecMul_transpose]
  rfl

end Frame

/-! ### The balanced functional -/

lemma vR_simple (e : Fin n) : vR (simple e : Vec n) = Pi.single e 1 := by
  ext i; simp [vR, simple, Pi.single_apply]

/-- **`psiB` splits into the two adjugate rows**: `psiB(e_a) = s·adj(ρI − c)_{r₊a} + ε s⁻¹ ρ^{n−1}
adj(ρ⁻¹I − c)_{r₋a}`, `s = t^j`, `t^{2n+1} = ρ`. -/
lemma psiB_split (U : Mat n) {t ρ : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = ρ) (rp rm : Fin n) (ε : ℤ)
    (j : ℕ) (a : Fin n) :
    Exact.psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t a =
      t ^ j * adjugate (scalar (Fin n) ρ - toReal (reflProd (U + Uᵀ) simple)) rp a +
        ε * (t ^ j)⁻¹ * (ρ ^ (n - 1) *
          adjugate (scalar (Fin n) ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a) := by
  have hρ : ρ ≠ 0 := by rw [← htq]; positivity
  rw [adjugate_scalar_sub_eq, adjugate_scalar_sub_eq, length_adjC]
  unfold Exact.psiB
  rw [length_adjC, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  have e1 : t ^ ((2 * n + 1) * k + j) = t ^ j * ρ ^ k := by rw [pow_add, pow_mul, htq, mul_comm]
  have e2 : t ^ ((2 * n + 1) * (n - 1 - k)) = ρ ^ (n - 1) * (ρ⁻¹) ^ k := by
    rw [pow_mul, htq, inv_pow, pow_sub₀ ρ hρ (by omega)]
  rw [e1, e2]
  ring

variable {B L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)

include hgram hU in
/-- The rows in terms of `ℓ⁺ ∘ L`, `ℓ⁻ ∘ L`. -/
lemma adj_rows_X (sd : SpectralData B) {D : ℝ}
    (hD : ∀ i j, adjugate (M0X sd) i j = D * sd.ym i * sd.yp j) (r e : Fin n) :
    adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) r e =
        sd.ρ ^ (n - 1) * D * xX sd L r * ev (ellP sd) (L *ᵥ simple e) ∧
      adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) r e =
        D * wX sd L r * ev (ellM sd) (L *ᵥ simple e) := by
  rw [ellP_L hgram hU, ellM_L hgram hU, vR_simple, dotProduct_single, dotProduct_single, mul_one, mul_one]
  exact ⟨adj_rho_input hgram hU sd hD r e, adj_rhoinv_input hgram hU sd hD r e⟩

include hgram hU in
/-- **The beacon is `κ · φ_u ∘ L`**: with `σ = sgn(D x_{r₊})`, `ε = −sgn(x_{r₊} w_{r₋})`, for every grid index
`j`, `σ psiB_j = κ_j · φ_{u_j} ∘ L` with `κ_j = ρ^{n−1}|D| s |x_{r₊}|`, `u_j = |w_{r₋}| / (|x_{r₊}| s²)`,
`s = t^j`. -/
theorem psiX_phiU (sd : SpectralData B) {D : ℝ}
    (hD : ∀ i j, adjugate (M0X sd) i j = D * sd.ym i * sd.yp j) (hD0 : D ≠ 0) {rp rm : Fin n}
    (hx : xX sd L rp ≠ 0) (hw : wX sd L rm ≠ 0) {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) :
    ∃ σ ε : ℤ, (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ ∀ (j : ℕ) (v : Vec n),
      ev (psiX U rp rm σ ε j t) v = (sd.ρ ^ (n - 1) * |D| * t ^ j * |xX sd L rp|) *
        ev (phiU sd (|wX sd L rm| / (|xX sd L rp| * (t ^ j) ^ 2))) (L *ᵥ v) := by
  set x := xX sd L rp with hxdef
  set w := wX sd L rm with hwdef
  refine ⟨if 0 < D * x then 1 else -1, if 0 < x * w then -1 else 1, by split_ifs <;> simp,
    by split_ifs <;> simp, fun j v => ?_⟩
  have hs : 0 < t ^ j := pow_pos ht j
  -- the coefficient identities
  set σr : ℝ := ((if 0 < D * x then 1 else -1 : ℤ) : ℝ) with hσr
  set εr : ℝ := ((if 0 < x * w then -1 else 1 : ℤ) : ℝ) with hεr
  have h1 : σr * (D * x) = |D * x| := by
    rw [hσr]; split_ifs with h
    · push_cast; rw [abs_of_pos h]; ring
    · push_cast; rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) (mul_ne_zero hD0 hx))]; ring
  have h2 : εr * (x * w) = -|x * w| := by
    rw [hεr]; split_ifs with h
    · push_cast; rw [abs_of_pos h]; ring
    · push_cast; rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) (mul_ne_zero hx hw))]; ring
  have hσ : σr * D * x = |D| * |x| := by rw [← abs_mul, ← h1]; ring
  have hσε : σr * D * εr * w = -(|D| * |w|) := by
    have hxx : x * x ≠ 0 := mul_ne_zero hx hx
    have hsq : |x| * |x| = x * x := abs_mul_abs_self x
    have : σr * D * εr * w * (x * x) = -(|D| * |w|) * (x * x) := by
      calc σr * D * εr * w * (x * x) = (σr * (D * x)) * (εr * (x * w)) := by ring
        _ = |D * x| * (-|x * w|) := by rw [h1, h2]
        _ = -(|D| * |w|) * (|x| * |x|) := by rw [abs_mul, abs_mul]; ring
        _ = -(|D| * |w|) * (x * x) := by rw [hsq]
    exact mul_right_cancel₀ hxx this
  -- per coordinate
  have hcoord : ∀ e, psiX U rp rm (if 0 < D * x then 1 else -1) (if 0 < x * w then -1 else 1) j t e =
      (sd.ρ ^ (n - 1) * |D| * t ^ j * |x|) *
        ev (phiU sd (|w| / (|x| * (t ^ j) ^ 2))) (L *ᵥ simple e) := by
    intro e
    obtain ⟨hr1, -⟩ := adj_rows_X hgram hU sd hD rp e
    obtain ⟨-, hr2⟩ := adj_rows_X hgram hU sd hD rm e
    have hx0 : 0 < |x| := abs_pos.2 hx
    have hphi : ev (phiU sd (|w| / (|x| * (t ^ j) ^ 2))) (L *ᵥ simple e) =
        ev (ellP sd) (L *ᵥ simple e) - |w| / (|x| * (t ^ j) ^ 2) * ev (ellM sd) (L *ᵥ simple e) := by
      simp only [phiU, pF, qF, ev, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [psiX, Pi.smul_apply, smul_eq_mul]
    rw [psiB_split U ht htq, hr1, hr2, hphi, ← hxdef, ← hwdef]
    set P := ev (ellP sd) (L *ᵥ simple e)
    set Q := ev (ellM sd) (L *ᵥ simple e)
    have hR : sd.ρ ^ (n - 1) * |D| * t ^ j * |x| * (P - |w| / (|x| * (t ^ j) ^ 2) * Q) =
        sd.ρ ^ (n - 1) * t ^ j * P * (|D| * |x|) - sd.ρ ^ (n - 1) * (t ^ j)⁻¹ * Q * (|D| * |w|) := by
      field_simp
    rw [hR]
    linear_combination (sd.ρ ^ (n - 1) * t ^ j * P) * hσ + (sd.ρ ^ (n - 1) * (t ^ j)⁻¹ * Q) * hσε
  rw [Caps.ev_mulVec_expand (phiU sd _) L v]
  show ∑ i, psiX U rp rm (if 0 < D * x then 1 else -1) (if 0 < x * w then -1 else 1) j t i * (v i : ℝ) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hcoord e]; ring

include hgram hU in
/-- **The maximizing rows** give `|x_r| ≤ |x_{r₊}|` and `|w_r| ≤ |w_{r₋}|`, and the rows, `D`, `x_{r₊}`, `w_{r₋}`
are nonzero. -/
theorem max_rows_X (sd : SpectralData B) {D : ℝ}
    (hD : ∀ i j, adjugate (M0X sd) i j = D * sd.ym i * sd.yp j) {rp rm : Fin n}
    (hpmax : ∀ r a, |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a|)
    (hmmax : ∀ r a, |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a|)
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0) :
    D ≠ 0 ∧ xX sd L rp ≠ 0 ∧ wX sd L rm ≠ 0 ∧ (∀ r, |xX sd L r| ≤ |xX sd L rp|) ∧
      (∀ r, |wX sd L r| ≤ |wX sd L rm|) := by
  obtain ⟨a0, ha0⟩ := hp0
  obtain ⟨b0, hb0⟩ := hm0
  rw [(adj_rows_X hgram hU sd hD rp a0).1] at ha0
  rw [(adj_rows_X hgram hU sd hD rm b0).2] at hb0
  have hD0 : D ≠ 0 := fun h => ha0 (by rw [h]; ring)
  have hx0 : xX sd L rp ≠ 0 := fun h => ha0 (by rw [h]; ring)
  have hw0 : wX sd L rm ≠ 0 := fun h => hb0 (by rw [h]; ring)
  have hP0 : ev (ellP sd) (L *ᵥ simple a0) ≠ 0 := fun h => ha0 (by rw [h]; ring)
  have hQ0 : ev (ellM sd) (L *ᵥ simple b0) ≠ 0 := fun h => hb0 (by rw [h]; ring)
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  refine ⟨hD0, hx0, hw0, fun r => ?_, fun r => ?_⟩
  · have h := hpmax r a0
    rw [(adj_rows_X hgram hU sd hD r a0).1, (adj_rows_X hgram hU sd hD rp a0).1] at h
    have hc : 0 < |sd.ρ ^ (n - 1) * D| * |ev (ellP sd) (L *ᵥ simple a0)| :=
      mul_pos (abs_pos.2 (mul_ne_zero (pow_ne_zero _ hρ.ne') hD0)) (abs_pos.2 hP0)
    have e1 : |sd.ρ ^ (n - 1) * D * xX sd L r * ev (ellP sd) (L *ᵥ simple a0)| =
        |xX sd L r| * (|sd.ρ ^ (n - 1) * D| * |ev (ellP sd) (L *ᵥ simple a0)|) := by
      rw [abs_mul, abs_mul]; ring
    have e2 : |sd.ρ ^ (n - 1) * D * xX sd L rp * ev (ellP sd) (L *ᵥ simple a0)| =
        |xX sd L rp| * (|sd.ρ ^ (n - 1) * D| * |ev (ellP sd) (L *ᵥ simple a0)|) := by
      rw [abs_mul, abs_mul]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h hc
  · have h := hmmax r b0
    rw [(adj_rows_X hgram hU sd hD r b0).2, (adj_rows_X hgram hU sd hD rm b0).2] at h
    have hc : 0 < |D| * |ev (ellM sd) (L *ᵥ simple b0)| := mul_pos (abs_pos.2 hD0) (abs_pos.2 hQ0)
    have e1 : |D * wX sd L r * ev (ellM sd) (L *ᵥ simple b0)| =
        |wX sd L r| * (|D| * |ev (ellM sd) (L *ᵥ simple b0)|) := by
      rw [abs_mul, abs_mul]; ring
    have e2 : |D * wX sd L rm * ev (ellM sd) (L *ᵥ simple b0)| =
        |wX sd L rm| * (|D| * |ev (ellM sd) (L *ᵥ simple b0)|) := by
      rw [abs_mul, abs_mul]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h hc

include hgram hU in
/-- **The start heights**: `|ℓ⁺(L e)| ≤ nβ·max|w|` and `|ℓ⁻(L e)| ≤ nβ·max|x|`. -/
lemma ell_L_le (sd : SpectralData B) {β : ℕ} (hβ : ∀ i k, |U i k| ≤ β) {a b : ℝ}
    (ha : ∀ r, |xX sd L r| ≤ a) (hb : ∀ r, |wX sd L r| ≤ b) (e : Fin n) :
    |ev (ellP sd) (L *ᵥ simple e)| ≤ n * β * b ∧ |ev (ellM sd) (L *ᵥ simple e)| ≤ n * β * a := by
  rw [ellP_L hgram hU, ellM_L hgram hU, vR_simple, dotProduct_single, dotProduct_single, mul_one, mul_one]
  have key : ∀ (z : Fin n → ℝ) (c : ℝ), (∀ r, |z r| ≤ c) → |(z ᵥ* toReal U) e| ≤ n * β * c := by
    intro z c hz
    simp only [vecMul, dotProduct]
    calc |∑ k, z k * toReal U k e| ≤ ∑ k, |z k * toReal U k e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, c * β := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |toReal U k e| ≤ β := by
            simp only [toReal, Matrix.map_apply, eq_intCast]
            exact_mod_cast hβ k e
          exact mul_le_mul (hz k) h1 (abs_nonneg _) ((abs_nonneg _).trans (hz k))
      _ = n * β * c := by simp; ring
  exact ⟨key _ b hb, key _ a ha⟩

/-- `|M_{ij}| ≤ 2β`. -/
lemma abs_MUX_le {ρ : ℝ} (hρ : 1 ≤ ρ) {β : ℕ} (hβ : ∀ i k, |U i k| ≤ β) (i j : Fin n) :
    |MUX ρ U i j| ≤ 2 * β := by
  have h1 : |toReal U i j| ≤ β := by
    simp only [toReal, Matrix.map_apply, eq_intCast]; exact_mod_cast hβ i j
  have h2 : |toReal U j i| ≤ β := by
    simp only [toReal, Matrix.map_apply, eq_intCast]; exact_mod_cast hβ j i
  have hr : 0 < ρ⁻¹ := inv_pos.2 (by linarith)
  have hr1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  simp only [MUX, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply]
  calc |ρ⁻¹ * toReal U i j + toReal U j i| ≤ |ρ⁻¹ * toReal U i j| + |toReal U j i| := abs_add_le _ _
    _ = ρ⁻¹ * |toReal U i j| + |toReal U j i| := by rw [abs_mul, abs_of_pos hr]
    _ ≤ 1 * β + β := by gcongr
    _ = 2 * β := by ring

/-- **Leibniz**: every adjugate entry of `M` is `≤ n! (2β)^n` (`1 ≤ β`). -/
lemma abs_adj_MUX_le {ρ : ℝ} (hρ : 1 ≤ ρ) {β : ℕ} (hβ1 : 1 ≤ β) (hβ : ∀ i k, |U i k| ≤ β) (i j : Fin n) :
    |adjugate (MUX ρ U) i j| ≤ n.factorial * (2 * β) ^ n := by
  rw [adjugate_apply]
  have hx : ∀ a b, |(MUX ρ U).updateRow j (Pi.single i 1) a b| ≤ 2 * β := by
    intro a b
    by_cases ha : a = j
    · subst ha
      rw [updateRow_self]
      simp only [Pi.single_apply]
      split_ifs
      · simp; exact_mod_cast (by omega : 1 ≤ 2 * β)
      · simp
    · rw [updateRow_ne ha]; exact abs_MUX_le hρ hβ a b
  have := Matrix.det_le (abv := AbsoluteValue.abs) hx
  simpa [Fintype.card_fin, nsmul_eq_mul] using this


end QuiverMutation.E2E.A
