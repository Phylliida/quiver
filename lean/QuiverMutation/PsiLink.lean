import QuiverMutation.SpectralAdj
import QuiverMutation.ExactOracle

/-!
# The functional of the algorithm is a positive multiple of `φ_u ∘ L`

The algorithm builds `ψ_j = s λ₊ + ε s⁻¹ λ₋` (`Exact.psiF`, `s = t^j`, `ρ = t^q`) from rows `r₊`, `r₋` of
`adj(ρ^{±1} I − Φ_in)`, where `Φ_in = reflProd (U + Uᵀ)` is the Coxeter matrix in input coordinates.
* `adj(ρI − Φ)` has rank one along `y⁺ ℓ⁺ᵀ` (`adj_coxeter`); so does `adj(ρ⁻¹I − Φ)` along `y⁻ ℓ⁻ᵀ`
  (`adj_coxeter_inv`, from `ρ⁻¹I − Φ = (−ρ⁻¹Φ)(ρI − Φ⁻¹)` and `adj_coxInv`).
* Conjugating by `L` (`Φ L = L Φ_in`), the rows are `λ₊ = a (ℓ⁺ ∘ L)` and `λ₋ = b (ℓ⁻ ∘ L)`.
* `psiF_phiU`: if both rows are nonzero, then for the signs `σ = sgn a`, `ε = −sgn(ab)` and every `j`,
  `σ ψ_j = t^j κ · φ_{A/t^{2j}} ∘ L` with `κ = |a| > 0` and `A = |b|/|a| > 0` independent of `j`.

So one of the four sign choices of the algorithm gives the functional of the theory, up to a positive factor.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

lemma scalar_eq_smul_one (μ : ℝ) : scalar (Fin n) μ = μ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- The adjugate of a conjugate. -/
lemma adjugate_conj {P Q A : Matrix (Fin n) (Fin n) ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    adjugate (Q * A * P) = Q * adjugate A * P := by
  have hP : adjugate P = P.det • Q := by
    have h1 : P * adjugate P = P.det • (1 : Matrix (Fin n) (Fin n) ℝ) := mul_adjugate P
    calc adjugate P = (Q * P) * adjugate P := by rw [hQP, Matrix.one_mul]
      _ = Q * (P.det • 1) := by rw [Matrix.mul_assoc, h1]
      _ = P.det • Q := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hQ : adjugate Q = Q.det • P := by
    have h1 : Q * adjugate Q = Q.det • (1 : Matrix (Fin n) (Fin n) ℝ) := mul_adjugate Q
    calc adjugate Q = (P * Q) * adjugate Q := by rw [hPQ, Matrix.one_mul]
      _ = P * (Q.det • 1) := by rw [Matrix.mul_assoc, h1]
      _ = Q.det • P := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hdet : P.det * Q.det = 1 := by rw [← det_mul, hPQ, det_one]
  have hdet' : Q.det * P.det = 1 := by rw [mul_comm]; exact hdet
  rw [adjugate_mul_distrib, adjugate_mul_distrib, hP, hQ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, hdet', one_smul]

/-- An entry of a conjugated rank-one matrix. -/
lemma conj_rank_one_apply {P Q X : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} {y ℓ : Fin n → ℝ}
    (hX : ∀ i j, X i j = c * y i * ℓ j) (r a : Fin n) :
    (Q * X * P) r a = c * (Q *ᵥ y) r * (Pᵀ *ᵥ ℓ) a := by
  simp only [mul_apply, hX, mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

section Seed

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

/-- **The adjugate of `ρ⁻¹I − Φ` is rank one along `y⁻ ℓ⁻ᵀ`.** -/
lemma adj_coxeter_inv : ∃ c : ℝ, c ≠ 0 ∧ ∀ i j,
    adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeter B)) i j = c * sd.ym i * ellM sd j := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hPhiPsi : toReal (coxeter B) * coxInvR B = 1 := by
    rw [coxInvR, ← toReal_mul, ← coxPow_one_eq hskew hup, (coxPow_inv (companion_isUnitri B) 1).2,
      toReal_one]
  have hPsiPhi : coxInvR B * toReal (coxeter B) = 1 := by
    rw [coxInvR, ← toReal_mul, ← coxPow_one_eq hskew hup, (coxPow_inv (companion_isUnitri B) 1).1,
      toReal_one]
  set M := (-sd.ρ⁻¹) • toReal (coxeter B)
  set N := (-sd.ρ) • coxInvR B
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
  have hid : scalar (Fin n) sd.ρ⁻¹ - toReal (coxeter B) = M * (scalar (Fin n) sd.ρ - coxInvR B) := by
    rw [Matrix.mul_sub, scalar_eq_smul_one, scalar_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
    simp only [M, Matrix.smul_mul, hPhiPsi, smul_smul]
    rw [show sd.ρ * -sd.ρ⁻¹ = (-1 : ℝ) by field_simp]
    simp only [neg_smul, one_smul]
    abel
  have hPsiEll : (coxInvR B)ᵀ *ᵥ ellM sd = sd.ρ • ellM sd :=
    transpose_mulVec_eq_of_left (ellM_coxInv hskew hup sd)
  have hcp : (coxInvR B).charpoly = (toReal (coxeter B)).charpoly := by
    rw [coxInvR, show toReal (coxPow (companion_isUnitri B) (-1)) =
        (coxPow (companion_isUnitri B) (-1)).map (Int.castRingHom ℝ) from rfl,
      show toReal (coxeter B) = (coxeter B).map (Int.castRingHom ℝ) from rfl,
      Matrix.charpoly_map, Matrix.charpoly_map, charpoly_coxInv hskew hup]
  have hC : eval sd.ρ (derivative (coxInvR B).charpoly) / (ellM sd ⬝ᵥ sd.ym) ≠ 0 :=
    div_ne_zero (eval_derivative_ne_zero_of_simple (by rw [hcp, charpoly_toReal_coxeter]; exact sd.simple))
      (ellM_ym_ne_zero hskew hup hconn hwild sd)
  have hdetM : M.det ≠ 0 := by
    intro h0
    have := congrArg det hMN
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  refine ⟨eval sd.ρ (derivative (coxInvR B).charpoly) / (ellM sd ⬝ᵥ sd.ym) * M.det * (-sd.ρ * sd.ρ),
    mul_ne_zero (mul_ne_zero hC hdetM) (by nlinarith [hρ, mul_self_pos.2 hρ]), fun i j => ?_⟩
  rw [hid, adjugate_mul_distrib, hadjM, Matrix.mul_smul, Matrix.smul_apply, mul_apply]
  simp only [adj_coxInv hskew hup hconn hwild sd, N, Matrix.smul_apply, smul_eq_mul]
  have hrow : ∑ k, ellM sd k * coxInvR B k j = sd.ρ * ellM sd j := by
    have := congrFun hPsiEll j
    simpa [mulVec, dotProduct, transpose_apply, mul_comm] using this
  set C := eval sd.ρ (derivative (coxInvR B).charpoly) / ellM sd ⬝ᵥ sd.ym
  have hsum : ∑ x, C * sd.ym i * ellM sd x * (-sd.ρ * coxInvR B x j) =
      C * sd.ym i * (-sd.ρ) * ∑ k, ellM sd k * coxInvR B k j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hrow]; ring

end Seed

/-! ### In input coordinates -/

lemma ev_smul_fun (c : ℝ) (φ : Fin n → ℝ) (v : Vec n) : ev (c • φ) v = c * ev φ v := by
  simp [ev, Finset.mul_sum, mul_assoc]

section Input

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

/-- **The functional of the algorithm is a positive multiple of `φ_u ∘ L`.** For rows `r₊`, `r₋` with nonzero
`ρ`- and `ρ⁻¹`-adjugate rows, there are signs `σ`, `ε` and constants `κ, A > 0` such that for every grid index
`j`, `σ ψ_j = t^j κ · φ_{A / t^{2j}} ∘ L`. -/
theorem psiF_phiU {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple) {Bs : List (Matrix (Fin n) (Fin n) ℤ)}
    (hBs : ∀ (μ : ℝ) (i k : Fin n), adjugate (scalar (Fin n) μ - toReal (reflProd (U + Uᵀ) simple)) i k =
      ∑ m ∈ Finset.range Bs.length, ((Bs.getD m 0) i k : ℝ) * μ ^ m)
    {q : ℕ} {t : ℝ} (ht : 0 < t) (htq : t ^ q = sd.ρ) {rp rm : Fin n}
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0) :
    ∃ (σ ε : ℤ) (κ A : ℝ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ 0 < κ ∧ 0 < A ∧
      ∀ (j : ℕ) (v : Vec n), ev ((σ : ℝ) • Exact.psiF Bs rp rm ε q j t) v =
        (t ^ j * κ) * ev (phiU sd (A / (t ^ j) ^ 2)) (L *ᵥ v) := by
  set Φin := toReal (reflProd (U + Uᵀ) simple) with hΦin
  set P := toReal L with hPdef
  have hdetL : IsUnit L.det := by
    have h1 : U.det = 1 := det_eq_one_of_unitri hU
    rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
      mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hdetP : IsUnit P.det := by
    rw [hPdef, show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  set Q := P⁻¹ with hQdef
  have hPQ : P * Q = 1 := mul_nonsing_inv P hdetP
  have hQP : Q * P = 1 := nonsing_inv_mul P hdetP
  have hconj : Φin = Q * toReal (coxeter B) * P := by
    have h := congrArg toReal hcox
    rw [toReal_mul, toReal_mul] at h
    calc Φin = Q * (P * Φin) := by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = Q * toReal (coxeter B) * P := by rw [← h, Matrix.mul_assoc]
  have hsc : ∀ μ : ℝ, scalar (Fin n) μ - Φin = Q * (scalar (Fin n) μ - toReal (coxeter B)) * P := fun μ => by
    rw [hconj, Matrix.mul_sub, Matrix.sub_mul, scalar_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hQP]
  obtain ⟨cm, -, hadjm⟩ := adj_coxeter_inv hskew hup hconn hwild sd
  set cp := eval sd.ρ (derivative (toReal (coxeter B)).charpoly) / (ellP sd ⬝ᵥ sd.yp)
  have hlp : ∀ a, adjugate (scalar (Fin n) sd.ρ - Φin) rp a =
      cp * (Q *ᵥ sd.yp) rp * (Pᵀ *ᵥ ellP sd) a := fun a => by
    rw [hsc, adjugate_conj hPQ hQP]
    exact conj_rank_one_apply (fun i k => adj_coxeter hskew hup hconn hwild sd i k) rp a
  have hlm : ∀ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - Φin) rm a =
      cm * (Q *ᵥ sd.ym) rm * (Pᵀ *ᵥ ellM sd) a := fun a => by
    rw [hsc, adjugate_conj hPQ hQP]
    exact conj_rank_one_apply hadjm rm a
  set ap := cp * (Q *ᵥ sd.yp) rp
  set bm := cm * (Q *ᵥ sd.ym) rm
  have hap : ap ≠ 0 := by
    obtain ⟨a, ha⟩ := hp0; rw [hlp] at ha; intro h; exact ha (by rw [h, zero_mul])
  have hbm : bm ≠ 0 := by
    obtain ⟨a, ha⟩ := hm0; rw [hlm] at ha; intro h; exact ha (by rw [h, zero_mul])
  have hdot : ∀ (ℓ : Fin n → ℝ) (v : Vec n), ∑ a, (Pᵀ *ᵥ ℓ) a * (v a : ℝ) = ℓ ⬝ᵥ (P *ᵥ vR v) := by
    intro ℓ v
    rw [dotProduct_mulVec, ← mulVec_transpose]
    simp [dotProduct, vR]
  have hpsi : ∀ (ε : ℤ) (j : ℕ) (v : Vec n), ev (Exact.psiF Bs rp rm ε q j t) v =
      t ^ j * ap * (ellP sd ⬝ᵥ (P *ᵥ vR v)) + ε * (t ^ j)⁻¹ * bm * (ellM sd ⬝ᵥ (P *ᵥ vR v)) := by
    intro ε j v
    have hrow : ∀ a, Exact.psiF Bs rp rm ε q j t a =
        t ^ j * (ap * (Pᵀ *ᵥ ellP sd) a) + ε * (t ^ j)⁻¹ * (bm * (Pᵀ *ᵥ ellM sd) a) := by
      intro a
      rw [← hlp, ← hlm, hBs, hBs]
      unfold Exact.psiF
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : t ^ (q * m + j) = t ^ j * sd.ρ ^ m := by rw [pow_add, pow_mul, htq, mul_comm]
      rw [h1, mul_inv, inv_pow]
      ring
    unfold ev
    simp only [hrow]
    rw [show (∑ a, (t ^ j * (ap * (Pᵀ *ᵥ ellP sd) a) + (ε : ℝ) * (t ^ j)⁻¹ * (bm * (Pᵀ *ᵥ ellM sd) a)) *
        (v a : ℝ)) = t ^ j * ap * ∑ a, (Pᵀ *ᵥ ellP sd) a * (v a : ℝ) +
          (ε : ℝ) * (t ^ j)⁻¹ * bm * ∑ a, (Pᵀ *ᵥ ellM sd) a * (v a : ℝ) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring]
    rw [hdot, hdot]
  have hphi : ∀ (u : ℝ) (v : Vec n), ev (phiU sd u) (L *ᵥ v) =
      ellP sd ⬝ᵥ (P *ᵥ vR v) - u * (ellM sd ⬝ᵥ (P *ᵥ vR v)) := by
    intro u v
    rw [ev_phiU, ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec]
    simp only [qF, pF, neg_dotProduct]; ring
  refine ⟨if 0 < ap then 1 else -1, if 0 < ap * bm then -1 else 1, |ap|, |bm| / |ap|,
    by split_ifs <;> simp, by split_ifs <;> simp, abs_pos.2 hap, div_pos (abs_pos.2 hbm) (abs_pos.2 hap),
    fun j v => ?_⟩
  rw [ev_smul_fun, hpsi, hphi]
  have htj : t ^ j ≠ 0 := pow_ne_zero _ ht.ne'
  set X := ellP sd ⬝ᵥ (P *ᵥ vR v)
  set Y := ellM sd ⬝ᵥ (P *ᵥ vR v)
  rcases lt_or_gt_of_ne hap with ha | ha <;> rcases lt_or_gt_of_ne hbm with hb | hb
  · rw [if_neg (not_lt.2 ha.le), if_pos (mul_pos_of_neg_of_neg ha hb), abs_of_neg ha, abs_of_neg hb]
    field_simp; push_cast; ring
  · rw [if_neg (not_lt.2 ha.le), if_neg (not_lt.2 (mul_neg_of_neg_of_pos ha hb).le), abs_of_neg ha,
      abs_of_pos hb]
    field_simp; push_cast; ring
  · rw [if_pos ha, if_neg (not_lt.2 (mul_neg_of_pos_of_neg ha hb).le), abs_of_pos ha, abs_of_neg hb]
    field_simp; push_cast; ring
  · rw [if_pos ha, if_pos (mul_pos ha hb), abs_of_pos ha, abs_of_pos hb]
    field_simp; push_cast; ring

/-- **Rows with nonzero adjugate rows exist** (the algorithm finds them by exact zero tests). -/
theorem exists_nonzero_rows {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple) :
    (∃ rp a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0) ∧
      (∃ rm a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0) := by
  set Φin := toReal (reflProd (U + Uᵀ) simple)
  set P := toReal L with hPdef
  have hdetL : IsUnit L.det := by
    have h1 : U.det = 1 := det_eq_one_of_unitri hU
    rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
      mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hdetP : IsUnit P.det := by
    rw [hPdef, show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  set Q := P⁻¹
  have hPQ : P * Q = 1 := mul_nonsing_inv P hdetP
  have hQP : Q * P = 1 := nonsing_inv_mul P hdetP
  have hconj : Φin = Q * toReal (coxeter B) * P := by
    have h := congrArg toReal hcox
    rw [toReal_mul, toReal_mul] at h
    calc Φin = Q * (P * Φin) := by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = Q * toReal (coxeter B) * P := by rw [← h, Matrix.mul_assoc]
  have hsc : ∀ μ : ℝ, scalar (Fin n) μ - Φin = Q * (scalar (Fin n) μ - toReal (coxeter B)) * P := fun μ => by
    rw [hconj, Matrix.mul_sub, Matrix.sub_mul, scalar_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hQP]
  obtain ⟨cm, hcm, hadjm⟩ := adj_coxeter_inv hskew hup hconn hwild sd
  have hcp : eval sd.ρ (derivative (toReal (coxeter B)).charpoly) / (ellP sd ⬝ᵥ sd.yp) ≠ 0 :=
    div_ne_zero (eval_derivative_ne_zero_of_simple (by rw [charpoly_toReal_coxeter]; exact sd.simple))
      (ellP_yp_ne_zero hskew hup hconn hwild sd)
  have hQv : ∀ v : Fin n → ℝ, v ≠ 0 → Q *ᵥ v ≠ 0 := fun v hv h =>
    hv (by rw [← one_mulVec v, ← hPQ, ← mulVec_mulVec, h, mulVec_zero])
  have hQPt : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  have hPv : ∀ v : Fin n → ℝ, v ≠ 0 → Pᵀ *ᵥ v ≠ 0 := fun v hv h =>
    hv (by rw [← one_mulVec v, ← hQPt, ← mulVec_mulVec, h, mulVec_zero])
  have hex : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i, v i ≠ 0 := fun v hv => by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨r1, hr1⟩ := hex _ (hQv _ (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos))
  obtain ⟨a1, ha1⟩ := hex _ (hPv _ (ellP_ne_zero sd))
  obtain ⟨r2, hr2⟩ := hex _ (hQv _ (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.ym_pos))
  obtain ⟨a2, ha2⟩ := hex _ (hPv _ (ellM_ne_zero sd))
  refine ⟨⟨r1, a1, ?_⟩, ⟨r2, a2, ?_⟩⟩
  · rw [hsc, adjugate_conj hPQ hQP,
      conj_rank_one_apply (fun i k => adj_coxeter hskew hup hconn hwild sd i k)]
    exact mul_ne_zero (mul_ne_zero hcp hr1) ha1
  · rw [hsc, adjugate_conj hPQ hQP, conj_rank_one_apply hadjm]
    exact mul_ne_zero (mul_ne_zero hcm hr2) ha2

end Input

end QuiverMutation
