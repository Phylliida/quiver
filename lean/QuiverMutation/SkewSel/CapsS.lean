import QuiverMutation.SkewSel.SelectExistsS

/-!
# Caps: the adjugate rows at an input order, for skew-symmetrizable `B⁰`

`IsSymz d B⁰`, `B⁰` upper labelled, connected and wild, `Φ = coxeter B⁰`, spectral data `sd`,
`ℓ⁺ = ellPS d sd` (a left `ρ`-eigenvector of `Φ`, `AxisFactsS.ellP_yp`: `ℓ⁺ · y⁺ > 0`).

* `adj_coxeterS`: `adj(ρI − Φ)` is the rank-one matrix `c · y⁺ ℓ⁺ᵀ` with `c = χ'(ρ)/(ℓ⁺·y⁺) ≠ 0`.
* `adj_rowsS`: for an integer matrix `A` with `Φ L = L A` (`det L = ±1`), every row of `adj(ρI − A)` is a
  multiple of `ℓ⁺ ∘ L` (`a ↦ ℓ⁺(L e_a)`).
* `exists_nonzero_rowS`: some entry of `adj(ρI − A)` is nonzero.
* `ell_neS`: `ℓ⁺` does not vanish on real roots.
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

section Caps

variable (h : IsSymz d B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include h hup hconn hwild

lemma ellPS_ne_zero : ellPS d sd ≠ 0 := by
  intro h0
  have := (axisFactsS h hup hconn hwild sd).ellP_yp
  rw [h0, zero_dotProduct] at this
  exact lt_irrefl _ this

/-- **The adjugate of `ρI − Φ` is rank one along `y⁺ ℓ⁺ᵀ`.** -/
theorem adj_coxeterS (i j : Fin n) :
    adjugate (scalar (Fin n) sd.ρ - toReal (coxeter B)) i j =
      eval sd.ρ (derivative (toReal (coxeter B)).charpoly) / (ellPS d sd ⬝ᵥ sd.yp) *
        sd.yp i * ellPS d sd j :=
  adjugate_simple_eig _ (by rw [charpoly_toReal_coxeter]; exact sd.simple) sd.yp_eig
    (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos)
    (transpose_mulVec_eq_of_left (ellPS_coxeter h hup sd)) (ellPS_ne_zero h hup hconn hwild sd)
    (ne_of_gt (axisFactsS h hup hconn hwild sd).ellP_yp) i j

lemma adj_coeff_ne_zero :
    eval sd.ρ (derivative (toReal (coxeter B)).charpoly) / (ellPS d sd ⬝ᵥ sd.yp) ≠ 0 :=
  div_ne_zero (eval_derivative_ne_zero_of_simple (by rw [charpoly_toReal_coxeter]; exact sd.simple))
    (ne_of_gt (axisFactsS h hup hconn hwild sd).ellP_yp)

variable {L A : Mat n} (hdetL : IsUnit L.det) (hcox : coxeter B * L = L * A)
include hdetL hcox

/-- `ρI − A = L⁻¹ (ρI − Φ) L` over `ℝ`. -/
lemma scalar_sub_conj : ∀ μ : ℝ, scalar (Fin n) μ - toReal A =
    (toReal L)⁻¹ * (scalar (Fin n) μ - toReal (coxeter B)) * toReal L := by
  have hdetP : IsUnit (toReal L).det := by
    rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  have hQP : (toReal L)⁻¹ * toReal L = 1 := nonsing_inv_mul _ hdetP
  have hconj : toReal A = (toReal L)⁻¹ * toReal (coxeter B) * toReal L := by
    have h' := congrArg toReal hcox
    rw [toReal_mul, toReal_mul] at h'
    calc toReal A = (toReal L)⁻¹ * (toReal L * toReal A) := by
          rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = _ := by rw [← h', Matrix.mul_assoc]
  intro μ
  rw [hconj, Matrix.mul_sub, Matrix.sub_mul, scalar_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hQP]

/-- **The adjugate rows are multiples of `ℓ⁺ ∘ L`.** -/
theorem adj_rowsS (r : Fin n) : ∃ ap : ℝ, ∀ a,
    adjugate (scalar (Fin n) sd.ρ - toReal A) r a = ap * ev (ellPS d sd) (L *ᵥ simple a) := by
  have hdetP : IsUnit (toReal L).det := by
    rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  have hPQ : toReal L * (toReal L)⁻¹ = 1 := mul_nonsing_inv _ hdetP
  have hQP : (toReal L)⁻¹ * toReal L = 1 := nonsing_inv_mul _ hdetP
  refine ⟨eval sd.ρ (derivative (toReal (coxeter B)).charpoly) / (ellPS d sd ⬝ᵥ sd.yp) *
    ((toReal L)⁻¹ *ᵥ sd.yp) r, fun a => ?_⟩
  rw [scalar_sub_conj h hup hconn hwild hdetL hcox, adjugate_conj hPQ hQP,
    conj_rank_one_apply (fun i k => adj_coxeterS h hup hconn hwild sd i k) r a, mulVec_transpose,
    Accel.vecMul_toReal_apply]

/-- Some entry of `adj(ρI − A)` is nonzero. -/
theorem exists_nonzero_rowS : ∃ r a, adjugate (scalar (Fin n) sd.ρ - toReal A) r a ≠ 0 := by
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
  obtain ⟨r1, hr1⟩ := hex _ (hQv _ (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos))
  obtain ⟨a1, ha1⟩ := hex _ (hPv _ (ellPS_ne_zero h hup hconn hwild sd))
  refine ⟨r1, a1, ?_⟩
  rw [scalar_sub_conj h hup hconn hwild hdetL hcox, adjugate_conj hPQ hQP,
    conj_rank_one_apply (fun i k => adj_coxeterS h hup hconn hwild sd i k)]
  exact mul_ne_zero (mul_ne_zero (adj_coeff_ne_zero h hup hconn hwild sd) hr1) ha1

end Caps

/-- `ℓ⁺` does not vanish on real roots. -/
lemma ell_neS (h : IsSymz d B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
    (sd : SpectralData B) {v : Vec n} (hv : IsRealRoot (cartan B) v) : ev (ellPS d sd) v ≠ 0 := by
  have := ((axisFactsS h hup hconn hwild sd).pq_ne hv).1
  rwa [pFS, ev_negS, neg_ne_zero] at this

end QuiverMutation.SkewSel
