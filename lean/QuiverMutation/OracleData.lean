import QuiverMutation.ExactOracle
import QuiverMutation.LinAlg.Berkowitz
import QuiverMutation.CoxConj
import QuiverMutation.PerronLimit

/-!
# The inputs of the exact oracle, from the seed data

The algorithm runs `Exact.mkOracle` with
* `fch = berk n Φ_in`, the integer characteristic polynomial of `Φ_in = reflProd (U + Uᵀ)` (Berkowitz);
* `c = Φ_in`, whose eigenvector for `ρ` gives the Liouville bound for `t = ρ^{1/q}`;
* `S = rowS Φ_in` (one more than the largest absolute row sum) and the bracket `[0, S]`.

`seed_oracle_inputs` proves all hypotheses of `mkOracle` for these data at the spectral radius `ρ` of an acyclic
seed transported to the input frame (`Φ L = L Φ_in`).
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

lemma realPoly_berk (A : Mat n) : Exact.realPoly (LinAlg.berk n A) = (toReal A).charpoly := by
  have h : LP.toPoly (LinAlg.berk n A) = A.charpoly := by
    ext k; rw [LP.coeff_toPoly, LinAlg.berk_getD]
  unfold Exact.realPoly; rw [h]; exact (Matrix.charpoly_map _ _).symm

/-- One more than the largest absolute row sum of an integer matrix. -/
def rowS (A : Mat n) : ℕ := (Finset.univ.sup fun k => ∑ l, (A k l).natAbs) + 1

lemma rowsum_le_rowS (A : Mat n) (k : Fin n) : ∑ l, (|A k l| : ℝ) ≤ (rowS A : ℝ) - 1 := by
  have h1 : ∑ l, (A k l).natAbs ≤ Finset.univ.sup fun k => ∑ l, (A k l).natAbs :=
    Finset.le_sup (f := fun k => ∑ l, (A k l).natAbs) (Finset.mem_univ k)
  have h2 : ∑ l, (|A k l| : ℝ) = ((∑ l, (A k l).natAbs : ℕ) : ℝ) := by
    push_cast; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : ((∑ l, (A k l).natAbs : ℕ) : ℝ) ≤ ((Finset.univ.sup fun k => ∑ l, (A k l).natAbs : ℕ) : ℝ) := by
    exact_mod_cast h1
  rw [h2, rowS, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  exact h3

/-- **An eigenvalue is at most the largest absolute row sum.** -/
lemma eig_le_rowS {c : Mat n} {w : Fin n → ℝ} (hw0 : w ≠ 0) {ρ : ℝ}
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) : ρ ≤ (rowS c : ℝ) - 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by by_contra h; push Not at h; exact hw0 (funext h)
    exact ⟨i, Finset.mem_univ i⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |w i|) hne
  have hwk : 0 < |w k| := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by by_contra h; push Not at h; exact hw0 (funext h)
    exact lt_of_lt_of_le (abs_pos.2 hi) (hk i (Finset.mem_univ i))
  have hrow := congrFun hw k
  simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have h1 : ρ * |w k| ≤ |ρ * w k| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self ρ) (abs_nonneg _)
  have h2 : |ρ * w k| ≤ (∑ l, (|c k l| : ℝ)) * |w k| := by
    rw [← hrow, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    simp only [algebraMap_int_eq, eq_intCast]
    exact mul_le_mul_of_nonneg_left (hk l (Finset.mem_univ l)) (abs_nonneg _)
  have h3 := rowsum_le_rowS c k
  have : ρ * |w k| ≤ ((rowS c : ℝ) - 1) * |w k| :=
    (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 hwk.le)
  exact le_of_mul_le_mul_right this hwk

section Seed

variable {B : Mat n} (sd : SpectralData B)

/-- **The inputs of `mkOracle` from the seed data.** -/
theorem seed_oracle_inputs {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple) {q : ℕ} (hq : 0 < q) {t : ℝ}
    (htq : t ^ q = sd.ρ) :
    (Exact.realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple))).Monic ∧
      (Exact.realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple))).natDegree = n ∧
      (Exact.realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple))).IsRoot sd.ρ ∧
      (∀ μ : ℂ, aeval μ (Exact.realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple))) = 0 → μ.re ≤ sd.ρ) ∧
      (∃ w : Fin n → ℝ, w ≠ 0 ∧
        ((reflProd (U + Uᵀ) simple).map (algebraMap ℤ ℝ)) *ᵥ w = sd.ρ • w) ∧
      (1 : ℚ) ≤ rowS (reflProd (U + Uᵀ) simple) ∧
      (∀ k, ∑ l, (|(reflProd (U + Uᵀ) simple) k l| : ℝ) ≤ ((rowS (reflProd (U + Uᵀ) simple) : ℚ) : ℝ)) ∧
      t < ((rowS (reflProd (U + Uᵀ) simple) : ℚ) : ℝ) := by
  set Φin := reflProd (U + Uᵀ) simple
  have hdetL : IsUnit L.det := by
    have h1 : U.det = 1 := det_eq_one_of_unitri hU
    rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
      mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hcp : (toReal Φin).charpoly = coxPoly ℝ B := by
    rw [← charpoly_toReal_coxeter, toReal, toReal, Matrix.charpoly_map, Matrix.charpoly_map,
      charpoly_eq_of_conj hdetL hcox]
  have hreal : Exact.realPoly (LinAlg.berk n Φin) = coxPoly ℝ B := by rw [realPoly_berk, hcp]
  -- the eigenvector of `Φ_in`
  set P := toReal L
  have hdetP : IsUnit P.det := by
    rw [show P.det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  have hQP : P⁻¹ * P = 1 := nonsing_inv_mul P hdetP
  have hconj : toReal (coxeter B) * P = P * toReal Φin := by
    have h := congrArg toReal hcox; rwa [toReal_mul, toReal_mul] at h
  set w := P⁻¹ *ᵥ sd.yp
  have hw : (Φin.map (algebraMap ℤ ℝ)) *ᵥ w = sd.ρ • w := by
    have hΦ : Φin.map (algebraMap ℤ ℝ) = toReal Φin := rfl
    have h2 : toReal Φin = P⁻¹ * toReal (coxeter B) * P := by
      calc toReal Φin = P⁻¹ * (P * toReal Φin) := by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
        _ = P⁻¹ * toReal (coxeter B) * P := by rw [← hconj, Matrix.mul_assoc]
    have hPw : P *ᵥ w = sd.yp := by
      simp only [w, mulVec_mulVec, mul_nonsing_inv P hdetP, one_mulVec]
    rw [hΦ, h2, ← mulVec_mulVec, ← mulVec_mulVec, hPw, sd.yp_eig, mulVec_smul]
  have hw0 : w ≠ 0 := by
    intro h0
    have : P *ᵥ w = sd.yp := by simp only [w, mulVec_mulVec, mul_nonsing_inv P hdetP, one_mulVec]
    rw [h0, mulVec_zero] at this
    exact vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos this.symm
  have hρ1 := sd.one_lt
  have hρS : sd.ρ ≤ (rowS Φin : ℝ) - 1 := eig_le_rowS hw0 hw
  have ht1 : t ≤ sd.ρ := by
    rcases le_or_gt t 1 with h | h
    · linarith
    · calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ q := pow_le_pow_right₀ h.le hq
        _ = sd.ρ := htq
  refine ⟨?_, ?_, ?_, ?_, ⟨w, hw0, hw⟩, ?_, ?_, ?_⟩
  · rw [realPoly_berk]; exact Matrix.charpoly_monic _
  · rw [realPoly_berk]; simp [Matrix.charpoly_natDegree_eq_dim (toReal Φin)]
  · rw [hreal]; exact sd.isRoot
  · intro μ hμ
    rw [hreal] at hμ
    have hroot : (coxPoly ℂ B).IsRoot μ := by
      rw [← coxPoly_map_complex, IsRoot, eval_map]; exact hμ
    exact (Complex.re_le_norm μ).trans (sd.maximal μ hroot)
  · have : (1 : ℕ) ≤ rowS Φin := by unfold rowS; omega
    exact_mod_cast this
  · intro k; push_cast; linarith [rowsum_le_rowS Φin k]
  · push_cast; linarith

end Seed

end QuiverMutation
