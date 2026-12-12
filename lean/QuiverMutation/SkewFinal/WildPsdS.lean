import QuiverMutation.SkewFinal.WildCostS
import QuiverMutation.Axioms.FiniteType

/-!
# Indefinite symmetrized Cartan form implies wild (species form)

Let `B` be skew-symmetrizable (`IsSymz d B`) and upper labelled. If the symmetrized Cartan form
`(x, x) = xᵀ (D · cartan B) x` (`symz d B`) is not positive semidefinite, then the Coxeter polynomial of `B` has a
real root `t > 1`, so `B` is wild (`isWild_of_not_psdS`). This is the skew-symmetrizable case of the library
`isWild_of_bil_neg` (Ringel 1994, Howlett 1982), with the same proof: for `U = companionS d B = D · companion B`
(nonpositive off the diagonal, `U u = d > 0` for `u = companion⁻¹ 1 > 0`, `U + Uᵀ = symz d B`), the sweep
`WildPSD.exists_root_gt_one` finds `t > 1` with `det(tU + Uᵀ) = 0`, and `tU + Uᵀ = U (t − Φ)` (`U Φ = −Uᵀ`,
`companionS_mul_coxeter`) with `det U = ∏ d_i ≠ 0`.
-/

namespace QuiverMutation.SkewFinal

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewSel

variable {n : ℕ}

/-- `det(tU + Uᵀ) = det U · χ_Φ(t)` for `U = companionS d Q`. -/
lemma det_Amat_eq {d : Fin n → ℤ} {Q : Mat n} (h : IsSymz d Q) (hup : UpperLabelled Q) (t : ℝ) :
    (WildPSD.Amat (toReal (companionS d Q)) t).det =
      (toReal (companionS d Q)).det * (coxPoly ℝ Q).eval t := by
  rw [← charpoly_toReal_coxeter, Matrix.eval_charpoly]
  set U := toReal (companionS d Q)
  have hUΦ : U * toReal (coxeter Q) = -Uᵀ := by
    rw [← toReal_mul, companionS_mul_coxeter h hup, toReal_neg, toReal_transpose]
  have : WildPSD.Amat U t = U * (scalar (Fin n) t - toReal (coxeter Q)) := by
    rw [Matrix.mul_sub, hUΦ, sub_neg_eq_add, WildPSD.Amat]
    congr 1
    ext i j; simp [mul_comm]
  rw [this, det_mul]

/-- `det U = ∏ d_i`. -/
lemma det_companionS {d : Fin n → ℤ} (Q : Mat n) (hd : ∀ i, 0 < d i) : (toReal (companionS d Q)).det ≠ 0 := by
  have hbt : (toReal (companionS d Q)).BlockTriangular id := by
    intro i j hji
    have hji' : j < i := hji
    simp only [toReal, map_apply, companionS, Int.coe_castRingHom]
    rw [if_neg (ne_of_gt hji'), if_neg (not_lt.2 hji'.le)]; simp
  rw [det_of_upperTriangular hbt, Finset.prod_ne_zero_iff]
  intro i _
  simp only [toReal, map_apply, companionS, if_pos rfl, Int.coe_castRingHom]
  exact_mod_cast (hd i).ne'

/-- **Indefinite symmetrized Cartan form implies wild** (skew-symmetrizable `isWild_of_bil_neg`). -/
theorem isWild_of_not_psdS {d : Fin n → ℤ} {Q : Mat n} (h : IsSymz d Q) (hup : UpperLabelled Q)
    (hnot : ¬ ∀ x : Vec n, 0 ≤ bil (symz d Q) x x) : IsWild Q := by
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot
  set U := toReal (companionS d Q) with hUdef
  have hZ : WildPSD.IsZ U := by
    intro i j hij
    simp only [U, toReal, map_apply, companionS, if_neg hij, Int.coe_castRingHom]
    split_ifs with hlt
    · have h1 : (0 : ℝ) ≤ Q i j := by exact_mod_cast hup i j hlt
      have h2 : (0 : ℝ) < d i := by exact_mod_cast h.1 i
      push_cast; nlinarith
    · simp
  set u : Fin n → ℝ := toReal (companionInv Q) *ᵥ fun _ => 1
  have hu : ∀ i, 0 < u i := by
    intro i
    have : (1 : ℝ) ≤ u i := by
      simp only [u, mulVec, dotProduct, mul_one, toReal, map_apply, Int.coe_castRingHom]
      calc (1 : ℝ) = ((companionInv Q i i : ℤ) : ℝ) := by rw [companionInv_diag]; simp
        _ ≤ ∑ j, ((companionInv Q i j : ℤ) : ℝ) :=
          Finset.single_le_sum (f := fun j => ((companionInv Q i j : ℤ) : ℝ))
            (fun j _ => show (0 : ℝ) ≤ ((companionInv Q i j : ℤ) : ℝ) by
              exact_mod_cast companionInv_nonneg hup i j) (Finset.mem_univ i)
    linarith
  have hUu : ∀ i, 0 < (U *ᵥ u) i := by
    intro i
    have hUI : companion Q * companionInv Q = 1 := mul_eq_one_comm.1 (companionInv_mul Q)
    have e : U *ᵥ u = toReal (diagonal d) *ᵥ fun _ => 1 := by
      simp only [u, U, mulVec_mulVec, ← toReal_mul, companionS_eq_diagonal_mul, Matrix.mul_assoc, hUI,
        Matrix.mul_one]
    rw [e]
    simp only [toReal, mulVec, dotProduct, map_apply, diagonal_apply, Int.coe_castRingHom, mul_one]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [if_pos rfl]
    exact_mod_cast h.1 i
  have hvR : vR v ⬝ᵥ ((U + Uᵀ) *ᵥ vR v) < 0 := by
    have hC : U + Uᵀ = toReal (symz d Q) := by
      rw [symz_eq_companionS_add h hup]; ext i j; simp [U, toReal]
    rw [hC, toReal_mulVec]
    have : vR v ⬝ᵥ vR (symz d Q *ᵥ v) = ((bil (symz d Q) v v : ℤ) : ℝ) := by
      simp [bil, vR, dotProduct]
    rw [this]; exact_mod_cast hv
  obtain ⟨t, ht, hdet⟩ := WildPSD.exists_root_gt_one hZ hu hUu hvR
  have hev : (coxPoly ℝ Q).eval t = 0 := by
    have := det_Amat_eq h hup t
    rw [hdet] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (det_companionS Q h.1)
  refine ⟨(t : ℂ), ?_, ?_⟩
  · rw [← coxPoly_map_complex, Polynomial.IsRoot, Polynomial.eval_map,
      ← Complex.ofRealHom_eq_coe, Polynomial.eval₂_hom, hev, map_zero]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact ht

end QuiverMutation.SkewFinal
