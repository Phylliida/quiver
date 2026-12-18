import QuiverMutation.Paper.Order.Thm48
import QuiverMutation.Paper.Order.Example44
import QuiverMutation.Paper.Spectral.Example35

/-!
# Paper Example 4.9 (ex:select), for every `m ≥ 1`

For `Q_m` with `ρ = 3 + 2√2`: the first column `z` of `adj M(ρ)` is a kernel vector of `M(ρ)` with
signs `(+, +, -)`; with `J_z = diag(1, 1, -1)`, `U_* = U_m` of (1.2), whose relation is
`1 ≺ 2 ≺ 3`; the sign test for this order is the sign pattern `(+, +, -)` (a left eigenvector
`λ = (1, (m+1)√2 - m, (m-1) - m√2)` of `c_{U_m}` for `ρ`), and the order passes the sign test.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

/-- `U_m` of (1.2). -/
def Um49 (m : ℕ) : Mat 3 := !![1, -(2 * m + 2), 2 * m; 0, 1, -2; 0, 0, 1]

/-- `M(ρ)` for `Q_m`, `ρ = 3 + 2√2`. -/
noncomputable def ex49M (m : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  pencilM (Qm44 m) (Plane.Laurent.coeff (Qm44 m)) (3 + 2 * √2)

/-- The first column of `adj M(ρ)`. -/
noncomputable def ex49z (m : ℕ) : Fin 3 → ℝ := fun i => (ex49M m).adjugate i 0

/-- The left eigenvector `λ = (1, (m+1)√2 - m, (m-1) - m√2)`. -/
noncomputable def ex49lam (m : ℕ) : Fin 3 → ℝ := ![1, (m + 1) * √2 - m, (m - 1) - m * √2]

/-- `c_{U_m}`. -/
def ex49C (m : ℕ) : Mat 3 := !![3, 2 * m + 6, -2 * m - 4; 2 - 2 * m, 3, -2; -2 * m, 2, -1]

lemma Qm_companion (m : ℕ) : companion (Qm44 m) = Um49 m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [companion, Qm44, Um49]

lemma Um_unitri (m : ℕ) : IsUnitri (Um49 m) := by rw [← Qm_companion]; exact companion_isUnitri _

lemma cU_of_mul {U C : Mat 3} (hU : IsUnitri U) (h : U * C = -Uᵀ) : cU U = C := by
  have h1 : U⁻¹ * (U * C) = U⁻¹ * (U * cU U) := by rw [h, mul_cU hU]
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_mul_unitri hU, Matrix.one_mul,
    Matrix.one_mul, eq_comm] at h1

lemma cU_Um (m : ℕ) : cU (Um49 m) = ex49C m := by
  apply cU_of_mul (Um_unitri m)
  ext i j; fin_cases i <;> fin_cases j <;> simp [Um49, ex49C, mul_apply, Fin.sum_univ_three] <;> ring

lemma fU_Um (m : ℕ) : fU (Um49 m) = (1 + X) * (X ^ 2 - 6 * X + 1) := by
  rw [fU, det_fin_three]
  simp [RingHom.mapMatrix_apply, Um49]
  ring

lemma Smat_Qm (m : ℕ) (hm : 1 ≤ m) :
    Smat (Qm44 m) = (!![2, -(2 * m + 2), -(2 * m); -(2 * m + 2), 2, 2; -(2 * m), 2, 2] : Mat 3) := by
  have h1 := (text_4_S (Qm44_skew m)).1
  have h2 := (ex_4_4 m hm).2.2.2.2.2.2.2.1 1
  rw [← h1] at h2
  ext i j
  have := congrFun (congrFun h2 i) j
  fin_cases i <;> fin_cases j <;> simp [toReal] at this ⊢ <;> norm_num at this <;> exact_mod_cast this

lemma ex49_adj (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    (pencilM (Qm44 m) (Plane.Laurent.coeff (Qm44 m)) t).adjugate 0 0 = t ^ 2 - 2 * t + 1 ∧
    (pencilM (Qm44 m) (Plane.Laurent.coeff (Qm44 m)) t).adjugate 1 0 =
      2 * m * t ^ 2 - 2 * m * t + 2 * t ^ 2 + 2 * t ∧
    (pencilM (Qm44 m) (Plane.Laurent.coeff (Qm44 m)) t).adjugate 2 0 = -2 * m * t + 2 * m - 4 * t := by
  rw [(ex_4_4 m hm).2.2.2.2.2.2.2.1 t, adjugate_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma ex49_z (m : ℕ) (hm : 1 ≤ m) :
    ex49z m = ![12 + 8 * √2, (28 + 20 * √2) * m + 28 * √2 + 40, -((4 + 4 * √2) * m) - 12 - 8 * √2] := by
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  obtain ⟨h0, h1, h2⟩ := ex49_adj m hm (3 + 2 * √2)
  have e0 : ex49z m 0 = 12 + 8 * √2 := by
    simp only [ex49z, ex49M]; rw [h0]; linear_combination 4 * hs
  have e1 : ex49z m 1 = (28 + 20 * √2) * m + 28 * √2 + 40 := by
    simp only [ex49z, ex49M]; rw [h1]; linear_combination (8 * (m + 1) : ℝ) * hs
  have e2 : ex49z m 2 = -((4 + 4 * √2) * m) - 12 - 8 * √2 := by
    simp only [ex49z, ex49M]; rw [h2]; ring
  ext i; fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- **Example 4.9 (ex:select).** For every `m ≥ 1`, with `ρ = 3 + 2√2`:
* the first column `z` of `adj M(ρ)` is `(12+8√2, (28+20√2)m+28√2+40, -(4+4√2)m-12-8√2)`, a kernel
  vector of `M(ρ)` with signs `(+, +, -)`, so `J_z = diag(1, 1, -1)`;
* `U_* = U_m` of (1.2), which is the companion of `Q_m` in the order `1, 2, 3`, and the relation of
  `U_*` is `1 ≺ 2 ≺ 3` (`i` before `j` exactly when `i < j`);
* the sign test for this order: `ρ` is the (simple, `> 1`) largest real root of `f_{U_m}`, the left
  eigenvector `λ = (1, (m+1)√2 - m, (m-1) - m√2)` of `c_{U_m}` has the sign pattern `(+, +, -)`,
  which satisfies the sign condition; so the order `1, 2, 3` passes the sign test. -/
theorem ex_4_9 (m : ℕ) (hm : 1 ≤ m) :
    ex49z m = ![12 + 8 * √2, (28 + 20 * √2) * m + 28 * √2 + 40, -((4 + 4 * √2) * m) - 12 - 8 * √2] ∧
    ex49M m *ᵥ ex49z m = 0 ∧ 0 < ex49z m 0 ∧ 0 < ex49z m 1 ∧ ex49z m 2 < 0 ∧
    (fun i => sgnZ (ex49z m i)) = ![1, 1, -1] ∧
    Ustar (Qm44 m) (ex49z m) = Um49 m ∧ companionAt (Qm44 m) 1 = Um49 m ∧
    (∀ i j, UstarRel (Qm44 m) (ex49z m) i j ↔ i < j) ∧
    PerronRoot (Um49 m) (3 + 2 * √2) ∧
    ex49lam m ᵥ* toReal (cU (Um49 m)) = (3 + 2 * √2) • ex49lam m ∧
    0 < ex49lam m 0 ∧ 0 < ex49lam m 1 ∧ ex49lam m 2 < 0 ∧
    StOk (Um49 m) (fun i => sgnZ (ex49lam m i)) ∧
    PassesSignTest (companionAt (Qm44 m) 1) := by
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hs1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hz := ex49_z m hm
  have hz0 : 0 < ex49z m 0 := by rw [hz]; simp; positivity
  have hz1 : 0 < ex49z m 1 := by rw [hz]; simp; positivity
  have hz2 : ex49z m 2 < 0 := by rw [hz]; simp; nlinarith
  have hsg : (fun i => sgnZ (ex49z m i)) = ![1, 1, -1] := by
    ext i; fin_cases i
    · simp [sgnZ, hz0]
    · simp [sgnZ, hz1]
    · simp [sgnZ, not_lt.2 hz2.le]
  have hker : ex49M m *ᵥ ex49z m = 0 := by
    have hdet : (ex49M m).det = 0 := by
      have := (ex_4_4 m hm).2.2.2.2.2.2.2.2.2.1
      rwa [fPen] at this
    have := congrArg (· *ᵥ Pi.single (0 : Fin 3) (1 : ℝ)) (mul_adjugate (ex49M m))
    simp only [hdet, zero_smul, zero_mulVec, ← mulVec_mulVec] at this
    rw [← this]; funext i
    simp [ex49z, mulVec, dotProduct, Pi.single_apply]
  have hUstar : Ustar (Qm44 m) (ex49z m) = Um49 m := by
    have hsgi : ∀ i, sgnZ (ex49z m i) = ![1, 1, -1] i := fun i => congrFun hsg i
    ext i j
    simp only [Ustar, hsgi, Smat_Qm m hm]
    fin_cases i <;> fin_cases j <;> simp [Qm44, Um49] <;> omega
  have hlamE : ex49lam m ᵥ* toReal (cU (Um49 m)) = (3 + 2 * √2) • ex49lam m := by
    rw [cU_Um]
    ext j; fin_cases j
    · simp [ex49lam, ex49C, vecMul, dotProduct, toReal, Fin.sum_univ_three]; ring
    · simp [ex49lam, ex49C, vecMul, dotProduct, toReal, Fin.sum_univ_three]
      linear_combination (-2 * (m : ℝ) - 2) * hs
    · simp [ex49lam, ex49C, vecMul, dotProduct, toReal, Fin.sum_univ_three]
      linear_combination (2 * (m : ℝ)) * hs
  have hl0 : 0 < ex49lam m 0 := by simp [ex49lam]
  have hl1 : 0 < ex49lam m 1 := by simp [ex49lam]; nlinarith
  have hl2 : ex49lam m 2 < 0 := by simp [ex49lam]; nlinarith
  have hst : StOk (Um49 m) (fun i => sgnZ (ex49lam m i)) := by
    have e : (fun i => sgnZ (ex49lam m i)) = ![1, 1, -1] := by
      ext i; fin_cases i
      · simp [sgnZ, hl0]
      · simp [sgnZ, hl1]
      · simp [sgnZ, not_lt.2 hl2.le]
    rw [e]
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [Um49] at hab ⊢ <;> omega
  have hPR : PerronRoot (Um49 m) (3 + 2 * √2) := by
    have hfu : fU (Um49 m) = fU (companion chainQ) := by rw [fU_Um, chain_fU]
    have hP := ex35_perron
    refine ⟨by rw [hfu]; exact hP.largest, by linarith, ?_⟩
    rw [hfu, realP_fU_companion chainQ_standing.skew chainQ_standing.up]
    exact (hP.toSD chainQ_standing).simple
  have hcomp : companionAt (Qm44 m) 1 = Um49 m := by
    rw [companionAt, show relabel 1 (Qm44 m) = Qm44 m from rfl, Qm_companion]
  refine ⟨hz, hker, hz0, hz1, hz2, hsg, hUstar, hcomp, fun i j => ?_, hPR, hlamE, hl0, hl1, hl2, hst,
    ?_⟩
  · rw [UstarRel, hUstar]
    fin_cases i <;> fin_cases j <;> simp [Um49] <;> omega
  · rw [hcomp]
    refine ⟨_, hPR, ex49lam m, fun h => by have := congrFun h 0; simp [ex49lam] at this, hlamE,
      fun i => ?_, 1, Or.inl rfl, by simpa using hst⟩
    fin_cases i
    · exact hl0.ne'
    · exact hl1.ne'
    · exact hl2.ne

end QuiverMutation.Paper
