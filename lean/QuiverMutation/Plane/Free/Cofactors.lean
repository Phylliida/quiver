import QuiverMutation.Plane.Free.Schur
namespace QuiverMutation.Plane.Free
open Matrix ST
variable {n : ℕ} {Q : Mat n} {sd : SpectralData Q}
noncomputable def tilt (sd : SpectralData Q) :=
  toReal (companion Q) + sd.ρ • (toReal (companion Q))ᵀ

lemma tilt_diag (h : Base Q) (sd : SpectralData Q) (i : Fin n) :
    (tilt sd).adjugate i i = residue sd * sd.ym i * sd.yp i := by
  let E := toReal (companion Q)
  have ed : E.det = 1 := by
    rw [show E.det = ((companion Q).det : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) _).symm,
      det_of_isUnitri (companion_isUnitri _),Int.cast_one]
  have eq : E * toReal (coxeter Q) = -Eᵀ := by
    unfold E;rw [←toReal_mul, companion_mul_coxeter h.sk h.up,toReal_neg,toReal_transpose]
  have tr : (tilt sd)ᵀ = E * (scalar (Fin n) sd.ρ - toReal (coxeter Q)) := by
    rw [tilt,transpose_add,transpose_smul,transpose_transpose,mul_sub,eq,
      sub_neg_eq_add,scalar_eq_smul_one,Matrix.mul_smul,mul_one,add_comm]
  have dot : (ellP sd ᵥ* E.adjugate) i = sd.ym i := by
    change ((sd.ym ᵥ* E) ᵥ* E.adjugate) i = _
    rw [vecMul_vecMul,mul_adjugate,ed,one_smul,vecMul_one]
  rw [←show (tilt sd)ᵀ.adjugate i i = (tilt sd).adjugate i i by rw [←adjugate_transpose,transpose_apply],
    tr,adjugate_mul_distrib,Matrix.mul_apply,←dot]
  simp only [adj_coxeter h.sk h.up h.co h.wi sd,residue,vecMul,dotProduct,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro l _;ring

lemma tilt_entry (hq : Base Q) (sd : SpectralData Q) (a b : Fin n) :
    tilt sd a b = (if a = b then 1 + sd.ρ else 0) - (ppR (Q a b) + sd.ρ * ppR (Q b a)) := by
  simp only [tilt,add_apply,smul_apply,smul_eq_mul,transpose_apply,toReal,Matrix.map_apply,Int.coe_castRingHom,
    companion_real hq.sk hq.up];by_cases eq : a = b
  · subst b;simp;ring
  · simp only [if_neg eq,if_neg (Ne.symm eq)];ring

lemma cofactor (h : Base Q) (sd : SpectralData Q) (i : Fin n) :
    (1/2:ℝ)^(n-1) ≤ residue sd * sd.ym i * sd.yp i ∧
    residue sd * sd.ym i * sd.yp i ≤ (1+sd.ρ)^(n-1) := by
  rw [←tilt_diag h]
  have r := sd.one_lt
  have rp : 0 < sd.ρ := by linarith
  apply Pivot.cofactor h.sk h.co r sd.ym_pos _ i
  refine ⟨by simp,?_,?_,?_,?_⟩
  · intro a b ne;rw [tilt_entry h,if_neg ne]
    exact sub_nonpos.mpr (add_nonneg (ppR_nonneg _) (mul_nonneg rp.le (ppR_nonneg _)))
  · intro a;rw [tilt_entry h,if_pos rfl];exact sub_le_self _ (add_nonneg (ppR_nonneg _) (mul_nonneg rp.le (ppR_nonneg _)))
  · intro a _
    have g := (eigEq_iff_coxeter h.sk h.up _ _).mpr sd.ym_eig a
    simp only [tilt_entry h,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_assoc,←Finset.mul_sum]
    field_simp at g;linarith
  · intro a _ b _ edge
    have ne : a ≠ b := by intro e;subst b;have := h.sk a a;omega
    have g : Q b a = -Q a b := h.sk a b
    rw [tilt_entry h,tilt_entry h,if_neg ne,if_neg ne.symm,g,zero_sub,zero_sub,neg_mul_neg]
    rcases lt_or_gt_of_ne edge with l|l
    · rw [ppR_of_nonpos l.le,ppR_of_nonneg (neg_nonneg.mpr l.le)]
      have hi : 1 ≤ ((-Q a b:ℤ):ℝ) := by exact_mod_cast (by omega : (1:ℤ) ≤ -Q a b)
      simp only [mul_zero,add_zero,zero_add];nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ ((-Q a b:ℤ):ℝ)^2 by nlinarith) rp.le]
    · rw [ppR_of_nonpos (neg_nonpos.mpr l.le),ppR_of_nonneg l.le]
      have hi : 1 ≤ (Q a b:ℝ) := by exact_mod_cast (by omega : (1:ℤ) ≤ Q a b)
      simp only [mul_zero,add_zero,zero_add];nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (Q a b:ℝ)^2 by nlinarith) rp.le]

theorem class_mass (hq : Base Q) (sd : SpectralData Q) (m : ℤ) (i : Fin n) :
    residue sd * ev (pF sd) (tclass Q m i) * ev (qF sd) (tclass Q m i) =
    residue sd * sd.ym i * sd.yp i := by
  have r : 0 < sd.ρ := by linarith [sd.one_lt]
  rw [pF_tclass hq.sk hq.up,qF_tclass hq.sk hq.up,_root_.zpow_neg];field_simp

theorem space_bounds (h : Base Q) {v : Vec n} (hv : IsRealRoot (cartan Q) v)
    (hneg : massK sd v < 0) : (1/2:ℝ)^(n-1) ≤ -massK sd v ∧ -massK sd v ≤ (1+sd.ρ)^(n-1) := by
  have p : 0 < ev (pF sd) v * ev (qF sd) v := by
    rw [massK,neg_mul,neg_mul,neg_lt_zero,mul_assoc] at hneg
    exact pos_of_mul_pos_right hneg (residue_pos h.sk h.up h.co h.wi sd).le
  obtain ⟨⟨m,i⟩,e⟩ := transjective h hv p
  have me : -massK sd v = residue sd * sd.ym i * sd.yp i := by
    rw [←class_mass h sd m i,massK];rcases e with e|e <;> rw [e] <;> simp only [ev_neg] <;> ring
  rw [me];exact cofactor h sd i
end QuiverMutation.Plane.Free
