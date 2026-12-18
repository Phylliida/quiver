import QuiverMutation.Plane.Free.SectionFlow
import QuiverMutation.Gstar
import QuiverMutation.Grid
/-! A uniform height bound in every sufficiently separated chamber. -/
namespace QuiverMutation.Plane.Free
open Matrix ST Finset DyadicDescent
variable {n : ℕ} {Q : Mat n} {k : Fin n → ℤ} {w : Mat n} {sd : SpectralData Q} {u : ℝ}
noncomputable def sep (n : ℕ) (r : ℝ) := eps r / (2*(2*n+1))
noncomputable def floorH (n : ℕ) (r : ℝ) :=
  sep n r ^ 2 * (1/2:ℝ)^(n-1) / r^(2*n+1)

def Clear (sd : SpectralData Q) (u : ℝ) : Prop :=
  ∀ x, sep n sd.ρ ≤ |Real.log u - Real.log (tu sd x)|
lemma sep_pos (sd : SpectralData Q) : 0 < sep n sd.ρ := div_pos (eps_pos sd.one_lt) (by positivity)
lemma floor_pos (sd : SpectralData Q) : 0 < floorH n sd.ρ := by
  have := sep_pos sd;have := sd.one_lt;unfold floorH;positivity
lemma sep_le (sd : SpectralData Q) : sep n sd.ρ ≤ eps sd.ρ :=
  div_le_self (eps_pos sd.one_lt).le (by linarith [Nat.cast_nonneg (α:=ℝ) n])

lemma near_grid (hq : Base Q) (sd : SpectralData Q) {a : ℝ} (ha : 0 < a) :
    ∃ u, 0 < u ∧ Clear sd u ∧ u ≤ a*sd.ρ ∧ a ≤ sd.ρ*u := by
  have rp : 0 < sd.ρ := by linarith [sd.one_lt]
  have hr := sd.one_lt
  let t := sd.ρ ^ ((↑(2*n+1 : ℕ):ℝ)⁻¹)
  have tp : 0 < t := Real.rpow_pos_of_pos rp _
  have et : t^(2*n+1) = sd.ρ := Real.rpow_inv_natCast_pow rp.le (by omega)
  have ht : 1 ≤ t := Real.one_le_rpow hr.le (by positivity)
  obtain ⟨j,jl,e⟩ := exists_good_grid hq.sk hq.up sd (mul_pos ha rp) tp et
  refine ⟨_,by exact div_pos (mul_pos ha rp) (sq_pos_of_pos (pow_pos tp j)),fun x => ?_,
    div_le_self (mul_pos ha rp).le (one_le_pow₀ (one_le_pow₀ ht)),?_⟩
  · have le : eps sd.ρ ≤ Real.log sd.ρ := by
      apply le_trans _ (Real.one_sub_inv_le_log_of_pos rp)
      unfold eps;field_simp;linarith
    exact (div_le_div_of_nonneg_right le (by positivity : (0:ℝ) ≤ 2*(2*(n:ℝ)+1))).trans (e x)
  · rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    have hh : t^j ≤ sd.ρ := et ▸ pow_le_pow_right₀ ht (by omega : j ≤ 2*n+1)
    calc _ ≤ a*sd.ρ^2 := by gcongr
         _ = _ := by ring

lemma simple_lower (hq : Base Q) (fr : SecFrame Q k w) (hu : 0 < u) (cl : Clear sd u)
    (i : Fin n) (pos : 0 < ev (phiU sd u) (w *ᵥ simple i)) :
    floorH n sd.ρ * u ≤ residue sd * ev (phiU sd u) (w *ᵥ simple i) ^ 2 := by
  let v := w *ᵥ simple i
  have hv : IsRealRoot (cartan Q) v := fr.1.isRealRoot (.simple i)
  have c := residue_pos hq.sk hq.up hq.co hq.wi sd
  have r := sd.one_lt
  have rp : 0 < sd.ρ := by linarith
  have ep := eps_pos r
  have sp := sep_pos sd
  have pw : 1 ≤ sd.ρ^(2*n+1) := one_le_pow₀ r.le
  have he : (1/2:ℝ)^(n-1) ≤ residue sd * tip (pF sd) Q k i * tip (qF sd) Q k i := by
    unfold tip;rw [class_mass hq];exact (cofactor hq sd i).1
  change floorH n sd.ρ * u ≤ residue sd * ev (phiU sd u) v ^ 2
  change 0 < ev (phiU sd u) v at pos
  by_cases neg : massK sd v < 0
  · have low := (space_bounds hq hv neg).1
    have H := TF.heights hq.sk hq.up hq.co hq.wi sd hu sp cl (β:=v) ⟨hv,pos⟩
    rw [min_eq_left (show sep n sd.ρ ≤ 2 by linarith [sep_le sd,eps_lt r]),le_div_iff₀ (by positivity)] at H
    have sq := pow_le_pow_left₀ (by positivity) H 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hu.le,Real.sq_sqrt (abs_nonneg _)] at sq
    have low' : (1/2:ℝ)^(n-1) ≤ residue sd * |ev (pF sd) v * ev (qF sd) v| := by
      rw [massK,neg_mul,neg_mul,neg_neg,mul_assoc] at low
      exact low.trans (mul_le_mul_of_nonneg_left (le_abs_self _) c.le)
    apply (mul_le_mul_of_nonneg_right (div_le_self (by positivity) pw) hu.le).trans
    calc _ ≤ sep n sd.ρ^2 * (residue sd * |ev (pF sd) v * ev (qF sd) v|) * u := by gcongr
         _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left sq c.le]
  · have hp : ev (pF sd) v * ev (qF sd) v ≤ 0 := by
      rw [massK,neg_mul,neg_mul,not_lt,neg_nonneg,mul_assoc] at neg
      exact nonpos_of_mul_nonpos_right neg c
    obtain ⟨pn,qn⟩ := pq_ne_zero hq.sk hq.up hq.co hq.wi sd hv
    have pair : ev (pF sd) v < 0 ∧ 0 < ev (qF sd) v := by
      rw [ev_phiU] at pos
      rcases lt_or_gt_of_ne pn with a|a <;> rcases lt_or_gt_of_ne qn with b|b <;>
        constructor <;> nlinarith [mul_pos hu (abs_pos.mpr qn)]
    obtain ⟨left,right⟩ := gradients hq sd fr i pair.1 pair.2
    have pp : 0 < tip (pF sd) Q k i := pF_tclass_pos hq.sk hq.up sd _ _
    have qp : 0 < tip (qF sd) Q k i := qF_tclass_pos hq.sk hq.up sd _ _
    have prod := mul_le_mul left right (mul_pos ep qp).le ((mul_pos ep pp).le.trans left)
    have key : floorH n sd.ρ ≤ massK sd v := by
      rw [floorH,div_le_iff₀ (by positivity)]
      calc _ ≤ eps sd.ρ^2 * (residue sd * tip (pF sd) Q k i * tip (qF sd) Q k i) := by
                 gcongr;exact sep_le sd
           _ ≤ _ := by
             rw [show 2*n+1=n+(n+1) by omega,pow_add,massK]
             unfold v;linarith only [mul_le_mul_of_nonneg_left prod c.le]
    apply (mul_le_mul_of_nonneg_right key hu.le).trans
    rw [massK,ev_phiU]
    have hh := sq_nonneg (u*ev (qF sd) v + ev (pF sd) v)
    nlinarith only [mul_nonneg c.le hh,mul_nonpos_of_nonneg_of_nonpos (mul_pos c hu).le hp]
end QuiverMutation.Plane.Free
