import QuiverMutation.Plane.Charts

/-! Rank-one geometry for the actual adjugate height. The sign of the
derivative matters: it distinguishes the interior axis from the other cone. -/
namespace QuiverMutation.Plane
open Matrix Polynomial
variable {n : ℕ} {Q U L : Mat n}

lemma deriv_top {f : ℝ[X]} (hm : f.Monic) {a : ℝ} (hr : f.IsRoot a)
    (hs : f.rootMultiplicity a = 1) (top : ∀ b, f.IsRoot b → b ≤ a) :
    0 < eval a (derivative f) := by
  have hn := eval_derivative_ne_zero_of_simple hs
  obtain ⟨g,e⟩ := dvd_iff_isRoot.mpr hr
  have mon : g.Monic := Monic.of_mul_monic_left (monic_X_sub_C a) (e ▸ hm)
  have eq : eval a (derivative f) = eval a g := by
    rw [e,derivative_mul,derivative_X_sub_C];simp
  rw [eq] at hn ⊢
  rcases (Nat.eq_zero_or_pos g.natDegree) with hz|hp
  · rw [eq_one_of_monic_natDegree_zero mon hz];simp
  by_contra! h
  have htop := g.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp hp)
    (show 0 ≤ g.leadingCoeff by rw [mon.leadingCoeff];norm_num)
  obtain ⟨b,hb,hbp⟩ := ((Filter.eventually_ge_atTop a).and
    (htop.eventually (Filter.eventually_ge_atTop 0))).exists
  obtain ⟨z,hz,hzg⟩ := intermediate_value_Icc hb g.continuous.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h,hbp⟩)
  change eval z g = 0 at hzg
  have ha := top z (by rw [IsRoot,e,eval_mul,hzg,mul_zero])
  rw [le_antisymm ha hz.1] at hzg;exact hn hzg

noncomputable def residue (sd : SpectralData Q) : ℝ :=
  eval sd.ρ (derivative (toReal (coxeter Q)).charpoly) / (ellP sd ⬝ᵥ sd.yp)

lemma residue_pos (sk : IsSkew Q) (up : UpperLabelled Q) (co : QuiverMutation.IsConnected Q)
    (wi : IsWild Q) (sd : SpectralData Q) : 0 < residue sd := by
  apply div_pos _ (ellP_yp_pos_comb sk up co wi sd)
  apply deriv_top (charpoly_monic _) (by rw [charpoly_toReal_coxeter];exact sd.isRoot)
    (by rw [charpoly_toReal_coxeter];exact sd.simple)
  intro b h;rw [charpoly_toReal_coxeter] at h
  have := sd.maximal b (isRoot_complex_of_real h)
  rw [Complex.norm_real,Real.norm_eq_abs] at this;exact (le_abs_self b).trans this

lemma cox_self (sk : IsSkew Q) (up : UpperLabelled Q) : Dyadic.phiU (companion Q) = coxeter Q := by
  simpa using (Dyadic.coxP sk up (L := (1:Mat n)) (by simp) (companion_isUnitri Q)).symm

lemma kernel_congr (sk : IsSkew Q) (up : UpperLabelled Q)
    (hg : Lᵀ * companion Q * L = U) (ht : IsUnitri U) (ρ : ℝ) :
    kernelAt U ρ = (toReal L)ᵀ * kernelAt (companion Q) ρ * toReal L := by
  have hu := det_isUnit_of_gram (companion_isUnitri Q) ht hg
  have li : toReal L⁻¹ * toReal L = 1 := by rw [←toReal_mul,nonsing_inv_mul _ hu,toReal_one]
  have ri : toReal L * toReal L⁻¹ = 1 := mul_eq_one_comm.mp li
  have hA : scalar (Fin n) ρ - toReal (Dyadic.phiU U) =
      toReal L⁻¹ * (scalar (Fin n) ρ - toReal (coxeter Q)) * toReal L := by
    rw [mul_sub,sub_mul,Matrix.mul_assoc _ (toReal (coxeter Q)), ←toReal_mul,Dyadic.coxP sk up hg ht,
      toReal_mul,←Matrix.mul_assoc,li,one_mul,scalar_eq_smul_one,Matrix.mul_smul,mul_one,Matrix.smul_mul,li]
  have hgr : toReal U = (toReal L)ᵀ * toReal (companion Q) * toReal L := by
    rw [←hg,toReal_mul,toReal_mul,show toReal Lᵀ = (toReal L)ᵀ from (Matrix.transpose_map).symm]
  unfold kernelAt
  rw [cox_self sk up,hA,adjugate_conj ri li,hgr,transpose_mul,transpose_mul]
  have inv : (toReal L⁻¹)ᵀ * (toReal L)ᵀ = 1 := by rw [←transpose_mul,ri,transpose_one]
  simp only [Matrix.neg_mul,Matrix.mul_neg,←Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (toReal L⁻¹)ᵀ,inv,one_mul]

lemma kernel_base (sk : IsSkew Q) (up : UpperLabelled Q) (co : QuiverMutation.IsConnected Q)
    (wi : IsWild Q) (sd : SpectralData Q) (i j : Fin n) :
    kernelAt (companion Q) sd.ρ i j = -residue sd * pF sd i * qF sd j := by
  rw [kernelAt,cox_self sk up,Matrix.mul_apply]
  simp only [neg_apply,transpose_apply,adj_coxeter sk up co wi sd,pF,qF,Pi.neg_apply,
    ellM,vecMul,dotProduct,Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro k _;unfold residue;unfold dotProduct;ring

lemma kernel_transport (sk : IsSkew Q) (up : UpperLabelled Q) (co : QuiverMutation.IsConnected Q)
    (wi : IsWild Q) (sd : SpectralData Q) (hg : Lᵀ * companion Q * L = U) (ht : IsUnitri U) (i j : Fin n) :
    kernelAt U sd.ρ i j = -residue sd * ev (pF sd) (L *ᵥ simple i) * ev (qF sd) (L *ᵥ simple j) := by
  rw [kernel_congr sk up hg ht,Dyadic.ev_col,Dyadic.ev_col]
  have h := conj_rank_one_apply (P := toReal L) (Q := (toReal L)ᵀ) (kernel_base sk up co wi sd) i j
  simp only [mulVec_transpose] at h;exact h


structure Axis (U : Mat n) (φ : Fin n → ℝ) (Q : Mat n) (sd : SpectralData Q) where
  L : Mat n
  unit : IsUnit L.det
  gram : Lᵀ * companion Q * L = U
  roots : ∀ i, IsRealRoot (cartan Q) (L *ᵥ simple i)
  u : ℝ
  hu : 0 < u
  scale : ℝ
  positive : 0 < scale
  row : ∀ v, ev φ v = scale * ev (phiU sd u) (L *ᵥ v)

lemma factors {c p q : ℝ} (hc : 0 < c) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ s : ℤ, s*s = 1 ∧ ∃ u r : ℝ, 0 < u ∧ 0 < r ∧ u*|q| = |p| ∧ ∀ a b : ℝ,
    -c*a*q + (if SignType.sign (-c*p*q) = -1 then (-1:ℝ) else 1) * (-c*p*b) =
      r * (s:ℝ) * (u*b-a) := by
  refine ⟨if 0 < q then 1 else -1,by split <;> norm_num,|p|/|q|,c*|q|,
    div_pos (abs_pos.mpr hp) (abs_pos.mpr hq), mul_pos hc (abs_pos.mpr hq),div_mul_cancel₀ _ (abs_ne_zero.mpr hq),?_⟩
  intro a b
  simp only [sign_eq_neg_one_iff]
  rcases lt_or_gt_of_ne hp with hp|hp <;> rcases lt_or_gt_of_ne hq with hq|hq
  · have neg : -c*p*q < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) hp) hq
    rw [if_pos neg,if_neg (by linarith : ¬0<q),abs_of_neg hp,abs_of_neg hq]; push_cast; field_simp;ring
  · have pos : 0 < -c*p*q := mul_pos (mul_pos_of_neg_of_neg (by linarith) hp) hq
    rw [if_neg (not_lt.mpr pos.le),if_pos hq,abs_of_neg hp,abs_of_pos hq]; push_cast;field_simp;ring
  · have pos : 0 < -c*p*q := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) hp) hq
    rw [if_neg (not_lt.mpr pos.le),if_neg (by linarith : ¬0<q),abs_of_pos hp,abs_of_neg hq];push_cast;field_simp;ring
  · have neg : -c*p*q < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hp) hq
    rw [if_pos neg,if_pos hq,abs_of_pos hp,abs_of_pos hq]; push_cast;field_simp;ring

lemma axis_exists (sk : IsSkew Q) (up : UpperLabelled Q) (co : QuiverMutation.IsConnected Q)
    (wi : IsWild Q) (sd : SpectralData Q) (tr : IsTransport Q U L) (ht : IsUnitri U) (a : Fin n) :
    ∃ A : Axis U (heightRow U a sd.ρ) Q sd,
      A.u * |ev (qF sd) (A.L *ᵥ simple a)| = |ev (pF sd) (A.L *ᵥ simple a)| := by
  obtain ⟨hp,hq⟩ := pq_ne_zero sk up co wi sd (tr.2.1 a)
  obtain ⟨s,ss,u,r,hu,hr,heq,e⟩ := factors (residue_pos sk up co wi sd) hp hq
  have gram : (s • L)ᵀ * companion Q * (s • L) = U := by
    rw [transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,ss,one_smul,tr.1]
  refine ⟨⟨s • L, det_isUnit_of_gram (companion_isUnitri _) ht gram,gram,?_,u,hu,r,hr,?_⟩,?_⟩
  · intro i
    rw [Matrix.smul_mulVec]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one ss with h|h
    · rw [h,one_smul];exact tr.2.1 i
    · rw [h,neg_one_smul];exact (tr.2.1 i).neg (isCartanLike_cartan sk)
  · have eq (i) : heightRow U a sd.ρ i = r * ev (phiU sd u) ((s • L) *ᵥ simple i) := by
      simp only [heightRow,kernel_transport sk up co wi sd tr.1 ht,Matrix.smul_mulVec,ev_smul,ev_phiU]
      rw [←mul_assoc r];exact e _ _
    intro v
    rw [ev_eq_sum_simple,mulVec_eq_sum_simple,ev_sum_smul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eq];ring

  · change u * |ev (qF sd) ((s • L) *ᵥ simple a)| = |ev (pF sd) ((s • L) *ᵥ simple a)|
    rw [Matrix.smul_mulVec,ev_smul,ev_smul,abs_mul,abs_mul,←mul_assoc,mul_comm u,mul_assoc,heq]

end QuiverMutation.Plane
