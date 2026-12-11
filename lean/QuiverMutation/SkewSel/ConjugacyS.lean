import QuiverMutation.SkewSel.TransportS
import QuiverMutation.SkewSel.PerronFlipS
import QuiverMutation.SelectStage

/-! # Coxeter similarity and seed-order hypotheses for SELECT -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d0 d : Fin n → ℤ} {B0 B : Mat n}

lemma det_companionS_eq_prod (d : Fin n → ℤ) (B : Mat n) : (companionS d B).det = ∏ i, d i := by
  rw [det_of_upperTriangular (companionS_lower d B)]
  simp only [companionS_diag]

lemma isUnit_det_of_gramS (h0 : IsSymz d0 B0) {L : Mat n} {o : Equiv.Perm (Fin n)}
    (hprod : ∏ i, d i = ∏ i, d0 i) (hG : Lᵀ * companionS d0 B0 * L = companionAtS d B o) :
    IsUnit L.det := by
  have hd := congrArg det hG
  simp only [det_mul, det_transpose, companionAtS, det_companionS_eq_prod] at hd
  rw [show (∏ i, (d ∘ ⇑o) i) = ∏ i, d (o i) from rfl, Equiv.prod_comp o d, hprod] at hd
  have hp : (∏ i, d0 i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (h0.pos i).ne'
  have he : (∏ i, d0 i) * (L.det * L.det) = (∏ i, d0 i) * 1 := by
    linear_combination hd
  exact IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp he)

lemma companionAtS_mul_coxeterAtS (h : IsSymz d B) (o : Equiv.Perm (Fin n)) :
    companionAtS d B o * coxeterAtS B o = -(companionAtS d B o)ᵀ :=
  companionS_mul_coxUnitS (isSymz_relabel h o)

/-- Gram congruence interchanges the source and input Coxeter elements. -/
theorem coxeter_conj_of_gramS (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (h : IsSymz d B)
    {L : Mat n} {o : Equiv.Perm (Fin n)} (hdet : L.det ≠ 0)
    (hG : Lᵀ * companionS d0 B0 * L = companionAtS d B o) :
    coxeter B0 * L = L * coxeterAtS B o := by
  let U := companionS d0 B0
  apply eq_of_det_mul_eqS (A := Lᵀ * U) (by
    rw [det_mul, det_transpose]
    exact mul_ne_zero hdet (det_companionS_ne_zero h0))
  calc
    (Lᵀ * U) * (coxeter B0 * L) = Lᵀ * (U * coxeter B0) * L := by simp only [Matrix.mul_assoc]
    _ = -(companionAtS d B o)ᵀ := by
      rw [companionS_mul_coxeter h0 hup, ← hG, transpose_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
    _ = companionAtS d B o * coxeterAtS B o := (companionAtS_mul_coxeterAtS h o).symm
    _ = _ := by rw [← hG]; simp only [Matrix.mul_assoc]; rfl

/-- Frame data at a SELECT candidate. The underlying companion has the permuted input weights. -/
structure SeedHypsS (d0 d : Fin n → ℤ) (B0 B : Mat n) (o : Equiv.Perm (Fin n)) (L : Mat n) : Prop where
  frame : IsTransportS d0 B0 (companionAtS d B o) L
  det : IsUnit L.det
  coxeter : coxeter B0 * L = L * coxeterAtS B o

lemma seedHyps_of_transportS (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (h : IsSymz d B)
    (hprod : ∏ i, d i = ∏ i, d0 i) {L : Mat n} {o : Equiv.Perm (Fin n)}
    (hL : IsTransportS d0 B0 (companionAtS d B o) L) : SeedHypsS d0 d B0 B o L := by
  have hd := isUnit_det_of_gramS h0 hprod hL.1
  exact ⟨hL, hd, coxeter_conj_of_gramS h0 hup h hd.ne_zero hL.1⟩

lemma companionAtS_sameOr {o σ : Equiv.Perm (Fin n)} (h : SameOr B o σ) (a b : Fin n) :
    companionAtS d B σ a b = companionAtS d B o (relOrd o σ a) (relOrd o σ b) := by
  simp only [companionAtS, companionS, relabel_apply, relOrd_apply, Function.comp_apply]
  by_cases hab : a = b
  · subst b
    simp
  have hn := (relOrd o σ).injective.ne hab
  rw [if_neg hab, if_neg hn]
  by_cases h0 : B (σ a) (σ b) = 0
  · simp [h0]
  by_cases hlt : a < b
  · rw [if_pos hlt, if_pos ((relOrd_lt_iff h h0).2 hlt)]
  · rw [if_neg hlt, if_neg (fun h' => hlt ((relOrd_lt_iff h h0).1 h'))]

lemma isTransport_sameOrS {o σ : Equiv.Perm (Fin n)} (h : SameOr B o σ) {L : Mat n}
    (hL : IsTransportS d0 B0 (companionAtS d B o) L) :
    IsTransportS d0 B0 (companionAtS d B σ) (L * colMat fun a => simple (relOrd o σ a)) := by
  obtain ⟨hG, hr, hgen⟩ := hL
  let π := relOrd o σ
  let P := colMat fun a => simple (π a)
  have hLP (a : Fin n) : (L * P) *ᵥ simple a = L *ᵥ simple (π a) := by
    rw [← mulVec_mulVec, colMat_mulVec_simple]
  refine ⟨?_, fun a => by rw [hLP]; exact hr _, ?_⟩
  · calc
      (L * P)ᵀ * companionS d0 B0 * (L * P) = Pᵀ * (Lᵀ * companionS d0 B0 * L) * P := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = companionAtS d B σ := by
        rw [hG]
        ext a b
        rw [transpose_colMat_mul_mul_apply, Skew.bil_simple_simple, companionAtS_sameOr h]
  · intro i
    have hcols : (fun a => (L * P) *ᵥ simple a) = fun a => L *ᵥ simple (π a) := funext hLP
    rw [hcols]
    apply (hgen i).mono
    intro a
    obtain ⟨b, rfl⟩ := π.surjective a
    exact IsWgenS.gen b

lemma stOk_sameOrS {o σ : Equiv.Perm (Fin n)} (h : SameOr B o σ) {ε : Fin n → ℤ}
    (hst : StOk (companionAtS d B o) ε) :
    StOk (companionAtS d B σ) (ε ∘ relOrd o σ) := by
  intro a b hab
  rw [companionAtS_sameOr h]
  by_cases h0 : B (σ a) (σ b) = 0
  · have he : companionAtS d B σ a b = 0 := by
      simp [companionAtS, companionS, ne_of_lt hab, hab, h0, relabel_apply]
    rw [companionAtS_sameOr h] at he
    simp [he]
  · exact hst _ _ ((relOrd_lt_iff h h0).2 hab)

/-- Reindex the vertex coordinates of the Perron kernel by its order. -/
lemma isPerronVecS_iff_mulVec (o : Equiv.Perm (Fin n)) (μ : ℝ) (z : Fin n → ℝ) :
    IsPerronVecS d B o μ z ↔
      (toReal (companionAtS d B o) + μ • (toReal (companionAtS d B o))ᵀ) *ᵥ (z ∘ o) = 0 := by
  have hentry (i j : Fin n) : compVS d B o (o i) (o j) = companionAtS d B o i j := by
    unfold compVS companionAtS companionS
    simp only [Om_apply, opos, Equiv.symm_apply_apply, relabel_apply, Function.comp_apply,
      o.injective.eq_iff, Fin.lt_def]
  have hsum (i : Fin n) :
      ∑ j, ((compVS d B o (o i) j : ℝ) + μ * compVS d B o j (o i)) * z j =
        ((toReal (companionAtS d B o) + μ • (toReal (companionAtS d B o))ᵀ) *ᵥ (z ∘ o)) i := by
    rw [← Equiv.sum_comp o (fun j => ((compVS d B o (o i) j : ℝ) + μ * compVS d B o j (o i)) * z j)]
    simp only [hentry, mulVec, dotProduct, add_apply, smul_apply, smul_eq_mul, transpose_apply,
      toReal, map_apply, eq_intCast, Function.comp_apply]
  constructor
  · intro hz
    ext i
    rw [← hsum]
    exact hz (o i)
  · intro hz i
    obtain ⟨j, rfl⟩ := o.surjective i
    rw [hsum, hz]
    rfl

/-- The weighted Perron kernel is equivalent to the transpose Coxeter eigenvector equation on the
Euler row of the vector. -/
lemma isPerronVecS_iff_leftEigen (h : IsSymz d B) (o : Equiv.Perm (Fin n)) (μ : ℝ) (z : Fin n → ℝ) :
    IsPerronVecS d B o μ z ↔
      (toReal (coxeterAtS B o))ᵀ *ᵥ ((toReal (companionAtS d B o))ᵀ *ᵥ (z ∘ o)) =
        μ • ((toReal (companionAtS d B o))ᵀ *ᵥ (z ∘ o)) := by
  have hc : (toReal (coxeterAtS B o))ᵀ * (toReal (companionAtS d B o))ᵀ =
      -toReal (companionAtS d B o) := by
    rw [← toReal_transpose, ← toReal_transpose, ← toReal_mul, ← transpose_mul,
      companionAtS_mul_coxeterAtS h, transpose_neg, transpose_transpose, toReal_neg]
  rw [isPerronVecS_iff_mulVec, mulVec_mulVec, hc, neg_mulVec, add_mulVec, smul_mulVec, add_eq_zero_iff_neg_eq]

end QuiverMutation.SkewSel
