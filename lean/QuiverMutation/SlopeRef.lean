import QuiverMutation.ChainCore
import QuiverMutation.NuTransport

/-!
# Slope references exist

Theorem `chain` (`ChainCore.lean`) is proved relative to a *slope reference*: an upper labelled
quiver `B⁰` in the mutation class whose projectives satisfy
`u(P_0) ≤ … ≤ u(P_{n-1}) < ρ² u(P_0)`. This file builds one from any connected wild acyclic `Q₀`.

* `ratY_transport`: along a frame `P` with `Pᵀ U₀ P = U₁` that sends the projectives of `B₁` to
  transjective classes `[τ^{k_a} P_{b_a}]` of `B`, `u₁(P'_a) = c ρ^{2 k_a} u(P_{b_a})` for one
  constant `c > 0` (the Perron functionals pull back to positive multiples).
* `upper_of_sorted`: listing the vertices by increasing `u(P_a)` is an upper labelling (Theorem M).
* `source_step`: if `u(P_{n-1}) ≥ ρ² u(P_0)`, the source mutation at `0` replaces `P_0` by `τP_0`
  (`u` times `ρ²`); after re-sorting, `∏_a u(P_{n-1}) / u(P_a)` has dropped by `ρ²`.
* `slopeRef_exists`: so finitely many steps reach a window.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `y⁻_a / y⁺_a`, so that `u(P_a) = ρ⁻² y⁻_a / y⁺_a`. -/
noncomputable def ratY {B : Mat n} (sd : SpectralData B) (a : Fin n) : ℝ := sd.ym a / sd.yp a

lemma ratY_pos {B : Mat n} (sd : SpectralData B) (a : Fin n) : 0 < ratY sd a :=
  div_pos (sd.ym_pos a) (sd.yp_pos a)

lemma DerivedModel.uT_zero {B : Mat n} (D : DerivedModel B) (hskew : IsSkew B)
    (hup : UpperLabelled B) (sd : SpectralData B) (a : Fin n) :
    D.uT sd (0, a) = (sd.ρ ^ 2)⁻¹ * ratY sd a := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hy := (sd.yp_pos a).ne'
  simp only [DerivedModel.uT, DerivedModel.pv, DerivedModel.qv, D.cls_tobj hskew hup,
    pF_tclass hskew hup, qF_tclass hskew hup, neg_zero, zpow_zero, one_mul, ratY]
  field_simp

lemma tclass_zero (B : Mat n) (i : Fin n) : tclass B 0 i = projClass B i := by
  simp [tclass, coxPow]

/-! ### Transport of `u` along a frame -/

section Transport

variable {B B1 : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hskew1 : IsSkew B1)
  (hup1 : UpperLabelled B1)
include hskew hup hskew1 hup1

/-- **Transport of `u` along a frame.** -/
theorem ratY_transport (sd : SpectralData B) (sd1 : SpectralData B1) {P : Mat n}
    (hgram : Pᵀ * companion B * P = companion B1) (k : Fin n → ℤ) (b : Fin n → Fin n)
    (hcls : ∀ a, P *ᵥ projClass B1 a = tclass B (k a) (b a)) :
    sd1.ρ = sd.ρ ∧ ∃ c : ℝ, 0 < c ∧ ∀ a, ratY sd1 a = c * (sd.ρ ^ (2 * k a) * ratY sd (b a)) := by
  have hU0 := companion_isUnitri B
  have hU1 := companion_isUnitri B1
  have hcox : coxeter B * P = P * coxeter B1 := by
    have := coxeter_conj_of_gram hU0 hU1 hgram
    show reflProd (cartan B) simple * P = P * reflProd (cartan B1) simple
    rwa [cartan_eq_companion_add hskew hup, cartan_eq_companion_add hskew1 hup1]
  have hdetP := det_isUnit_of_gram hU0 hU1 hgram
  have hpoly : coxPoly ℂ B = coxPoly ℂ B1 :=
    coxPoly_eq_of_charpoly (charpoly_eq_of_conj hdetP hcox) ℂ
  have hρ : sd.ρ = sd1.ρ := rho_eq_of_coxPoly_eq hpoly sd sd1
  have hμp : ∀ y, (ellP sd ᵥ* toReal P) ⬝ᵥ (toReal (coxeter B1) *ᵥ y) =
      sd1.ρ * ((ellP sd ᵥ* toReal P) ⬝ᵥ y) := by
    intro y
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← toReal_mul, ← hcox, toReal_mul,
      ← mulVec_mulVec, ellP_coxeter hskew hup sd, hρ]
  have hμm : ∀ y, (ellM sd ᵥ* toReal P) ⬝ᵥ (toReal (coxeter B1) *ᵥ y) =
      sd1.ρ⁻¹ * ((ellM sd ᵥ* toReal P) ⬝ᵥ y) := by
    intro y
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← toReal_mul, ← hcox, toReal_mul,
      ← mulVec_mulVec, ellM_coxeter hskew hup sd, hρ]
  obtain ⟨cp, hcp⟩ := left_eig_eq_smul_ellP hskew1 hup1 sd1 hμp
  obtain ⟨cm, hcm⟩ := left_eig_eq_smul_ellM hskew1 hup1 sd1 hμm
  have hpP : ∀ v : Vec n, ev (pF sd) (P *ᵥ v) = cp * ev (pF sd1) v := by
    intro v
    rw [ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, pF, pF, neg_dotProduct, neg_dotProduct,
      dotProduct_mulVec, hcp, smul_dotProduct, smul_eq_mul, mul_neg]
  have hqP : ∀ v : Vec n, ev (qF sd) (P *ᵥ v) = cm * ev (qF sd1) v := by
    intro v
    rw [ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec, qF, qF, neg_dotProduct, neg_dotProduct,
      dotProduct_mulVec, hcm, smul_dotProduct, smul_eq_mul, mul_neg]
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  refine ⟨hρ.symm, ?_⟩
  have hym : ∀ a, cp * sd1.ym a = sd.ρ ^ k a * sd.ym (b a) := by
    intro a
    have h := hpP (projClass B1 a)
    rw [hcls, pF_tclass hskew hup, pF_projClass hskew1 hup1, ← hρ] at h
    have h2 : sd.ρ⁻¹ * (cp * sd1.ym a) = sd.ρ⁻¹ * (sd.ρ ^ k a * sd.ym (b a)) := by
      linear_combination -h
    exact mul_left_cancel₀ (inv_ne_zero hρ0.ne') h2
  have hyp : ∀ a, cm * sd1.yp a * sd.ρ ^ k a = sd.yp (b a) := by
    intro a
    have h := hqP (projClass B1 a)
    rw [hcls, qF_tclass hskew hup, qF_projClass hskew1 hup1, ← hρ, _root_.zpow_neg] at h
    have ht : sd.ρ ^ k a ≠ 0 := (zpow_pos hρ0 _).ne'
    field_simp at h
    linear_combination h.symm
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨a0⟩⟩
  · exact ⟨1, one_pos, fun a => isEmptyElim a⟩
  have hcp0 : 0 < cp := by
    have : 0 < cp * sd1.ym a0 := by rw [hym]; exact mul_pos (zpow_pos hρ0 _) (sd.ym_pos _)
    exact pos_of_mul_pos_left this (sd1.ym_pos a0).le
  have hcm0 : 0 < cm := by
    have : 0 < cm * sd1.yp a0 * sd.ρ ^ k a0 := by rw [hyp]; exact sd.yp_pos _
    exact pos_of_mul_pos_left (pos_of_mul_pos_left this (zpow_pos hρ0 _).le) (sd1.yp_pos a0).le
  refine ⟨cm / cp, div_pos hcm0 hcp0, fun a => ?_⟩
  have h2k : sd.ρ ^ (2 * k a) = sd.ρ ^ k a * sd.ρ ^ k a := by rw [two_mul, zpow_add₀ hρ0.ne']
  rw [h2k]
  unfold ratY
  have e1 := hym a
  have e2 := hyp a
  have h1 := (sd1.yp_pos a).ne'
  have h3 := (sd.yp_pos (b a)).ne'
  field_simp
  linear_combination (sd.yp (b a)) * e1 - (sd.ρ ^ k a * sd.ym (b a)) * e2

end Transport

/-- The projectives of `B₁` through a frame: if `χ₀(w_a, P e_c) = δ_ac`, then `P [P'_a] = w_a`. -/
lemma mulVec_projClass_of_dual {B B1 P : Mat n} (hgram : Pᵀ * companion B * P = companion B1)
    {w : Fin n → Vec n} (hw : ∀ a, Pᵀ *ᵥ ((companion B)ᵀ *ᵥ w a) = simple a) (a : Fin n) :
    P *ᵥ projClass B1 a = w a := by
  have hdetP := det_isUnit_of_gram (companion_isUnitri B) (companion_isUnitri B1) hgram
  set M := Pᵀ * (companion B)ᵀ with hM
  have hdetM : IsUnit M.det := by
    rw [hM, det_mul, det_transpose, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
      mul_one]
    exact hdetP
  have hMP : M * P = (companion B1)ᵀ := by
    rw [hM, ← hgram]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have h1 : M *ᵥ (P *ᵥ projClass B1 a) = M *ᵥ w a := by
    rw [mulVec_mulVec, hMP, companion_transpose_mulVec_projClass, ← hw a, mulVec_mulVec]
  have := congrArg (M⁻¹ *ᵥ ·) h1
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hdetM, Matrix.one_mul,
    one_mulVec] using this

/-! ### Relabelling -/

/-- The permutation matrix `e_a ↦ e_{σ a}`. -/
def permMat (σ : Equiv.Perm (Fin n)) : Mat n := colMat fun a => simple (σ a)

lemma permMat_entry (σ : Equiv.Perm (Fin n)) (M : Mat n) (a b : Fin n) :
    ((permMat σ)ᵀ * M * permMat σ) a b = M (σ a) (σ b) := by
  simp [permMat, colMat, mul_apply, simple, Pi.single_apply]

lemma permMat_transpose_simple (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    (permMat σ)ᵀ *ᵥ simple (σ a) = simple a := by
  ext c
  simp [permMat, colMat, mulVec, dotProduct, simple, Pi.single_apply, σ.injective.eq_iff, eq_comm]

lemma permMat_gram {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (σ : Equiv.Perm (Fin n)) (hup' : UpperLabelled (relabel σ B)) :
    (permMat σ)ᵀ * companion B * permMat σ = companion (relabel σ B) := by
  ext a b
  rw [permMat_entry]
  simp only [companion, relabel_apply, σ.injective.eq_iff]
  by_cases hab : a = b
  · simp [hab]
  rw [if_neg hab, if_neg hab]
  have hσ : σ a ≠ σ b := fun h => hab (σ.injective h)
  rcases lt_trichotomy (B (σ a) (σ b)) 0 with hneg | h0 | hpos
  · have h1 : ¬ σ a < σ b := fun h => absurd (hup _ _ h) (not_le.2 hneg)
    have h2 : ¬ a < b := fun h => absurd (hup' _ _ h) (by rw [relabel_apply]; exact not_le.2 hneg)
    rw [if_neg h1, if_neg h2]
  · simp [h0]
  · have hn : B (σ b) (σ a) < 0 := by rw [hskew]; linarith
    have h1 : σ a < σ b := by
      rcases lt_or_gt_of_ne hσ with h | h
      · exact h
      · exact absurd (hup _ _ h) (not_le.2 hn)
    have h2 : a < b := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact h
      · exact absurd (hup' _ _ h) (by rw [relabel_apply]; exact not_le.2 hn)
    rw [if_pos h1, if_pos h2]

lemma permMat_projClass {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (σ : Equiv.Perm (Fin n)) (hup' : UpperLabelled (relabel σ B)) (a : Fin n) :
    permMat σ *ᵥ projClass (relabel σ B) a = tclass B 0 (σ a) := by
  refine mulVec_projClass_of_dual (w := fun a => tclass B 0 (σ a)) (permMat_gram hskew hup σ hup')
    (fun a => ?_) a
  simp only [tclass_zero]
  rw [companion_transpose_mulVec_projClass, permMat_transpose_simple]

/-- **Sorting by `u` is an upper labelling** (Theorem M: `u` increases along arrows). -/
lemma upper_of_sorted {B : Mat n} (D : DerivedModel B) (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (ratY sd ∘ σ)) : UpperLabelled (relabel σ B) := by
  intro a b hab
  rw [relabel_apply]
  by_contra hneg
  push Not at hneg
  have h1 : 0 < B (σ b) (σ a) := by rw [hskew]; linarith
  have harr : TArrow B (0, σ a) (0, σ b) := TArrow.down 0 h1
  have hne : ((0 : ℤ), σ a) ≠ (0, σ b) := fun h => hab.ne (σ.injective (Prod.ext_iff.1 h).2)
  have hM := D.theoremM sd hskew hup hconn hwild (0, σ a) (0, σ b) hne (D.arrow_hom _ _ harr)
  rw [D.uT_zero hskew hup, D.uT_zero hskew hup] at hM
  have hρ2 : 0 < (sd.ρ ^ 2)⁻¹ := by have := sd.one_lt; positivity
  have h2 := lt_of_mul_lt_mul_left hM hρ2.le
  have h3 := hσ hab.le
  simp only [Function.comp] at h3
  linarith

lemma coxPoly_eq_of_gram {B B1 P : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hskew1 : IsSkew B1) (hup1 : UpperLabelled B1) (hgram : Pᵀ * companion B * P = companion B1) :
    coxPoly ℂ B = coxPoly ℂ B1 := by
  have hU0 := companion_isUnitri B
  have hU1 := companion_isUnitri B1
  have hcox : coxeter B * P = P * coxeter B1 := by
    have := coxeter_conj_of_gram hU0 hU1 hgram
    show reflProd (cartan B) simple * P = P * reflProd (cartan B1) simple
    rwa [cartan_eq_companion_add hskew hup, cartan_eq_companion_add hskew1 hup1]
  exact coxPoly_eq_of_charpoly (charpoly_eq_of_conj (det_isUnit_of_gram hU0 hU1 hgram) hcox) ℂ

lemma mutEquiv_relabel (X : Mat n) (τ : Equiv.Perm (Fin n)) : MutEquiv X (relabel τ X) :=
  ⟨[], τ.symm, by rw [relabel_symm]; rfl⟩

/-! ### The source step -/

/-- The dual basis at the root `r_j` consists of the classes of `Σ_j = {τP_b (b < j), P_b}`. -/
lemma dual_col_prefix {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) {j : ℕ} (hj : j ≤ n)
    (b : Fin n) :
    (fun i => dualBasis B (srcPrefix n j) i b) = tclass B (if (b : ℕ) < j then 1 else 0) b := by
  rw [(srcPrefix_inv hskew hup j hj).2.2]
  ext i
  by_cases hb : (b : ℕ) < j
  · simp only [hb, if_true]
    rw [tclass, coxPow_one_eq hskew hup, coxeter_projClass hskew hup]
    simp [mulVec, dotProduct, simple, Pi.single_apply]
  · simp only [hb, if_false]
    rw [tclass_zero]
    simp [projClass, mulVec, dotProduct, transpose_apply, simple, Pi.single_apply]

lemma frameP_dual {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (j : ℕ) (a : Fin n) :
    (frameP B j)ᵀ *ᵥ ((companion B)ᵀ *ᵥ fun i => dualBasis B (srcPrefix n j) i (rotPerm j a)) =
      simple a := by
  ext c
  have h := congrFun (congrFun (dualBasis_spec hskew hup (srcPrefix n j)) (rotPerm j a))
    (rotPerm j c)
  simp only [mul_apply, transpose_apply, one_apply, (rotPerm j).injective.eq_iff] at h
  simp only [mulVec, dotProduct, transpose_apply, frameP, colMat, Matrix.of_apply, simple,
    Pi.single_apply]
  rw [show (if c = a then (1 : ℤ) else 0) = if a = c then 1 else 0 by simp [eq_comm], ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The potential `∏_a u(P_last) / u(P_a)` drops by `ρ²` when `u(P_0)` is multiplied by `ρ²`. -/
lemma potY_step {m : ℕ} {ρ : ℝ} (hρ : 1 < ρ) {r r2 : Fin (m + 1) → ℝ} (hr : ∀ i, 0 < r i)
    (hmono : ∀ a b, a ≤ b → r a ≤ r b) (hfail : ρ ^ 2 * r 0 ≤ r (Fin.last m))
    (β : Equiv.Perm (Fin (m + 1))) {C : ℝ} (hC : 0 < C)
    (hr2 : ∀ a, r2 a = C * ((if β a = 0 then ρ ^ 2 else 1) * r (β a)))
    (hmono2 : ∀ a b, a ≤ b → r2 a ≤ r2 b) :
    ∏ a, (r2 (Fin.last m) / r2 a) = (∏ a, (r (Fin.last m) / r a)) / ρ ^ 2 := by
  set L := Fin.last m
  have hρ2 : 1 < ρ ^ 2 := by nlinarith
  have hL0 : L ≠ 0 := by
    intro h
    rw [h] at hfail
    have := hr 0
    nlinarith
  set g : Fin (m + 1) → ℝ := fun i => if i = 0 then ρ ^ 2 else 1 with hg
  have hgpos : ∀ i, 0 < g i := fun i => by
    simp only [hg]; split_ifs <;> positivity
  have hfle : ∀ i, g i * r i ≤ r L := by
    intro i
    by_cases hi : i = 0
    · simp only [hg, hi, if_true]; exact hfail
    · simp only [hg, hi, if_false, one_mul]; exact hmono _ _ (Fin.le_last i)
  have hr2L : r2 L = C * r L := by
    apply le_antisymm
    · rw [hr2]; exact mul_le_mul_of_nonneg_left (hfle _) hC.le
    · have h1 : r2 (β.symm L) = C * r L := by
        rw [hr2, Equiv.apply_symm_apply, if_neg hL0, one_mul]
      rw [← h1]; exact hmono2 _ _ (Fin.le_last _)
  have e1 : ∀ a, r2 L / r2 a = (fun i => r L / r i / g i) (β a) := by
    intro a
    rw [hr2L, hr2 a]
    have := hgpos (β a); have := hr (β a)
    simp only [hg]
    field_simp
  rw [Fintype.prod_congr _ _ e1, Equiv.prod_comp β (fun i => r L / r i / g i),
    Finset.prod_div_distrib]
  congr 1
  simp [hg, Finset.prod_ite_eq']

/-- **One source step.** If `u(P_last) ≥ ρ² u(P_0)`, mutate at the source `0`, rotate it to the end,
and re-sort by `u`. -/
theorem source_step {m : ℕ} {B : Mat (m + 1)} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B)
    (hsort : ∀ a b, a ≤ b → ratY sd a ≤ ratY sd b)
    (hfail : sd.ρ ^ 2 * ratY sd 0 ≤ ratY sd (Fin.last m)) :
    ∃ (B2 : Mat (m + 1)) (sd2 : SpectralData B2), IsSkew B2 ∧ UpperLabelled B2 ∧
      IsConnected B2 ∧ IsWild B2 ∧ sd2.ρ = sd.ρ ∧ MutEquiv B2 B ∧
      (∀ a b, a ≤ b → ratY sd2 a ≤ ratY sd2 b) ∧
      ∏ a, (ratY sd2 (Fin.last m) / ratY sd2 a) = (∏ a, (ratY sd (Fin.last m) / ratY sd a)) / sd.ρ ^ 2 := by
  have hj : 1 ≤ m + 1 := by omega
  set R := (seedOf B (srcPrefix (m + 1) 1)).B with hR
  set B1 := relabel (rotPerm 1) R with hB1
  have hskew1 : IsSkew B1 := rootQ_skew hskew hup hj
  have hup1 : UpperLabelled B1 := rootQ_upper hskew hup hj
  have hconn1 : IsConnected B1 := by
    rw [hB1, hR, seedOf_B]; exact isConnected_relabel (isConnected_mutateSeq hconn _) _
  have hgram1 : (frameP B 1)ᵀ * companion B * frameP B 1 = companion B1 := frameP_gram hskew hup hj
  have hwild1 : IsWild B1 :=
    isWild_of_coxPoly_eq (coxPoly_eq_of_gram hskew hup hskew1 hup1 hgram1) hwild
  obtain ⟨sd1⟩ := spectralData_nonempty hskew1 hup1 hconn1 hwild1
  have hcls1 : ∀ a, frameP B 1 *ᵥ projClass B1 a =
      tclass B (if ((rotPerm 1 a : Fin (m + 1)) : ℕ) < 1 then 1 else 0) (rotPerm 1 a) := by
    intro a
    rw [mulVec_projClass_of_dual (w := fun a i => dualBasis B (srcPrefix (m + 1) 1) i (rotPerm 1 a))
      hgram1 (frameP_dual hskew hup 1) a]
    exact dual_col_prefix hskew hup hj _
  obtain ⟨hρ1, c1, hc1, hr1⟩ := ratY_transport hskew hup hskew1 hup1 sd sd1 hgram1 _ _ hcls1
  obtain ⟨D1⟩ := derivedModel_nonempty hskew1 hup1 hconn1 hwild1
  set σ := Tuple.sort (ratY sd1) with hσ
  have hσmono : Monotone (ratY sd1 ∘ σ) := Tuple.monotone_sort _
  set B2 := relabel σ B1 with hB2
  have hup2 : UpperLabelled B2 := upper_of_sorted D1 hskew1 hup1 hconn1 hwild1 sd1 hσmono
  have hskew2 : IsSkew B2 := fun a b => hskew1 _ _
  have hconn2 : IsConnected B2 := isConnected_relabel hconn1 σ
  have hgram2 := permMat_gram hskew1 hup1 σ hup2
  have hwild2 : IsWild B2 :=
    isWild_of_coxPoly_eq (coxPoly_eq_of_gram hskew1 hup1 hskew2 hup2 hgram2) hwild1
  obtain ⟨sd2⟩ := spectralData_nonempty hskew2 hup2 hconn2 hwild2
  obtain ⟨hρ2, c2, hc2, hr2⟩ := ratY_transport hskew1 hup1 hskew2 hup2 sd1 sd2 hgram2
    (fun _ => 0) σ (permMat_projClass hskew1 hup1 σ hup2)
  have hr2' : ∀ a, ratY sd2 a = c2 * ratY sd1 (σ a) := fun a => by
    rw [hr2]; simp
  have hsort2 : ∀ a b, a ≤ b → ratY sd2 a ≤ ratY sd2 b := fun a b hab => by
    rw [hr2', hr2']
    exact mul_le_mul_of_nonneg_left (hσmono hab) hc2.le
  refine ⟨B2, sd2, hskew2, hup2, hconn2, hwild2, hρ2.trans hρ1, ?_, hsort2, ?_⟩
  · have m1 : MutEquiv B R := ⟨srcPrefix (m + 1) 1, 1, by rw [relabel_one, hR, seedOf_B]⟩
    exact ((m1.trans (mutEquiv_relabel R _)).trans (mutEquiv_relabel B1 σ)).symm
  · refine potY_step sd.one_lt (ratY_pos sd) hsort hfail (σ.trans (rotPerm 1))
      (mul_pos hc2 hc1) (fun a => ?_) hsort2
    rw [hr2', hr1, Equiv.trans_apply]
    have hk : ((rotPerm 1 (σ a) : Fin (m + 1)) : ℕ) < 1 ↔ rotPerm 1 (σ a) = 0 := by
      rw [Fin.ext_iff]; simp only [Fin.val_zero]; omega
    by_cases h0 : rotPerm 1 (σ a) = 0
    · rw [if_pos (hk.2 h0), if_pos h0]
      simp only [mul_one, zpow_two, sq]; ring
    · rw [if_neg (fun h => h0 (hk.1 h)), if_neg h0]
      simp only [mul_zero, zpow_zero]; ring

/-- Iterating the source step. -/
theorem slopeRef_aux {m : ℕ} (K : ℕ) : ∀ (B : Mat (m + 1)) (sd : SpectralData B), IsSkew B →
    UpperLabelled B → IsConnected B → IsWild B → (∀ a b, a ≤ b → ratY sd a ≤ ratY sd b) →
    ∏ a, (ratY sd (Fin.last m) / ratY sd a) < (sd.ρ ^ 2) ^ K →
    ∃ (B0 : Mat (m + 1)) (sd0 : SpectralData B0), IsSkew B0 ∧ UpperLabelled B0 ∧
      IsConnected B0 ∧ IsWild B0 ∧ sd0.ρ = sd.ρ ∧ MutEquiv B0 B ∧
      (∀ a b, a ≤ b → ratY sd0 a ≤ ratY sd0 b) ∧ (∀ a b, ratY sd0 b < sd0.ρ ^ 2 * ratY sd0 a) := by
  induction K with
  | zero =>
    intro B sd _ _ _ _ hsort hpot
    exfalso
    have h1 : (∏ _a : Fin (m + 1), (1 : ℝ)) ≤ ∏ a, (ratY sd (Fin.last m) / ratY sd a) :=
      Finset.prod_le_prod (fun _ _ => zero_le_one) fun a _ =>
        (one_le_div (ratY_pos sd a)).2 (hsort _ _ (Fin.le_last a))
    simp only [Finset.prod_const_one, pow_zero] at h1 hpot
    linarith
  | succ K ih =>
    intro B sd hskew hup hconn hwild hsort hpot
    by_cases hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a
    · exact ⟨B, sd, hskew, hup, hconn, hwild, rfl, ⟨[], 1, rfl⟩, hsort, hwin⟩
    push Not at hwin
    obtain ⟨a, b, hab⟩ := hwin
    have hfail : sd.ρ ^ 2 * ratY sd 0 ≤ ratY sd (Fin.last m) := by
      have h1 := hsort 0 a (Fin.zero_le a)
      have h2 := hsort b (Fin.last m) (Fin.le_last b)
      have : 0 < sd.ρ ^ 2 := by have := sd.one_lt; positivity
      nlinarith
    obtain ⟨B2, sd2, hskew2, hup2, hconn2, hwild2, hρ2, hmut2, hsort2, hpot2⟩ :=
      source_step hskew hup hconn hwild sd hsort hfail
    have hρsq : 0 < sd.ρ ^ 2 := by have := sd.one_lt; positivity
    have hpot2' : ∏ a, (ratY sd2 (Fin.last m) / ratY sd2 a) < (sd2.ρ ^ 2) ^ K := by
      rw [hpot2, hρ2, div_lt_iff₀ hρsq, ← pow_succ]; exact hpot
    obtain ⟨B0, sd0, h0s, h0u, h0c, h0w, hρ0, hmut0, hsort0, hwin0⟩ :=
      ih B2 sd2 hskew2 hup2 hconn2 hwild2 hsort2 hpot2'
    exact ⟨B0, sd0, h0s, h0u, h0c, h0w, hρ0.trans hρ2, hmut0.trans hmut2, hsort0, hwin0⟩

/-- **Slope references exist.** Every connected wild acyclic quiver is mutation equivalent to an
upper labelled one whose projectives satisfy `u(P_0) ≤ … ≤ u(P_{n-1}) < ρ² u(P_0)`. -/
theorem slopeRef_exists {m : ℕ} {Q0 : Mat (m + 1)} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    (hconn : IsConnected Q0) (hwild : IsWild Q0) (sdQ : SpectralData Q0) :
    ∃ (B0 : Mat (m + 1)) (sd0 : SpectralData B0), IsSkew B0 ∧ UpperLabelled B0 ∧
      IsConnected B0 ∧ IsWild B0 ∧ sd0.ρ = sdQ.ρ ∧ MutEquiv B0 Q0 ∧
      (∀ a b, a ≤ b → ratY sd0 a ≤ ratY sd0 b) ∧ (∀ a b, ratY sd0 b < sd0.ρ ^ 2 * ratY sd0 a) := by
  obtain ⟨DQ⟩ := derivedModel_nonempty hskew hup hconn hwild
  set σ := Tuple.sort (ratY sdQ)
  have hσmono : Monotone (ratY sdQ ∘ σ) := Tuple.monotone_sort _
  set B := relabel σ Q0
  have hupB : UpperLabelled B := upper_of_sorted DQ hskew hup hconn hwild sdQ hσmono
  have hskewB : IsSkew B := fun a b => hskew _ _
  have hconnB : IsConnected B := isConnected_relabel hconn σ
  have hgram := permMat_gram hskew hup σ hupB
  have hwildB : IsWild B :=
    isWild_of_coxPoly_eq (coxPoly_eq_of_gram hskew hup hskewB hupB hgram) hwild
  obtain ⟨sdB⟩ := spectralData_nonempty hskewB hupB hconnB hwildB
  obtain ⟨hρB, c, hc, hr⟩ := ratY_transport hskew hup hskewB hupB sdQ sdB hgram (fun _ => 0) σ
    (permMat_projClass hskew hup σ hupB)
  have hsortB : ∀ a b, a ≤ b → ratY sdB a ≤ ratY sdB b := fun a b hab => by
    rw [hr, hr]; simp only [mul_zero, zpow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left (hσmono hab) hc.le
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (∏ a, (ratY sdB (Fin.last m) / ratY sdB a))
    (one_lt_pow₀ sdB.one_lt two_ne_zero)
  obtain ⟨B0, sd0, h0s, h0u, h0c, h0w, hρ0, hmut0, hsort0, hwin0⟩ :=
    slopeRef_aux K B sdB hskewB hupB hconnB hwildB hsortB hK
  exact ⟨B0, sd0, h0s, h0u, h0c, h0w, hρ0.trans hρB, hmut0.trans (mutEquiv_relabel Q0 σ).symm,
    hsort0, hwin0⟩

end QuiverMutation
