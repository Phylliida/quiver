import QuiverMutation.SkewSel.AxisClassesS

/-! # Coxeter inversion sets for symmetrizable Cartan matrices -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

lemma fold_nonnegS (h : IsSymz d B) {i : Fin n} {v : Vec n} {z : Vec (NL d)}
    (hproj : diagonal d *ᵥ v = d i • Sv z) (hz : Nonneg z) : Nonneg v := by
  intro j
  have hj := congrFun hproj j
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
  have hs : 0 ≤ Sv z j := Finset.sum_nonneg fun a _ => hz a
  apply nonneg_of_mul_nonneg_left _ (h.pos j)
  rw [mul_comm, hj]
  exact mul_nonneg (h.pos i).le hs

lemma fold_nonposS (h : IsSymz d B) {i : Fin n} {v : Vec n} {z : Vec (NL d)}
    (hproj : diagonal d *ᵥ v = d i • Sv z) (hz : Nonpos z) : Nonpos v := by
  intro j
  have hj := congrFun hproj j
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
  have hs : Sv z j ≤ 0 := Finset.sum_nonpos fun a _ => hz a
  apply nonpos_of_mul_nonpos_left _ (h.pos j)
  rw [mul_comm, hj]
  exact mul_nonpos_of_nonneg_of_nonpos (h.pos i).le hs

lemma nonneg_of_fold_nonnegS (h : IsSymz d B) {i : Fin n} {v : Vec n} {z : Vec (NL d)}
    (hproj : diagonal d *ᵥ v = d i • Sv z) (hv : Nonneg v) (h₀ : v ≠ 0)
    (hz : IsRealRoot (cartan (Bt d B)) z) : Nonneg z := by
  rcases realRoot_nonneg_or_nonpos (Bt d B) (Bt_skew h) hz with hpos | hneg
  · exact hpos
  · exact (h₀ (vec_eq_zero_of_nonneg_nonpos hv (fold_nonposS h hproj hneg))).elim

lemma nonpos_of_fold_nonposS (h : IsSymz d B) {i : Fin n} {v : Vec n} {z : Vec (NL d)}
    (hproj : diagonal d *ᵥ v = d i • Sv z) (hv : Nonpos v) (h₀ : v ≠ 0)
    (hz : IsRealRoot (cartan (Bt d B)) z) : Nonpos z := by
  rcases realRoot_nonneg_or_nonpos (Bt d B) (Bt_skew h) hz with hpos | hneg
  · exact (h₀ (vec_eq_zero_of_nonneg_nonpos (fold_nonnegS h hproj hpos) hv)).elim
  · exact hneg

lemma scaled_eq_of_common_projectionS (h : IsSymz d B) {i j : Fin n} {v w : Vec n} {z : Vec (NL d)}
    (hv : diagonal d *ᵥ v = d i • Sv z) (hw : diagonal d *ᵥ w = d j • Sv z) :
    d j • v = d i • w := by
  ext k
  have ev := congrFun hv k
  have ew := congrFun hw k
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at ev ew ⊢
  apply mul_left_cancel₀ (h.pos k).ne'
  linear_combination d j * ev - d i * ew

lemma coxeter_mulVec_projClassS (h : IsSymz d B) (hup : UpperLabelled B) (i : Fin n) :
    coxeter B *ᵥ projClassS B i = -injClass B i := by
  have hv : (companion (dualExchangeS B))ᵀ *ᵥ projClassS B i = simple i :=
    companion_transpose_mulVec_projClass (dualExchangeS B) i
  rw [← coxUnitS_val_eq h hup, coxUnitS_val, neg_mulVec, ← mulVec_mulVec, hv, injClass]

/-- The positive roots inverted by the Coxeter element are exactly the normalized projectives. -/
theorem coxeter_nonpos_iffS (h : IsSymz d B) (hup : UpperLabelled B) {v : Vec n}
    (hv : IsRealRoot (cartan B) v) (h₀ : Nonneg v) :
    Nonpos (coxeter B *ᵥ v) ↔ ∃ i, v = projClassS B i := by
  constructor
  · intro hneg
    obtain ⟨i, z, hz, hproj⟩ := exists_unfolded_realRootS h hv
    have hzpos := nonneg_of_fold_nonnegS h hproj h₀ (Skew.realRoot_ne_zero h hv) hz
    have he := fold_coxPowS h hup hproj 1
    have ht := Bt_skew h
    rw [coxPowS_one, coxUnitS_val_eq h hup, coxPow_one_eq ht Bt_upper] at he
    have hz' : IsRealRoot (cartan (Bt d B)) (coxeter (Bt d B) *ᵥ z) :=
      (isW_reflProd _).isRealRoot hz
    have hv' : IsRealRoot (cartan B) (coxeter B *ᵥ v) := (isW_reflProd _).isRealRoot hv
    have hzn := nonpos_of_fold_nonposS h he hneg (Skew.realRoot_ne_zero h hv') hz'
    obtain ⟨a, ha⟩ := (coxeter_nonpos_iff ht Bt_upper hz hzpos).1 hzn
    have ha' := diagonal_mulVec_projClassS h (ob a)
    rw [← Sv_projClass_BtS h hup a, ← ha] at ha'
    exact ⟨ob a, realRoot_eq_of_scaled_eqS hv (projClassS_isRealRoot h hup _)
      (h.pos _) (h.pos _) (scaled_eq_of_common_projectionS h hproj ha')⟩
  · rintro ⟨i, rfl⟩
    rw [coxeter_mulVec_projClassS h hup]
    exact nonpos_neg_iff_nonneg.2 (injClass_nonneg hup i)

lemma coxPowS_mulVec_tclassS (B : Mat n) (a b : ℤ) (i : Fin n) :
    coxPowS B a *ᵥ tclassS B b i = tclassS B (a + b) i := by
  rw [tclassS, mulVec_mulVec, ← coxPowS_add, tclassS]

@[simp] lemma tclassS_zero (B : Mat n) (i : Fin n) : tclassS B 0 i = projClassS B i := by
  simp [tclassS]

lemma coxPowS_mulVec_cancel (B : Mat n) (m : ℤ) (v : Vec n) :
    coxPowS B m *ᵥ (coxPowS B (-m) *ᵥ v) = v := by
  rw [mulVec_mulVec, ← coxPowS_add, add_neg_cancel, coxPowS_zero, one_mulVec]

lemma coxPowS_one_eq (h : IsSymz d B) (hup : UpperLabelled B) : coxPowS B 1 = coxeter B :=
  (coxPowS_one B).trans (coxUnitS_val_eq h hup)

lemma coxInv_mulVec_injClassS (h : IsSymz d B) (hup : UpperLabelled B) (i : Fin n) :
    coxPowS B (-1) *ᵥ injClass B i = -projClassS B i := by
  rw [← neg_neg (injClass B i), ← coxeter_mulVec_projClassS h hup, mulVec_neg, ← coxPowS_one_eq h hup]
  congr 1
  exact coxPowS_mulVec_cancel B (-1) _

lemma coxeter_inv_nonpos_iffS (h : IsSymz d B) (hup : UpperLabelled B) {v : Vec n}
    (hv : IsRealRoot (cartan B) v) (h₀ : Nonneg v) :
    Nonpos (coxPowS B (-1) *ᵥ v) ↔ ∃ i, v = injClass B i := by
  constructor
  · intro hneg
    let w := -(coxPowS B (-1) *ᵥ v)
    have hw : IsRealRoot (cartan B) w := Skew.realRoot_neg h ((isW_coxPowS h hup (-1)).isRealRoot hv)
    have hprod : coxeter B *ᵥ w = -v := by
      rw [show w = -(coxPowS B (-1) *ᵥ v) from rfl, mulVec_neg, ← coxPowS_one_eq h hup,
        coxPowS_mulVec_cancel]
    have hwp : Nonpos (coxeter B *ᵥ w) := by rw [hprod]; exact nonpos_neg_iff_nonneg.2 h₀
    obtain ⟨i, hi⟩ := (coxeter_nonpos_iffS h hup hw (nonneg_neg_iff_nonpos.2 hneg)).1 hwp
    rw [hi, coxeter_mulVec_projClassS h hup] at hprod
    exact ⟨i, (neg_inj.mp hprod).symm⟩
  · rintro ⟨i, rfl⟩
    rw [coxInv_mulVec_injClassS h hup]
    apply nonpos_neg_iff_nonneg.2
    apply projClass_nonneg
    intro a b hab
    change 0 ≤ -B b a
    apply neg_nonneg.2
    have hmul := h.2 a b
    apply nonpos_of_mul_nonpos_left _ (h.pos b)
    rw [mul_comm]
    linarith [mul_nonneg (h.pos a).le (hup a b hab)]

end QuiverMutation.SkewSel
