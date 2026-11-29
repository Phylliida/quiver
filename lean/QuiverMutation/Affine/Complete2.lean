import QuiverMutation.Affine.Complete1

/-!
# Completeness of the fueled fast path: helpers

* `regG_pos`: along a positive play the fired totals are nonnegative and sum to at least the length;
* `height_runW`: the height drops by at least `h_min` per unit fired;
* `sep_ncard`: with `(t_R − t_L) H² < 1`, at most `classBound m` roots become positive between `t_L` and `t_R`;
* `ncard_Qfam_ge`: at `ℓ ≥ 0`, at least `N` roots are positive for `Qfam U`, `U = (2 + N)/|v_{i₀}|`.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel UGFinite

set_option linter.unusedSectionVars false

section Pure

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {δ : Fin m → ℤ}

lemma regG_pos : ∀ (w : List (Fin m)) (p : Fin m → ℤ), PosPlay M p w →
    (∀ a, 0 ≤ regG M p w a) ∧ (w.length : ℤ) ≤ ∑ a, regG M p w a := by
  intro w
  induction w with
  | nil => intro p _; simp [regG]
  | cons a w ih =>
    intro p hw
    obtain ⟨ha, hw'⟩ := hw
    obtain ⟨h1, h2⟩ := ih _ hw'
    refine ⟨fun b => ?_, ?_⟩
    · simp only [regG, Pi.add_apply, Pi.single_apply]
      split_ifs with hb
      · subst hb; have := h1 b; omega
      · have := h1 b; omega
    · simp only [regG, Pi.add_apply, Finset.sum_add_distrib, List.length_cons]
      rw [Finset.sum_pi_single']
      simp only [Finset.mem_univ, if_true]
      push_cast; omega

lemma firedSum_mats {w : List (Fin m)} {p : Fin m → ℤ} (hw : PosPlay M p w) :
    (firedSum (mats M w) p : ℤ) = ∑ a, regG M p w a := by
  unfold firedSum
  rw [actR_mats]
  push_cast
  exact Finset.sum_congr rfl fun a _ => abs_of_nonneg ((regG_pos w p hw).1 a)

lemma Dfun_delta (p b δ : Fin m → ℤ) : ∑ j, (bdel b δ * p j - lev p δ * b j) * δ j = 0 := by
  have e1 : ∑ j, bdel b δ * p j * δ j = bdel b δ * lev p δ := by
    rw [lev, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, lev p δ * b j * δ j = lev p δ * bdel b δ := by
    rw [bdel, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [sub_mul, Finset.sum_sub_distrib, e1, e2]; ring

lemma Dfun_cong {p b : Fin m → ℤ} {z z' : Fin m → ℤ} (h : Cong δ z z') :
    ∑ j, (bdel b δ * p j - lev p δ * b j) * z j = ∑ j, (bdel b δ * p j - lev p δ * b j) * z' j := by
  obtain ⟨a, k, ha, h⟩ := h
  have h1 : ∑ j, (bdel b δ * p j - lev p δ * b j) * (a • (z - z')) j =
      ∑ j, (bdel b δ * p j - lev p δ * b j) * (k • δ) j := by rw [h]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1
  have h2 : a * (∑ j, (bdel b δ * p j - lev p δ * b j) * z j - ∑ j, (bdel b δ * p j - lev p δ * b j) * z' j) =
      k * ∑ j, (bdel b δ * p j - lev p δ * b j) * δ j := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ = ∑ j, (bdel b δ * p j - lev p δ * b j) * (a * (z j - z' j)) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = _ := h1
      _ = _ := Finset.sum_congr rfl fun j _ => by ring
  rw [Dfun_delta, mul_zero] at h2
  have := (mul_eq_zero.1 h2).resolve_left ha
  linarith

lemma Qfam_mem_iff {p b : Fin m → ℤ} (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) (t : ℚ) {z : Fin m → ℤ}
    (hz : z ∈ UGFinite.S M) :
    z ∈ Nset M (Qfam p b δ t) ↔
      ((∑ j, b j * z j : ℤ) : ℚ) < t * ((∑ j, (bdel b δ * p j - lev p δ * b j) * z j : ℤ) : ℚ) := by
  have hbd' : (0 : ℚ) < bdel b δ := by exact_mod_cast hbd
  have hB : evQ (fun j => (b j : ℚ)) z = ((∑ j, b j * z j : ℤ) : ℚ) := by simp [evQ, mul_comm]
  have hP : evQ (fun j => (p j : ℚ)) z = ((∑ j, p j * z j : ℤ) : ℚ) := by simp [evQ, mul_comm]
  have hD : ((∑ j, (bdel b δ * p j - lev p δ * b j) * z j : ℤ) : ℚ) =
      bdel b δ * ((∑ j, p j * z j : ℤ) : ℚ) - lev p δ * ((∑ j, b j * z j : ℤ) : ℚ) := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : evQ (qfam p b δ t) z = (-((∑ j, b j * z j : ℤ) : ℚ) +
      t * ((∑ j, (bdel b δ * p j - lev p δ * b j) * z j : ℤ) : ℚ)) / bdel b δ := by
    rw [evQ_qfam, evQ_vvec, hB, hP, hD]
    field_simp
  constructor
  · intro h
    have := (Qfam_pos_iff hb t hz).1 h.2
    rw [e1] at this
    have := (div_pos_iff_of_pos_right hbd').1 this
    linarith
  · intro h
    refine ⟨hz, (Qfam_pos_iff hb t hz).2 ?_⟩
    rw [e1]
    exact div_pos (by linarith) hbd'

/-- `|D(z)| < sepBound` for nonnegative norm-2 vectors. -/
lemma Dfun_lt_sep (hA : AffData M δ) {p b : Fin m → ℤ} (hb : ∀ j, 0 < b j ∧ b j ≤ 2) {z : Fin m → ℤ}
    (hz : z ∈ UGFinite.S M) :
    |∑ j, (bdel b δ * p j - lev p δ * b j) * z j| < sepBound p b δ := by
  obtain ⟨g, a, hg, hc⟩ := exists_short_rep hA hz
  rw [Dfun_cong hc]
  set z0 := rootW M g (e a)
  have hz0 : ∀ j, |z0 j| ≤ 1 + 2 * classBound m := fun j => by
    have := abs_rootW_le hA a g j
    calc |z0 j| ≤ 1 + 2 * g.length := this
      _ ≤ _ := by push_cast; linarith [show (g.length : ℤ) ≤ classBound m by exact_mod_cast hg]
  have hterm : ∀ j, |(bdel b δ * p j - lev p δ * b j) * z0 j| ≤
      ((bdel b δ).natAbs * (p j).natAbs + 2 * (lev p δ).natAbs : ℤ) * (1 + 2 * classBound m) := by
    intro j
    rw [abs_mul]
    refine mul_le_mul ?_ (hz0 j) (abs_nonneg _) (by positivity)
    calc |bdel b δ * p j - lev p δ * b j| ≤ |bdel b δ * p j| + |lev p δ * b j| := abs_sub _ _
      _ = |bdel b δ| * |p j| + |lev p δ| * |b j| := by rw [abs_mul, abs_mul]
      _ ≤ _ := by
          have hbj : |b j| ≤ 2 := by rw [abs_of_pos (hb j).1]; exact (hb j).2
          simp only [Int.natCast_natAbs]
          nlinarith [abs_nonneg (lev p δ), abs_nonneg (bdel b δ), abs_nonneg (p j)]
  calc |∑ j, (bdel b δ * p j - lev p δ * b j) * z0 j| ≤ ∑ j, |(bdel b δ * p j - lev p δ * b j) * z0 j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ((bdel b δ).natAbs * (p j).natAbs + 2 * (lev p δ).natAbs : ℤ) * (1 + 2 * classBound m) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ < sepBound p b δ := by
        unfold sepBound
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith

/-- **Separation.** -/
theorem sep_ncard (hA : AffData M δ) {p b : Fin m → ℤ} (hb : ∀ j, 0 < b j ∧ b j ≤ 2) (hbd : 0 < bdel b δ)
    {tL tR : ℚ} (htL : 0 ≤ tL) (hle : tL ≤ tR) (hw : (tR - tL) * (sepBound p b δ : ℚ) ^ 2 < 1)
    (hf : (Nset M (Qfam p b δ tR)).Finite) :
    (Nset M (Qfam p b δ tR) \ Nset M (Qfam p b δ tL)).ncard ≤ classBound m := by
  classical
  have hb' : ∀ j, 0 < b j := fun j => (hb j).1
  set T := hf.toFinset.filter (fun z => z ∉ Nset M (Qfam p b δ tL)) with hT
  have hTe : Nset M (Qfam p b δ tR) \ Nset M (Qfam p b δ tL) = ↑T := by
    ext z; simp [hT]
  rw [hTe, Set.ncard_coe_finset]
  have hmemT : ∀ z ∈ T, z ∈ UGFinite.S M ∧ z ∈ Nset M (Qfam p b δ tR) ∧ z ∉ Nset M (Qfam p b δ tL) := by
    intro z hz
    simp only [hT, Finset.mem_filter, Set.Finite.mem_toFinset] at hz
    exact ⟨hz.1.1, hz.1, hz.2⟩
  have hmul := card_le_classes_mul hA T (fun v hv => (hmemT v hv).1.2) 1 (fun z hz => by
    refine Finset.card_le_one.2 fun z1 h1 z2 h2 => ?_
    obtain ⟨h1T, hc1⟩ := Finset.mem_filter.1 h1
    obtain ⟨h2T, hc2⟩ := Finset.mem_filter.1 h2
    obtain ⟨s1, r1, n1⟩ := hmemT z1 h1T
    obtain ⟨s2, r2, n2⟩ := hmemT z2 h2T
    have hc : Cong δ z1 z2 := cong_trans hc1 (cong_symm hc2)
    rw [Qfam_mem_iff hb' hbd tR s1] at r1
    rw [Qfam_mem_iff hb' hbd tR s2] at r2
    rw [Qfam_mem_iff hb' hbd tL s1, not_lt] at n1
    rw [Qfam_mem_iff hb' hbd tL s2, not_lt] at n2
    have hDe := Dfun_cong (p := p) (b := b) hc
    rw [hDe] at r1 n1
    set D := ∑ j, (bdel b δ * p j - lev p δ * b j) * z2 j
    have hB1 := b_eval_pos hb' s1
    have hDpos : 0 < D := by
      by_contra hc'; push Not at hc'
      have h3 : tR * (D : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (htL.trans hle) (by exact_mod_cast hc')
      have h4 : (1 : ℚ) ≤ ((∑ j, b j * z1 j : ℤ) : ℚ) := by exact_mod_cast hB1
      have h5 := lt_of_lt_of_le (lt_of_le_of_lt h4 r1) h3
      norm_num at h5
    have hDH : (D : ℚ) < sepBound p b δ := by
      have := Dfun_lt_sep hA (p := p) hb s2
      have h' : D < sepBound p b δ := lt_of_le_of_lt (le_abs_self _) this
      exact_mod_cast h'
    have hH1 : (1 : ℚ) ≤ sepBound p b δ := by
      have : 1 ≤ sepBound p b δ := by unfold sepBound; omega
      exact_mod_cast this
    have hwD : (tR - tL) * D < 1 := by
      have h1 : (tR - tL) * D ≤ (tR - tL) * (sepBound p b δ : ℚ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        nlinarith
      linarith
    have hdiff : |((∑ j, b j * z1 j : ℤ) : ℚ) - ((∑ j, b j * z2 j : ℤ) : ℚ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith
    have heq : ∑ j, b j * z1 j = ∑ j, b j * z2 j := by
      obtain ⟨d1, d2⟩ := abs_lt.1 hdiff
      have e1 : ((∑ j, b j * z1 j - ∑ j, b j * z2 j : ℤ) : ℚ) < 1 := by rw [Int.cast_sub]; linarith
      have e2 : (-1 : ℚ) < ((∑ j, b j * z1 j - ∑ j, b j * z2 j : ℤ) : ℚ) := by rw [Int.cast_sub]; linarith
      have e1' : ∑ j, b j * z1 j - ∑ j, b j * z2 j < 1 := by exact_mod_cast e1
      have e2' : -1 < ∑ j, b j * z1 j - ∑ j, b j * z2 j := by exact_mod_cast e2
      omega
    exact eq_of_cong_of_eval_eq (β := b) (by simpa [bdel] using hbd.ne') hc heq)
  simpa using hmul

/-- **Many positive roots at `ℓ ≥ 0`.** -/
lemma ncard_Qfam_ge (hA : AffData M δ) {p b : Fin m → ℤ} (hb : ∀ j, 0 < b j ∧ b j ≤ 2)
    (hbd : 0 < bdel b δ) (hv : ∃ i, vvec p b δ i ≠ 0) (N : ℕ)
    (hf : (Nset M (Qfam p b δ (Uf (vvec p b δ) N))).Finite) :
    N ≤ (Nset M (Qfam p b δ (Uf (vvec p b δ) N))).ncard := by
  have hb' : ∀ j, 0 < b j := fun j => (hb j).1
  have hbd' : (0 : ℚ) < bdel b δ := by exact_mod_cast hbd
  unfold Uf at hf ⊢
  rcases hfind : (List.finRange m).find? (fun i => decide (vvec p b δ i ≠ 0)) with _ | i0
  · exfalso
    obtain ⟨i, hi⟩ := hv
    have := List.find?_eq_none.1 hfind i (List.mem_finRange i)
    simp [hi] at this
  rw [hfind] at hf
  simp only at hf ⊢
  have hvi : vvec p b δ i0 ≠ 0 := by have := List.find?_some hfind; simpa using this
  set σ : ℤ := if 0 < vvec p b δ i0 then 1 else -1 with hσ
  have hσv : (σ : ℚ) * vvec p b δ i0 = |vvec p b δ i0| := by
    simp only [hσ]; split_ifs with h
    · push_cast; rw [abs_of_pos h]; ring
    · push_cast; rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hvi)]; ring
  have hσ2 : σ * σ = 1 := by simp only [hσ]; split_ifs <;> norm_num
  set U : ℚ := (2 + N) / |vvec p b δ i0|
  set z : ℕ → Fin m → ℤ := fun l => σ • e i0 + ((l : ℤ) + 1) • δ with hz
  have hzmem : ∀ l < N, z l ∈ Nset M (Qfam p b δ U) := by
    intro l hl
    have hS : z l ∈ UGFinite.S M := by
      refine ⟨fun j => ?_, ?_⟩
      · simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
        have hdj := hA.pos j
        split_ifs
        · simp only [hσ]; split_ifs <;> nlinarith
        · nlinarith
      · simp only [hz]
        rw [Q_add_self hA.gcm, Q_smul_left, Q_smul_right, Q_smul_left, Q_smul_right, Q_smul_left,
          Q_smul_right, Q_e_e hA.gcm, Q_delta_right hA, Q_delta_left hA]
        nlinarith
    rw [Qfam_mem_iff hb' hbd U hS]
    have hBz : ∑ j, b j * z l j = σ * b i0 + ((l : ℤ) + 1) * bdel b δ := by
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, bdel,
        Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have hDz : ∑ j, (bdel b δ * p j - lev p δ * b j) * z l j = σ * (bdel b δ * p i0 - lev p δ * b i0) := by
      have h1 := Dfun_delta p b δ
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [show ∑ j, (bdel b δ * p j - lev p δ * b j) * ((↑l + 1) * δ j) =
        (↑l + 1) * ∑ j, (bdel b δ * p j - lev p δ * b j) * δ j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, h1]
      ring
    have hvnum : (vvec p b δ i0 : ℚ) = ((bdel b δ * p i0 - lev p δ * b i0 : ℤ) : ℚ) / bdel b δ := by
      unfold vvec; field_simp; push_cast; ring
    rw [hBz, hDz]
    have hvpos : 0 < |vvec p b δ i0| := abs_pos.2 hvi
    have key : U * ((σ * (bdel b δ * p i0 - lev p δ * b i0) : ℤ) : ℚ) = (2 + N) * bdel b δ := by
      simp only [U]
      push_cast
      rw [show ((σ : ℚ) * (bdel b δ * p i0 - lev p δ * b i0)) = σ * (vvec p b δ i0 * bdel b δ) by
        rw [hvnum]; push_cast; field_simp]
      rw [show (σ : ℚ) * (vvec p b δ i0 * bdel b δ) = (σ * vvec p b δ i0) * bdel b δ by ring, hσv]
      field_simp
    rw [key]
    have hbi : (b i0 : ℚ) ≤ bdel b δ := by
      have : b i0 ≤ bdel b δ := by
        unfold bdel
        calc b i0 ≤ b i0 * δ i0 := le_mul_of_one_le_right (hb' i0).le (hA.pos i0)
          _ ≤ ∑ j, b j * δ j := Finset.single_le_sum (f := fun j => b j * δ j)
              (fun j _ => mul_nonneg (hb' j).le (hA.pos j).le) (Finset.mem_univ i0)
      exact_mod_cast this
    have hσb : (σ : ℚ) * b i0 ≤ b i0 := by
      simp only [hσ]; split_ifs
      · push_cast; linarith
      · push_cast; have := (hb' i0); have : (0 : ℚ) < b i0 := by exact_mod_cast this
        linarith
    have hl' : (l : ℚ) + 1 ≤ N := by exact_mod_cast (show l + 1 ≤ N by omega)
    have hl2 : ((l : ℚ) + 1) * bdel b δ ≤ N * bdel b δ := mul_le_mul_of_nonneg_right hl' hbd'.le
    push_cast
    linarith
  have hinj : Set.InjOn z ↑(Finset.range N) := by
    intro l1 _ l2 _ he
    have := congr_fun he i0
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have hδ0 := hA.pos i0
    have : ((l1 : ℤ) + 1) * δ i0 = ((l2 : ℤ) + 1) * δ i0 := by linarith
    have := mul_right_cancel₀ hδ0.ne' this
    omega
  have hsub : ((Finset.range N).image z : Set (Fin m → ℤ)) ⊆ Nset M (Qfam p b δ U) := by
    intro v hv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at hv
    obtain ⟨l, hl, rfl⟩ := hv
    exact hzmem l hl
  have := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_range] at this
  exact this

end Pure

end Affine

end QuiverMutation
