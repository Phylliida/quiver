import QuiverMutation.SkewUG.MCorrectS

/-!
# Completeness of the symmetrizable macro: pure helpers (SKEWAFF2)

* `cv_identityG`: the coefficients of a level-zero vector in the rows `< m − 1`;
* `raWS_some`: on primitive affine data, random access succeeds at every `t`;
* `bisectS_width`, `bisectS_some`, `width_small`: the bisection returns, and halves the interval each step;
* `posPlay_transfer`: inclusions of positive root sets are preserved along a common positive play;
* `length_le_regG`: along a positive integer play the fired totals sum to at least the length.
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel UGFinite Affine

set_option linter.unusedSectionVars false

section Pure

variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℤ} {e δ0 c0 : Fin m → ℤ}

lemma cv_identityG (hA : AffDataS R e δ0) (hm : 0 < m) {u : Fin m → ℤ} (hu : ∑ j, δ0 j * u j = 0)
    (cvS : Fin (m - 1) → ℚ) (hcv : ∀ i, ∑ a, subAT R i a * cvS a = (u (emb i) : ℚ)) (j : Fin m) :
    ∑ a, cvS a * R (emb a) j = (u j : ℚ) := by
  set w : Fin m → ℚ := fun j => ∑ a, cvS a * R (emb a) j - (u j : ℚ)
  have hw : ∀ i : Fin (m - 1), w (emb i) = 0 := by
    intro i
    simp only [w, ← hcv i, subAT]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hA1 : ∑ j, (δ0 j : ℚ) * (∑ a, cvS a * R (emb a) j) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h' : ((∑ y, R (emb a) y * δ0 y : ℤ) : ℚ) = 0 := by exact_mod_cast hA.null (emb a)
    push_cast at h'
    rw [show ∑ y, (δ0 y : ℚ) * (cvS a * R (emb a) y) = cvS a * ∑ y, (R (emb a) y : ℚ) * δ0 y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring, h', mul_zero]
  have hA2 : ∑ j, (δ0 j : ℚ) * (u j : ℚ) = 0 := by exact_mod_cast hu
  have hsum : ∑ j, (δ0 j : ℚ) * w j = 0 := by
    simp only [w, mul_sub, Finset.sum_sub_distrib, hA1, hA2, sub_zero]
  rw [sum_split hm] at hsum
  simp only [hw, mul_zero, Finset.sum_const_zero, zero_add] at hsum
  have hl : (δ0 (lastF hm) : ℚ) ≠ 0 := by exact_mod_cast (hA.pos _).ne'
  have hlast : w (lastF hm) = 0 := (mul_eq_zero.1 hsum).resolve_left hl
  by_cases hj : j.val < m - 1
  · have hj' := hw ⟨j.val, hj⟩
    have e : (emb ⟨j.val, hj⟩ : Fin m) = j := Fin.ext rfl
    rw [e] at hj'
    exact sub_eq_zero.1 hj'
  · have : j = lastF hm := Fin.ext (by simp only [lastF]; have := j.isLt; omega)
    rw [this]; exact sub_eq_zero.1 hlast

lemma lev_Dv_zero (p b δ : Fin m → ℤ) : ∑ j, δ j * Dv p b δ j = 0 := by
  have := Dfun_delta p b δ
  simp only [Dfun] at this
  rw [← this]; exact Finset.sum_congr rfl fun j _ => by ring

/-- **Random access succeeds** on primitive affine data. -/
lemma raWS_some (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) (hm : 0 < m) {p b : Fin m → ℤ}
    (hb : ∀ j, 0 < b j) {W : Fin (m - 1) → List (Fin m)} {kk : Fin (m - 1) → ℤ}
    (hWs : ∀ a z, rrW R (W a) z = z - (kk a * pairC R z (emb a)) • δ0) (hk1 : ∀ a, 1 ≤ kk a)
    (hkK : ∀ a, kk a ≤ Kper m) (cvS : Fin (m - 1) → ℚ)
    (hcv : ∀ j, ∑ a, cvS a * R (emb a) j = ((bdel b δ0 * p j - lev p δ0 * b j : ℤ) : ℚ)) (t : ℚ) :
    ∃ X, raWS R W kk cvS b p δ0 ((2 * m * Kper m * (bdel b δ0).toNat + 1) * (m + 1) ^ 10) t = some X := by
  obtain ⟨wt, w1, hwt, -, -⟩ := raS_core hA hc hm hb t W kk hWs hk1 hkK cvS hcv _ le_rfl
  refine ⟨⟨sExp cvS kk (bdel b δ0) t, wt⟩, ?_⟩
  unfold raWS
  rw [prefixTot_eq hA W kk hWs]
  simp only [Option.bind_some]
  rw [hwt]; rfl

end Pure

/-! ### The bisection -/

lemma bisectS_width {α : Type} (ra : ℚ → Option α) (rc : ℕ) (fl : α → Costed Bool) :
    ∀ k tL XL tR r, tL ≤ tR → (bisectS ra rc fl k tL XL tR).val = some r →
      r.2.2 - r.1 = (tR - tL) / 2 ^ k ∧ tL ≤ r.1 ∧ r.1 ≤ r.2.2 ∧ r.2.2 ≤ tR := by
  intro k
  induction k with
  | zero =>
    intro tL XL tR r htt h
    simp only [bisectS, Costed.val_pure, Option.some.injEq] at h
    subst h; simp [htt]
  | succ k ih =>
    intro tL XL tR r htt h
    simp only [bisectS, Costed.val_bind] at h
    rcases hra : ra ((tL + tR) / 2) with _ | Xm
    · rw [hra] at h; simp at h
    · rw [hra] at h
      simp only [Costed.val_bind] at h
      split_ifs at h
      · obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ (by linarith) h
        refine ⟨by rw [h1, pow_succ]; field_simp; ring, h2, h3, by linarith⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ (by linarith) h
        refine ⟨by rw [h1, pow_succ]; field_simp; ring, by linarith, h3, h4⟩

lemma bisectS_some {α : Type} (ra : ℚ → Option α) (rc : ℕ) (fl : α → Costed Bool) (hra : ∀ t, ∃ X, ra t = some X) :
    ∀ k tL XL tR, ∃ r, (bisectS ra rc fl k tL XL tR).val = some r := by
  intro k
  induction k with
  | zero => intro tL XL tR; exact ⟨_, rfl⟩
  | succ k ih =>
    intro tL XL tR
    obtain ⟨Xm, hX⟩ := hra ((tL + tR) / 2)
    simp only [bisectS, Costed.val_bind, hX]
    split_ifs
    · exact ih _ _ _
    · exact ih _ _ _

lemma width_small {U : ℚ} (hU : 0 ≤ U) {H : ℤ} (hH : 1 ≤ H) :
    U / 2 ^ bisectLenS U H * (H : ℚ) < 1 := by
  unfold bisectLenS
  set N := ⌈U * H⌉₊
  have hN : U * H ≤ N := Nat.le_ceil _
  have hs : N < 2 ^ Nat.size N := Nat.lt_size_self N
  have hs' : ((N : ℕ) : ℚ) < (2 : ℚ) ^ Nat.size N := by exact_mod_cast hs
  have hpos : (0 : ℚ) < 2 ^ (Nat.size N + 1) := by positivity
  rw [div_mul_eq_mul_div, div_lt_one hpos, pow_succ]
  have : (0 : ℚ) ≤ (2 : ℚ) ^ Nat.size N := by positivity
  nlinarith

/-! ### Positive plays -/

section Plays

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℤ}
variable {G' G'' : Type*} [AddCommGroup G'] [LinearOrder G'] [IsOrderedAddMonoid G']
  [AddCommGroup G''] [LinearOrder G''] [IsOrderedAddMonoid G'']

/-- **Transfer.** An inclusion of positive root sets persists along a common positive play. -/
lemma posPlay_transfer (h : SGCM A d) :
    ∀ (w : List ι) {q : ι → G'} {q' : ι → G''}, (∀ z ∈ Spos A, 0 < evG q z → 0 < evG q' z) →
      PosPlay A.transpose q w → ∀ z ∈ Spos A, 0 < evG (playG A.transpose q w) z →
        0 < evG (playG A.transpose q' w) z := by
  intro w
  induction w with
  | nil => intro q q' hqq _; exact hqq
  | cons i w ih =>
    intro q q' hqq hw
    obtain ⟨hi, hw'⟩ := hw
    refine ih ?_ hw'
    intro z hz hpos
    rw [evG_fireS] at hpos ⊢
    have hzi : z ≠ UGFinite.e i := by
      rintro rfl
      rw [rr_e h, evG_neg, evG_e] at hpos
      exact absurd hpos (not_lt.2 (neg_nonpos.2 hi.le))
    exact hqq _ (rr_mem_Spos h hz hzi).1 hpos

lemma sorted_append {q : ι → G'} {w u : List ι} (hw : PosPlay A.transpose q w)
    (hu : Sorted A.transpose (playG A.transpose q w) u) : Sorted A.transpose q (w ++ u) := by
  refine ⟨?_, by rw [playG_append]; exact hu.2⟩
  induction w generalizing q with
  | nil => exact hu.1
  | cons i w ih => exact ⟨hw.1, ih hw.2 hu⟩

end Plays

lemma length_le_regG {m : ℕ} {N : Matrix (Fin m) (Fin m) ℤ} :
    ∀ (w : List (Fin m)) (q : Fin m → ℤ), PosPlay N q w → (w.length : ℤ) ≤ ∑ a, regG N q w a := by
  intro w
  induction w with
  | nil => intro q _; simp [regG]
  | cons i w ih =>
    intro q hw
    rw [regG_cons]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true,
      List.length_cons]
    have := ih _ hw.2
    have := hw.1
    push_cast
    omega

lemma firedSumS_eq {m : ℕ} {T : Fin m → ℤ} (hT : ∀ a, 0 ≤ T a) : (firedSumS T : ℤ) = ∑ a, T a := by
  unfold firedSumS
  push_cast
  exact Finset.sum_congr rfl fun a _ => abs_of_nonneg (hT a)

end SkewUG

end QuiverMutation
