import QuiverMutation.SkewSel.InversionsS

/-! # Signs of transjective classes and their axis values -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B0 : Mat n}

lemma projClassS_nonneg (h : IsSymz d B0) (hup : UpperLabelled B0) (i : Fin n) : Nonneg (projClassS B0 i) := by
  apply projClass_nonneg
  intro a b hab
  change 0 ≤ -B0 b a
  apply neg_nonneg.2
  have hh := h.2 a b
  apply nonpos_of_mul_nonpos_left _ (h.pos b)
  rw [mul_comm]
  linarith [mul_nonneg (h.pos a).le (hup a b hab)]

lemma coxeter_inv_nonneg_or_eq_injClassS (h : IsSymz d B0) (hup : UpperLabelled B0) {v : Vec n}
    (hv : IsRealRoot (cartan B0) v) (hp : Nonneg v) :
    Nonneg (coxPowS B0 (-1) *ᵥ v) ∨ ∃ i, v = injClass B0 i := by
  rcases realRootS_sign h ((isW_coxPowS h hup (-1)).isRealRoot hv) with h₁ | h₁
  · exact Or.inl h₁
  · exact Or.inr ((coxeter_inv_nonpos_iffS h hup hv hp).1 h₁)

lemma coxeter_nonneg_or_eq_projClassS (h : IsSymz d B0) (hup : UpperLabelled B0) {v : Vec n}
    (hv : IsRealRoot (cartan B0) v) (hp : Nonneg v) :
    Nonneg (coxeter B0 *ᵥ v) ∨ ∃ i, v = projClassS B0 i := by
  have hr : IsRealRoot (cartan B0) (coxeter B0 *ᵥ v) := (isW_reflProd _).isRealRoot hv
  rcases realRootS_sign h hr with h₁ | h₁
  · exact Or.inl h₁
  · exact Or.inr ((coxeter_nonpos_iffS h hup hv hp).1 h₁)

/-- Opposite transjective classes are distinct. -/
def TclassSepS (B0 : Mat n) : Prop := ∀ (a b : ℤ) (i j : Fin n), tclassS B0 a i ≠ -tclassS B0 b j

lemma tclassSepS (h : IsSymz d B0) (hup : UpperLabelled B0) (sd : SpectralData B0) : TclassSepS B0 := by
  intro a b i j he
  have h₁ := pFS_tclassS_pos h hup sd a i
  have h₂ := pFS_tclassS_pos h hup sd b j
  rw [he, ev_neg] at h₁
  linarith

section Signs

variable (hskew : IsSymz d B0) (hup : UpperLabelled B0) (hT : TclassSepS B0)
include hskew hup hT

/-- Preprojective classes are positive: `Φ^m [P_i] ≥ 0` for `m ≤ 0`. A first negative step
`Φ⁻¹ β ≤ 0` would force `β = [I_l]` (inversion set of `Φ⁻¹`), and then `Φ⁻¹ β = -[P_l]`. -/
theorem tclassS_nonneg {m : ℤ} (hm : m ≤ 0) (i : Fin n) : Nonneg (tclassS B0 m i) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨m.natAbs, by omega⟩
  induction k with
  | zero => rw [Nat.cast_zero, neg_zero, tclassS_zero]; exact projClassS_nonneg hskew hup i
  | succ k ih =>
    have h := ih (by omega)
    have hstep : tclassS B0 (-((k + 1 : ℕ) : ℤ)) i =
        coxPowS B0 (-1) *ᵥ tclassS B0 (-(k : ℤ)) i := by
      rw [coxPowS_mulVec_tclassS]; congr 1; push_cast; ring
    rw [hstep]
    rcases coxeter_inv_nonneg_or_eq_injClassS hskew hup (tclassS_isRealRoot hskew hup _ i) h with
      h' | ⟨l, hl⟩
    · exact h'
    · exfalso
      have e := coxInv_mulVec_injClassS hskew hup l
      rw [← hl, coxPowS_mulVec_tclassS, ← tclassS_zero] at e
      exact hT _ _ _ _ e

/-- Preinjective classes are negative: `Φ^m [P_i] ≤ 0` for `m ≥ 1`. -/
theorem tclassS_nonpos {m : ℤ} (hm : 1 ≤ m) (i : Fin n) : Nonpos (tclassS B0 m i) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, tclassS, coxPowS_one_eq hskew hup,
      coxeter_mulVec_projClassS hskew hup, nonpos_neg_iff_nonneg]
    exact injClass_nonneg hup i
  | succ k ih =>
    have h := nonneg_neg_iff_nonpos.2 (ih (by omega))
    have hr : IsRealRoot (cartan B0) (-tclassS B0 ((k : ℤ) + 1) i) :=
      Skew.realRoot_neg hskew (tclassS_isRealRoot hskew hup _ i)
    have hstep : tclassS B0 (((k + 1 : ℕ) : ℤ) + 1) i =
        -(coxeter B0 *ᵥ -tclassS B0 ((k : ℤ) + 1) i) := by
      rw [mulVec_neg, neg_neg, ← coxPowS_one_eq hskew hup, coxPowS_mulVec_tclassS]
      congr 1; push_cast; ring
    rw [hstep, nonpos_neg_iff_nonneg]
    rcases coxeter_nonneg_or_eq_projClassS hskew hup hr h with h' | ⟨l, hl⟩
    · exact h'
    · exfalso
      rw [← tclassS_zero, neg_eq_iff_eq_neg] at hl
      exact hT _ _ _ _ hl

end Signs

section Levels

variable (hskew : IsSymz d B0) (hup : UpperLabelled B0) (sd : SpectralData B0)
include hskew hup

lemma tuS_pos (x : ℤ × Fin n) : 0 < tuS d sd x :=
  div_pos (pFS_tclassS_pos hskew hup sd _ _) (qFS_tclassS_pos hskew hup sd _ _)

lemma tuS_eq (x : ℤ × Fin n) : tuS d sd x = sd.ρ ^ (2 * x.1) * tuS d sd (0, x.2) := by
  have hρ : sd.ρ ≠ 0 := (lt_trans zero_lt_one sd.one_lt).ne'
  simp only [tuS, pFS_tclassS hskew hup, qFS_tclassS hskew hup, zpow_zero, neg_zero, one_mul]
  rw [_root_.zpow_neg, two_mul, zpow_add₀ hρ]
  field_simp

lemma tlevel_ltS {c : ℝ} (hc : 0 < c) : ∃ M0 : ℤ, ∀ z : ℤ × Fin n, z.1 ≤ M0 → tuS d sd z < c := by
  set C := ∑ i, tuS d sd (0, i) + 1
  have hC : 0 < C := by
    have : 0 ≤ ∑ i, tuS d sd (0, i) := Finset.sum_nonneg fun i _ => (tuS_pos hskew hup sd _).le
    linarith
  have hρ1 := sd.one_lt
  have hr : (sd.ρ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hc hC) hr
  refine ⟨-(N : ℤ), fun z hz => ?_⟩
  rw [tuS_eq hskew hup sd]
  have hle : tuS d sd (0, z.2) ≤ C := by
    have := Finset.single_le_sum (f := fun i => tuS d sd (0, i))
      (fun i _ => (tuS_pos hskew hup sd _).le) (Finset.mem_univ z.2)
    simp only at this; linarith
  have hpow : sd.ρ ^ (2 * z.1) ≤ ((sd.ρ ^ 2)⁻¹) ^ N := by
    rw [← zpow_natCast, _root_.inv_zpow', ← zpow_natCast, ← _root_.zpow_mul]
    exact zpow_le_zpow_right₀ hρ1.le (by push_cast; omega)
  calc sd.ρ ^ (2 * z.1) * tuS d sd (0, z.2) ≤ ((sd.ρ ^ 2)⁻¹) ^ N * C :=
        mul_le_mul hpow hle (tuS_pos hskew hup sd _).le (by positivity)
    _ < c / C * C := by gcongr
    _ = c := div_mul_cancel₀ c hC.ne'

lemma tlevel_gtS (c : ℝ) : ∃ M1 : ℤ, ∀ z : ℤ × Fin n, M1 ≤ z.1 → c < tuS d sd z := by
  set C := ∑ i, |c| / tuS d sd (0, i) + 1
  have hρ1 := sd.one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C (show 1 < sd.ρ ^ 2 by nlinarith)
  refine ⟨N, fun z hz => ?_⟩
  rw [tuS_eq hskew hup sd]
  have hu := tuS_pos hskew hup sd (0, z.2)
  have hle : |c| / tuS d sd (0, z.2) < C := by
    have := Finset.single_le_sum (f := fun i => |c| / tuS d sd (0, i))
      (fun i _ => div_nonneg (abs_nonneg c) (tuS_pos hskew hup sd _).le) (Finset.mem_univ z.2)
    simp only at this; linarith
  have hpow : (sd.ρ ^ 2) ^ N ≤ sd.ρ ^ (2 * z.1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul]
    exact zpow_le_zpow_right₀ hρ1.le (by push_cast; omega)
  have : |c| < sd.ρ ^ (2 * z.1) * tuS d sd (0, z.2) := by
    have h1 : |c| < C * tuS d sd (0, z.2) := by rwa [div_lt_iff₀ hu] at hle
    calc |c| < C * tuS d sd (0, z.2) := h1
      _ ≤ (sd.ρ ^ 2) ^ N * tuS d sd (0, z.2) := by gcongr
      _ ≤ sd.ρ ^ (2 * z.1) * tuS d sd (0, z.2) := by gcongr
  exact lt_of_le_of_lt (le_abs_self c) this

end Levels

end QuiverMutation.SkewSel
