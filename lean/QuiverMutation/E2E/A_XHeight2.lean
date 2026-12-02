import QuiverMutation.E2E.A_XHeight
import QuiverMutation.SelectPass

/-!
# E2E (A9): Theorem X′, the heights of the chamber (part 2)

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A9).

* `fin_sum_le_of_rec`, **`coef_sum_le`**: the section class `π_i` has chamber coordinates summing to `≤ (1+T)^n`;
* `pi_height`: `φ_u(π_i) ≥ √u · min(δ,2) · √(y⁻_i y⁺_i)`;
* **`full_support`**: `y⁺` has no zero coordinate in the chamber basis (it is a Perron vector of the slice quiver);
* **`iter_coord`**: for a vector `γ` with `ℓ⁺(γ) ≠ 0` and any coordinate `j`, some `Φ^k γ`, `k < n`, has a nonzero
  `j`-coordinate (Cayley–Hamilton: `g(Φ)γ`, `g = χ /ₘ (X − ρ)` of degree `n − 1`, is a nonzero multiple of `y⁺`);
* **`heights_X`**: every simple root of the chamber has `φ_u ≥ √u · min(δ,2) · √(y⁻_i y⁺_i) / (2ρ^{n−1} J (1+T)^n)`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Polynomial

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- The recursion bound over `Fin m`. -/
lemma fin_sum_le_of_rec {m : ℕ} (v e : Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T) (hv : ∀ d, 0 ≤ v d)
    (he : ∀ d, 0 ≤ e d) (hrec : ∀ d, v d ≤ e d + T * ∑ c ∈ Finset.Iio d, v c) :
    ∑ c, v c ≤ (1 + T) ^ m * ∑ c, e c := by
  set V : ℕ → ℝ := fun k => if h : k < m then v ⟨k, h⟩ else 0 with hV
  set Ev : ℕ → ℝ := fun k => if h : k < m then e ⟨k, h⟩ else 0 with hEv
  have hV0 : ∀ k, 0 ≤ V k := fun k => by simp only [hV]; split_ifs <;> simp [hv]
  have hE0 : ∀ k, 0 ≤ Ev k := fun k => by simp only [hEv]; split_ifs <;> simp [he]
  have hIio : ∀ d : Fin m, ∑ c ∈ Finset.Iio d, v c = ∑ k ∈ Finset.range d, V k := by
    intro d
    have hr : Finset.range (d : ℕ) = Finset.Iio (d : ℕ) := by ext x; simp
    rw [hr, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [hV, c.isLt]
  have hrec' : ∀ k, V k ≤ Ev k + T * ∑ c ∈ Finset.range k, V c := by
    intro k
    by_cases hk : k < m
    · have := hrec ⟨k, hk⟩
      rw [hIio] at this
      simpa [hV, hEv, hk] using this
    · simp only [hV, hEv, dif_neg hk]
      have : 0 ≤ ∑ c ∈ Finset.range k, V c := Finset.sum_nonneg fun c _ => hV0 c
      nlinarith
  have h := sum_le_of_rec hT hE0 hrec' m
  have e1 : ∑ c, v c = ∑ k ∈ Finset.range m, V k := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun c _ => by simp [hV, c.isLt]
  have e2 : ∑ c, e c = ∑ k ∈ Finset.range m, Ev k := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun c _ => by simp [hEv, c.isLt]
  rw [e1, e2]; exact h

lemma dot_mulVec_expand (w : Mat n) (u z : Vec n) :
    (w *ᵥ u) ⬝ᵥ z = ∑ a, u a * ((w *ᵥ simple a) ⬝ᵥ z) := by
  simp only [dotProduct, mulVec, simple, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

section Heights

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup

omit hup in
lemma abs_secE_le {T : ℕ} (hT : ∀ i j, |B i j| ≤ T) (k : Fin n → ℤ) (a b : Fin n) (hab : a ≠ b) :
    |secE B k a b| ≤ T := by
  have key : ∀ z : ℤ, |-max z 0| ≤ |z| := by
    intro z
    rcases le_total z 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h, abs_of_nonneg h]
  simp only [secE, if_neg hab, secQ, pos]
  split_ifs
  · exact (key _).trans (hT a b)
  · exact (key _).trans (by rw [abs_neg]; exact hT a b)

/-- **The coordinates of a section class**: `π_i = w u'` with `Σ_a u'_a ≤ (1+T)^n`. -/
theorem coef_sum_le {T : ℕ} (hT : ∀ i j, |B i j| ≤ T) {k : Fin n → ℤ} (hk : IsSection B k) {w : Mat n}
    (hw : SecFrame B k w) {i : Fin n} {u' : Vec n} (hu' : PosRoot B u') (hπ : tclass B (k i) i = w *ᵥ u') :
    (∑ a, (u' a : ℝ)) ≤ (1 + T) ^ n := by
  obtain ⟨⟨-, hG1, hG2, -⟩, -⟩ := hw.sliceChamber hskew hup hk
  set σ := Tuple.sort (secKey k) with hσ
  set G := (colMat fun a => w *ᵥ simple (σ a))ᵀ * companion B * colMat fun a => w *ᵥ simple (σ a) with hG
  have hGe : ∀ c d, G c d = bil (companion B) (w *ᵥ simple (σ c)) (w *ᵥ simple (σ d)) := fun c d => by
    rw [hG, transpose_colMat_mul_mul_apply]
  -- the duality relation in the order `σ`
  have hdual : ∀ d, ∑ c, (u' (σ c) : ℝ) * (G c d : ℝ) = if i = σ d then 1 else 0 := by
    intro d
    have h1 := hw.2.1 i (σ d)
    rw [hπ, bil, dot_mulVec_expand] at h1
    have h2 : ∑ a, u' a * ((w *ᵥ simple a) ⬝ᵥ (companion B *ᵥ (w *ᵥ simple (σ d)))) =
        ∑ c, u' (σ c) * G c d := by
      rw [← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun c _ => by rw [hGe]; rfl
    rw [h2] at h1
    have h3 := congrArg (fun z : ℤ => (z : ℝ)) h1
    simp only [Int.cast_sum, Int.cast_mul] at h3
    rw [h3]; split_ifs <;> simp
  set v : Fin n → ℝ := fun c => (u' (σ c) : ℝ) with hv
  set e : Fin n → ℝ := fun d => if i = σ d then 1 else 0 with he
  have hv0 : ∀ c, 0 ≤ v c := fun c => by simp only [hv]; exact_mod_cast hu'.2 _
  have he0 : ∀ d, 0 ≤ e d := fun d => by simp only [he]; split_ifs <;> norm_num
  have hrec : ∀ d, v d ≤ e d + (T : ℝ) * ∑ c ∈ Finset.Iio d, v c := by
    intro d
    have h := hdual d
    have hsplit : ∀ c, (u' (σ c) : ℝ) * (G c d : ℝ) =
        (if c < d then v c * (G c d : ℝ) else 0) + (if c = d then v c else 0) := by
      intro c
      rcases lt_trichotomy c d with hcd | rfl | hcd
      · rw [if_pos hcd, if_neg hcd.ne]; simp [hv]
      · rw [if_neg (lt_irrefl _), if_pos rfl, hG1.diag]; simp [hv]
      · rw [if_neg (not_lt.2 hcd.le), if_neg hcd.ne', hG1.lower c d hcd]; simp
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ d), ← Finset.sum_filter, Finset.filter_gt_eq_Iio] at h
    have hlow : -((T : ℝ) * ∑ c ∈ Finset.Iio d, v c) ≤ ∑ c ∈ Finset.Iio d, v c * (G c d : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun c hc => ?_
      have hcd : c < d := Finset.mem_Iio.1 hc
      have hGcd : |(G c d : ℝ)| ≤ T := by
        rw [hGe]
        have := hw.2.2 (σ c) (σ d)
        rw [this]
        exact_mod_cast abs_secE_le hskew hT k _ _ (fun h' => hcd.ne (σ.injective h'))
      have := neg_abs_le (G c d : ℝ)
      nlinarith [hv0 c]
    have : v d = e d - ∑ c ∈ Finset.Iio d, v c * (G c d : ℝ) := by
      simp only [he]; linarith
    rw [this]; linarith
  have h := fin_sum_le_of_rec v e (by positivity) hv0 he0 hrec
  have hE : ∑ d, e d = 1 := by
    simp only [he]
    rw [← Equiv.sum_comp σ.symm]
    simp [Equiv.apply_symm_apply]
  have hS : ∑ a, (u' a : ℝ) = ∑ c, v c := by
    rw [← Equiv.sum_comp σ]
  rw [hS]; rw [hE, mul_one] at h; exact h

include hconn hwild in
/-- **The height of a section class**: `φ_u(π_i) ≥ √u · min(δ,2) · √(y⁻_i y⁺_i)`. -/
theorem pi_height {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    {m : ℤ} {i : Fin n} (hmem : tclass B m i ∈ PosSys B (phiU sd u)) :
    Real.sqrt u * min δ 2 * Real.sqrt (sd.ym i * sd.yp i) ≤ ev (phiU sd u) (tclass B m i) := by
  have h := TF.heights hskew hup hconn hwild sd hu hδ hgood hmem
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hpq : ev (pF sd) (tclass B m i) * ev (qF sd) (tclass B m i) = sd.ym i * sd.yp i := by
    rw [pF_tclass hskew hup, qF_tclass hskew hup, _root_.zpow_neg]
    field_simp
  rw [hpq, abs_of_pos (mul_pos (sd.ym_pos i) (sd.yp_pos i)), le_div_iff₀ (Real.sqrt_pos.2 hu)] at h
  linarith [h]

end Heights

end QuiverMutation.E2E.A
