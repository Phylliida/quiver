import QuiverMutation.SkewUG.R2AffS

/-!
# The fast rank-2 macro: correctness of `r2C` and of the thick test (SKEWAFF4)

* **`r2C_correct`**: from a valid state with heights `≤ h_min·Bn`, with search range `R ≥ Bn` and loop fuel
  `F ≥ fuelR2 Bn` (and the cap test passing on valid states below the start), `r2C` returns an obtuse end of a
  rank-2 descent of the pair `(i, j)`.
* **`thickR2C_iff`**: for a positive pair, `thickR2C` decides whether a thick macro (`ThickMove`) exists.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP Accel

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

section Main

variable (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 : Mat n} (hw0 : IsW (cartan B) w0)
  (hP : PosSys B φ = WPos B w0) (O : Oracle φ) (cap : (Fin n → Vec n) → Bool) {i j : Fin n} (hij : i ≠ j)
  {Γ : Fin n → Vec n} (hinv : DInvS d B φ Γ) {hmin : ℝ} (hm : 0 < hmin)
  (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) {Bn R F : ℕ} (hH : ∀ k, ev φ (Γ k) ≤ hmin * Bn) (hR : Bn ≤ R)
  (hF : fuelR2 Bn ≤ F)
  (hcap : ∀ Γ' : Fin n → Vec n, DInvS d B φ Γ' → (∀ k, ev φ (Γ' k) ≤ ev φ (Γ k)) → cap Γ' = true)
include h hgen hw0 hP hij hinv hm hmle hH hR hF hcap

/-- **The fast rank-2 macro returns an obtuse end of the rank-2 descent.** -/
theorem r2C_correct :
    R2 d B φ i j Γ (r2C (symz d B) O cap R F Γ i j).val ∧
      bil (symz d B) ((r2C (symz d B) O cap R F Γ i j).val i) ((r2C (symz d B) O cap R F Γ i j).val j) ≤ 0 := by
  have rx := (hinv.pos i).1; have ry := (hinv.pos j).1
  unfold r2C
  by_cases hb : bil (symz d B) (Γ i) (Γ j) ≤ 0
  · rw [if_pos hb]; exact ⟨.refl, hb⟩
  have hpos := lt_of_not_ge hb
  rw [if_neg hb, copG_symz h rx, copG_symz h ry]
  by_cases h4 : cpS d B (Γ i) (Γ j) * cpS d B (Γ j) (Γ i) = 4
  · rw [if_pos h4]
    simp only [Costed.val_bind, O.lin_spec]
    have ew : (2 : ℤ) • Γ i - cpS d B (Γ j) (Γ i) • Γ j = wA d B (Γ i) (Γ j) := rfl
    rw [ew]
    -- `p w = 2 v`
    have hpw : cpS d B (Γ i) (Γ j) • wA d B (Γ i) (Γ j) = (2 : ℤ) • vA d B (Γ i) (Γ j) := by
      ext k
      simp only [wA, vA, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(Γ j k)) * h4
    have hp : (0 : ℝ) < cpS d B (Γ i) (Γ j) := by exact_mod_cast (cpS_pos_iff h rx _).2 hpos
    have hev : (cpS d B (Γ i) (Γ j) : ℝ) * ev φ (wA d B (Γ i) (Γ j)) = 2 * ev φ (vA d B (Γ i) (Γ j)) := by
      have := congrArg (ev φ) hpw; rw [ev_smul, ev_smul] at this; exact_mod_cast this
    have hHi := hH i; have hHj := hH j
    rcases lt_trichotomy (ev φ (wA d B (Γ i) (Γ j))) 0 with hw | hw | hw
    · rw [if_pos (by rw [sign_neg hw]; rfl)]
      exact aff_correct h hgen hij h4 hpos hinv O hm hmle hHi hHj hR hw
    · exfalso
      have hv : ev φ (vA d B (Γ i) (Γ j)) = 0 := by rw [hw] at hev; linarith
      rcases low_of_pos h hij hw0 hP hinv hpos with hl | hl
      · unfold Low at hl
        have : ev φ (vA d B (Γ i) (Γ j)) = cpS d B (Γ i) (Γ j) * ev φ (Γ i) - 2 * ev φ (Γ j) := by
          rw [vA, ev_sub_smul', ev_smul]; push_cast; ring
        rw [show ev φ (Γ j) - cpS d B (Γ i) (Γ j) * ev φ (Γ i) = -ev φ (Γ j) by linarith, abs_neg,
          abs_of_pos (hinv.pos j).2] at hl
        exact lt_irrefl _ hl
      · unfold Low at hl
        have : ev φ (wA d B (Γ i) (Γ j)) = 2 * ev φ (Γ i) - cpS d B (Γ j) (Γ i) * ev φ (Γ j) := by
          rw [wA, ev_sub_smul', ev_smul]; push_cast; ring
        rw [show ev φ (Γ i) - cpS d B (Γ j) (Γ i) * ev φ (Γ j) = -ev φ (Γ i) by linarith, abs_neg,
          abs_of_pos (hinv.pos i).2] at hl
        exact lt_irrefl _ hl
    · rw [if_neg (by rw [sign_pos hw]; decide), if_pos (by rw [sign_pos hw]; rfl)]
      have hv : 0 < ev φ (vA d B (Γ i) (Γ j)) := by nlinarith
      have hw' : ev φ (wA d B (Γ j) (Γ i)) < 0 := by
        have : wA d B (Γ j) (Γ i) = -vA d B (Γ i) (Γ j) := by
          unfold wA vA; ext k; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
        rw [this, ev_neg]; linarith
      have hpos' : 0 < bil (symz d B) (Γ j) (Γ i) := by rw [bil_symz_comm h]; exact hpos
      obtain ⟨hR2, hob⟩ := aff_correct h hgen (Ne.symm hij) (by rw [mul_comm]; exact h4) hpos' hinv O hm hmle
        hHj hHi hR hw'
      exact ⟨r2_comm hR2, by rw [bil_symz_comm h]; exact hob⟩
  · rw [if_neg h4]
    have hit : ∀ t, cap ((stepV (symz d B) φ i j)^[t] Γ) = true := fun t =>
      hcap _ (iter_inv h hgen hw0 hP hij hinv t) (R2.props h hgen hij (iter_R2 h hgen hw0 hP hij hinv t) hinv).2.2
    rw [val_loopR2C (symz d B) O cap i j F Γ (fun t _ => hit t)]
    exact ⟨iter_R2 h hgen hw0 hP hij hinv F, trace_obtuse h hgen hw0 hP hij hinv hpos h4 hm hmle hH hF⟩

/-- **The thick test decides the existence of a thick macro** of a positive pair. -/
theorem thickR2C_iff (hpos : 0 < bil (symz d B) (Γ i) (Γ j)) :
    (thickR2C (symz d B) O cap R F Γ i j).val = true ↔ ∃ Γ'' : StS d B φ, ThickMove d B φ i j Γ Γ''.1 := by
  obtain ⟨hR2, hob⟩ := r2C_correct h hgen hw0 hP O cap hij hinv hm hmle hH hR hF hcap
  rw [thick_iff_end h hgen hij hinv hpos hR2 hob]
  simp only [thickR2C, Costed.val_bind, Costed.val_pure, O.quad_spec, ne_eq, sign_eq_neg_iff', not_lt,
    decide_eq_true_eq, sub_nonneg]
  constructor <;> intro h' <;> linarith

end Main

end QuiverMutation.SkewUG.AccS
