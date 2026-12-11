import QuiverMutation.SkewSel.OrderS
import QuiverMutation.SkewSel.CoxeterS

/-! # The Perron rule for weighted companions -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The weighted companion in vertex coordinates. -/
def compVS (d : Fin n → ℤ) (B : Mat n) (o : Equiv.Perm (Fin n)) : Mat n := fun x y =>
  if x = y then d x else if opos o x < opos o y then -Om d B x y else 0

/-- The equation `(X_o + μ X_oᵀ) z = 0` in vertex coordinates. -/
def IsPerronVecS (d : Fin n → ℤ) (B : Mat n) (o : Equiv.Perm (Fin n)) (μ : ℝ)
    (z : Fin n → ℝ) : Prop := ∀ x, ∑ y, ((compVS d B o x y : ℝ) + μ * compVS d B o y x) * z y = 0

private def reverseEdge (o : Equiv.Perm (Fin n)) (x y : Fin n) : ℕ :=
  if opos o x < opos o y then 0 else 1

private lemma kernel_entryS (h : IsSymz d B) (o : Equiv.Perm (Fin n)) (μ : ℝ) {x y : Fin n} (hne : x ≠ y) :
    (compVS d B o x y : ℝ) + μ * compVS d B o y x =
      -(Om d B x y : ℝ) * (-μ) ^ reverseEdge o x y := by
  have hn : opos o x ≠ opos o y := fun he => hne (opos_injective o he)
  rcases lt_or_gt_of_ne hn with hr | hr
  · simp [compVS, reverseEdge, hne, hne.symm, hr, not_lt_of_gt hr]
  · have hs := h.skew y x
    simp only [compVS, reverseEdge, if_neg hne, if_neg hne.symm, if_neg (not_lt_of_gt hr), if_pos hr]
    rw [hs]
    push_cast
    ring

private lemma no_edge_kernel_entryS (o : Equiv.Perm (Fin n)) (μ : ℝ) (h : IsSymz d B)
    {x y : Fin n} (hne : x ≠ y) (h0 : B x y = 0) :
    (compVS d B o x y : ℝ) + μ * compVS d B o y x = 0 := by
  rw [kernel_entryS h o μ hne, Om_apply, h0, mul_zero]
  simp

lemma eta_signMatrixS (o : Equiv.Perm (Fin n)) (x y : Fin n) :
    eta (signMatrixS B) o x y = eta B o x y := by
  simp only [eta, signMatrixS_pos_iff, signMatrixS_neg_iff]

lemma exists_nat_potentialS {m : ℕ} {B : Mat (m + 1)} {d : Fin (m + 1) → ℤ} (h : IsSymz d B)
    {o o' : Equiv.Perm (Fin (m + 1))}
    (hw : ∀ ℓ (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B w → wind B o w = wind B o' w) :
    ∃ g : Fin (m + 1) → ℕ, ∀ v w, B v w ≠ 0 → eta B o' v w - eta B o v w = (g v : ℤ) - g w := by
  obtain ⟨g, hg⟩ := exists_nat_potential (signMatrixS_skew h) (o := o) (o' := o') (by
    intro ℓ w hcyc
    rw [wind_signMatrixS, wind_signMatrixS]
    exact hw ℓ w ((chordlessCycle_signMatrixS_iff w).1 hcyc))
  exact ⟨g, by simpa only [ne_eq, signMatrixS_zero_iff, eta_signMatrixS] using hg⟩

private lemma reverseEdge_subS {o o' : Equiv.Perm (Fin n)} (h : IsSymz d B) {v w : Fin n}
    (he : B v w ≠ 0) :
    (reverseEdge o' v w : ℤ) - reverseEdge o v w = eta B o' v w - eta B o v w := by
  have hvw : v ≠ w := fun hvw => he (hvw ▸ h.diag w)
  have hop (σ : Equiv.Perm (Fin n)) : opos σ v ≠ opos σ w := fun e => hvw (opos_injective σ e)
  unfold reverseEdge eta
  rcases lt_or_gt_of_ne he with hneg | hpos
  · simp only [not_lt_of_gt hneg, false_and, if_false, true_and, hneg]
    split_ifs <;> omega
  · simp only [not_lt_of_gt hpos, false_and, if_false, true_and, hpos]
    have h₁ := hop o
    have h₂ := hop o'
    split_ifs <;> omega

/-- The winding potential changes a Perron vector by multiplying coordinate `v` by `(-μ)^g_v`. -/
theorem perronVec_of_potS (h : IsSymz d B) {o o' : Equiv.Perm (Fin n)} (g : Fin n → ℕ)
    (hg : ∀ v w, B v w ≠ 0 → eta B o' v w - eta B o v w = (g v : ℤ) - g w)
    {μ : ℝ} {z : Fin n → ℝ} (hz : IsPerronVecS d B o μ z) :
    IsPerronVecS d B o' μ (fun v => (-μ) ^ g v * z v) := by
  intro v
  have he (w : Fin n) :
      ((compVS d B o' v w : ℝ) + μ * compVS d B o' w v) * ((-μ) ^ g w * z w) =
        (-μ) ^ g v * (((compVS d B o v w : ℝ) + μ * compVS d B o w v) * z w) := by
    by_cases hvw : v = w
    · subst w
      simp [compVS]
      ring
    by_cases h0 : B v w = 0
    · rw [no_edge_kernel_entryS o' μ h hvw h0, no_edge_kernel_entryS o μ h hvw h0]
      simp
    · have hdiff := (reverseEdge_subS (o := o) (o' := o') h h0).trans (hg v w h0)
      have hsum : reverseEdge o' v w + g w = g v + reverseEdge o v w := by omega
      rw [kernel_entryS h o' μ hvw, kernel_entryS h o μ hvw]
      calc _ = -(Om d B v w : ℝ) * ((-μ) ^ (reverseEdge o' v w + g w) * z w) := by rw [pow_add]; ring
        _ = _ := by rw [hsum, pow_add]; ring
  simp_rw [he, ← Finset.mul_sum]
  rw [hz v, mul_zero]

/-- **Lemma `perronrule`** (the Perron rule). Let `o, o'` have the same winding numbers, let the
Perron vectors of `o'` for `μ > 0` form a line spanned by a positive vector `z'`, and let `z` be a
Perron vector of `o` with no zero entry. Then a joined pair is oriented the same way by `o` and
`o'` if and only if `z` has the same sign at its two ends. -/
theorem perron_ruleS {m : ℕ} {B : Mat (m + 1)} {d : Fin (m + 1) → ℤ} (hB : IsSymz d B) {o o' : Equiv.Perm (Fin (m + 1))}
    (hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B w → wind B o w = wind B o' w)
    {μ : ℝ} (hμ : 0 < μ) {z z' : Fin (m + 1) → ℝ} (hz : IsPerronVecS d B o μ z)
    (hz0 : ∀ x, z x ≠ 0) (hline : ∀ y, IsPerronVecS d B o' μ y → ∃ c : ℝ, y = c • z')
    (hpos' : ∀ x, 0 < z' x) {v w : Fin (m + 1)} (hvw : B v w ≠ 0) :
    (opos o v < opos o w ↔ opos o' v < opos o' w) ↔ 0 < z v * z w := by
  obtain ⟨g, hg⟩ := exists_nat_potentialS hB hw
  obtain ⟨c, hc⟩ := hline _ (perronVec_of_potS hB g hg hz)
  have hcx : ∀ x, (-μ) ^ g x * z x = c * z' x := fun x => by
    have := congrFun hc x; simpa using this
  have hc0 : c ≠ 0 := by
    intro h0; have := hcx v; rw [h0, zero_mul] at this
    exact mul_ne_zero (pow_ne_zero _ (by linarith)) (hz0 v) this
  have hP : 0 < (-μ) ^ (g v + g w) * (z v * z w) := by
    have e : (-μ) ^ (g v + g w) * (z v * z w) = (c * z' v) * (c * z' w) := by
      rw [← hcx v, ← hcx w, pow_add]; ring
    rw [e]
    have := hpos' v; have := hpos' w
    have : 0 < c * c := mul_self_pos.2 hc0
    nlinarith [mul_pos (hpos' v) (hpos' w)]
  have hsign : signMatrixS B v w ≠ 0 := fun he => hvw ((signMatrixS_zero_iff B v w).1 he)
  rw [← eta_eq_iff (signMatrixS_skew hB) hsign, eta_signMatrixS, eta_signMatrixS]
  have hd := hg v w hvw
  have hb := eta_diff_le (B := B) o o' v w
  constructor
  · intro heq
    have hgg : g v = g w := by omega
    rw [hgg, ← two_mul, pow_mul, neg_sq] at hP
    exact pos_of_mul_pos_right hP (pow_pos (by positivity) _).le
  · intro hzz
    by_contra hne
    have hodd : Odd (g v + g w) := by
      rcases Nat.even_or_odd (g v + g w) with he | ho
      · exfalso; apply hne; obtain ⟨k, hk⟩ := he
        rw [abs_le] at hb; omega
      · exact ho
    rw [hodd.neg_pow] at hP
    have : 0 < μ ^ (g v + g w) * (z v * z w) := mul_pos (pow_pos hμ _) hzz
    linarith

end QuiverMutation.SkewSel
