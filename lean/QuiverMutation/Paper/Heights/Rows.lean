import QuiverMutation.Paper.Heights.Defs

/-!
# Paper §6.1: two rows from one adjugate (Lemma 6.1 and the text after it)

* `KU_eq_kernelAt`: the paper's `K(U) = -Uᵀ adj(U + ρUᵀ) U` is the library's `Plane.kernelAt U ρ = -adj(ρI - c_U)ᵀ U`.
* `KU_formula`: in the §6 setting, `K(U)_ij = -α (aL)_i (bL)_j` with `α = Plane.residue > 0` (the library's
  `Plane.kernel_transport`, `Plane.residue_pos`).
* `Paper.lemma_6_1` (Lemma 6.1, lem:rows) and `Paper.text_6_1` (the paragraph after it).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-! ### `K(U)` is the library's `kernelAt` -/

lemma pen_eq_transpose_mul {U : Mat n} (hU : IsUnitri U) (ρ : ℝ) :
    pen U ρ = (scalar (Fin n) ρ - toReal (reflProd (U + Uᵀ) simple))ᵀ * (toReal U)ᵀ := by
  have hc : toReal U * toReal (reflProd (U + Uᵀ) simple) = -(toReal U)ᵀ := by
    rw [← toReal_mul, mul_reflProd_simple hU, toReal_neg, toReal_transpose]
  have h2 : (toReal (reflProd (U + Uᵀ) simple))ᵀ * (toReal U)ᵀ = -toReal U := by
    rw [← transpose_mul, hc, transpose_neg, transpose_transpose]
  rw [transpose_sub, Matrix.sub_mul, h2, pen, sub_neg_eq_add, add_comm]
  congr 1
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.mul_apply, transpose_apply]

/-- The paper's `K(U)` (6.1) is the library's `Plane.kernelAt U ρ = -adj(ρI - c_U)ᵀ U`. -/
lemma KU_eq_kernelAt {U : Mat n} (hU : IsUnitri U) (ρ : ℝ) : KU U ρ = Plane.kernelAt U ρ := by
  have hdet : ((toReal U)ᵀ).det = 1 := by
    have := RingHom.map_det (Int.castRingHom ℝ) U
    rw [det_unitri hU, map_one] at this
    rw [det_transpose]; exact this.symm
  have hUadj : (toReal U)ᵀ * (adjugate (toReal U))ᵀ = 1 := by
    rw [← transpose_mul, adjugate_mul, ← det_transpose, hdet, one_smul, transpose_one]
  rw [KU, pen_eq_transpose_mul hU, adjugate_mul_distrib, ← adjugate_transpose, Plane.kernelAt]
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, ← Matrix.mul_assoc, hUadj, Matrix.one_mul,
    ← adjugate_transpose]

/-! ### The rank-one formula -/

lemma ev_smul_row (c : ℝ) (φ : Fin n → ℝ) (v : Vec n) : ev (c • φ) v = c * ev φ v := by
  simp [ev, Finset.mul_sum, mul_assoc]

lemma ev_vecMul_toReal (φ : Fin n → ℝ) (L : Mat n) (v : Vec n) :
    ev (φ ᵥ* toReal L) v = ev φ (L *ᵥ v) := by
  simp only [ev, vecMul, mulVec, dotProduct, toReal, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul, Finset.mul_sum, eq_intCast]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma ev_col_toReal (φ : Fin n → ℝ) (L : Mat n) (k : Fin n) :
    ev φ (L *ᵥ simple k) = (φ ᵥ* toReal L) k := by
  rw [← ev_vecMul_toReal, ev_simple]

section Setting

variable {U Q L : Mat n} (h6 : Setting6 U Q L) {ρ : ℝ} {η ξ : Fin n → ℝ} (hP : PerronData Q ρ η ξ)
include h6 hP

/-- The scalar `α > 0` of the proof of Lemma 6.1 (`adj(E + ρEᵀ) = α ηξᵀ`): the library's residue
`f'(ρ)/(aξ)`. -/
lemma alpha_pos : 0 < Plane.residue (hP.toSD h6.stand) :=
  Plane.residue_pos h6.stand.skew h6.stand.up h6.stand.conn h6.stand.wild _

/-- **Proof of Lemma 6.1, rank-one formula**: `K(U)_ij = -α (aL)_i (bL)_j`. -/
lemma KU_formula (i j : Fin n) :
    KU U ρ i j = -Plane.residue (hP.toSD h6.stand) * (rowA Q η ᵥ* toReal L) i *
      (rowB Q ξ ᵥ* toReal L) j := by
  have h := Plane.kernel_transport h6.stand.skew h6.stand.up h6.stand.conn h6.stand.wild
    (hP.toSD h6.stand) h6.frame.1 h6.unitri i j
  rw [KU_eq_kernelAt h6.unitri]
  have hp : pF (hP.toSD h6.stand) = -rowA Q η := rfl
  have hq : qF (hP.toSD h6.stand) = -rowB Q ξ := rfl
  rw [PerronData.toSD_ρ] at h
  rw [h, hp, hq, ev_col_toReal, ev_col_toReal, neg_vecMul, neg_vecMul]
  simp only [Pi.neg_apply]
  ring

/-- The entries of `aL` and `bL` do not vanish (the columns of `L` are real roots, Theorem 3.4(c)). -/
lemma aL_ne_zero (i : Fin n) : (rowA Q η ᵥ* toReal L) i ≠ 0 := by
  rw [← ev_col_toReal]; exact (thm_3_4_c h6.stand hP (h6.frame.2 i)).1

lemma bL_ne_zero (i : Fin n) : (rowB Q ξ ᵥ* toReal L) i ≠ 0 := by
  rw [← ev_col_toReal]; exact (thm_3_4_c h6.stand hP (h6.frame.2 i)).2.1

/-- `aL` is a left eigenvector of `c_U` for `ρ` (from `c_U = L⁻¹ΦL`). -/
lemma aL_eig : (rowA Q η ᵥ* toReal L) ᵥ* toReal (cU U) = ρ • (rowA Q η ᵥ* toReal L) := by
  have hcox : coxeter Q * L = L * cU U := by
    rw [cU_eq_reflProd h6.unitri]
    exact Dyadic.coxP h6.stand.skew h6.stand.up h6.frame.1 h6.unitri
  rw [vecMul_vecMul, ← toReal_mul, ← hcox, toReal_mul, ← vecMul_vecMul,
    (text_3_eigenrows h6.stand hP).1, smul_vecMul]

end Setting

/-! ### Lemma 6.1 -/

section Lemma61

variable [NeZero n] {U Q L : Mat n} (h6 : Setting6 U Q L) {ρ : ℝ} {η ξ : Fin n → ℝ}
  (hP : PerronData Q ρ η ξ)
include h6 hP

/-- The explicit `κ = -α (bL)₁` and `q = |(aL)₁/(bL)₁|` of the proof of Lemma 6.1. -/
lemma rows_explicit :
    xRow U ρ = (-Plane.residue (hP.toSD h6.stand) * (rowB Q ξ ᵥ* toReal L) 0) • (rowA Q η ᵥ* toReal L) ∧
    yRow U ρ = ((-Plane.residue (hP.toSD h6.stand) * (rowB Q ξ ᵥ* toReal L) 0) *
      |(rowA Q η ᵥ* toReal L) 0 / (rowB Q ξ ᵥ* toReal L) 0|) • (rowB Q ξ ᵥ* toReal L) := by
  set α := Plane.residue (hP.toSD h6.stand)
  set A := rowA Q η ᵥ* toReal L
  set B := rowB Q ξ ᵥ* toReal L
  have hα := alpha_pos h6 hP
  have hA := aL_ne_zero h6 hP 0
  have hB := bL_ne_zero h6 hP 0
  constructor
  · funext i
    simp only [xRow, KU_formula h6 hP, Pi.smul_apply, smul_eq_mul]
    ring
  · funext j
    simp only [yRow, KU_formula h6 hP, Pi.smul_apply, smul_eq_mul]
    have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → (SignType.sign (-α * A 0 * B 0) : ℝ) = -s →
        s * A 0 = B 0 * |A 0 / B 0| → -(SignType.sign (-α * A 0 * B 0) : ℝ) * (-α * A 0 * B j) =
          -α * B 0 * |A 0 / B 0| * B j := by
      intro s _ hs he
      rw [hs, show -α * B 0 * |A 0 / B 0| * B j = -α * (B 0 * |A 0 / B 0|) * B j by ring, ← he]; ring
    rcases lt_or_gt_of_ne hA with hA' | hA' <;> rcases lt_or_gt_of_ne hB with hB' | hB'
    · refine key 1 (Or.inl rfl) ?_ ?_
      · have : -α * A 0 * B 0 < 0 := by
          have := mul_pos hα (mul_pos_of_neg_of_neg hA' hB'); nlinarith
        rw [sign_neg this]; simp
      · rw [abs_div, abs_of_neg hA', abs_of_neg hB', mul_div_assoc', eq_div_iff (by linarith)]; ring
    · refine key (-1) (Or.inr rfl) ?_ ?_
      · have : 0 < -α * A 0 * B 0 := by
          have := mul_pos hα (mul_pos (neg_pos.2 hA') hB'); nlinarith
        rw [sign_pos this]; simp
      · rw [abs_div, abs_of_neg hA', abs_of_pos hB', mul_div_assoc', eq_div_iff (by linarith)]; ring
    · refine key (-1) (Or.inr rfl) ?_ ?_
      · have : 0 < -α * A 0 * B 0 := by
          have := mul_pos hα (mul_pos hA' (neg_pos.2 hB')); nlinarith
        rw [sign_pos this]; simp
      · rw [abs_div, abs_of_pos hA', abs_of_neg hB', mul_div_assoc', eq_div_iff (by linarith)]; ring
    · refine key 1 (Or.inl rfl) ?_ ?_
      · have : -α * A 0 * B 0 < 0 := by
          have := mul_pos hα (mul_pos hA' hB'); nlinarith
        rw [sign_neg this]; simp
      · rw [abs_div, abs_of_pos hA', abs_of_pos hB', mul_div_assoc', eq_div_iff (by linarith)]; ring

/-- **Lemma 6.1 (lem:rows).** Let `a, b` be the eigenrows of `Φ = c_E` from Section 3 (`a = ηᵀE`, `b = ξᵀE` for
the Perron data `ρ, η, ξ` of Proposition 3.1). There are real numbers `κ ≠ 0` and `q > 0`, depending on `L`, such that
`x - ty = κ(aL - tq bL)` for all `t` (6.2). Moreover `K(U)₁₁ ≠ 0`, all entries of `x` are nonzero, and `x` is a left
eigenvector of `c_U` for `ρ` (`x ≠ 0`, `x c_U = ρx`). -/
theorem lemma_6_1 :
    (∃ κ q : ℝ, κ ≠ 0 ∧ 0 < q ∧ ∀ t : ℝ,
      xRow U ρ - t • yRow U ρ = κ • (rowA Q η ᵥ* toReal L - (t * q) • (rowB Q ξ ᵥ* toReal L))) ∧
    KU U ρ 0 0 ≠ 0 ∧ (∀ i, xRow U ρ i ≠ 0) ∧
    xRow U ρ ≠ 0 ∧ xRow U ρ ᵥ* toReal (cU U) = ρ • xRow U ρ := by
  obtain ⟨hx, hy⟩ := rows_explicit h6 hP
  have hα := alpha_pos h6 hP
  have hA := aL_ne_zero h6 hP
  have hB := bL_ne_zero h6 hP
  set κ := -Plane.residue (hP.toSD h6.stand) * (rowB Q ξ ᵥ* toReal L) 0
  have hκ : κ ≠ 0 := mul_ne_zero (neg_ne_zero.2 hα.ne') (hB 0)
  have hxi : ∀ i, xRow U ρ i ≠ 0 := fun i => by
    rw [hx]; exact mul_ne_zero hκ (hA i)
  refine ⟨⟨κ, |(rowA Q η ᵥ* toReal L) 0 / (rowB Q ξ ᵥ* toReal L) 0|, hκ,
    abs_pos.2 (div_ne_zero (hA 0) (hB 0)), fun t => ?_⟩, ?_, hxi, ?_, ?_⟩
  · rw [hx, hy, smul_sub, smul_smul, smul_smul]
    congr 2
    ring
  · rw [KU_formula h6 hP]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hα.ne') (hA 0)) (hB 0)
  · intro h0
    exact hxi 0 (by rw [h0]; rfl)
  · rw [hx, smul_vecMul, aL_eig h6 hP, smul_comm]

end Lemma61

/-! ### The text after Lemma 6.1 -/

/-- **Paper §6.1, after Lemma 6.1.** The rows `x - ty` are, up to the common factor `κ ≠ 0`, the heights `h_u` of
(3.4) with `u = tq`, transported to the input basis: `(x - ty)(v) = κ h_{tq}(Lv)` for every integer vector `v`.
As `t` runs over `(1, ρ²)`, `u = tq` runs over `(q, ρ²q)`, which by Theorem 3.4(a) contains at most `n` walls:
the set of `t ∈ (1, ρ²)` with `tq` a wall has at most `n` elements. -/
theorem text_6_1 [NeZero n] {U Q L : Mat n} (h6 : Setting6 U Q L) {ρ : ℝ} {η ξ : Fin n → ℝ}
    (hP : PerronData Q ρ η ξ) :
    ∃ κ q : ℝ, κ ≠ 0 ∧ 0 < q ∧
      (∀ (t : ℝ) (v : Vec n), ev (xRow U ρ - t • yRow U ρ) v = κ * ev (hgt Q η ξ (t * q)) (L *ᵥ v)) ∧
      {t : ℝ | 1 < t ∧ t < ρ ^ 2 ∧ IsWall Q η ξ (t * q)}.encard ≤ n := by
  obtain ⟨⟨κ, q, hκ, hq, hrow⟩, -⟩ := lemma_6_1 h6 hP
  refine ⟨κ, q, hκ, hq, fun t v => ?_, ?_⟩
  · have e : rowA Q η ᵥ* toReal L - (t * q) • (rowB Q ξ ᵥ* toReal L) = hgt Q η ξ (t * q) ᵥ* toReal L := by
      rw [hgt, sub_vecMul, smul_vecMul]
    rw [hrow t, e, ev_smul_row, ev_vecMul_toReal]
  · have hS := h6.stand
    calc {t : ℝ | 1 < t ∧ t < ρ ^ 2 ∧ IsWall Q η ξ (t * q)}.encard
        ≤ {u | IsWall Q η ξ u ∧ q < u ∧ u < ρ ^ 2 * q}.encard := by
          refine Set.encard_le_encard_of_injOn (f := fun t => t * q) ?_ ?_
          · rintro t ⟨h1, h2, hw⟩
            refine ⟨hw, ?_, ?_⟩
            · nlinarith
            · nlinarith
          · intro t _ t' _ h
            exact mul_right_cancel₀ hq.ne' h
      _ ≤ n := (thm_3_4_a hS hP).2 q

end QuiverMutation.Paper
