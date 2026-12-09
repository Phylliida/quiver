import QuiverMutation.COQ3.Cosquare
import QuiverMutation.COQ2.Exceptional

/-!
# Two 8-vertex tree quivers with equal Alexander polynomials ([FN, Ex 10.6])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

`treeL`, `treeR` are the two tree quivers of [FN, (10.1)] (vertices labelled as in the comments;
cyclic ordering = labelling). **`fn_ex_10_6_mod3`**: the polynomial `t⁴ + 3t³ + t² + 3t + 1`
evaluated at the cosquare `U_Q^{-T} U_Q` vanishes modulo `3` for the left quiver but not for the right
one; hence (**`fn_ex_10_6_not_conj`**) the cosquares are not conjugate in `GL(8, ℤ)`, so the two COQs
are distinguished by the `GL(n, ℤ)` conjugacy classes of their cosquares ([FN, Cor 7.5]).
-/

namespace QuiverMutation.COQ3

open Matrix QuiverMutation QuiverMutation.COQ QuiverMutation.COQ2

/-- Left tree of [FN, (10.1)]: path `0 → 1 → 2 → 3`, leaves `4, 5 → 1`, `6, 7 → 2`. -/
def treeL : Mat 8 := arrowsMat 8 [(0, 1), (1, 2), (2, 3), (4, 1), (5, 1), (6, 2), (7, 2)]

/-- Right tree of [FN, (10.1)]: `0, 1, 2 → 3`, `3 → 4`, `3 → 5 → 6 → 7`. -/
def treeR : Mat 8 := arrowsMat 8 [(0, 3), (1, 3), (2, 3), (3, 4), (3, 5), (5, 6), (6, 7)]

/-- The cosquare of `treeL`. -/
def cosqL : Mat 8 := !![1, -1, 0, 0, 0, 0, 0, 0; 1, 0, -1, 0, 1, 1, 0, 0; 1, 0, 0, -1, 1, 1, 1, 1; 1, 0, 0, 0, 1, 1, 1, 1; -1, 0, 1, 0, 0, -1, 0, 0; -1, 0, 1, 0, -1, 0, 0, 0; -1, 0, 0, 1, -1, -1, 0, -1; -1, 0, 0, 1, -1, -1, -1, 0]

/-- The cosquare of `treeR`. -/
def cosqR : Mat 8 := !![1, 0, 0, -1, 0, 0, 0, 0; 0, 1, 0, -1, 0, 0, 0, 0; 0, 0, 1, -1, 0, 0, 0, 0; 1, 1, 1, -2, -1, -1, 0, 0; 1, 1, 1, -2, 0, -1, 0, 0; 1, 1, 1, -2, -1, 0, -1, 0; 1, 1, 1, -2, -1, 0, 0, -1; 1, 1, 1, -2, -1, 0, 0, 0]

lemma cosquare_treeL : cosquare (companion treeL) = cosqL :=
  cosquare_eq_of (companion_isUnitri _) (by decide)

lemma cosquare_treeR : cosquare (companion treeR) = cosqR :=
  cosquare_eq_of (companion_isUnitri _) (by decide)

/-- `p(M) = M⁴ + 3M³ + M² + 3M + 1`. -/
def p4 (M : Mat 8) : Mat 8 := M * M * M * M + 3 • (M * M * M) + M * M + 3 • M + 1

def p4L_div3 : Mat 8 := !![2, -2, 0, 0, -1, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 2, 0, 0, 1, 1; -1, 1, 0, 0, 2, -1, 0, 0; -1, 1, 0, 0, -1, 2, 0, 0; 0, 0, 0, 1, 0, 0, 2, -1; 0, 0, 0, 1, 0, 0, -1, 2]

lemma p4_cosqL : p4 cosqL = 3 • p4L_div3 := by decide

lemma p4_cosqR_00 : p4 cosqR 0 0 = 7 := by decide

/-- **[FN, Ex 10.6]** `p(t) = t⁴ + 3t³ + t² + 3t + 1` evaluated at the cosquare of the left tree quiver
vanishes modulo `3`, at the cosquare of the right one it does not. -/
theorem fn_ex_10_6_mod3 :
    (∀ i j, p4 (cosquare (companion treeL)) i j % 3 = 0) ∧
      ∃ i j, p4 (cosquare (companion treeR)) i j % 3 ≠ 0 := by
  rw [cosquare_treeL, cosquare_treeR, p4_cosqL]
  refine ⟨fun i j => ?_, 0, 0, by rw [p4_cosqR_00]; decide⟩
  simp [Matrix.smul_apply]

lemma conj_mul {H : (Mat 8)ˣ} (X Y : Mat 8) :
    (↑H * X * ↑H⁻¹) * (↑H * Y * ↑H⁻¹) = ↑H * (X * Y) * ↑H⁻¹ := by
  rw [show (↑H * X * ↑H⁻¹) * (↑H * Y * ↑H⁻¹) = ↑H * X * (↑H⁻¹ * ↑H) * Y * ↑H⁻¹ by
    simp only [Matrix.mul_assoc]]
  rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma p4_conj (H : (Mat 8)ˣ) (X : Mat 8) : p4 (↑H * X * ↑H⁻¹) = ↑H * p4 X * ↑H⁻¹ := by
  unfold p4
  simp only [conj_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
  rw [Units.mul_inv]

/-- **[FN, Ex 10.6]** The cosquares of the two tree quivers are not conjugate in `GL(8, ℤ)`. -/
theorem fn_ex_10_6_not_conj :
    ¬ IntConj (cosquare (companion treeL)) (cosquare (companion treeR)) := by
  rintro ⟨H, hH⟩
  rw [cosquare_treeL, cosquare_treeR] at hH
  have h1 : p4 cosqR = 3 • (↑H * p4L_div3 * ↑H⁻¹) := by
    rw [hH, p4_conj, p4_cosqL, Matrix.mul_smul, Matrix.smul_mul]
  have h2 := congrArg (fun M => M 0 0) h1
  simp only [p4_cosqR_00, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h2
  omega

end QuiverMutation.COQ3
