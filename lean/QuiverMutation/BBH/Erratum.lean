import QuiverMutation.BBH.Roots

/-!
# Beineke–Brüstle–Hille: an erratum in §1

The introduction of BBH (arXiv:math/0612213, §1) claims, for `x, y ≥ 2`,
`m₊(x, m₋(x, y)) = m₊(x, xy − m₊(x, y)) = y = m₋(x, m₊(x, y)) = m₋(x, xy − m₋(x, y))`.
The first two equalities are false in general: `m₊(10, m₋(10, 3)) ≥ 10` (`bbh_erratum`). (The last two
hold; they are not needed anywhere.)
-/

namespace QuiverMutation.BBH

/-- `m₊(x, w) ≥ xw/2`. -/
lemma half_mul_le_mPlus (x w : ℝ) : x * w / 2 ≤ mPlus x w := by
  unfold mPlus
  have := Real.sqrt_nonneg ((x ^ 2 - 4) * (w ^ 2 - 4))
  linarith

/-- **Erratum to BBH §1.** The identities `m₊(x, m₋(x, y)) = y` and `m₊(x, xy − m₊(x, y)) = y` stated in
the introduction fail for `(x, y) = (10, 3)`: both left-hand sides are `≥ 10`. -/
theorem bbh_erratum :
    mPlus 10 (mMinus 10 3) ≠ 3 ∧ mPlus 10 (10 * 3 - mPlus 10 3) ≠ 3 := by
  have hm : 2 ≤ mMinus 10 3 := two_le_mMinus (by norm_num) (by norm_num)
  have h1 : 10 ≤ mPlus 10 (mMinus 10 3) := by
    have := half_mul_le_mPlus 10 (mMinus 10 3); linarith
  have he : (10 : ℝ) * 3 - mPlus 10 3 = mMinus 10 3 := by
    have := mPlus_add_mMinus 10 3; linarith
  refine ⟨by linarith, ?_⟩
  rw [he]; linarith

end QuiverMutation.BBH
