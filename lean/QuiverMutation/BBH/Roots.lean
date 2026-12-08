import QuiverMutation.BBH.Classify
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Beineke–Brüstle–Hille: the functions `m₋`, `m₊` (condition (4) of Theorems 1.1 and 1.2)

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), §1.

For `x, y ≥ 2`, `m∓(x, y) = ½ (xy ∓ √((x² − 4)(y² − 4)))`; these are the two solutions `z` of
`C(x, y, z) = 4`, and `C(x, y, z) − 4 = (z − m₊)(z − m₋)` (`markovC_sub_four_eq`).

* `mMinus_le_mPlus`, `two_le_mMinus` — `m₊(x, y) ≥ m₋(x, y) ≥ 2` for `x, y ≥ 2` (§1).
* **`bbh_thm_1_2_4`** — Thm 1.2 (1) ⇔ (4); **`bbh_thm_1_1_4`** — Thm 1.1 (1) ⇔ (4).
-/

namespace QuiverMutation.BBH

open QuiverMutation

/-- `m₋(x, y) = ½ (xy − √((x² − 4)(y² − 4)))` (BBH §1). -/
noncomputable def mMinus (x y : ℝ) : ℝ := (x * y - Real.sqrt ((x ^ 2 - 4) * (y ^ 2 - 4))) / 2

/-- `m₊(x, y) = ½ (xy + √((x² − 4)(y² − 4)))` (BBH §1). -/
noncomputable def mPlus (x y : ℝ) : ℝ := (x * y + Real.sqrt ((x ^ 2 - 4) * (y ^ 2 - 4))) / 2

lemma radicand_nonneg {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) : 0 ≤ (x ^ 2 - 4) * (y ^ 2 - 4) :=
  mul_nonneg (by nlinarith) (by nlinarith)

lemma mMinus_le_mPlus (x y : ℝ) : mMinus x y ≤ mPlus x y := by
  unfold mMinus mPlus
  have := Real.sqrt_nonneg ((x ^ 2 - 4) * (y ^ 2 - 4))
  linarith

/-- `m₋(x, y) ≥ 2` for `x, y ≥ 2` (BBH §1). -/
lemma two_le_mMinus {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) : 2 ≤ mMinus x y := by
  unfold mMinus
  have hs : Real.sqrt ((x ^ 2 - 4) * (y ^ 2 - 4)) ≤ x * y - 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by nlinarith, by nlinarith [sq_nonneg (x - y)]⟩
  linarith

/-- `m₊ + m₋ = xy`. -/
lemma mPlus_add_mMinus (x y : ℝ) : mPlus x y + mMinus x y = x * y := by
  unfold mMinus mPlus; ring

/-- `C(x, y, z) − 4 = (z − m₊(x, y)) (z − m₋(x, y))` for `x, y ≥ 2`. -/
lemma markovC_sub_four_eq {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (z : ℝ) :
    x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 4 = (z - mPlus x y) * (z - mMinus x y) := by
  have hs := Real.sq_sqrt (radicand_nonneg hx hy)
  unfold mMinus mPlus
  linear_combination (1 / 4 : ℝ) * hs

/-- For `x, y ≥ 2`: `C(x, y, z) ≤ 4` iff `m₋(x, y) ≤ z ≤ m₊(x, y)`. -/
lemma markov_le_four_iff_between {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (z : ℝ) :
    x ^ 2 + y ^ 2 + z ^ 2 - x * y * z ≤ 4 ↔ mMinus x y ≤ z ∧ z ≤ mPlus x y := by
  have he := markovC_sub_four_eq hx hy z
  have hle := mMinus_le_mPlus x y
  constructor
  · intro h
    have hprod : (z - mPlus x y) * (z - mMinus x y) ≤ 0 := by linarith
    by_contra hc
    rw [not_and_or, not_le, not_le] at hc
    rcases hc with hc | hc
    · have : 0 < (z - mPlus x y) * (z - mMinus x y) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · have : 0 < (z - mPlus x y) * (z - mMinus x y) := mul_pos (by linarith) (by linarith)
      linarith
  · rintro ⟨h1, h2⟩
    have : (z - mPlus x y) * (z - mMinus x y) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith

lemma markovC_cast (x y z : ℤ) :
    ((markovC x y z : ℤ) : ℝ) = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2 - x * y * z := by
  unfold markovC; push_cast; ring

/-- **BBH Theorem 1.2, (1) ⇔ (4).** For `x, y, z ≥ 0`, the triple `(x, y, z)` is cluster-cyclic iff
`x, y, z ≥ 2` and `m₊(x, y) ≥ z ≥ m₋(x, y)`. -/
theorem bbh_thm_1_2_4 (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ¬ MutationAcyclic (cycQ x y z) ↔
      2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ (z : ℝ) ≤ mPlus x y ∧ mMinus x y ≤ (z : ℝ) := by
  rw [bbh_thm_1_2 x y z hx hy hz]
  constructor
  · rintro ⟨hx2, hy2, hz2, hC⟩
    have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    have hyr : (2 : ℝ) ≤ y := by exact_mod_cast hy2
    have hCr : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2 - x * y * z ≤ 4 := by
      rw [← markovC_cast]; exact_mod_cast hC
    obtain ⟨h1, h2⟩ := (markov_le_four_iff_between hxr hyr z).1 hCr
    exact ⟨hx2, hy2, hz2, h2, h1⟩
  · rintro ⟨hx2, hy2, hz2, h2, h1⟩
    have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    have hyr : (2 : ℝ) ≤ y := by exact_mod_cast hy2
    have hCr := (markov_le_four_iff_between hxr hyr z).2 ⟨h1, h2⟩
    rw [← markovC_cast] at hCr
    exact ⟨hx2, hy2, hz2, by exact_mod_cast hCr⟩

/-- **BBH Theorem 1.1, (1) ⇔ (4).** For `x, y, z ≥ 0`, the triple `(x, y, z)` is cluster-acyclic iff
`min {x, y, z} < 2`, or `min {x, y} ≥ 2` and precisely one of `z > m₊(x, y)`, `z < m₋(x, y)` holds. -/
theorem bbh_thm_1_1_4 (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    MutationAcyclic (cycQ x y z) ↔
      min (min x y) z < 2 ∨
        (2 ≤ min x y ∧ Xor' (mPlus x y < (z : ℝ)) ((z : ℝ) < mMinus x y)) := by
  rw [bbh_thm_1_1 x y z hx hy hz]
  by_cases hm : min (min x y) z < 2
  · exact ⟨fun _ => Or.inl hm, fun _ => Or.inr hm⟩
  · simp only [hm, false_or, or_false]
    simp only [min_lt_iff, not_or, not_lt] at hm
    obtain ⟨⟨hx2, hy2⟩, hz2⟩ := hm
    have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    have hyr : (2 : ℝ) ≤ y := by exact_mod_cast hy2
    have hle := mMinus_le_mPlus x y
    have key := markov_le_four_iff_between hxr hyr z
    rw [← markovC_cast] at key
    have hmin : 2 ≤ min x y := le_min hx2 hy2
    simp only [hmin, true_and]
    constructor
    · intro hC
      have hCr : ¬ ((markovC x y z : ℤ) : ℝ) ≤ 4 := by
        intro h; have : markovC x y z ≤ 4 := by exact_mod_cast h
        omega
      rw [key, not_and_or, not_le, not_le] at hCr
      rcases hCr with h | h
      · exact Or.inr ⟨h, by linarith⟩
      · exact Or.inl ⟨h, by linarith⟩
    · intro hX
      by_contra hC
      have hC' : ((markovC x y z : ℤ) : ℝ) ≤ 4 := by exact_mod_cast (not_lt.1 hC)
      obtain ⟨h1, h2⟩ := key.1 hC'
      rcases hX with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

end QuiverMutation.BBH
