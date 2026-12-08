import QuiverMutation.BBH.Classify
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Beineke–Brüstle–Hille §3: the Coxeter matrix and the Markov constant (Lemma 3.2)

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), §3.

For the Cartan matrix `D = [[1, x, y], [0, 1, z], [0, 0, 1]]` of an exceptional sequence of length `3`,
the Coxeter matrix is `Φ = −Dᵀ D⁻¹`.

* `bbh_trace_coxeter` — `tr Φ = x² + y² + z² − xyz − 3 = C(x, y, z) − 3` (§3 display).
* `bbh_charpoly_coxeter` — `χ_Φ = (X + 1)(X² − (C − 2) X + 1)`.
* **`bbh_lemma_3_2`** — Lemma 3.2: the eigenvalues of `Φ` are `−1, λ, 1/λ` with
  `−1 + λ + 1/λ = C − 3`, where either `λ` is real with `|λ| ≥ 1` and `C ≥ 4` or `C ≤ 0`, or `|λ| = 1`
  and `0 ≤ C ≤ 4`.
-/

namespace QuiverMutation.BBH

open Matrix Polynomial

/-- The Cartan matrix `D` of BBH §3. -/
def cartanD (x y z : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, x, y; 0, 1, z; 0, 0, 1]

/-- The inverse of `D`. -/
def cartanDinv (x y z : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, -x, x * z - y; 0, 1, -z; 0, 0, 1]

lemma cartanD_mul_inv (x y z : ℤ) : cartanD x y z * cartanDinv x y z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanD, cartanDinv, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma cartanD_inv (x y z : ℤ) : (cartanD x y z)⁻¹ = cartanDinv x y z :=
  Matrix.inv_eq_right_inv (cartanD_mul_inv x y z)

/-- The Coxeter matrix `Φ = −Dᵀ D⁻¹` of BBH §3. -/
noncomputable def coxeterPhi (x y z : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := -(cartanD x y z)ᵀ * (cartanD x y z)⁻¹

lemma coxeterPhi_eq (x y z : ℤ) : coxeterPhi x y z =
    !![-1, x, y - x * z; -x, x ^ 2 - 1, z - x * (x * z - y); -y, x * y - z,
      z ^ 2 - 1 - y * (x * z - y)] := by
  rw [coxeterPhi, cartanD_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanD, cartanDinv, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **BBH §3.** `tr Φ = x² + y² + z² − xyz − 3`. -/
theorem bbh_trace_coxeter (x y z : ℤ) : (coxeterPhi x y z).trace = markovC x y z - 3 := by
  rw [coxeterPhi_eq]
  simp [Matrix.trace, Fin.sum_univ_three, markovC]
  ring

/-- The characteristic polynomial of the Coxeter matrix: `(X + 1)(X² − (C − 2) X + 1)`. -/
theorem bbh_charpoly_coxeter (x y z : ℤ) :
    (coxeterPhi x y z).charpoly = (X + 1) * (X ^ 2 - C (markovC x y z - 2) * X + 1) := by
  rw [coxeterPhi_eq, Matrix.charpoly, Matrix.det_fin_three]
  simp [markovC]
  ring

/-- The roots of `X² − sX + 1` for real `s`: a root `λ` with `λ (s − λ) = 1`, real with `|λ| ≥ 1`
when `|s| ≥ 2`, and on the unit circle when `|s| ≤ 2`. -/
lemma quadratic_root (s : ℝ) : ∃ l : ℂ, l * ((s : ℂ) - l) = 1 ∧
    ((l.im = 0 ∧ 1 ≤ ‖l‖ ∧ (2 ≤ s ∨ s ≤ -2)) ∨ (‖l‖ = 1 ∧ -2 ≤ s ∧ s ≤ 2)) := by
  rcases le_or_gt 2 s with hs | hs
  · set r := Real.sqrt (s ^ 2 - 4) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = s ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    refine ⟨(((s + r) / 2 : ℝ) : ℂ), ?_, Or.inl ⟨Complex.ofReal_im _, ?_, Or.inl hs⟩⟩
    · rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
      norm_cast
      nlinarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
  rcases le_or_gt s (-2) with hs' | hs'
  · set r := Real.sqrt (s ^ 2 - 4) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = s ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    refine ⟨(((s - r) / 2 : ℝ) : ℂ), ?_, Or.inl ⟨Complex.ofReal_im _, ?_, Or.inr hs'⟩⟩
    · rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
      norm_cast
      nlinarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
  · set r := Real.sqrt (4 - s ^ 2) with hr
    have hr2 : r ^ 2 = 4 - s ^ 2 := Real.sq_sqrt (by nlinarith)
    refine ⟨⟨s / 2, r / 2⟩, ?_, Or.inr ⟨?_, hs'.le, hs.le⟩⟩
    · apply Complex.ext <;> simp <;> nlinarith
    · have hn : ‖(⟨s / 2, r / 2⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
        nlinarith
      have h0 : 0 ≤ ‖(⟨s / 2, r / 2⟩ : ℂ)‖ := norm_nonneg _
      nlinarith

/-- **BBH Lemma 3.2.** The eigenvalues of the Coxeter matrix `Φ = −Dᵀ D⁻¹` are `−1, λ, 1/λ`, where
`−1 + λ + 1/λ = C(x, y, z) − 3`, and either
1) `λ` is real with `|λ| ≥ 1`, and then `C(x, y, z) ≥ 4` or `C(x, y, z) ≤ 0`, or
2) `|λ| = 1`, and then `0 ≤ C(x, y, z) ≤ 4`.
(The eigenvalues are the roots of `χ_Φ`, mapped to `ℂ`.) -/
theorem bbh_lemma_3_2 (x y z : ℤ) :
    ∃ l : ℂ, l ≠ 0 ∧
      (coxeterPhi x y z).charpoly.map (Int.castRingHom ℂ) = (X + 1) * (X - C l) * (X - C l⁻¹) ∧
      -1 + l + l⁻¹ = (markovC x y z : ℂ) - 3 ∧
      ((l.im = 0 ∧ 1 ≤ ‖l‖ ∧ (4 ≤ markovC x y z ∨ markovC x y z ≤ 0)) ∨
        (‖l‖ = 1 ∧ 0 ≤ markovC x y z ∧ markovC x y z ≤ 4)) := by
  set c := markovC x y z with hc
  obtain ⟨l, hl, hcase⟩ := quadratic_root ((c : ℝ) - 2)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  have hinv : l⁻¹ = ((((c : ℝ) - 2 : ℝ)) : ℂ) - l := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hl0, mul_comm]; exact hl
  have hcast : ((((c : ℝ) - 2 : ℝ)) : ℂ) = (c : ℂ) - 2 := by push_cast; ring
  rw [hcast] at hinv hl
  refine ⟨l, hl0, ?_, ?_, ?_⟩
  · rw [bbh_charpoly_coxeter, ← hc]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C]
    have hs : (Int.castRingHom ℂ) (c - 2) = (c : ℂ) - 2 := by simp
    rw [hs, hinv, C_sub (a := (c : ℂ) - 2) (b := l)]
    have h1 : C l * (C ((c : ℂ) - 2) - C l) = (1 : ℂ[X]) := by rw [← C_sub, ← C_mul, hl, C_1]
    linear_combination (-(X + 1)) * h1
  · rw [hinv]; ring
  · rcases hcase with ⟨him, hn, h | h⟩ | ⟨hn, h1, h2⟩
    · left; refine ⟨him, hn, Or.inl ?_⟩
      have : (4 : ℝ) ≤ c := by linarith
      exact_mod_cast this
    · left; refine ⟨him, hn, Or.inr ?_⟩
      have : (c : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    · right; refine ⟨hn, ?_, ?_⟩
      · have : (0 : ℝ) ≤ c := by linarith
        exact_mod_cast this
      · have : (c : ℝ) ≤ 4 := by linarith
        exact_mod_cast this

end QuiverMutation.BBH
