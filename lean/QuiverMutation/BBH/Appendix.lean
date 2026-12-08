import QuiverMutation.BBH.Extra
import Mathlib.Data.Matrix.Mul

/-!
# Beineke–Brüstle–Hille, Appendix (O. Kerner): the computational part

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Appendix by O. Kerner.

The appendix theorem: if the cyclic quiver `C(x, y, z)` is the quiver of a cluster-tilted algebra of
type `H` (`H` connected hereditary of rank three), then `C(x, y, z) − 2 = dim HH¹(H)`. Its proof combines
* Happel's formula `dim HH¹(KQ) = d − n + Σ_{α ∈ Q₁} ν(α)` (`d` connected components, `n` vertices,
  `ν(α)` = number of paths from `s(α)` to `t(α)`) for `Q = Q(r, s, t)`; and
* the computation `C(μ₂ Q(r, s, t)) = r² + s² + t² + rst` with invariance of `C` along cyclic mutations.

Mathlib has no Hochschild cohomology, no cluster-tilted algebras and no Happel formula, so the
identification with `dim HH¹(H)` is **not** formalized. Formalized here:
* `happel_sum` — for `Q(r, s, t)` (adjacency matrix `A`, `A³ = 0`, paths of positive length counted by
  `A + A²`), `Σ_α ν(α) = Σ_{i,j} A_{ij} (A + A²)_{ij} = r² + s² + t² + rst`, so for `r, s > 0`
  (connected), `d − n + Σ_α ν(α) = r² + s² + t² + rst − 2 = C(μ₂ Q(r, s, t)) − 2`
  (`bbh_appendix_happel_side`, with `bbh_appendix_markov` for the mutation).
* `bbh_appendix_orbit` — every cluster-acyclic positive triple `(x, y, z)` has in its `Γ̄`-orbit the
  triple `(r, s, −t)` (`r, s > 0`, `t ≥ 0`) of an acyclic quiver `Q(r, s, t)`, and
  `C(x, y, z) = r² + s² + t² + rst` (`= d − n + Σ_α ν(α) + 2` for `Q(r, s, t)`).
-/

namespace QuiverMutation.BBH

open Matrix

/-- The adjacency matrix of `Q(r, s, t)`: `r` arrows `1 → 2`, `s` arrows `2 → 3`, `t` arrows `1 → 3`. -/
def adjQ (r s t : ℕ) : Matrix (Fin 3) (Fin 3) ℕ := !![0, r, t; 0, 0, s; 0, 0, 0]

lemma adjQ_cube (r s t : ℕ) : adjQ r s t ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjQ, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- Numbers of paths of positive length (`Σ_{k ≥ 1} Aᵏ = A + A²` since `A³ = 0`). -/
def pathCnt (r s t : ℕ) : Matrix (Fin 3) (Fin 3) ℕ := adjQ r s t + adjQ r s t ^ 2

lemma pathCnt_13 (r s t : ℕ) : pathCnt r s t 0 2 = t + r * s := by
  simp [pathCnt, adjQ, sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- **`Σ_α ν(α) = r² + s² + t² + rst`** for `Q(r, s, t)`: an arrow `i → j` contributes the number of
paths `i ⇝ j`. -/
theorem happel_sum (r s t : ℕ) :
    ∑ i : Fin 3, ∑ j : Fin 3, adjQ r s t i j * pathCnt r s t i j =
      r ^ 2 + s ^ 2 + t ^ 2 + r * s * t := by
  simp [pathCnt, adjQ, sq, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- **The appendix identity (computational side).** For `r, s > 0` (so `Q(r, s, t)` is connected,
`d = 1`, `n = 3`), Happel's expression `d − n + Σ_α ν(α)` equals `C(μ₂ Q(r, s, t)) − 2`, where
`μ₂ Q(r, s, t)` is the cyclic triangle with weights `(r, s, rs + t)` (`bbh_appendix_markov`). -/
theorem bbh_appendix_happel_side (r s t : ℕ) :
    (1 : ℤ) - 3 + (∑ i : Fin 3, ∑ j : Fin 3, adjQ r s t i j * pathCnt r s t i j : ℕ) =
      markovC r s (r * s + t) - 2 := by
  rw [happel_sum]
  unfold markovC
  push_cast; ring

/-- **The appendix, orbit form.** A positive triple `(x, y, z)` that is cluster-acyclic has in its
`Γ̄`-orbit the triple `(r, s, −t)` of an acyclic quiver `Q(r, s, t)` (`r, s > 0`, `t ≥ 0`), and
`C(x, y, z) = r² + s² + t² + rst`. -/
theorem bbh_appendix_orbit (x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hA : MutationAcyclic (cycQ x y z)) :
    ∃ r s t : ℤ, 0 < r ∧ 0 < s ∧ 0 ≤ t ∧ GammaOrbit (x, y, z) (r, s, -t) ∧
      markovC x y z = r ^ 2 + s ^ 2 + t ^ 2 + r * s * t := by
  have hS : ¬ InST (x, y, z) := fun hS =>
    (inST_iff_not_mutationAcyclic hx.le hy.le hz.le).1 hS hA
  obtain ⟨t', ho, hlow⟩ := mu_descent (x + y + z).toNat x y z (by omega) hx hy hz
    (notS_of_not_inS hS)
  have hgo := MuOrbit.gammaOrbit ho
  have hC : markovT t' = markovC x y z := bbh_lemma_3_1 hgo
  obtain ⟨a, b, c⟩ := t'
  unfold IsLow at hlow
  simp only at hlow
  simp only [markovT_mk] at hC
  rcases hlow with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- `(a, b, c)` with `a ≤ 0`: rotate to `(b, c, a)`
    refine ⟨b, c, -a, h2, h3, by omega, hgo.trans ?_, ?_⟩
    · have := (isPerm_cyc a b c).gammaOrbit; simpa using this
    · rw [← hC]; unfold markovC; ring
  · -- `b ≤ 0`: rotate to `(c, a, b)`
    refine ⟨c, a, -b, h3, h1, by omega, hgo.trans ?_, ?_⟩
    · have := (isPerm_cyc2 a b c).gammaOrbit; simpa using this
    · rw [← hC]; unfold markovC; ring
  · refine ⟨a, b, -c, h1, h2, by omega, by simpa using hgo, ?_⟩
    rw [← hC]; unfold markovC; ring

end QuiverMutation.BBH
