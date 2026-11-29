import QuiverMutation.LinAlg.CharpolyCost
import QuiverMutation.Spectral

/-!
# The computed adjugate coefficients evaluate to the adjugate

`LinAlg.adjC n A` returns the coefficient matrices `B_0, …, B_{n−1}` of `adj(XI − A)`. Evaluated at a real `μ`
they give `adj(μI − A)` (`adjugate_scalar_sub_eq`): the hypothesis `hBs` of `psiF_phiU`.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

lemma length_adjC (A : Matrix (Fin n) (Fin n) ℤ) : (LinAlg.adjC n A).val.length = n := by
  rw [LinAlg.val_adjC, List.length_map, List.length_range]

/-- **`adj(μI − A) = Σ_k B_k μ^k`** for the coefficients computed by `LinAlg.adjC`. -/
theorem adjugate_scalar_sub_eq (A : Matrix (Fin n) (Fin n) ℤ) (μ : ℝ) (i j : Fin n) :
    adjugate (scalar (Fin n) μ - toReal A) i j =
      ∑ k ∈ Finset.range (LinAlg.adjC n A).val.length, (((LinAlg.adjC n A).val.getD k 0) i j : ℝ) * μ ^ k := by
  set f : ℤ[X] →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) μ
  have hmap : (charmatrix A).map f = scalar (Fin n) μ - toReal A := by
    ext a b
    by_cases h : a = b
    · subst h; simp [f, charmatrix_apply_eq, toReal]
      exact map_intCast (Polynomial.eval₂RingHom (Int.castRingHom ℝ) μ) _
    · simp [f, toReal, h]
      exact map_intCast (Polynomial.eval₂RingHom (Int.castRingHom ℝ) μ) _
  have hadj : adjugate (scalar (Fin n) μ - toReal A) = (adjugate (charmatrix A)).map f := by
    rw [← hmap]
    exact (RingHom.map_adjugate f (charmatrix A)).symm
  rw [hadj, Matrix.map_apply, LinAlg.adjugate_eq_sum_adjC, map_sum, length_adjC]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [f, Polynomial.eval₂_monomial]

end QuiverMutation
