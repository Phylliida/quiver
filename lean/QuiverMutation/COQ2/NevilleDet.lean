import QuiverMutation.COQ2.NevilleCor
import Mathlib.Analysis.Matrix.PosDef

/-!
# [Ne, Cor 6.8]: `det(B_Q) ≤ (2 M_Q)^{n/2}` for totally proper mutation-acyclic COQs

[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832.

Proof as in [Ne]: pass to an acyclic representative `A` of the proper mutation class (`det` and `M`
are read off from the Alexander polynomial, [FN, Prop 8.11, Cor 8.5]); there
`‖A‖_F^2 = 2 Σ_{i<j} a_{ij}^2 ≤ 2 M` ([Ne, Prop 3.21], `markov_ge_of_topological`), and
`det(A)^2 = det(AᵀA) = Π λ_i ≤ (tr AᵀA)^n = ‖A‖_F^{2n}` since the eigenvalues `λ_i` of the positive
semidefinite matrix `AᵀA` are nonnegative with sum `tr(AᵀA)`.
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- `det(A)^2 ≤ (Σ_{i,j} a_{ij}^2)^n` for a real square matrix. -/
lemma det_sq_le_frob (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) ^ n := by
  set S := Aᴴ * A
  have hS : S.PosSemidef := posSemidef_conjTranspose_mul_self A
  have hdet : S.det = A.det ^ 2 := by
    simp only [S, det_mul, det_conjTranspose, star_trivial]; ring
  have htr : S.trace = ∑ i, ∑ j, A i j ^ 2 := by
    simp only [S, trace, diag, mul_apply, conjTranspose_apply, star_trivial]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hev := hS.1.det_eq_prod_eigenvalues
  have htr' := hS.1.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hev htr'
  have h0 : ∀ i, 0 ≤ hS.1.eigenvalues i := fun i => hS.eigenvalues_nonneg i
  rw [← hdet, ← htr, hev, htr']
  calc ∏ i, hS.1.eigenvalues i ≤ ∏ _i : Fin n, ∑ j, hS.1.eigenvalues j :=
        Finset.prod_le_prod (fun i _ => h0 i)
          (fun i _ => Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i))
    _ = (∑ j, hS.1.eigenvalues j) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma abs_det_le_rpow (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ (∑ i, ∑ j, A i j ^ 2) ^ ((n : ℝ) / 2) := by
  have hT : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine (Real.abs_le_sqrt (det_sq_le_frob A)).trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT]
  ring_nf

/-- **[Ne, Cor 6.8]** Let `(Q, σ)` be a totally proper COQ on a mutation-acyclic quiver with `n`
vertices. Then `det(B_Q) ≤ (2 M_Q)^{n/2}`. -/
theorem neville_cor_6_8 {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    {o : Equiv.Perm (Fin n)} (h : TotallyProper B o) :
    (B.det : ℝ) ≤ (2 * (markov (companionAt B o) : ℝ)) ^ ((n : ℝ) / 2) := by
  obtain ⟨ks, ot, hpm, htop⟩ := exists_topological_rep hB hMA h
  set A := mutateSeq ks B
  have hAs : IsSkew A := mutateSeq_isSkew ks hB
  -- `det` and `M` agree with those of the acyclic representative
  have hdet : B.det = A.det := by
    rw [fn_prop_8_12 hB o, fn_prop_8_12 hAs ot, fn_cor_8_6 hB hpm]
  rw [← markov_pmClass hB hpm, hdet]
  have hge := markov_ge_of_topological hAs htop
  -- the Frobenius norm
  set Ar : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hdetr : (A.det : ℝ) = Ar.det := (Int.castRingHom ℝ).map_det A
  have hfrob : ∑ i, ∑ j, Ar i j ^ 2 =
      2 * ((∑ a, ∑ b, (if a < b then A (ot a) (ot b) ^ 2 else 0) : ℤ) : ℝ) := by
    simp only [Ar, map_apply]
    rw [← Equiv.sum_comp ot, Finset.sum_congr rfl fun a _ => (Equiv.sum_comp ot _).symm]
    push_cast
    have : ∀ a b : Fin n, ((A (ot a) (ot b) : ℝ)) ^ 2 =
        (if a < b then (A (ot a) (ot b) : ℝ) ^ 2 else 0) +
          (if b < a then (A (ot b) (ot a) : ℝ) ^ 2 else 0) := by
      intro a b
      rcases lt_trichotomy a b with hab | rfl | hab
      · simp [hab, not_lt.2 hab.le]
      · have h0 : A (ot a) (ot a) = 0 := by have := hAs (ot a) (ot a); omega
        simp [h0]
      · simp only [hab, not_lt.2 hab.le, if_true, if_false, zero_add]
        rw [hAs (ot a) (ot b)]; push_cast; ring
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => this a b]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => if b < a then (A (ot b) (ot a) : ℝ) ^ 2 else 0)]
    ring
  have hM : ∑ i, ∑ j, Ar i j ^ 2 ≤ 2 * (markov (companionAt A ot) : ℝ) := by
    rw [hfrob]; have : ((∑ a, ∑ b, (if a < b then A (ot a) (ot b) ^ 2 else 0) : ℤ) : ℝ) ≤
      (markov (companionAt A ot) : ℝ) := by exact_mod_cast hge
    linarith
  have hT : 0 ≤ ∑ i, ∑ j, Ar i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hdetr]
  calc Ar.det ≤ |Ar.det| := le_abs_self _
    _ ≤ (∑ i, ∑ j, Ar i j ^ 2) ^ ((n : ℝ) / 2) := abs_det_le_rpow Ar
    _ ≤ (2 * (markov (companionAt A ot) : ℝ)) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow hT hM (by positivity)

end QuiverMutation.COQ2
