import QuiverMutation.FNPair.Small

/-!
# Integral congruence of unipotent companions is not a complete mutation invariant

* `congruence_not_complete`: **headline.** There are skew `4 × 4` quivers `Q`, `Q'` whose unipotent
  companions are integrally congruent (`gᵀ U(Q) g = U(Q')`, `det g = ±1`) but which are not
  mutation equivalent. Witness: the Fomin–Neville pair (arXiv:2406.03604, Remark
  `rem:conjugacy-vs-mut-equiv`) in the vertex order `4 < 3 < 2 < 1`.
* `fn_pair`: the full statement for the Fomin–Neville pair: the order lies in `Λ` of both quivers,
  the companions are congruent, neither quiver is mutation-acyclic, and they are not mutation
  equivalent.
* Relation to `CK.braidOrbit_iff_mutEquiv` (the signed braid orbit of `Λ`-companions is a complete
  invariant on mutation-acyclic quivers): `congruent_of_inBraidOrbit` shows that the braid orbit
  refines integral congruence; `fn_pair` shows that on non-mutation-acyclic quivers integral
  congruence of `Λ`-companions does not determine the mutation class. Neither pair shows that
  congruence is strictly coarser than the braid orbit on mutation-acyclic quivers (no pair here has
  both quivers mutation-acyclic). `fn_small_pair`: the companion at an order outside `Λ` can lie in the
  braid orbit of a `Λ`-companion of a mutation-acyclic quiver without mutation equivalence, so the
  `Λ` hypotheses in `CK.cor1` matter.
* `fork_mutationAcyclic_example`: forks can be mutation-acyclic (so "fork ⇒ not mutation-acyclic"
  is false; only "forkless part without acyclic members ⇒ not mutation-acyclic" holds,
  `not_mutationAcyclic_of_forkless`).
-/

namespace QuiverMutation

namespace FNPair

open Matrix

/-! ### Braid orbit ⊆ integral congruence -/

lemma gramSeq_eq_colMat {n : ℕ} (U : Mat n) (V : Fin n → Vec n) :
    gramSeq U V = (colMat V)ᵀ * U * colMat V := by
  ext a b
  simp only [gramSeq, bil, colMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The signed braid orbit refines integral congruence: if `U(B')` lies in the orbit of `U(B)`,
the companions are integrally congruent. -/
theorem congruent_of_inBraidOrbit {n : ℕ} {B B' : Mat n}
    (h : CKWild.InBraidOrbit (companion B) (companion B')) :
    ∃ g : Mat n, IsUnit g.det ∧ gᵀ * companion B * g = companion B' := by
  obtain ⟨V, _, hV⟩ := h
  rw [gramSeq_eq_colMat] at hV
  exact ⟨colMat V, isUnit_det_of_congr hV, hV⟩

/-! ### Mutation equivalence and relabelling -/

lemma mutEquiv_relabel_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (B B' : Mat n) :
    MutEquiv (relabel π B) (relabel π B') ↔ MutEquiv B B' := by
  have h1 : ∀ X : Mat n, MutEquiv (relabel π X) X := fun X => ⟨[], π, rfl⟩
  constructor
  · intro h; exact ((h1 B).symm.trans h).trans (h1 B')
  · intro h; exact ((h1 B).trans h).trans (h1 B').symm

/-! ### The Fomin–Neville pair -/

theorem fnB1_inLambda : InLambda fnB1 Fin.revPerm :=
  inLambda_of_four _ _ (by decide) (by decide)

theorem fnB2_inLambda : InLambda fnB2 Fin.revPerm :=
  inLambda_of_four _ _ (by decide) (by decide)

/-- **The Fomin–Neville pair** (arXiv:2406.03604, Remark `rem:conjugacy-vs-mut-equiv`): for the
order `o = (4 < 3 < 2 < 1)`, `o ∈ Λ(Q₁)` and `o ∈ Λ(Q₂)`, the unipotent companions `U(Q₁, o)` and
`U(Q₂, o)` are integrally congruent, neither quiver is mutation-acyclic, and `Q₁`, `Q₂` are not
mutation equivalent. -/
theorem fn_pair :
    IsSkew fnB1 ∧ IsSkew fnB2 ∧ InLambda fnB1 Fin.revPerm ∧ InLambda fnB2 Fin.revPerm ∧
      (∃ g : Mat 4, IsUnit g.det ∧
        gᵀ * companionAt fnB1 Fin.revPerm * g = companionAt fnB2 Fin.revPerm) ∧
      ¬ MutationAcyclic fnB1 ∧ ¬ MutationAcyclic fnB2 ∧ ¬ MutEquiv fnB1 fnB2 :=
  ⟨fnB1_isSkew, fnB2_isSkew, fnB1_inLambda, fnB2_inLambda,
    ⟨gFNrev, fn_congruent.2, fn_congruent.1⟩, fn_not_mutationAcyclic_1, fn_not_mutationAcyclic_2,
    fn_not_mutEquiv⟩

/-- **Integral congruence of unipotent companions is not a complete mutation invariant.** There
are skew quivers `Q`, `Q'` (on `4` vertices) and an integer matrix `g` with `det g = ±1` and
`gᵀ U(Q) g = U(Q')`, where `U` is the unipotent companion (`-B = U - Uᵀ`), such that `Q` and `Q'`
are not mutation equivalent. -/
theorem congruence_not_complete :
    ∃ Q Q' : Mat 4, IsSkew Q ∧ IsSkew Q' ∧
      (∃ g : Mat 4, IsUnit g.det ∧ gᵀ * companion Q * g = companion Q') ∧ ¬ MutEquiv Q Q' := by
  refine ⟨relabel Fin.revPerm fnB1, relabel Fin.revPerm fnB2, ?_, ?_,
    ⟨gFNrev, fn_congruent.2, fn_congruent.1⟩, ?_⟩
  · intro i j; exact fnB1_isSkew _ _
  · intro i j; exact fnB2_isSkew _ _
  · rw [mutEquiv_relabel_iff]; exact fn_not_mutEquiv

/-! ### The small pair -/

/-- **The small pair** (`writeup/acyclicity.tex`): `Q'` is acyclic with `τ ∈ Λ(Q')`, `Q` is not
mutation-acyclic, `U(Q, σ)` lies in the signed braid orbit of `U(Q', τ)` (hence is integrally
congruent to it), `σ ∉ Λ(Q)`, and `Q`, `Q'` are not mutation equivalent. -/
theorem fn_small_pair :
    IsSkew smallQ' ∧ IsSkew smallQ ∧ MutationAcyclic smallQ' ∧ InLambda smallQ' tauS ∧
      ¬ MutationAcyclic smallQ ∧ ¬ InLambda smallQ sigmaS ∧
      CKWild.InBraidOrbit (companionAt smallQ' tauS) (companionAt smallQ sigmaS) ∧
      ¬ MutEquiv smallQ' smallQ :=
  ⟨smallQ'_isSkew, smallQ_isSkew, smallQ'_mutationAcyclic, smallQ'_inLambda,
    smallQ_not_mutationAcyclic, smallQ_not_inLambda, small_inBraidOrbit,
    fun h => small_not_mutEquiv h.symm⟩

/-! ### A mutation-acyclic fork -/

/-- The acyclic quiver `0 → 1`, `1 → 2`, `0 → 2`, all of weight `2`. -/
def forkExA : Mat 3 := !![0, 2, 2; -2, 0, 2; -2, -2, 0]

/-- **Forks can be mutation-acyclic.** `μ₁` of the acyclic quiver `forkExA` (arrows `1 → 0`,
`2 → 1` of weight `2`, `0 → 2` of weight `6`) is a fork with point of return `1`, and it is
mutation-acyclic. -/
theorem fork_mutationAcyclic_example :
    IsSkew (mutate 1 forkExA) ∧ IsForkAt (mutate 1 forkExA) 1 ∧
      MutationAcyclic (mutate 1 forkExA) := by
  refine ⟨by decide, ForkCheck.isForkAt (by decide), ⟨[1], ?_⟩⟩
  rw [mutateSeq_cons, mutateSeq_nil, mutate_mutate]
  exact UpperLabelled.isAcyclic (by decide)

end FNPair

end QuiverMutation
