import QuiverMutation.UserImpl.AdjModel
import QuiverMutation.UserImpl.Yes

/-!
# (Y) for the adjacent program, with and without the entry cap

For every integer upper unitriangular `U`, every beacon `ψ`, every window `mmax` and every cap
`E`: if `is_mutation_acyclic_adj` (`adj_yes`) or its capped version (`adj_yes_capped`) returns
`True`, then `B = Uᵀ - U` is mutation-acyclic.

Proof: the exit family `C` is visited, so (`Visited.reach`) it is reached by `AStep`s and its Gram
matrix `C U Cᵀ` is upper unitriangular. Sage's obtuse check `all(G[a,b] <= 0 for a<b)` then gives
exactly the hypotheses of `theoremA` in the identity order (`adjFinal_gram`: in particular the
original program's `tri_order` succeeds, `adjFinal_finalTest`). `AdjDescent.reach_dstep` reindexes
the `AStep` chain into a `DStep` chain ending at `C ∘ Q`, whose families are `Reachable`, and
`theoremA` with `γ = C ∘ Q`, `π = Q⁻¹` concludes. A capped `True` is an uncapped `True`
(`adjReturns_of_capped_true`). Since the capped program always halts (`adj_capped_halts`), on a
quiver that is not mutation-acyclic it returns `False` (`adj_capped_false`).
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

lemma comp_one_perm (C : Fin n → Vec n) : C ∘ ⇑(1 : Equiv.Perm (Fin n)) = C := rfl

/-- Sage's obtuse check at a family with upper unitriangular Gram matrix gives the hypotheses of
`theoremA` in the identity order (`tri_order`'s output is not needed). -/
theorem adjFinal_gram {U : Mat n} {C : Fin n → Vec n} (hgram : IsUnitri (gram U C)) {mmax : ℕ}
    (h : adjFinal U C mmax = true) :
    IsUnitri ((colMat C)ᵀ * U * colMat C) ∧ (∀ a b, a < b → ((colMat C)ᵀ * U * colMat C) a b ≤ 0) ∧
      ∃ m, certify U (Matrix.of C) mmax = some m := by
  simp only [adjFinal, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hob, hcert⟩ := h
  refine ⟨by rw [colMat_gram]; exact hgram, fun a b hab => ?_, Option.isSome_iff_exists.1 hcert⟩
  rw [colMat_gram, gram_apply, ← adjGram_apply]
  exact hob a b hab

/-- At a visited family, a `True` final test of the adjacent program is a `True` final test of
the original program (`tri_order` succeeds, by `tri_order_complete`). -/
theorem adjFinal_finalTest {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {C : Fin n → Vec n}
    (hv : Visited U ψ C) {mmax : ℕ} (h : adjFinal U C mmax = true) : finalTest U C mmax = true := by
  obtain ⟨hG1, hG2, m, hm⟩ := adjFinal_gram (hv.reach hU).2 h
  simp only [finalTest, Bool.and_eq_true]
  exact ⟨tri_order_complete_gram ⟨1, by rwa [comp_one_perm], by rwa [comp_one_perm]⟩,
    by rw [hm]; rfl⟩

/-- **(Y) for the adjacent program.** For every integer upper unitriangular `U`, every beacon `ψ`
and every window `mmax`: if `is_mutation_acyclic_adj` returns `True`, then `Uᵀ - U` is
mutation-acyclic. -/
theorem adj_yes {U : Mat n} (hU : IsUnitri U) (ψ : Fin n → ℝ) (mmax : ℕ)
    (h : AdjReturns U ψ mmax true) : MutationAcyclic (Uᵀ - U) := by
  by_cases hn : n ≤ 1
  · exact (upperLabelled_of_le_one hn).isAcyclic.mutationAcyclic
  push Not at hn
  obtain ⟨C, hv, -, hfin⟩ := adjReturns_iff.1 h
  obtain ⟨hreach, hgram⟩ := hv.reach hU
  obtain ⟨hG1, hG2, m, hm⟩ := adjFinal_gram hgram hfin
  -- the reindexed family is reached by moves
  obtain ⟨Q, hQ⟩ := reach_dstep hreach
  have hS := isCartanLike_symm_of_unitri hU
  have hreachQ : Reachable (U + Uᵀ) (C ∘ Q) :=
    reachable_of_chain hS hQ (reachable_initFamily hS hn ψ)
  have hCQ : (C ∘ ⇑Q) ∘ ⇑Q.symm = C := by funext a; simp
  -- the certificate
  have hdet : IsUnit (colMat C).det :=
    isUnit_det_of_gram hU (π := 1) (by rwa [comp_one_perm])
  obtain ⟨-, g, r, hg, hr, hne, hsc, hst⟩ := certify_sound hU hdet 1 hm
  rw [comp_one_perm] at hr
  set B := Uᵀ - U
  have hB : IsSkew B := isSkew_transpose_sub U
  have hUB : companionAt B 1 = U := companion_transpose_sub hU
  have hcox : coxPow (companion_isUnitri (relabel 1 B)) m = coxPow hU m :=
    coxPow_congr _ _ hUB m
  obtain ⟨ks, π', hmut⟩ := theoremA hB 1 (γ := C ∘ Q) (by rw [hUB]; exact hreachQ) Q.symm
    (by rw [hUB, hCQ]; exact hG1) (by rw [hUB, hCQ]; exact hG2) m g hg r
    (by rw [hcox, hCQ]; exact hr) hne hsc (by rw [hUB]; exact hst)
  rw [hUB, hCQ] at hmut
  exact mutationAcyclic_of_mutateSeq (quiverOfGram_upper hG2).isAcyclic ks π' hmut

/-- **(Y) for the capped program.** For every integer upper unitriangular `U`, every beacon `ψ`,
every cap `E` and every window `mmax`: if the capped program returns `True`, then `Uᵀ - U` is
mutation-acyclic. -/
theorem adj_yes_capped {U : Mat n} (hU : IsUnitri U) (ψ : Fin n → ℝ) (E mmax : ℕ)
    (h : AdjReturnsCapped U ψ E mmax true) : MutationAcyclic (Uᵀ - U) :=
  adj_yes hU ψ mmax (adjReturns_of_capped_true h)

/-- (Y) in terms of the quiver: for a skew `B`, a capped `True` on `U(B, id)` is correct. -/
theorem adj_yes_capped_companion {B : Mat n} (hB : IsSkew B) (ψ : Fin n → ℝ) (E mmax : ℕ)
    (h : AdjReturnsCapped (companion B) ψ E mmax true) : MutationAcyclic B := by
  have := adj_yes_capped (companion_isUnitri B) ψ E mmax h
  rwa [transpose_sub_companion hB] at this

/-- On a quiver that is not mutation-acyclic, the capped program (which always halts) returns
`False`. -/
theorem adj_capped_false {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ}
    (hna : ¬ MutationAcyclic (Uᵀ - U)) (E mmax : ℕ) : AdjReturnsCapped U ψ E mmax false := by
  obtain ⟨b, hb⟩ := adj_capped_halts U ψ E mmax
  cases b
  · exact hb
  · exact absurd (adj_yes_capped hU ψ E mmax hb) hna

/-- On a quiver that is not mutation-acyclic, a halting run of the uncapped program returns
`False`. -/
theorem adj_returns_false {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ}
    (hna : ¬ MutationAcyclic (Uᵀ - U)) {mmax : ℕ} {b : Bool} (h : AdjReturns U ψ mmax b) :
    b = false := by
  cases b
  · rfl
  · exact absurd (adj_yes hU ψ mmax h) hna

end QuiverMutation.UserImpl
