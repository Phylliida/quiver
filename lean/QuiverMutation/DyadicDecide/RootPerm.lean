import QuiverMutation.DyadicDecide.Beacon

/-!
# Real roots under a relabelling of the Cartan matrix (DYAD2)
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

lemma simple_comp (σ : Equiv.Perm (Fin n)) (i : Fin n) : (simple i) ∘ σ = simple (σ.symm i) := by
  funext a
  simp only [Function.comp_apply, simple, Pi.single_apply]
  congr 1
  exact propext ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩

lemma reflMat_comp (S : Mat n) (σ : Equiv.Perm (Fin n)) (i : Fin n) (v : Vec n) :
    (reflMat S (simple i) *ᵥ v) ∘ σ = reflMat (S.submatrix σ σ) (simple (σ.symm i)) *ᵥ (v ∘ σ) := by
  funext a
  simp only [Function.comp_apply, reflMat, sub_mulVec, one_mulVec, Pi.sub_apply]
  congr 1
  simp only [mulVec, vecMulVec, dotProduct, vecMul, of_apply, simple, Pi.single_apply, submatrix_apply]
  have h1 : ∀ x : Fin n, (∑ y, (if y = i then (1 : ℤ) else 0) * S y x) = S i x := fun x => by simp
  have h2 : ∀ x : Fin n, (∑ y, (if y = σ.symm i then (1 : ℤ) else 0) * S (σ y) (σ x)) = S i (σ x) := fun x => by
    simp
  simp only [h1, h2]
  rw [show (∑ x, ((if σ a = i then (1 : ℤ) else 0) * S i x) * v x) =
      (if σ a = i then (1 : ℤ) else 0) * ∑ x, S i x * v x by rw [Finset.mul_sum]; congr 1; funext x; ring]
  have hs : (∑ x, S i (σ x) * v (σ x)) = ∑ x, S i x * v x := Equiv.sum_comp σ (fun x => S i x * v x)
  simp only [Function.comp_apply, mul_assoc, ← Finset.mul_sum, hs]
  congr 1
  simp only [Equiv.eq_symm_apply]

/-- **Real roots of a relabelled form.** -/
lemma isRealRoot_submatrix {S : Mat n} (σ : Equiv.Perm (Fin n)) {v : Vec n} (h : IsRealRoot S v) :
    IsRealRoot (S.submatrix σ σ) (v ∘ σ) := by
  induction h with
  | simple i => rw [simple_comp]; exact IsRealRoot.simple _
  | reflect i _ ih => rw [reflMat_comp]; exact IsRealRoot.reflect _ ih

end QuiverMutation.Dyadic
