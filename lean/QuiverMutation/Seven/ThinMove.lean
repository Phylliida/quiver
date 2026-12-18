import QuiverMutation.Seven.Transport
import QuiverMutation.Seven.Minimal

/-! # Mutation preserves the corank and all non-pivot support coordinates

These statements need no admissibility promise at the target. -/
namespace QuiverMutation.Seven
open FiniteType
open scoped Matrix
variable {n : ℕ} {S B : Mat n} {k v : Fin n}

lemma jF_off (S B : Mat n) (x : Vec n) (ne : v ≠ k) : (jF S B k *ᵥ x) v = x v := by
  simp [Matrix.mulVec,dotProduct,jF,ne,ite_mul]

lemma jF_on (S B : Mat n) (x : Vec n) (k) :
    (jF S B k *ᵥ x) k = -x k - ∑ i, (if B k i < 0 then S k i else 0) * x i := by
  simp [Matrix.mulVec,dotProduct,jF,sub_mul,Finset.sum_sub_distrib,ite_mul]

lemma jF_square (S : Mat n) (x : Vec n) (sk : IsSkew B) (k) :
    jF S B k *ᵥ jF S B k *ᵥ x = x := by
  funext v
  by_cases e : v = k
  · subst v
    have core : ∑ i, (if B k i < 0 then S k i else 0) * (jF S B k *ᵥ x) i =
        ∑ i, (if B k i < 0 then S k i else 0) * x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i = k
      · subst i; have := sk k k;rw [if_neg (by omega),zero_mul,zero_mul]
      rw [jF_off _ _ _ h]
    rw [jF_on,core,jF_on];ring
  rw [jF_off _ _ _ e,jF_off _ _ _ e]

lemma radAt_compMut_iff (sk : IsSkew B) (ne : v ≠ k) : RadAt (compMut S B k) v ↔ RadAt S v := by
  have nz (x : Vec n) (h : x ≠ 0) : jF S B k *ᵥ x ≠ 0 := fun e =>
    h (jF_mulVec_eq_zero (by have := sk k k;omega) e)
  constructor
  · intro r x h q
    have nk := r _ (nz x h) (by rw [bil_compMut,jF_square _ _ sk];exact q)
    rwa [jF_off _ _ _ ne] at nk
  · intro r x h q;rw [bil_compMut] at q
    have nk := r _ (nz x h) q; rwa [jF_off _ _ _ ne] at nk

/-- A PSD form of corank one and nonzero diagonal has a support coordinate
other than any prescribed vertex. -/
lemma other_support (sy : ∀ i j, S i j = S j i) (diag : ∀ i, S i i = 2)
    (ps : IsPSD S) (one : corank S = 1) (k) : ∃ v, v ≠ k ∧ RadAt S v := by
  obtain ⟨⟨v,h⟩,np⟩ := (corank_one_iff sy ps).mp one
  obtain ⟨x,nx,q⟩ := AffClass.exists_isotropic ps np
  by_contra! bad
  have z (j) (ne : j ≠ k) : x j = 0 := by
    by_contra e; exact bad j ne (h.transfer sy ps q e)
  have zero := congrFun (ker_of_isotropic sy ps q) k
  change ∑ j, S k j * x j = 0 at zero
  rw [Finset.sum_eq_single k,diag] at zero
  · apply nx;funext i;by_cases e : i = k
    · subst i;simp;omega
    exact z _ e
  · intro j _ ne;rw [z j ne,mul_zero]
  · simp

lemma compMut_psd (ps : IsPSD S) (B : Mat n) (k) : IsPSD (compMut S B k) := by
  intro x; rw [bil_compMut];exact ps _

theorem compMut_one (sk : IsSkew B) (sy : ∀ i j, S i j = S j i) (diag : ∀ i, S i i = 2)
    (ps : IsPSD S) (one : corank S = 1) (k) : corank (compMut S B k) = 1 := by
  obtain ⟨v,ne,h⟩ := other_support sy diag ps one k
  apply (corank_one_iff (compMut_symm sy _) (compMut_psd ps _ _)).mpr
  refine ⟨⟨v,(radAt_compMut_iff sk ne).mpr h⟩,?_⟩
  intro t
  apply ((corank_one_iff sy ps).mp one).2
  intro x nx
  have m := t (jF S B k *ᵥ x) (fun e => nx (jF_mulVec_eq_zero (by have := sk k k;omega) e))
  rwa [bil_compMut,jF_square _ _ sk] at m

/-- All parts of the signed corank-one hypothesis except the longer-cycle
condition are available a priori at the mutant. -/
theorem transport_one (sk : IsSkew B) (ad : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (ps : IsPSD S) (one : corank S = 1) (k) :
    IsQuasiCartanCompanion (compMut S B k) (mutate k B) ∧
    IsPSD (compMut S B k) ∧ corank (compMut S B k) = 1 :=
  ⟨compMut_quasi sk ad sy k,compMut_psd ps _ _,compMut_one sk sy ad.1 ps one k⟩
end QuiverMutation.Seven
