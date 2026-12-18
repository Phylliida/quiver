import QuiverMutation.Seven.Cartan
import QuiverMutation.CKFin.Main

/-! # The two uniqueness assertions in the Cartan description

The forest converse includes the Kronecker quiver (the simple graph
forgets edge multiplicities). On polygons we keep the orientation counts. -/
namespace QuiverMutation.Seven
open CKFin AffClass
variable {n : ℕ} {B Q M A S : Mat n}

lemma refl_abs (sk : IsSkew B) (h : Relation.ReflTransGen ReflStep B M) :
    IsSkew M ∧ ∀ i j, |M i j| = |B i j| := by
  induction h with
  | refl => exact ⟨sk,fun _ _ => rfl⟩
  | tail _ s ih =>
    obtain ⟨k,hk,rfl⟩ := s
    exact ⟨mutate_isSkew ih.1,fun i j => by
      rw [mutate_eq_flipAcross ih.1 hk,abs_flipAcross,ih.2]⟩

/-- Generalized Cartan companions of mutation-equivalent quivers agree
up to simultaneous permutation when the first is semipositive. -/
theorem cartan_unique (sk : IsSkew B) (h : MutEquiv B M)
    (a : Admissible A B) (sa : ∀ i j, i ≠ j → A i j ≤ 0) (ps : IsPSD A)
    (b : Admissible S M) (sb : ∀ i j, i ≠ j → S i j ≤ 0) :
    ∃ σ, relabel σ S = A := by
  rw [gcm_eq_cartan a sa] at ps ⊢
  rw [gcm_eq_cartan b sb]
  obtain ⟨σ,e⟩ := calderoKeller_psd sk
    ((cartan_admissible_iff sk).mp (gcm_eq_cartan a sa ▸ a))
    ((cartan_admissible_iff (skew_of_class sk h)).mp (gcm_eq_cartan b sb ▸ b)) h ps
  refine ⟨σ,?_⟩
  change (cartan M).submatrix σ σ = _
  rw [cartan_submatrix σ.injective]
  exact cartan_congr_abs (refl_abs sk e).2

/-- Conversely, the same Cartan matrix gives the same mutation class
on any forest, allowing arbitrary edge weights and relabellings. -/
theorem same_class_of_forest (sk : IsSkew B) (sm : IsSkew M)
    (a : Admissible (cartan B) B) (forest : (ugraph B).IsAcyclic)
    {σ} (eq : relabel σ (cartan M) = cartan B) : MutEquiv B M := by
  have abs (i j) : |relabel σ M i j| = |B i j| := by
    by_cases ne : i = j
    · subst j;have := sk i i;have := isSkew_relabel sm σ i i
      rw [show B i i = 0 by omega,show relabel σ M i i = 0 by omega]
    have e := congrFun (congrFun eq i) j
    simpa [cartan,ne,σ.injective.ne ne] using e
  exact mutEquiv_of_reflEquiv ⟨σ,bgp sk ((cartan_admissible_iff sk).mp a) forest
    (isSkew_relabel sm σ) abs⟩

/-- The only other underlying simple graph in connected PSD type is a polygon. -/
theorem polygon_of_not_forest (sk : IsSkew B) (conn : IsConnected B) (ps : IsPSD (cartan B))
    (nf : ¬(ugraph B).IsAcyclic) : ∃ p, IsCycleQ B p := by
  obtain ⟨hn,σ,s,e⟩ := cycle_of_not_forest sk conn ps nf
  exact ⟨_,hn,σ.symm,s,by rw [←e,relabel_symm],rfl⟩

/-- The additional invariant on polygons is the unordered pair of orientation counts. -/
theorem polygon_class_iff {p q : ℕ} (a : IsCycleQ B p) (b : IsCycleQ M q)
    (ac : IsAcyclic B) (mc : IsAcyclic M) : MutEquiv B M ↔ q = p ∨ q = n-p :=
  ⟨atilde_mutEquiv a b ac mc,fun h => mutEquiv_of_reflEquiv ((atilde_reflEquiv_iff a b ac mc).mpr h)⟩
end QuiverMutation.Seven
