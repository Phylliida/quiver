import QuiverMutation.Seven.Words
import QuiverMutation.Seven.Cartan

/-! # Necessary single-diagram conditions for the affine class

The `Forbidden` predicate is local, expressed by induced paths, untouched
entries and injective vertex maps. There is no mutation search in that
predicate. Its negative certificate is a finite word on each instance. -/
namespace QuiverMutation.Seven
open Patterns FiniteType
variable {n : ℕ} {B M S : Mat n}

/-- The quiver cases of the excluded induced patterns, for all lengths.
No PSD, connectivity or rank promise is needed to rule them out. -/
theorem Patterns.Forbidden.outside (g : Forbidden B) (sk : IsSkew B) : Outside B := by
  rcases g with ⟨h,s,t,sub⟩|sub
  · have c := checked h s t
    exact (bad h s t).stretch c.2.2.2.1 c.1 sk sub
  · exact twin_bad.stretch (by decide) (by decide +kernel) sk sub

/-- Exclusions hold in every mutant, even when the companion witnesses
are specified only by existential quantifiers. -/
theorem Everywhere.avoid (e : Everywhere B) (sk : IsSkew B) (eq : MutEquiv B M) :
    ¬ Forbidden M := fun g => g.outside (skew_of_class sk eq) (e.of_equiv eq)

/-- The *single-input* predicate, not the assumption in 3.3. -/
def LocalAffine (B : Mat n) : Prop :=
  (∃ S : Mat n, Admissible S B ∧ (∀ i j, S i j = S j i) ∧ IsPSD S ∧ corank S = 1) ∧
    ¬ Forbidden B

lemma LocalAffine.thin (h : LocalAffine B) : ∃ S, Thin B S ∧ ¬ PosDef S := by
  obtain ⟨⟨S,a,s,p,k⟩,_⟩ := h
  obtain ⟨r,np⟩ := (corank_one_iff s p).mp k
  exact ⟨S,⟨a,s,p,r⟩,np⟩

/-- Seven 3.1, forward direction for nonempty connected skew quivers. -/
theorem theorem_3_1_forward (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n)
    (aff : AffineClass B) : LocalAffine B :=
  ⟨(theorem_3_3 sk co hn).mp aff B ⟨[],1,rfl⟩,
    ((affine_iff_everywhere sk co hn).mp aff).1.avoid sk ⟨[],1,rfl⟩⟩

/-- The reverse implication for acyclic inputs follows by switching to
Cartan and uses no exclusions. -/
theorem affine_of_acyclic_signing (sk : IsSkew B) (co : IsConnected B) (ac : IsAcyclic B)
    (a : Admissible S B) (s : ∀ i j, S i j = S j i) (p : IsPSD S) (k : corank S = 1) :
    AffineClass B := by
  have c := (cartan_admissible_iff sk).mpr ac
  have pc : IsPSD (cartan B) := by
    obtain ⟨e,_,eq⟩ := admissible_unique sk a c s (cartan_symm sk)
    intro x
    let y : Vec n := fun i => e i * x i
    have z : bil (cartan B) x x = bil S y y := by
      rw [bil_eq_sum,bil_eq_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [eq];dsimp [y];ring
    rw [z];exact p y
  have np : ¬PosDef (cartan B) := fun t => ((corank_one_iff s p).mp k).2
    ((positive_iff_twoFinite sk a s).mpr ((positive_iff_twoFinite sk c (cartan_symm sk)).mp t))
  have aff := (AffClass.psd_not_posDef_iff sk co).mp ⟨pc,np⟩
  obtain ⟨σ,up⟩ := ac
  refine ⟨relabel σ B,isSkew_relabel sk _,up,?_,mutEquiv_relabel B σ⟩
  obtain ⟨Y,v,π,e⟩ := aff
  refine ⟨Y,v,π.trans σ.symm,fun i j => ?_⟩
  simpa only [relabel_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using e i j

theorem theorem_3_1_acyclic (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n)
    (ac : IsAcyclic B) : AffineClass B ↔ LocalAffine B := by
  refine ⟨theorem_3_1_forward sk co hn,?_⟩
  rintro ⟨⟨S,a,s,p,k⟩,_⟩
  exact affine_of_acyclic_signing sk co ac a s p k
end QuiverMutation.Seven
