import QuiverMutation.Ren.QuiverN
import QuiverMutation.NormRoute.PairN3
import QuiverMutation.WordProblem.Main

/-!
# A universal finitely presented group's equality relation on 38-vertex quivers

`universal_pairs38` gives a single primitive recursive mapping from two-generator words
preserving *and reflecting* equality in a universal finitely presented group. Every image
quiver, not just the one encoding the identity, has a many-one complete mutation class.
-/

namespace NormRoute
open QuiverMutation Tang Ren.SmallPresentationStatements

private theorem wp_complete {n r : ℕ} {P : FP n r} (hP : IsUniversal P.Group)
    (A : ℕ → Prop) (hA : REPred A) :
    ∃ f : ℕ → Word n, Computable f ∧ ∀ i, A i ↔ P.wordProblem (f i) := by
  obtain ⟨k, rels, h⟩ := WordProblem.novikovBoone
  let Q : FP k rels.length := ⟨rels.get⟩
  have he : Q.relSet = {g | ∃ w ∈ rels, FreeGroup.mk w = g} := by
    ext g
    change (∃ j, FreeGroup.mk (rels.get j) = g) ↔ ∃ w ∈ rels, FreeGroup.mk w = g
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, List.get_mem _ _, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hw
      exact ⟨j, rfl⟩
  obtain ⟨e, he'⟩ := hP _ _ Q
  obtain ⟨σ, hσ, hmap⟩ := FP.wordProblem_reduction_of_injective e he'
  obtain ⟨f, hf, hiff⟩ := h A hA
  refine ⟨σ ∘ f, hσ.comp hf, fun i => ?_⟩
  rw [Function.comp_apply, hmap, hiff, FP.wordProblem, PresentedGroup.mk_eq_one_iff, he]
  rfl

private theorem complete_at {n r N : ℕ} {P : FP n r} (hP : IsUniversal P.Group)
    (F : Word n → Mat N) (hF : Primrec F)
    (hE : ∀ u v, MutEquiv (F u) (F v) ↔ P.wordProblem (invA u ++ v))
    (u : Word n) (A : ℕ → Prop) (hA : REPred A) : ManyOneReducible A (MutEquiv (F u)) := by
  obtain ⟨f, hf, hiff⟩ := wp_complete hP A hA
  refine ⟨fun i => F (u ++ f i), hF.to_comp.comp (Computable.list_append.comp (Computable.const u) hf),
    fun i => ?_⟩
  show A i ↔ MutEquiv (F u) (F (u ++ f i))
  rw [hE, hiff, FP.wordProblem, FP.wordProblem, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_invA,
    inv_mul_cancel_left]

private theorem at_size {n r N : ℕ} {P : FP n r} (hP : IsUniversal P.Group)
    (hN : N = 38) (F : Word n → Mat N) (hF : Primrec F) (hsk : ∀ u, IsSkew (F u))
    (hE : ∀ u v, MutEquiv (F u) (F v) ↔ P.wordProblem (invA u ++ v)) :
    ∃ f : Word n → Mat 38, Primrec f ∧ (∀ u, IsSkew (f u)) ∧
      (∀ u v, MutEquiv (f u) (f v) ↔ PresentedGroup.mk P.relSet (FreeGroup.mk u) =
        PresentedGroup.mk P.relSet (FreeGroup.mk v)) ∧
      ∀ u, REPred (MutEquiv (f u)) ∧ ∀ A : ℕ → Prop, REPred A → ManyOneReducible A (MutEquiv (f u)) := by
  subst N
  refine ⟨F, hF, hsk, fun u v => ?_, fun u => ⟨rePred_mutEquiv _, complete_at hP F hF hE u⟩⟩
  rw [hE, FP.wordProblem, ← FreeGroup.mul_mk, mk_invA, map_mul, map_inv, inv_mul_eq_one]

/-- **38 vertices** suffice to represent word equality in a universal group, with
many-one complete ambient mutation class at every representative. -/
theorem universal_pairs38 :
    ∃ P : FP 2 3, IsUniversal P.Group ∧ ∃ f : Word 2 → Mat 38, Primrec f ∧ (∀ u, IsSkew (f u)) ∧
      (∀ u v, MutEquiv (f u) (f v) ↔ PresentedGroup.mk P.relSet (FreeGroup.mk u) =
        PresentedGroup.mk P.relSet (FreeGroup.mk v)) ∧
      ∀ u, REPred (MutEquiv (f u)) ∧ ∀ A : ℕ → Prop, REPred A → ManyOneReducible A (MutEquiv (f u)) := by
  obtain ⟨P, hP, _⟩ := exists_two_three_universal_with_abelianization_Z
  let R := renRelsOfFP P
  have hlen : R.length = 3 := renRelsOfFP_length P
  have hodd : Odd R.length := by rw [hlen]; decide
  have hN : NSC3of (GN R ξRen).length = 38 := by rw [NSC3of_GN, hlen]
  refine ⟨P, hP, at_size hP hN (tgtN3 R ξRen) (primrec_tgtN3 R ξRen)
    (fun u => quiverOfSC3E_skew _ (frameHyp_vN R ξRen) (admE_EN R ξRen) _) (fun u v => ?_)⟩
  exact (tgtN3_pair_iff R ξRen winHyp_renN hRenN_reduced hodd u v).trans
    (ren_wordProblem_iff_isTrivial P _).symm

end NormRoute

#print axioms NormRoute.universal_pairs38
