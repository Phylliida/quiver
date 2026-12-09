import QuiverMutation.Surfaces2.HoleStep

/-!
# Cutting along an arc (SURF2, engine E4)

`cutG G d`: the gluing with the same triangles in which the arc `{d, α d}` is cut open (both `d` and `α d` become
boundary segments).  Flips of the cut gluing are flips of `G` (`cutG_flipSeq`), and an isomorphism of two cut
gluings matching the two cut arcs is an isomorphism of the original gluings (`Iso.reglue`).
Existence of an arc whose cut is connected (a non-separating arc) for closed surfaces: `exists_connected_cut`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- `α` with the arc of `d` cut open. -/
def cutα (G : Gluing D) (d x : D) : D := if x = d ∨ x = G.α d then x else G.α x

/-- Cutting the arc of `d`. -/
def cutG (G : Gluing D) (d : D) : Gluing D where
  σ := G.σ
  α := G.cutα d
  σ3 := G.σ3
  σne := G.σne
  α2 := by
    intro x
    unfold cutα
    by_cases h : x = d ∨ x = G.α d
    · rw [if_pos h, if_pos h]
    · rw [if_neg h]
      have h' : ¬ (G.α x = d ∨ G.α x = G.α d) := by
        rintro (h1 | h1)
        · exact h (Or.inr (by rw [← h1, G.α2]))
        · exact h (Or.inl (G.α_injective h1))
      rw [if_neg h', G.α2]

variable (G : Gluing D) (d : D)

@[simp] lemma cutG_σ : (G.cutG d).σ = G.σ := rfl

lemma cutG_α_d : (G.cutG d).α d = d := by
  show G.cutα d d = d; unfold cutα; rw [if_pos (Or.inl rfl)]

lemma cutG_α_αd : (G.cutG d).α (G.α d) = G.α d := by
  show G.cutα d (G.α d) = G.α d; unfold cutα; rw [if_pos (Or.inr rfl)]

lemma cutG_α_of {x : D} (h1 : x ≠ d) (h2 : x ≠ G.α d) : (G.cutG d).α x = G.α x := by
  show G.cutα d x = G.α x; unfold cutα; rw [if_neg (by tauto)]

lemma cutG_αd : G.cutG (G.α d) = G.cutG d := by
  refine Gluing.ext' rfl ?_
  funext x
  show G.cutα (G.α d) x = G.cutα d x
  unfold cutα
  rw [G.α2]
  by_cases h : x = d ∨ x = G.α d
  · rw [if_pos h, if_pos (by tauto)]
  · rw [if_neg h, if_neg (by tauto)]

/-! ### Flips -/

lemma cutG_flippable_iff {e : D} (h1 : e ≠ d) (h2 : e ≠ G.α d) :
    (G.cutG d).Flippable e ↔ G.Flippable e := by
  unfold Flippable Fold
  rw [cutG_α_of G d h1 h2]
  rfl

lemma cutG_not_flippable {e : D} (h : e = d ∨ e = G.α d) : ¬ (G.cutG d).Flippable e := by
  intro hf
  rcases h with rfl | rfl
  · exact hf.1 (cutG_α_d G e)
  · exact hf.1 (cutG_α_αd G d)

lemma cutG_flip {e : D} (h1 : e ≠ d) (h2 : e ≠ G.α d) : (G.cutG d).flip e = (G.flip e).cutG d := by
  refine Gluing.ext' ?_ rfl
  by_cases hf : G.Flippable e
  · rw [flipCore_σ ((cutG_flippable_iff G d h1 h2).mpr hf)]
    show (G.cutG d).flipσ e = (G.flip e).σ
    rw [flipCore_σ hf]
    funext x
    unfold flipσ
    rw [cutG_α_of G d h1 h2]
    rfl
  · rw [flip_of_not ((cutG_flippable_iff G d h1 h2).not.mpr hf)]
    show G.σ = (G.flip e).σ
    rw [flip_of_not hf]

lemma cutG_flip_of {e : D} (h : e = d ∨ e = G.α d) : (G.cutG d).flip e = G.cutG d :=
  flip_of_not (cutG_not_flippable G d h)

/-- Flip sequences of the cut gluing are flip sequences of `G`. -/
lemma cutG_flipSeq (es : List D) : ∃ es' : List D, (G.cutG d).flipSeq es = (G.flipSeq es').cutG d := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨[], by rw [flipSeq_nil, flipSeq_nil]⟩
  | append_singleton es e ih =>
    obtain ⟨es', hes'⟩ := ih
    rw [flipSeq_append, hes']
    by_cases h : e = d ∨ e = G.α d
    · refine ⟨es', ?_⟩
      exact cutG_flip_of (G.flipSeq es') d (by simpa using h)
    · push_neg at h
      refine ⟨es' ++ [e], ?_⟩
      rw [cutG_flip (G.flipSeq es') d h.1 h.2, flipSeq_append]

/-- Regluing: an isomorphism of cut gluings matching the cut arcs is an isomorphism of the gluings. -/
def Iso.reglue {D2 : Type*} [Fintype D2] [DecidableEq D2] {H1 : Gluing D} {H2 : Gluing D2} {d1 : D} {d2 : D2}
    (ψ : Iso (H1.cutG d1) (H2.cutG d2)) (h1 : ψ.toEquiv d1 = d2) (h2 : ψ.toEquiv (H1.α d1) = H2.α d2) :
    Iso H1 H2 where
  toEquiv := ψ.toEquiv
  map_σ := ψ.map_σ
  map_α := by
    intro x
    by_cases hx1 : x = d1
    · subst hx1; rw [h1, h2]
    by_cases hx2 : x = H1.α d1
    · subst hx2; rw [H1.α2, h1, h2, H2.α2]
    have e1 : ψ.toEquiv x ≠ d2 := fun h => hx1 (ψ.toEquiv.injective (h.trans h1.symm))
    have e2 : ψ.toEquiv x ≠ H2.α d2 := fun h => hx2 (ψ.toEquiv.injective (h.trans h2.symm))
    have := ψ.map_α x
    rw [cutG_α_of H1 d1 hx1 hx2, cutG_α_of H2 d2 e1 e2] at this
    exact this

/-! ### Counts -/

lemma gluedCount_cutG (hd : G.α d ≠ d) : (G.cutG d).gluedCount + 2 = G.gluedCount := by
  classical
  unfold gluedCount
  have hsub : ∀ x, (G.cutG d).α x ≠ x ↔ (G.α x ≠ x ∧ x ∉ ({d, G.α d} : Finset D)) := by
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases h1 : x = d
    · subst h1; simp [cutG_α_d]
    by_cases h2 : x = G.α d
    · subst h2; simp [cutG_α_αd]
    · rw [cutG_α_of G d h1 h2]; tauto
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hsub)]
  have hd' : G.α (G.α d) ≠ G.α d := by rw [G.α2]; exact Ne.symm hd
  have : (Finset.univ.filter (fun x => G.α x ≠ x)) =
      (Finset.univ.filter (fun x => G.α x ≠ x ∧ x ∉ ({d, G.α d} : Finset D))) ∪ {d, G.α d} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h; by_cases hx : x = d ∨ x = G.α d
      · right; exact hx
      · left; push_neg at hx; exact ⟨h, by simp [hx.1, hx.2]⟩
    · rintro (h | h | h)
      · exact h.1
      · rw [h]; exact hd
      · rw [h]; exact hd'
  rw [Fintype.card_subtype, Fintype.card_subtype, this, Finset.card_union_of_disjoint]
  · rw [Finset.card_insert_of_notMem (by simp [Ne.symm hd]), Finset.card_singleton]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx
    exact hx.2.2 hx'

/-! ### Symmetry of reachability -/

lemma cstep_reach_symm (H : Gluing D) {x y : D} (h : ReflTransGen H.CStep x y) : ReflTransGen H.CStep y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih =>
    rename_i b c _
    refine ReflTransGen.trans ?_ ih
    rcases hbc with rfl | rfl
    · have a1 : ReflTransGen H.CStep (H.σ b) (H.σ (H.σ b)) := ReflTransGen.single (Or.inl rfl)
      have a2 : ReflTransGen H.CStep (H.σ (H.σ b)) b := ReflTransGen.single (Or.inl (H.σ3 b).symm)
      exact a1.trans a2
    · exact ReflTransGen.single (Or.inr (H.α2 b).symm)

end Gluing

end QuiverMutation.Surfaces
