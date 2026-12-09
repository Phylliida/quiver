import QuiverMutation.Surfaces2.HoleInv

/-!
# Closing a one-segment boundary component (SURF2, engine E3')

If `s` is a boundary segment whose triangle `(s, σ s, σ² s)` has two glued sides that are not glued to each other
(`HData G s`), deleting the triangle and gluing `α (σ s)` to `α (σ² s)` gives a gluing `K = removeH hH` with
`insC K (α (σ s)) ≅ G` (`removeIso`).  The end of the insertion dart is a puncture of `K` (`endPunct`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Data of a boundary segment ready for closing. -/
structure HData (G : Gluing D) (s : D) : Prop where
  hs : G.α s = s
  h1 : G.α (G.σ s) ≠ G.σ s
  h2 : G.α (G.σ (G.σ s)) ≠ G.σ (G.σ s)
  h12 : G.α (G.σ s) ≠ G.σ (G.σ s)

/-- The three darts of the triangle, in the order of `insC`. -/
def hThree (G : Gluing D) (s : D) : Fin 3 → D := ![s, G.σ s, G.σ (G.σ s)]

/-- The set of the three darts. -/
def hSet (G : Gluing D) (s : D) : Finset D := Finset.univ.image (G.hThree s)

lemma hThree_injective (G : Gluing D) (s : D) : Function.Injective (G.hThree s) := by
  have t1 := G.σne s; have t2 := G.σσ_ne s; have t3 := G.σ_ne_σσ s
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | (simp only [hThree] at hab; first | exact absurd hab t1 | exact absurd hab t2 | exact absurd hab t3 | exact absurd hab.symm t1 | exact absurd hab.symm t2 | exact absurd hab.symm t3)

lemma mem_hSet (G : Gluing D) (s : D) {d : D} : d ∈ G.hSet s ↔ ∃ i, G.hThree s i = d := by simp [hSet]

lemma mem_hSet' (G : Gluing D) (s : D) {d : D} : d ∈ G.hSet s ↔ d = s ∨ d = G.σ s ∨ d = G.σ (G.σ s) := by
  rw [mem_hSet]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [hThree]
  · rintro (h | h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩

lemma card_hSet (G : Gluing D) (s : D) : (G.hSet s).card = 3 := by
  unfold hSet
  rw [Finset.card_image_of_injective _ (G.hThree_injective s)]
  simp

lemma σ_not_mem_hSet (G : Gluing D) (s : D) {d : D} (hd : d ∉ G.hSet s) : G.σ d ∉ G.hSet s := by
  rw [mem_hSet'] at hd ⊢
  intro h
  apply hd
  rcases h with h | h | h
  · right; right; rw [← h, G.σ3]
  · left; exact G.σ_injective h
  · right; left; exact G.σ_injective h

namespace HData

variable {G : Gluing D} {s : D} (hH : HData G s)
include hH

lemma a1_not_mem : G.α (G.σ s) ∉ G.hSet s := by
  rw [mem_hSet']
  rintro (h | h | h)
  · exact G.σne s ((G.α2 _).symm.trans ((congrArg G.α h).trans hH.hs))
  · exact hH.h1 h
  · exact hH.h12 h

lemma a2_not_mem : G.α (G.σ (G.σ s)) ∉ G.hSet s := by
  rw [mem_hSet']
  rintro (h | h | h)
  · exact G.σσ_ne s ((G.α2 _).symm.trans ((congrArg G.α h).trans hH.hs))
  · exact hH.h12 ((congrArg G.α h).symm.trans (G.α2 _))
  · exact hH.h2 h

lemma a1_ne_a2 : G.α (G.σ s) ≠ G.α (G.σ (G.σ s)) := fun h => G.σ_ne_σσ s (G.α_injective h)

lemma alpha_mem {d : D} (hd : d ∉ G.hSet s) (h : G.α d ∈ G.hSet s) :
    d = G.α (G.σ s) ∨ d = G.α (G.σ (G.σ s)) := by
  rw [mem_hSet'] at h
  rcases h with h | h | h
  · exact absurd (by rw [← G.α2 d, h, hH.hs]) (show d ≠ s from fun e => hd ((G.mem_hSet' s).mpr (Or.inl e)))
  · left; rw [← h, G.α2]
  · right; rw [← h, G.α2]

lemma bdry_not_mem {b : D} (hb : G.α b = b) (hbs : b ≠ s) : b ∉ G.hSet s := by
  rw [mem_hSet']
  rintro (h | h | h)
  · exact hbs h
  · exact hH.h1 (h ▸ hb)
  · exact hH.h2 (h ▸ hb)

end HData

/-- The gluing map of the removal. -/
def hrα {G : Gluing D} {s : D} (hH : HData G s) (d : {d : D // d ∉ G.hSet s}) : {d : D // d ∉ G.hSet s} :=
  if h1 : d.1 = G.α (G.σ s) then ⟨_, hH.a2_not_mem⟩
  else if h2 : d.1 = G.α (G.σ (G.σ s)) then ⟨_, hH.a1_not_mem⟩
  else ⟨G.α d.1, fun h => (hH.alpha_mem d.2 h).elim h1 h2⟩

lemma hrα_a1 {G : Gluing D} {s : D} (hH : HData G s) {d : {d : D // d ∉ G.hSet s}}
    (h : d.1 = G.α (G.σ s)) : hrα hH d = ⟨_, hH.a2_not_mem⟩ := by
  unfold hrα; rw [dif_pos h]

lemma hrα_a2 {G : Gluing D} {s : D} (hH : HData G s) {d : {d : D // d ∉ G.hSet s}}
    (h : d.1 = G.α (G.σ (G.σ s))) : hrα hH d = ⟨_, hH.a1_not_mem⟩ := by
  unfold hrα; rw [dif_neg (by rw [h]; exact Ne.symm hH.a1_ne_a2), dif_pos h]

lemma hrα_of {G : Gluing D} {s : D} (hH : HData G s) {d : {d : D // d ∉ G.hSet s}}
    (h1 : d.1 ≠ G.α (G.σ s)) (h2 : d.1 ≠ G.α (G.σ (G.σ s))) : (hrα hH d).1 = G.α d.1 := by
  unfold hrα; rw [dif_neg h1, dif_neg h2]

/-- Closing the one-segment boundary component: the triangle of `s` is deleted and `α (σ s) ~ α (σ² s)`. -/
def removeH {G : Gluing D} {s : D} (hH : HData G s) : Gluing {d : D // d ∉ G.hSet s} where
  σ := fun d => ⟨G.σ d.1, G.σ_not_mem_hSet s d.2⟩
  α := hrα hH
  σ3 := fun d => Subtype.ext (G.σ3 d.1)
  σne := fun d h => G.σne d.1 (congrArg Subtype.val h)
  α2 := by
    intro d
    by_cases h1 : d.1 = G.α (G.σ s)
    · rw [hrα_a1 hH h1, hrα_a2 hH rfl]; exact Subtype.ext h1.symm
    by_cases h2 : d.1 = G.α (G.σ (G.σ s))
    · rw [hrα_a2 hH h2, hrα_a1 hH rfl]; exact Subtype.ext h2.symm
    · apply Subtype.ext
      have n1 : G.α d.1 ≠ G.α (G.σ s) := fun h =>
        d.2 ((G.mem_hSet' s).mpr (Or.inr (Or.inl (G.α_injective h))))
      have n2 : G.α d.1 ≠ G.α (G.σ (G.σ s)) := fun h =>
        d.2 ((G.mem_hSet' s).mpr (Or.inr (Or.inr (G.α_injective h))))
      have e1 := hrα_of hH h1 h2
      have e2 := hrα_of hH (d := hrα hH d) (by rw [e1]; exact n1) (by rw [e1]; exact n2)
      rw [e2, e1, G.α2]

namespace HData

variable {G : Gluing D} {s : D} (hH : HData G s)
include hH

/-- The insertion dart of the removal. -/
def wH : {d : D // d ∉ G.hSet s} := ⟨_, hH.a1_not_mem⟩

lemma removeH_α_wH : (removeH hH).α hH.wH = ⟨_, hH.a2_not_mem⟩ := hrα_a1 hH rfl

lemma wH_glued : (removeH hH).α hH.wH ≠ hH.wH := by
  rw [hH.removeH_α_wH]
  exact fun h => hH.a1_ne_a2 (congrArg Subtype.val h).symm

lemma removeH_α_of {d : {d : D // d ∉ G.hSet s}} (h1 : d.1 ≠ G.α (G.σ s))
    (h2 : d.1 ≠ G.α (G.σ (G.σ s))) : ((removeH hH).α d).1 = G.α d.1 := hrα_of hH h1 h2

lemma removeH_bdry_iff (d : {d : D // d ∉ G.hSet s}) : (removeH hH).α d = d ↔ G.α d.1 = d.1 := by
  by_cases h1 : d.1 = G.α (G.σ s)
  · have e : (removeH hH).α d = ⟨_, hH.a2_not_mem⟩ := hrα_a1 hH h1
    rw [e]
    constructor
    · intro h; exact absurd (h1.symm.trans (congrArg Subtype.val h).symm) hH.a1_ne_a2
    · intro h
      exfalso
      rw [h1, G.α2] at h
      exact hH.h1 h.symm
  by_cases h2 : d.1 = G.α (G.σ (G.σ s))
  · have e : (removeH hH).α d = ⟨_, hH.a1_not_mem⟩ := hrα_a2 hH h2
    rw [e]
    constructor
    · intro h; exact absurd (h2.symm.trans (congrArg Subtype.val h).symm) (Ne.symm hH.a1_ne_a2)
    · intro h
      exfalso
      rw [h2, G.α2] at h
      exact hH.h2 h.symm
  · constructor
    · intro h; rw [← hH.removeH_α_of h1 h2, h]
    · intro h; exact Subtype.ext ((hH.removeH_α_of h1 h2).trans h)

/-- The map from the insertion into the removal back to `G`. -/
def removeMap : {d : D // d ∉ G.hSet s} ⊕ Fin 3 → D := Sum.elim Subtype.val (G.hThree s)

lemma removeMap_bijective : Function.Bijective (removeMap (G := G) (s := s)) := by
  refine ⟨?_, ?_⟩
  · rintro (a | i) (b | j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd ((G.mem_hSet s).mpr ⟨j, h.symm⟩) a.2
    · exact absurd ((G.mem_hSet s).mpr ⟨i, h⟩) b.2
    · exact congrArg Sum.inr (G.hThree_injective s h)
  · intro d
    by_cases hd : d ∈ G.hSet s
    · obtain ⟨i, hi⟩ := (G.mem_hSet s).mp hd
      exact ⟨Sum.inr i, hi⟩
    · exact ⟨Sum.inl ⟨d, hd⟩, rfl⟩

/-- **Removal**: `G` is the insertion of a holed triangle into the removal. -/
noncomputable def removeIso : Iso ((removeH hH).insC hH.wH hH.wH_glued) G where
  toEquiv := Equiv.ofBijective _ hH.removeMap_bijective
  map_σ := by
    rintro (d | i)
    · rfl
    · show G.hThree s (hσ i) = G.σ (G.hThree s i)
      fin_cases i <;> simp [hThree, hσ, G.σ3]
  map_α := by
    rintro (d | i)
    · show removeMap ((removeH hH).hαO hH.wH d) = G.α d.1
      unfold hαO
      by_cases h1 : d = hH.wH
      · rw [if_pos h1]
        show G.σ s = G.α d.1
        rw [h1]; exact (G.α2 _).symm
      · rw [if_neg h1]
        by_cases h2 : d = (removeH hH).α hH.wH
        · rw [if_pos h2]
          show G.σ (G.σ s) = G.α d.1
          rw [h2, hH.removeH_α_wH]; exact (G.α2 _).symm
        · rw [if_neg h2]
          show ((removeH hH).α d).1 = G.α d.1
          apply hH.removeH_α_of
          · exact fun h => h1 (Subtype.ext h)
          · exact fun h => h2 (by rw [hH.removeH_α_wH]; exact Subtype.ext h)
    · show removeMap ((removeH hH).hαN hH.wH i) = G.α (G.hThree s i)
      fin_cases i
      · show s = G.α s; rw [hH.hs]
      · rfl
      · show ((removeH hH).α hH.wH).1 = _
        rw [hH.removeH_α_wH]; rfl

lemma removeIso_inl (d : {d : D // d ∉ G.hSet s}) : hH.removeIso.toEquiv (Sum.inl d) = d.1 := rfl
lemma removeIso_inr0 : hH.removeIso.toEquiv (Sum.inr 0) = s := rfl

end HData

end Gluing

end QuiverMutation.Surfaces
