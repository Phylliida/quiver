import QuiverMutation.Surfaces.PunctureInv

/-!
# Removing an enclosed puncture (SURF, milestone M5, engine E1)

If `q` is the corner of a puncture enclosed by a self-folded triangle (`α q = σ² q`), with loop `σ q` glued to the
side `r = α (σ q)` of a triangle `(r, u, v)` whose other sides `u, v` are arcs not glued to each other, then
removing the two triangles and gluing `α u` to `α v` gives a gluing `K` with `insP K (α v) ≅ G` (`removeIso`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Data of an enclosed puncture ready for removal. -/
structure PData (G : Gluing D) (q : D) : Prop where
  hq : G.α q = G.σ (G.σ q)
  hr : G.α (G.σ q) ≠ G.σ q
  hu : G.α (G.σ (G.α (G.σ q))) ≠ G.σ (G.α (G.σ q))
  hv : G.α (G.σ (G.σ (G.α (G.σ q)))) ≠ G.σ (G.σ (G.α (G.σ q)))
  huv : G.α (G.σ (G.α (G.σ q))) ≠ G.σ (G.σ (G.α (G.σ q)))

/-- The six darts of the punctured digon, in the order of `insP`. -/
def pSix (G : Gluing D) (q : D) : Fin 6 → D :=
  ![G.σ q, G.σ (G.σ q), q, G.σ (G.σ (G.α (G.σ q))), G.α (G.σ q), G.σ (G.α (G.σ q))]

/-- The set of the six darts. -/
def pSet (G : Gluing D) (q : D) : Finset D := Finset.univ.image (G.pSix q)

namespace PData

variable {G : Gluing D} {q : D} (hP : PData G q)
include hP

lemma r_ne : G.α (G.σ q) ≠ q ∧ G.α (G.σ q) ≠ G.σ q ∧ G.α (G.σ q) ≠ G.σ (G.σ q) := by
  have hq := hP.hq
  refine ⟨fun h => G.σ_ne_σσ q ?_, hP.hr, fun h => G.σne q ?_⟩
  · calc G.σ q = G.α (G.α (G.σ q)) := (G.α2 _).symm
      _ = G.α q := by rw [h]
      _ = G.σ (G.σ q) := hq
  · calc G.σ q = G.α (G.α (G.σ q)) := (G.α2 _).symm
      _ = G.α (G.σ (G.σ q)) := by rw [h]
      _ = q := by rw [← hq, G.α2]

lemma pSix_injective : Function.Injective (G.pSix q) := by
  obtain ⟨h0, h1, h2⟩ := hP.r_ne
  have c1 : G.σ (G.α (G.σ q)) ≠ q := fun h => h2 (by rw [← G.σ3 (G.α (G.σ q)), h])
  have c2 : G.σ (G.α (G.σ q)) ≠ G.σ q := fun h => h0 (G.σ_injective h)
  have c3 : G.σ (G.α (G.σ q)) ≠ G.σ (G.σ q) := fun h => h1 (G.σ_injective h)
  have c4 : G.σ (G.σ (G.α (G.σ q))) ≠ q := fun h => h1 (by rw [← G.σ3 (G.α (G.σ q)), h])
  have c5 : G.σ (G.σ (G.α (G.σ q))) ≠ G.σ q := fun h => c1 (G.σ_injective h)
  have c6 : G.σ (G.σ (G.α (G.σ q))) ≠ G.σ (G.σ q) := fun h => h0 (G.σ_injective (G.σ_injective h))
  have t1 := G.σne q; have t2 := G.σσ_ne q; have t3 := G.σ_ne_σσ q
  have s1 := G.σne (G.α (G.σ q)); have s2 := G.σσ_ne (G.α (G.σ q)); have s3 := G.σ_ne_σσ (G.α (G.σ q))
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | (simp only [pSix] at hab; first | exact absurd hab h0 | exact absurd hab h1 | exact absurd hab h2 | exact absurd hab c1 | exact absurd hab c2 | exact absurd hab c3 | exact absurd hab c4 | exact absurd hab c5 | exact absurd hab c6 | exact absurd hab t1 | exact absurd hab t2 | exact absurd hab t3 | exact absurd hab s1 | exact absurd hab s2 | exact absurd hab s3 | exact absurd hab.symm h0 | exact absurd hab.symm h1 | exact absurd hab.symm h2 | exact absurd hab.symm c1 | exact absurd hab.symm c2 | exact absurd hab.symm c3 | exact absurd hab.symm c4 | exact absurd hab.symm c5 | exact absurd hab.symm c6 | exact absurd hab.symm t1 | exact absurd hab.symm t2 | exact absurd hab.symm t3 | exact absurd hab.symm s1 | exact absurd hab.symm s2 | exact absurd hab.symm s3)

lemma mem_pSet {d : D} : d ∈ G.pSet q ↔ ∃ i, G.pSix q i = d := by simp [pSet]

lemma σ_not_mem {d : D} (hd : d ∉ G.pSet q) : G.σ d ∉ G.pSet q := by
  rw [hP.mem_pSet] at hd ⊢
  rintro ⟨i, hi⟩
  apply hd
  refine ⟨![2, 0, 1, 5, 3, 4] i, ?_⟩
  apply G.σ_injective
  rw [← hi]
  fin_cases i <;> simp [pSix, G.σ3]

lemma alpha_pSix (i : Fin 6) : G.α (G.pSix q i) = ![G.α (G.σ q), q, G.σ (G.σ q),
    G.α (G.σ (G.σ (G.α (G.σ q)))), G.σ q, G.α (G.σ (G.α (G.σ q)))] i := by
  have hq := hP.hq
  fin_cases i
  · rfl
  · show G.α (G.σ (G.σ q)) = q; rw [← hq, G.α2]
  · exact hq
  · rfl
  · exact G.α2 _
  · rfl

lemma alpha_mem {d : D} (hd : d ∉ G.pSet q) (h : G.α d ∈ G.pSet q) :
    d = G.α (G.σ (G.α (G.σ q))) ∨ d = G.α (G.σ (G.σ (G.α (G.σ q)))) := by
  obtain ⟨i, hi⟩ := hP.mem_pSet.mp h
  have hd' : d = G.α (G.pSix q i) := by rw [hi, G.α2]
  rw [hP.alpha_pSix] at hd'
  fin_cases i
  · exact absurd (hP.mem_pSet.mpr ⟨4, hd'.symm⟩) hd
  · exact absurd (hP.mem_pSet.mpr ⟨2, hd'.symm⟩) hd
  · exact absurd (hP.mem_pSet.mpr ⟨1, hd'.symm⟩) hd
  · exact Or.inr hd'
  · exact absurd (hP.mem_pSet.mpr ⟨0, hd'.symm⟩) hd
  · exact Or.inl hd'

lemma au_not_mem : G.α (G.σ (G.α (G.σ q))) ∉ G.pSet q := by
  intro h
  obtain ⟨i, hi⟩ := hP.mem_pSet.mp h
  have hu : G.pSix q 5 = G.α (G.pSix q i) := by rw [hi, G.α2]; rfl
  rw [hP.alpha_pSix] at hu
  have inj := hP.pSix_injective
  fin_cases i
  · exact absurd (@inj 5 4 hu) (by decide)
  · exact absurd (@inj 5 2 hu) (by decide)
  · exact absurd (@inj 5 1 hu) (by decide)
  · have hu' : G.σ (G.α (G.σ q)) = G.α (G.σ (G.σ (G.α (G.σ q)))) := hu
    exact hP.huv ((congrArg G.α hu').trans (G.α2 _))
  · exact absurd (@inj 5 0 hu) (by decide)
  · exact hP.hu hu.symm

lemma av_not_mem : G.α (G.σ (G.σ (G.α (G.σ q)))) ∉ G.pSet q := by
  intro h
  obtain ⟨i, hi⟩ := hP.mem_pSet.mp h
  have hv : G.pSix q 3 = G.α (G.pSix q i) := by rw [hi, G.α2]; rfl
  rw [hP.alpha_pSix] at hv
  have inj := hP.pSix_injective
  fin_cases i
  · exact absurd (@inj 3 4 hv) (by decide)
  · exact absurd (@inj 3 2 hv) (by decide)
  · exact absurd (@inj 3 1 hv) (by decide)
  · exact hP.hv hv.symm
  · exact absurd (@inj 3 0 hv) (by decide)
  · have hv' : G.σ (G.σ (G.α (G.σ q))) = G.α (G.σ (G.α (G.σ q))) := hv
    exact hP.huv hv'.symm

lemma au_ne_av : G.α (G.σ (G.α (G.σ q))) ≠ G.α (G.σ (G.σ (G.α (G.σ q)))) :=
  fun h => G.σ_ne_σσ _ (G.α_injective h)

end PData

/-- The gluing map of the removal. -/
def rα {G : Gluing D} {q : D} (hP : PData G q) (d : {d : D // d ∉ G.pSet q}) : {d : D // d ∉ G.pSet q} :=
  if h1 : d.1 = G.α (G.σ (G.σ (G.α (G.σ q)))) then ⟨_, hP.au_not_mem⟩
  else if h2 : d.1 = G.α (G.σ (G.α (G.σ q))) then ⟨_, hP.av_not_mem⟩
  else ⟨G.α d.1, fun h => (hP.alpha_mem d.2 h).elim h2 h1⟩

lemma rα_av {G : Gluing D} {q : D} (hP : PData G q) {d : {d : D // d ∉ G.pSet q}}
    (h : d.1 = G.α (G.σ (G.σ (G.α (G.σ q))))) : rα hP d = ⟨_, hP.au_not_mem⟩ := by
  unfold rα; rw [dif_pos h]

lemma rα_au {G : Gluing D} {q : D} (hP : PData G q) {d : {d : D // d ∉ G.pSet q}}
    (h : d.1 = G.α (G.σ (G.α (G.σ q)))) : rα hP d = ⟨_, hP.av_not_mem⟩ := by
  unfold rα; rw [dif_neg (by rw [h]; exact hP.au_ne_av), dif_pos h]

lemma rα_of {G : Gluing D} {q : D} (hP : PData G q) {d : {d : D // d ∉ G.pSet q}}
    (h1 : d.1 ≠ G.α (G.σ (G.σ (G.α (G.σ q))))) (h2 : d.1 ≠ G.α (G.σ (G.α (G.σ q)))) :
    (rα hP d).1 = G.α d.1 := by
  unfold rα; rw [dif_neg h1, dif_neg h2]

/-- Removing the enclosed puncture: the two triangles of the punctured digon are deleted and `α u ~ α v`. -/
def removeP {G : Gluing D} {q : D} (hP : PData G q) : Gluing {d : D // d ∉ G.pSet q} where
  σ := fun d => ⟨G.σ d.1, hP.σ_not_mem d.2⟩
  α := rα hP
  σ3 := fun d => Subtype.ext (G.σ3 d.1)
  σne := fun d h => G.σne d.1 (congrArg Subtype.val h)
  α2 := by
    intro d
    by_cases h1 : d.1 = G.α (G.σ (G.σ (G.α (G.σ q))))
    · rw [rα_av hP h1, rα_au hP rfl]; exact Subtype.ext h1.symm
    by_cases h2 : d.1 = G.α (G.σ (G.α (G.σ q)))
    · rw [rα_au hP h2, rα_av hP rfl]; exact Subtype.ext h2.symm
    · apply Subtype.ext
      have n1 : G.α d.1 ≠ G.α (G.σ (G.σ (G.α (G.σ q)))) := fun h =>
        d.2 (hP.mem_pSet.mpr ⟨3, (G.α_injective h).symm⟩)
      have n2 : G.α d.1 ≠ G.α (G.σ (G.α (G.σ q))) := fun h =>
        d.2 (hP.mem_pSet.mpr ⟨5, (G.α_injective h).symm⟩)
      have e1 := rα_of hP h1 h2
      have e2 := rα_of hP (d := rα hP d) (by rw [e1]; exact n1) (by rw [e1]; exact n2)
      rw [e2, e1, G.α2]

namespace PData

variable {G : Gluing D} {q : D} (hP : PData G q)
include hP

/-- The insertion arc of the removal. -/
def wR : {d : D // d ∉ G.pSet q} := ⟨_, hP.av_not_mem⟩

lemma removeP_α_wR : (removeP hP).α hP.wR = ⟨_, hP.au_not_mem⟩ := rα_av hP rfl

lemma wR_glued : (removeP hP).α hP.wR ≠ hP.wR := by
  rw [hP.removeP_α_wR]
  exact fun h => hP.au_ne_av (congrArg Subtype.val h)

lemma removeP_α_of {d : {d : D // d ∉ G.pSet q}} (h1 : d.1 ≠ G.α (G.σ (G.σ (G.α (G.σ q)))))
    (h2 : d.1 ≠ G.α (G.σ (G.α (G.σ q)))) : ((removeP hP).α d).1 = G.α d.1 := rα_of hP h1 h2

/-- The map from the insertion into the removal back to `G`. -/
def removeMap : {d : D // d ∉ G.pSet q} ⊕ Fin 6 → D := Sum.elim Subtype.val (G.pSix q)

lemma removeMap_bijective : Function.Bijective (removeMap (G := G) (q := q)) := by
  refine ⟨?_, ?_⟩
  · rintro (a | i) (b | j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd (hP.mem_pSet.mpr ⟨j, h.symm⟩) a.2
    · exact absurd (hP.mem_pSet.mpr ⟨i, h⟩) b.2
    · exact congrArg Sum.inr (hP.pSix_injective h)
  · intro d
    by_cases hd : d ∈ G.pSet q
    · obtain ⟨i, hi⟩ := hP.mem_pSet.mp hd
      exact ⟨Sum.inr i, hi⟩
    · exact ⟨Sum.inl ⟨d, hd⟩, rfl⟩

/-- **Removal**: the gluing with an enclosed puncture is the insertion of a once-punctured digon into the
removal. -/
noncomputable def removeIso : Iso ((removeP hP).insP hP.wR hP.wR_glued) G where
  toEquiv := Equiv.ofBijective _ hP.removeMap_bijective
  map_σ := by
    rintro (d | i)
    · rfl
    · show G.pSix q (pσ i) = G.σ (G.pSix q i)
      fin_cases i <;> simp [pSix, pσ, G.σ3]
  map_α := by
    rintro (d | i)
    · show removeMap ((removeP hP).oα hP.wR d) = G.α d.1
      unfold oα
      by_cases h1 : d = hP.wR
      · rw [if_pos h1]
        show G.σ (G.σ (G.α (G.σ q))) = G.α d.1
        rw [h1]; exact (G.α2 _).symm
      · rw [if_neg h1]
        by_cases h2 : d = (removeP hP).α hP.wR
        · rw [if_pos h2]
          show G.σ (G.α (G.σ q)) = G.α d.1
          rw [h2, hP.removeP_α_wR]; exact (G.α2 _).symm
        · rw [if_neg h2]
          show ((removeP hP).α d).1 = G.α d.1
          apply hP.removeP_α_of
          · exact fun h => h1 (Subtype.ext h)
          · exact fun h => h2 (by rw [hP.removeP_α_wR]; exact Subtype.ext h)
    · show removeMap ((removeP hP).pα hP.wR i) = G.α (G.pSix q i)
      rw [hP.alpha_pSix]
      fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · show ((removeP hP).α hP.wR).1 = _
        rw [hP.removeP_α_wR]; rfl

lemma removeIso_inl (d : {d : D // d ∉ G.pSet q}) : hP.removeIso.toEquiv (Sum.inl d) = d.1 := rfl

end PData

end Gluing

end QuiverMutation.Surfaces
