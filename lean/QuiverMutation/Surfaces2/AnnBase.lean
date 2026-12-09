import QuiverMutation.Surfaces2.AnnEar
import QuiverMutation.COQ2.Exceptional

/-!
# A triangulation of the once-punctured annulus with one marked point on each boundary component (SURF2)

`annP11`: four triangles `(a″, c″, ∂O)`, `(a′, b′, d′)`, `(b″, c′, e′)`, `(d″, e″, ∂I)` (darts `0, …, 11`), glued
along the arcs `a, b, c, d, e` ([FN, Fig. 16.1]).  Marked points: the outer boundary point (darts `0, 4, 7, 2`),
the inner boundary point (`9, 3, 1, 8, 11`) and the puncture (`5, 10, 6`).  `annP11_B`: its signed adjacency
matrix on the arcs `a, b, c, d, e` is the quiver `COQ2.quivAnn` of [FN, Fig. 16.1].
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

/-- The triangulation of [FN, Fig. 16.1]. -/
def annP11 : Gluing (Fin 12) where
  σ := fun i => ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9] i
  α := fun i => ![3, 7, 2, 0, 6, 9, 4, 1, 10, 5, 8, 11] i
  σ3 := by decide
  σne := by decide
  α2 := by decide

lemma annP11_noSF : annP11.NoSF := by unfold NoSF Fold; decide

lemma annP11_reach0 (d : Fin 12) : ReflTransGen annP11.CStep 0 d := by
  have st : ∀ x y : Fin 12, (y = annP11.σ x ∨ y = annP11.α x) → ReflTransGen annP11.CStep x y :=
    fun x y h => ReflTransGen.single h
  have s01 := st 0 1 (by decide); have s12 := st 1 2 (by decide); have s03 := st 0 3 (by decide)
  have s34 := st 3 4 (by decide); have s45 := st 4 5 (by decide); have s17 := st 1 7 (by decide)
  have s78 := st 7 8 (by decide); have s86 := st 8 6 (by decide); have s59 := st 5 9 (by decide)
  have s910 := st 9 10 (by decide); have s1011 := st 10 11 (by decide)
  fin_cases d
  · exact ReflTransGen.refl
  · exact s01
  · exact s01.trans s12
  · exact s03
  · exact s03.trans s34
  · exact s03.trans (s34.trans s45)
  · exact s01.trans (s17.trans (s78.trans s86))
  · exact s01.trans s17
  · exact s01.trans (s17.trans s78)
  · exact s03.trans (s34.trans (s45.trans s59))
  · exact s03.trans (s34.trans (s45.trans (s59.trans s910)))
  · exact s03.trans (s34.trans (s45.trans (s59.trans (s910.trans s1011))))

lemma annP11_connected : annP11.Connected := fun x y =>
  (cstep_reach_symm _ (annP11_reach0 x)).trans (annP11_reach0 y)

lemma annP11_step (x : Fin 12) (hx : annP11.α x ≠ x) (y : Fin 12) (hy : annP11.σ (annP11.α x) = y) :
    (⟦x⟧ : annP11.Vtx) = ⟦y⟧ := by rw [← hy]; exact vtx_step annP11 hx

/-- The marked point of each dart: `0` outer boundary point, `1` inner boundary point, `2` puncture. -/
def annV : Fin 12 → Fin 3 := fun i => ![0, 1, 0, 1, 0, 2, 2, 0, 1, 1, 2, 1] i

lemma annP11_vtx_rep (d : Fin 12) : (⟦d⟧ : annP11.Vtx) = ⟦(![2, 11, 5] : Fin 3 → Fin 12) (annV d)⟧ := by
  have e0 := annP11_step 0 (by decide) 4 (by decide)
  have e4 := annP11_step 4 (by decide) 7 (by decide)
  have e7 := annP11_step 7 (by decide) 2 (by decide)
  have e9 := annP11_step 9 (by decide) 3 (by decide)
  have e3 := annP11_step 3 (by decide) 1 (by decide)
  have e1 := annP11_step 1 (by decide) 8 (by decide)
  have e8 := annP11_step 8 (by decide) 11 (by decide)
  have e5 := annP11_step 5 (by decide) 10 (by decide)
  have e10 := annP11_step 10 (by decide) 6 (by decide)
  fin_cases d
  · exact e0.trans (e4.trans e7)
  · exact e1.trans e8
  · rfl
  · exact e3.trans (e1.trans e8)
  · exact e4.trans e7
  · rfl
  · exact (e5.trans e10).symm
  · exact e7
  · exact e8
  · exact e9.trans (e3.trans (e1.trans e8))
  · exact e5.symm
  · rfl

lemma annV_step (x : Fin 12) (hx : annP11.α x ≠ x) : annV (annP11.σ (annP11.α x)) = annV x := by
  revert x; decide

lemma annV_eqv {x y : Fin 12} (h : EqvGen annP11.RotStep x y) : annV x = annV y := by
  induction h with
  | rel a b hab => obtain ⟨ha, rfl⟩ := hab; exact (annV_step a ha).symm
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

lemma annP11_numV : annP11.numV = 3 := by
  classical
  let F : annP11.Vtx → Fin 3 := Quotient.lift annV (fun a b hab => annV_eqv hab)
  have hbij : Function.Bijective F := by
    refine ⟨fun p q hpq => ?_, fun i => ⟨⟦(![2, 11, 5] : Fin 3 → Fin 12) i⟧, by fin_cases i <;> rfl⟩⟩
    induction p using Quotient.inductionOn with
    | h x =>
      induction q using Quotient.inductionOn with
      | h y =>
        rw [annP11_vtx_rep x, annP11_vtx_rep y]
        have : annV x = annV y := hpq
        rw [this]
  unfold numV
  rw [Fintype.card_of_bijective hbij, Fintype.card_fin]

lemma annP11_bdry_iff (x : Fin 12) : annP11.α x = x ↔ x = 2 ∨ x = 11 := by revert x; decide

lemma annP11_bsucc (x : Fin 12) (hx : annP11.α x = x) : annP11.bsucc x = x := by
  rw [annP11.bsucc_eq_iff hx hx, annP11_vtx_rep x, annP11_vtx_rep (annP11.σ x)]
  rcases (annP11_bdry_iff x).mp hx with rfl | rfl <;> rfl

lemma annP11_bdryCount : annP11.bdryCount = 2 := by
  unfold bdryCount
  rw [Fintype.card_subtype]
  decide

/-- The arc of a glued dart. -/
def dartArc {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D) (x : D) (hx : G.α x ≠ x) : Arc G.α :=
  ⟨s(x, G.α x), x, hx, rfl⟩

lemma arcOf_dartArc_iff {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D) {x : D} (hx : G.α x ≠ x)
    (d : D) : arcOf G.α d = some (G.dartArc x hx) ↔ d = x ∨ d = G.α x := by
  unfold arcOf dartArc
  by_cases hd : G.α d = d
  · rw [dif_pos hd]
    simp only [reduceCtorEq, false_iff, not_or]
    refine ⟨fun h => hx (h ▸ hd), fun h => hx ?_⟩
    have := h ▸ hd
    rw [G.α2] at this
    exact this.symm
  · rw [dif_neg hd]
    simp only [Option.some.injEq, Subtype.mk.injEq, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, G.α2 x⟩

/-- The five arcs `a, b, c, d, e`. -/
def annW (i : Fin 5) : Arc annP11.α :=
  annP11.dartArc ((![3, 4, 7, 5, 8] : Fin 5 → Fin 12) i) (by fin_cases i <;> decide)

lemma annW_injective : Function.Injective annW := by
  intro i j h
  have h1 : arcOf annP11.α ((![3, 4, 7, 5, 8] : Fin 5 → Fin 12) i) = some (annW j) := by
    rw [← h]; unfold annW; rw [arcOf_dartArc_iff]; exact Or.inl rfl
  unfold annW at h1
  rw [arcOf_dartArc_iff] at h1
  revert h1; revert i j; decide

lemma annB_sum : ∀ i j : Fin 5,
    (∑ d : Fin 12, ((if d = (![3, 4, 7, 5, 8] : Fin 5 → Fin 12) i ∨ d = annP11.α ((![3, 4, 7, 5, 8] : Fin 5 → Fin 12) i)
      then (1 : ℤ) else 0) *
      (if annP11.σ d = (![3, 4, 7, 5, 8] : Fin 5 → Fin 12) j ∨
        annP11.σ d = annP11.α ((![3, 4, 7, 5, 8] : Fin 5 → Fin 12) j) then 1 else 0) -
      (if d = (![3, 4, 7, 5, 8] : Fin 5 → Fin 12) j ∨ d = annP11.α ((![3, 4, 7, 5, 8] : Fin 5 → Fin 12) j)
        then 1 else 0) *
      (if annP11.σ d = (![3, 4, 7, 5, 8] : Fin 5 → Fin 12) i ∨
        annP11.σ d = annP11.α ((![3, 4, 7, 5, 8] : Fin 5 → Fin 12) i) then 1 else 0))) =
      COQ2.quivAnn i j := by
  decide +kernel

/-- **[FN, Fig. 16.1]**: the signed adjacency matrix of `annP11` on the arcs `a, b, c, d, e` is `quivAnn`. -/
theorem annP11_B : annP11.Bmat.submatrix annW annW = COQ2.quivAnn := by
  funext i j
  rw [Matrix.submatrix_apply, Bmat_simple annP11_noSF, ← annB_sum i j]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  unfold annW
  simp only [arcOf_dartArc_iff]

end Gluing

end QuiverMutation.Surfaces
