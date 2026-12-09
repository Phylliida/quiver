import QuiverMutation.Restoring.Embed
import QuiverMutation.Restoring.Panel
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid

/-!
# The panel graph of a rank-two strict source (RESTO, T6)

Prover's construction (improved-gadget-3.txt, lines 5374–5415): a bipartite graph with the matrices reachable
from `P` and the commuting panels as vertices.

* `PV P`: reachable matrices `⊕` panel keys `(L, can B L)`; an edge `B → (L, C)` iff `L` is a class of `B` and
  `C = can B L`. Edges are propositions, so parallel edges are equal.
* `freeGroupoid_isFree`: the free groupoid on any quiver is free in the sense of Mathlib's `IsFreeGroupoid`.
* `letterHom`: a mutation `B → μ_k B` as the two-edge path through the panel of `k`.
* `pathTo`: the path of a word (explicit target, no casts in the recursion).
* `pathTo_moves`: move-equivalent words give the same morphism (cancellation = backtracking, commutation =
  two paths through one panel).
-/

namespace Restoring

open QuiverMutation Matrix Tang KDesc CategoryTheory

/-! ### The free groupoid on a quiver is free -/

instance freeGroupoid_isFree (V : Type) [Quiver.{0} V] : IsFreeGroupoid (Quiver.FreeGroupoid V) where
  quiverGenerators := ⟨fun a b => @Quiver.Hom V _ a.as b.as⟩
  of := fun {a b} e => (Quiver.FreeGroupoid.of V).map (X := a.as) (Y := b.as) e
  unique_lift := by
    intro X _ f
    let φ : V ⥤q SingleObj X :=
      { obj := fun _ => SingleObj.star X
        map := fun {a b} e => @f (⟨a⟩ : Quiver.FreeGroupoid V) (⟨b⟩ : Quiver.FreeGroupoid V) e }
    refine ⟨Quiver.FreeGroupoid.lift φ, ?_, ?_⟩
    · intro a b e
      have h := Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec φ) (X := a.as) (Y := b.as) e
      simpa using h
    · intro F hF
      apply Quiver.FreeGroupoid.lift_unique
      fapply Prefunctor.ext
      · intro _; rfl
      · intro a b e
        exact hF (⟨a⟩ : Quiver.FreeGroupoid V) (⟨b⟩ : Quiver.FreeGroupoid V) e

variable {n : ℕ}

/-! ### The panel graph -/

/-- Matrices reachable from `P` (labelled mutation). -/
def Reach (P B : Mat n) : Prop := ∃ w, mutateSeq w P = B

lemma Reach.refl (P : Mat n) : Reach P P := ⟨[], rfl⟩

lemma Reach.mutate {P B : Mat n} (h : Reach P B) (k : Fin n) : Reach P (mutate k B) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w ++ [k], by rw [mutateSeq_append]; rfl⟩

lemma Reach.mutateSeq {P B : Mat n} (h : Reach P B) (w : List (Fin n)) : Reach P (mutateSeq w B) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ++ w, by rw [mutateSeq_append]⟩

/-- The panel key of the class `L` of `B`. -/
def pkey (B : Mat n) (k : Fin n) : Finset (Fin n) × Mat n := (cls B k, can B (cls B k))

/-- Panel keys. -/
def PanelKey (P : Mat n) : Type := {q : Finset (Fin n) × Mat n // ∃ B k, Reach P B ∧ q = pkey B k}

/-- Vertices of the panel graph. -/
def PV (P : Mat n) : Type := {B : Mat n // Reach P B} ⊕ PanelKey P

/-- `B` is a corner of the panel `q`. -/
def Adj (B : Mat n) (q : Finset (Fin n) × Mat n) : Prop := ∃ k, q = pkey B k

instance pvQuiver (P : Mat n) : Quiver.{0} (PV P) where
  Hom
  | Sum.inl B, Sum.inr q => PLift (Adj B.1 q.1)
  | Sum.inl _, Sum.inl _ => PEmpty.{1}
  | Sum.inr _, Sum.inl _ => PEmpty.{1}
  | Sum.inr _, Sum.inr _ => PEmpty.{1}

/-- The free groupoid of the panel graph. -/
abbrev FG (P : Mat n) := Quiver.FreeGroupoid (PV P)

variable {P : Mat n}

/-- The matrix vertex `B`. -/
def mo (B : Mat n) (hB : Reach P B) : FG P := ⟨Sum.inl ⟨B, hB⟩⟩

/-- The panel vertex `q`. -/
def po (q : PanelKey P) : FG P := ⟨Sum.inr q⟩

/-- The edge from a corner to its panel. -/
def edge (B : Mat n) (hB : Reach P B) (q : PanelKey P) (h : Adj B q.1) : mo B hB ⟶ po q :=
  (Quiver.FreeGroupoid.of (PV P)).map (X := Sum.inl ⟨B, hB⟩) (Y := Sum.inr q) ⟨h⟩

lemma mo_congr {B₁ B₂ : Mat n} (e : B₁ = B₂) (h₁ : Reach P B₁) (h₂ : Reach P B₂) : mo B₁ h₁ = mo B₂ h₂ := by
  subst e; rfl

lemma po_congr {q₁ q₂ : PanelKey P} (e : q₁ = q₂) : po q₁ = po q₂ := by subst e; rfl

/-- **Zigzag congruence**: corner–panel–corner composites only depend on the vertices. -/
lemma edge_zz {B₁ B₂ C₁ C₂ : Mat n} (eB : B₁ = B₂) (eC : C₁ = C₂) {q₁ q₂ : PanelKey P} (eq : q₁ = q₂)
    (hB₁ : Reach P B₁) (hB₂ : Reach P B₂) (hC₁ : Reach P C₁) (hC₂ : Reach P C₂)
    (a₁ : Adj B₁ q₁.1) (c₁ : Adj C₁ q₁.1) (a₂ : Adj B₂ q₂.1) (c₂ : Adj C₂ q₂.1) :
    edge B₁ hB₁ q₁ a₁ ≫ Groupoid.inv (edge C₁ hC₁ q₁ c₁) =
      eqToHom (mo_congr eB hB₁ hB₂) ≫ edge B₂ hB₂ q₂ a₂ ≫ Groupoid.inv (edge C₂ hC₂ q₂ c₂) ≫
        eqToHom (mo_congr eC.symm hC₂ hC₁) := by
  subst eB eC eq
  simp

/-- Going into a panel and out again along the same corner is trivial. -/
lemma edge_back {B : Mat n} (hB : Reach P B) {q₁ q₂ : PanelKey P} (eq : q₁ = q₂) (a₁ : Adj B q₁.1)
    (a₂ : Adj B q₂.1) : Groupoid.inv (edge B hB q₁ a₁) ≫ edge B hB q₂ a₂ = eqToHom (po_congr eq) := by
  subst eq
  simp

/-- In, then out along the same corner (vertices given up to equality). -/
lemma edge_there_back {B₁ B₂ : Mat n} (eB : B₁ = B₂) {q₁ q₂ : PanelKey P} (eq : q₁ = q₂)
    (hB₁ : Reach P B₁) (hB₂ : Reach P B₂) (a₁ : Adj B₁ q₁.1) (a₂ : Adj B₂ q₂.1) :
    edge B₁ hB₁ q₁ a₁ ≫ eqToHom (po_congr eq) ≫ Groupoid.inv (edge B₂ hB₂ q₂ a₂) =
      eqToHom (mo_congr eB hB₁ hB₂) := by
  subst eB eq
  simp

/-- Two corner–panel–corner composites with equal vertices agree. -/
lemma edge_via {B Y Y' : Mat n} (eY : Y' = Y) {q₁ q₂ q₃ q₄ : PanelKey P} (e₁₂ : q₁ = q₂) (e₁₃ : q₁ = q₃)
    (e₃₄ : q₃ = q₄) (hB : Reach P B) (hY : Reach P Y) (hY' : Reach P Y')
    (a₁ : Adj B q₁.1) (c₂ : Adj Y q₂.1) (a₃ : Adj B q₃.1) (c₄ : Adj Y' q₄.1) :
    edge B hB q₁ a₁ ≫ eqToHom (po_congr e₁₂) ≫ Groupoid.inv (edge Y hY q₂ c₂) =
      edge B hB q₃ a₃ ≫ eqToHom (po_congr e₃₄) ≫ Groupoid.inv (edge Y' hY' q₄ c₄) ≫
        eqToHom (mo_congr eY hY' hY) := by
  subst eY e₁₂ e₁₃ e₃₄
  simp

/-- Move-equivalent words have the same endpoint matrix. -/
lemma moves_mutateSeq {B : Mat n} (hs : IsSkew B) {w w' : List (Fin n)} (h : Moves B w w') :
    mutateSeq w B = mutateSeq w' B := by
  induction h with
  | rel a b hst =>
    cases hst with
    | cancel u u' k =>
      simp only [mutateSeq_append, mutateSeq_cons, mutate_eq_gmutate, gmutate_gmutate]
    | comm u u' k j hz =>
      simp only [mutateSeq_append, mutateSeq_cons]
      congr 1
      by_cases hkj : k = j
      · rw [hkj]
      · have hs' : IsSkew (mutateSeq u B) := GIsSkew.gmutateSeq hs u
        have hz' : mutateSeq u B k j = 0 := by rw [mutateSeq_eq_gmutateSeq]; exact hz
        have hz'' : mutateSeq u B j k = 0 := by rw [hs' k j, hz', neg_zero]
        simp only [mutate_eq_gmutate]
        exact gmutate_comm hkj hz' hz''
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-! ### Mutations as two-edge paths -/

section Strict

variable {v : Vec n} (hP : IsStrictSource P v) (hr : P.rank ≤ 2)
include hP hr

lemma good2_of_reach {B : Mat n} (hB : Reach P B) : Good2 B := by
  obtain ⟨w, rfl⟩ := hB
  exact ⟨GIsSkew.gmutateSeq hP.skew w, by rw [rank_mutateSeq hP.skew]; exact hr,
    row_ne_zero_of_strict hP w⟩

/-- The panel key of a corner does not change when mutating inside the class. -/
lemma pkey_mutate {B : Mat n} (hB : Reach P B) {k k' : Fin n} (h : k' ∈ cls B k) :
    pkey (mutate k' B) k = pkey B k := by
  have hG := good2_of_reach hP hr hB
  unfold pkey
  rw [cls_mutate h, can_mutate hG h]

lemma pkey_eq_of_mem {B : Mat n} (hB : Reach P B) {k j : Fin n} (h : j ∈ cls B k) :
    pkey B j = pkey B k := by
  unfold pkey
  rw [cls_eq_of_mem (good2_of_reach hP hr hB) h]

omit hP hr in
lemma pkey_mem {B : Mat n} (hB : Reach P B) (k : Fin n) :
    ∃ B' k', Reach P B' ∧ pkey B k = pkey B' k' := ⟨B, k, hB, rfl⟩

/-- The panel vertex of `k` at `B`. -/
def panelOf (B : Mat n) (hB : Reach P B) (k : Fin n) : PanelKey P := ⟨pkey B k, B, k, hB, rfl⟩

omit hP hr in
lemma panelOf_val (B : Mat n) (hB : Reach P B) (k : Fin n) : (panelOf B hB k).1 = pkey B k := rfl

lemma adj_mutate {B : Mat n} (hB : Reach P B) (k : Fin n) {B' : Mat n} (h : mutate k B = B') :
    Adj B' (pkey B k) := by
  refine ⟨k, ?_⟩
  rw [← h, pkey_mutate hP hr hB (self_mem_cls (good2_of_reach hP hr hB).skew k)]

/-- The mutation `B → μ_k B` as a two-edge path through the panel of `k`. -/
def letterHom (B : Mat n) (hB : Reach P B) (k : Fin n) (B' : Mat n) (hB' : Reach P B')
    (h : mutate k B = B') : mo B hB ⟶ mo B' hB' :=
  edge B hB (panelOf B hB k) ⟨k, rfl⟩ ≫
    Groupoid.inv (edge B' hB' (panelOf B hB k) (adj_mutate hP hr hB k h))

/-- The path of a word, with an explicit target. -/
def pathTo : ∀ (B : Mat n) (hB : Reach P B) (w : List (Fin n)) (C : Mat n) (hC : Reach P C),
    mutateSeq w B = C → (mo B hB ⟶ mo C hC)
  | B, hB, [], C, hC, h => eqToHom (mo_congr h hB hC)
  | B, hB, k :: w, C, hC, h =>
      letterHom hP hr B hB k (mutate k B) (hB.mutate k) rfl ≫ pathTo (mutate k B) (hB.mutate k) w C hC h

lemma pathTo_append (u x : List (Fin n)) : ∀ (B : Mat n) (hB : Reach P B) (C : Mat n) (hC : Reach P C)
    (h : mutateSeq (u ++ x) B = C),
    pathTo hP hr B hB (u ++ x) C hC h =
      pathTo hP hr B hB u (mutateSeq u B) (hB.mutateSeq u) rfl ≫
        pathTo hP hr (mutateSeq u B) (hB.mutateSeq u) x C hC (by rw [← mutateSeq_append]; exact h) := by
  induction u with
  | nil => intro B hB C hC h; simp [pathTo]
  | cons k u ih =>
    intro B hB C hC h
    simp only [List.cons_append, pathTo]
    rw [ih (mutate k B) (hB.mutate k) C hC h, Category.assoc]
    rfl

lemma pathTo_start {B₁ B₂ : Mat n} (eB : B₁ = B₂) (h₁ : Reach P B₁) (h₂ : Reach P B₂) (w : List (Fin n))
    (C : Mat n) (hC : Reach P C) (h : mutateSeq w B₁ = C) (h' : mutateSeq w B₂ = C) :
    pathTo hP hr B₁ h₁ w C hC h = eqToHom (mo_congr eB h₁ h₂) ≫ pathTo hP hr B₂ h₂ w C hC h' := by
  subst eB
  simp

lemma letter_cancel {B : Mat n} (hB : Reach P B) (k : Fin n) {B' B'' : Mat n} (hB' : Reach P B')
    (hB'' : Reach P B'') (h : mutate k B = B') (h' : mutate k B' = B'') :
    letterHom hP hr B hB k B' hB' h ≫ letterHom hP hr B' hB' k B'' hB'' h' =
      eqToHom (mo_congr (by rw [← h', ← h, mutate_eq_gmutate, mutate_eq_gmutate, gmutate_gmutate])
        hB hB'') := by
  unfold letterHom
  have ep : panelOf B hB k = panelOf B' hB' k := by
    apply Subtype.ext
    rw [panelOf_val, panelOf_val, ← h, pkey_mutate hP hr hB (self_mem_cls (good2_of_reach hP hr hB).skew k)]
  simp only [Category.assoc]
  rw [← Category.assoc (Groupoid.inv _), edge_back hB' ep]
  exact edge_there_back (by rw [← h', ← h, mutate_eq_gmutate, mutate_eq_gmutate, gmutate_gmutate]) ep _ _ _ _

lemma letter_comm {B : Mat n} (hB : Reach P B) {k j : Fin n} (hz : B k j = 0) {X Y X' Y' : Mat n}
    (hX : Reach P X) (hY : Reach P Y) (hX' : Reach P X') (hY' : Reach P Y')
    (h₁ : mutate k B = X) (h₂ : mutate j X = Y) (h₃ : mutate j B = X') (h₄ : mutate k X' = Y') (eY : Y' = Y) :
    letterHom hP hr B hB k X hX h₁ ≫ letterHom hP hr X hX j Y hY h₂ =
      letterHom hP hr B hB j X' hX' h₃ ≫ letterHom hP hr X' hX' k Y' hY' h₄ ≫ eqToHom (mo_congr eY hY' hY) := by
  have hG := good2_of_reach hP hr hB
  have hjk : B j k = 0 := by rw [hG.skew k j, hz, neg_zero]
  have hjmem : j ∈ cls B k := mem_cls.2 hz
  have hkmem : k ∈ cls B j := mem_cls.2 hjk
  have e1 : pkey X j = pkey B k := by
    rw [← h₁, pkey_mutate hP hr hB hkmem, pkey_eq_of_mem hP hr hB hjmem]
  have e2 : pkey X' k = pkey B k := by
    rw [← h₃, pkey_mutate hP hr hB hjmem]
  have e3 : pkey B j = pkey B k := pkey_eq_of_mem hP hr hB hjmem
  unfold letterHom
  simp only [Category.assoc]
  have ep1 : panelOf B hB k = panelOf X hX j := Subtype.ext (by rw [panelOf_val, panelOf_val, e1])
  have ep2 : panelOf B hB j = panelOf X' hX' k := Subtype.ext (by rw [panelOf_val, panelOf_val, e2, e3])
  rw [← Category.assoc (Groupoid.inv (edge X hX _ _)), edge_back hX ep1,
    ← Category.assoc (Groupoid.inv (edge X' hX' _ _)), edge_back hX' ep2]
  exact edge_via eY ep1 (Subtype.ext (by rw [panelOf_val, panelOf_val, e3])) ep2 hB hY hY' _ _ _ _

/-- **Move-equivalent words give the same path.** -/
theorem pathTo_moves {B : Mat n} (hB : Reach P B) {w w' : List (Fin n)} (hm : Moves B w w') :
    ∀ (C : Mat n) (hC : Reach P C) (h : mutateSeq w B = C) (h' : mutateSeq w' B = C),
      pathTo hP hr B hB w C hC h = pathTo hP hr B hB w' C hC h' := by
  have hs : IsSkew B := (good2_of_reach hP hr hB).skew
  induction hm with
  | rel a b hst =>
    intro C hC h h'
    cases hst with
    | cancel u u' k =>
      rw [pathTo_append hP hr u, pathTo_append hP hr u]
      apply congrArg (pathTo hP hr B hB u (mutateSeq u B) (hB.mutateSeq u) rfl ≫ ·)
      simp only [pathTo]
      rw [← Category.assoc, letter_cancel hP hr]
      rw [pathTo_start hP hr (by rw [mutate_eq_gmutate, mutate_eq_gmutate, gmutate_gmutate])
        _ (hB.mutateSeq u) u' C hC _ (by rw [← mutateSeq_append]; exact h')]
      simp
    | comm u u' k j hz =>
      rw [pathTo_append hP hr u, pathTo_append hP hr u]
      apply congrArg (pathTo hP hr B hB u (mutateSeq u B) (hB.mutateSeq u) rfl ≫ ·)
      simp only [pathTo]
      have hz' : mutateSeq u B k j = 0 := by rw [mutateSeq_eq_gmutateSeq]; exact hz
      have hcomm : mutate k (mutate j (mutateSeq u B)) = mutate j (mutate k (mutateSeq u B)) := by
        by_cases hkj : k = j
        · rw [hkj]
        · have hs' : IsSkew (mutateSeq u B) := GIsSkew.gmutateSeq hs u
          have hz'' : mutateSeq u B j k = 0 := by rw [hs' k j, hz', neg_zero]
          simp only [mutate_eq_gmutate]
          exact (gmutate_comm hkj hz' hz'').symm
      rw [← Category.assoc, letter_comm hP hr (hB.mutateSeq u) hz' ((hB.mutateSeq u).mutate k)
        (((hB.mutateSeq u).mutate k).mutate j) ((hB.mutateSeq u).mutate j)
        (((hB.mutateSeq u).mutate j).mutate k) rfl rfl rfl rfl hcomm]
      rw [pathTo_start hP hr hcomm _ (((hB.mutateSeq u).mutate k).mutate j) u' C hC _
        (by simpa [mutateSeq_append] using h)]
      simp
  | refl a => intro C hC h h'; rfl
  | symm a b hab ih =>
    intro C hC h h'
    exact (ih C hC h' h).symm
  | trans a b c hab hbc ih ih' =>
    intro C hC h h'
    have hb : mutateSeq b B = C := by rw [← moves_mutateSeq hs hab]; exact h
    exact (ih C hC h hb).trans (ih' C hC hb h')

end Strict

end Restoring
