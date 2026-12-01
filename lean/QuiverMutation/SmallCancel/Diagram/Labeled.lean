import QuiverMutation.SmallCancel.Diagram.Ops

/-!
# Labeled diagrams (diagram layer, part 4)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §6. A diagram is a map `φ` with dart labels `lab` (`lab (rev d)` is
the inverse of `lab d`) and an outer dart `o`. The invariant `Inv D m` says: Euler, labels compatible, and every
live face other than the face of `o` and the face of the exempt dart `m` reads a `Good` word (`m = o` outside
of surgery).

* `fold_classify`: after a fold, every live face is the remainder of the folded face or the renamed image of an
  old face disjoint from it;
* `fold_inv`: folding a face preserves `Inv` (with the images of the special darts), keeps the readings, and
  removes two live darts.
-/

namespace SmallCancel.Diagram

open Equiv

set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {A : Type*}

/-- A labeled map with an outer dart. -/
structure Diag (E A : Type*) where
  φ : Perm (E × Bool)
  lab : E × Bool → A
  o : E × Bool

/-- The invariant, with an exempt dart `m`. -/
def Inv (inv : A → A) (Good : List A → Prop) (D : Diag E A) (m : E × Bool) : Prop :=
  Euler D.φ ∧ (∀ d, D.lab (rev d) = inv (D.lab d)) ∧
    ∀ z C, Cyc D.φ z C → ¬ ghost D.φ z → ¬ D.φ.SameCycle D.o z → ¬ D.φ.SameCycle m z →
      Good ((z :: C).map D.lab)

open Classical in
/-- The number of live (non-ghost) darts. -/
noncomputable def live (φ : Perm (E × Bool)) : ℕ := (Finset.univ.filter fun d => ¬ ghost φ d).card

theorem map_lab_map {lab : E × Bool → A} {s : E × Bool → E × Bool} {l : List (E × Bool)}
    (h : ∀ w ∈ l, lab (s w) = lab w) : (l.map s).map lab = l.map lab := by
  rw [List.map_map]; exact List.map_congr_left h

/-! ### Classifying the faces after a fold -/

section Fold

variable {φ φ' : Perm (E × Bool)} {d₁ d₂ : E × Bool} {Q : List (E × Bool)}

/-- The images of old faces disjoint from the folded face. -/
def FoldOld (φ φ' : Perm (E × Bool)) (d₁ d₂ : E × Bool) (Q : List (E × Bool)) : Prop :=
  ∀ z C, Cyc φ z C → (∀ w ∈ z :: C, w ∉ d₁ :: d₂ :: Q) → Cyc φ' (sub d₂ d₁ z) (C.map (sub d₂ d₁))

/-- The remainder of the folded face. -/
def FoldRest (φ' : Perm (E × Bool)) (d₁ d₂ : E × Bool) (Q : List (E × Bool)) : Prop :=
  ∀ q Q', Q = q :: Q' → Cyc φ' (sub d₂ d₁ q) (Q'.map (sub d₂ d₁))

theorem Cyc.ghost {φ : Perm (E × Bool)} {d : E × Bool} (h : Cyc φ d [rev d]) : ghost φ d :=
  ⟨h.apply_head, by simpa using h.chain_last.2⟩

theorem ghost.cyc {φ : Perm (E × Bool)} {d : E × Bool} (h : ghost φ d) : Cyc φ d [rev d] := by
  refine ⟨by simpa using Ne.symm (rev_ne d), ?_⟩
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h.1, h.2⟩

theorem not_mem_of_cyc (hM : Cyc φ d₁ (d₂ :: Q)) {z₀ : E × Bool} {C₀ : List (E × Bool)} (h0 : Cyc φ z₀ C₀)
    (hz : z₀ ∉ d₁ :: d₂ :: Q) : ∀ w ∈ z₀ :: C₀, w ∉ d₁ :: d₂ :: Q := by
  intro w hw hwM
  apply hz
  rw [← hM.sameCycle_iff] at hwM ⊢
  exact hwM.trans ((h0.sameCycle_iff).2 hw).symm

theorem fold_classify (hM : Cyc φ d₁ (d₂ :: Q)) (hg : ghost φ' d₂) (hold : FoldOld φ φ' d₁ d₂ Q)
    (hrest : FoldRest φ' d₁ d₂ Q) {z : E × Bool} {C : List (E × Bool)} (hz : Cyc φ' z C)
    (hzg : ¬ ghost φ' z) :
    (∃ q Q', Q = q :: Q' ∧ φ'.SameCycle (sub d₂ d₁ q) z) ∨
      (∃ z₀ C₀, Cyc φ z₀ C₀ ∧ (∀ w ∈ z₀ :: C₀, w ∉ d₁ :: d₂ :: Q) ∧ sub d₂ d₁ z₀ = z ∧
        C = C₀.map (sub d₂ d₁)) := by
  by_cases hzQ : z ∈ Q.map (sub d₂ d₁)
  · left
    cases Q with
    | nil => simp at hzQ
    | cons q Q' =>
      refine ⟨q, Q', rfl, ?_⟩
      exact ((hrest q Q' rfl).sameCycle_iff).2 (by simpa using hzQ)
  · right
    have hz2 : z ≠ d₂ := fun h => hzg (h ▸ hg)
    have hz2' : z ≠ rev d₂ := fun h => hzg (h ▸ hg.rev_ghost)
    set z₀ := if z = d₁ then rev d₂ else z with hz₀
    have hs : sub d₂ d₁ z₀ = z := by
      by_cases h : z = d₁
      · simp [hz₀, h, sub]
      · rw [hz₀, if_neg h, sub_of_ne hz2']
    have hz₀M : z₀ ∉ d₁ :: d₂ :: Q := by
      by_cases h : z = d₁
      · rw [hz₀, if_pos h]
        simp only [List.mem_cons, not_or]
        refine ⟨fun e => hz2' (h.trans e.symm), rev_ne d₂, fun hq => hzQ ?_⟩
        have h3 : sub d₂ d₁ (rev d₂) = d₁ := by simp [sub]
        have := List.mem_map_of_mem (f := sub d₂ d₁) hq
        rw [h3] at this
        rw [h]; exact this
      · rw [hz₀, if_neg h]
        simp only [List.mem_cons, not_or]
        refine ⟨h, hz2, fun hq => hzQ ?_⟩
        rw [← sub_of_ne hz2' (d₁ := d₁)]
        exact List.mem_map_of_mem hq
    obtain ⟨C₀, h0⟩ := exists_cyc φ z₀
    have hdis := not_mem_of_cyc hM h0 hz₀M
    refine ⟨z₀, C₀, h0, hdis, hs, ?_⟩
    have := hold z₀ C₀ h0 hdis
    rw [hs] at this
    exact hz.unique this

open Classical in
/-- Folding a live face: Euler, the ghost, old faces renamed, the remainder, and two live darts fewer. -/
theorem fold_core (hM : Cyc φ d₁ (d₂ :: Q)) (he : Euler φ) (hl : ¬ ghost φ d₁) :
    ∃ φ', Euler φ' ∧ ghost φ' d₂ ∧ FoldOld φ φ' d₁ d₂ Q ∧ FoldRest φ' d₁ d₂ Q ∧
      live φ' + 2 ≤ live φ ∧ (∀ w, ghost φ w → ghost φ' w) := by
  obtain ⟨φ', he', hg, hold, hrest⟩ := fold_spec hM he
  have hghost : ∀ w, ghost φ w → ghost φ' w := by
    intro w hw
    have hc := hw.cyc
    by_cases hd : ∀ v ∈ w :: [rev w], v ∉ d₁ :: d₂ :: Q
    · have h1 : w ≠ rev d₂ := fun e => hd (rev w) (by simp) (by rw [e, rev_rev]; simp)
      have h2 : rev w ≠ rev d₂ := fun e => hd w (by simp) (by
        have : w = d₂ := by rw [← rev_rev w, e, rev_rev]
        rw [this]; simp)
      have := hold w [rev w] hc hd
      rw [sub_of_ne h1, List.map_singleton, sub_of_ne h2] at this
      exact this.ghost
    · push_neg at hd
      obtain ⟨v, hv, hvM⟩ := hd
      exfalso; apply hl
      have h1 : φ.SameCycle d₁ v := (hM.sameCycle_iff).2 hvM
      have h2 : φ.SameCycle w v := (hc.sameCycle_iff).2 hv
      exact (ghost_comp (compSetoid_of_sameCycle (h2.trans h1.symm))).1 hw
  refine ⟨φ', he', hg, hold, hrest, ?_, hghost⟩
  have hd2 : ¬ ghost φ d₂ := fun h =>
    hl ((ghost_comp (compSetoid_of_sameCycle ((hM.sameCycle_iff).2 (by simp)))).2 h)
  have hsub : (Finset.univ.filter fun d => ¬ ghost φ' d) ⊆
      ((Finset.univ.filter fun d => ¬ ghost φ d).erase d₂).erase (rev d₂) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => hw (e ▸ hg.rev_ghost), fun e => hw (e ▸ hg), fun h => hw (hghost w h)⟩
  have hc := Finset.card_le_card hsub
  have hm1 : d₂ ∈ Finset.univ.filter fun d => ¬ ghost φ d := by simpa using hd2
  have hm2 : rev d₂ ∈ (Finset.univ.filter fun d => ¬ ghost φ d).erase d₂ := by
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨rev_ne d₂, fun h => hd2 (by simpa using h.rev_ghost)⟩
  rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1] at hc
  unfold live
  have : 2 ≤ (Finset.univ.filter fun d => ¬ ghost φ d).card := by
    have := Finset.card_le_card (s := {d₂, rev d₂}) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h
      · rw [h]; exact hm1
      · rw [h]; exact Finset.mem_of_mem_erase hm2)
    rwa [Finset.card_pair (Ne.symm (rev_ne d₂))] at this
  omega

variable {inv : A → A} {Good : List A → Prop}

theorem lab_sub (hinv : ∀ a, inv (inv a) = a) {D : Diag E A} {m : E × Bool} (hI : Inv inv Good D m)
    (hlab : D.lab d₂ = inv (D.lab d₁)) (w : E × Bool) : D.lab (sub d₂ d₁ w) = D.lab w := by
  unfold sub; split_ifs with h
  · rw [h, hI.2.1, hlab, hinv]
  · rfl

theorem fold_old_good (hinv : ∀ a, inv (inv a) = a) {D : Diag E A} {m : E × Bool} (hI : Inv inv Good D m)
    (hlab : D.lab d₂ = inv (D.lab d₁)) {z : E × Bool} {C : List (E × Bool)}
    (hz : Cyc φ' z C) (hzg : ¬ ghost φ' z) {z₀ : E × Bool} {C₀ : List (E × Bool)} (h0 : Cyc D.φ z₀ C₀)
    (hdis : ∀ w ∈ z₀ :: C₀, w ∉ d₁ :: d₂ :: Q) (hs : sub d₂ d₁ z₀ = z) (hC : C = C₀.map (sub d₂ d₁))
    (hno : ¬ D.φ.SameCycle D.o z₀) (hnm : ¬ D.φ.SameCycle m z₀) : Good ((z :: C).map D.lab) := by
  have hng : ¬ ghost D.φ z₀ := by
    intro hgz
    have hC0 : C₀ = [rev z₀] := h0.unique hgz.cyc
    have h1 : z₀ ≠ rev d₂ := fun e => hdis (rev z₀) (by simp [hC0]) (by rw [e, rev_rev]; simp)
    have h2 : rev z₀ ≠ rev d₂ := fun e => hdis z₀ (by simp) (by
      have : z₀ = d₂ := by rw [← rev_rev z₀, e, rev_rev]
      rw [this]; simp)
    rw [hC, hC0, List.map_singleton, sub_of_ne h2] at hz
    rw [← hs, sub_of_ne h1] at hz hzg
    exact hzg hz.ghost
  have := hI.2.2 z₀ C₀ h0 hng hno hnm
  rw [← hs, hC, ← List.map_cons, map_lab_map fun w _ => lab_sub hinv hI hlab w]
  exact this

/-- Folding the exempt face (surgery). -/
theorem fold_inner (hinv : ∀ a, inv (inv a) = a) {D : Diag E A} {m : E × Bool} (hI : Inv inv Good D m)
    (hM : Cyc D.φ d₁ (d₂ :: Q)) (hm : D.φ.SameCycle m d₁) (ho : ¬ D.φ.SameCycle D.o d₁)
    (hl : ¬ ghost D.φ d₁) (hlab : D.lab d₂ = inv (D.lab d₁)) :
    ∃ φ', live φ' + 2 ≤ live D.φ ∧ FoldRest φ' d₁ d₂ Q ∧ FoldOld D.φ φ' d₁ d₂ Q ∧
      Inv inv Good ⟨φ', D.lab, sub d₂ d₁ D.o⟩ ((Q.head?.map (sub d₂ d₁)).getD (sub d₂ d₁ D.o)) := by
  obtain ⟨φ', he', hg, hold, hrest, hlive, -⟩ := fold_core hM hI.1 hl
  refine ⟨φ', hlive, hrest, hold, he', hI.2.1, ?_⟩
  intro z C hz hzg hzo hzm
  simp only at hz hzg hzo hzm ⊢
  rcases fold_classify hM hg hold hrest hz hzg with ⟨q, Q', rfl, hq⟩ | ⟨z₀, C₀, h0, hdis, hs, hC⟩
  · exact absurd hq (by simpa using hzm)
  · refine fold_old_good hinv hI hlab hz hzg h0 hdis hs hC ?_ ?_
    · intro hoz
      obtain ⟨Ω, hΩ⟩ := exists_cyc D.φ D.o
      have hoM : D.o ∉ d₁ :: d₂ :: Q := fun h => ho ((hM.sameCycle_iff).2 h).symm
      have hΩ' := hold D.o Ω hΩ (not_mem_of_cyc hM hΩ hoM)
      apply hzo
      rw [hΩ'.sameCycle_iff, ← hs, ← List.map_cons]
      exact List.mem_map_of_mem ((hΩ.sameCycle_iff).1 hoz)
    · intro hmz
      exact hdis z₀ List.mem_cons_self ((hM.sameCycle_iff).1 (hm.symm.trans hmz))

/-- Folding the outer face (boundary reduction). -/
theorem fold_outer (hinv : ∀ a, inv (inv a) = a) {D : Diag E A} (hI : Inv inv Good D D.o)
    (hM : Cyc D.φ d₁ (d₂ :: Q)) (ho : D.φ.SameCycle D.o d₁) (hl : ¬ ghost D.φ d₁)
    (hlab : D.lab d₂ = inv (D.lab d₁)) :
    ∃ φ', live φ' + 2 ≤ live D.φ ∧ FoldRest φ' d₁ d₂ Q ∧
      ∀ o', (∃ q Q', Q = q :: Q' ∧ φ'.SameCycle (sub d₂ d₁ q) o') → Inv inv Good ⟨φ', D.lab, o'⟩ o' := by
  obtain ⟨φ', he', hg, hold, hrest, hlive, -⟩ := fold_core hM hI.1 hl
  refine ⟨φ', hlive, hrest, fun o' ho' => ⟨he', hI.2.1, ?_⟩⟩
  obtain ⟨q₀, Q₀, hQ₀, hq₀⟩ := ho'
  intro z C hz hzg hzo _
  simp only at hz hzg hzo ⊢
  rcases fold_classify hM hg hold hrest hz hzg with ⟨q, Q', hQ, hq⟩ | ⟨z₀, C₀, h0, hdis, hs, hC⟩
  · rw [hQ] at hQ₀
    obtain ⟨rfl, rfl⟩ := List.cons.inj hQ₀
    exact absurd (hq₀.symm.trans hq) hzo
  · have hno : ¬ D.φ.SameCycle D.o z₀ := fun h =>
      hdis z₀ List.mem_cons_self ((hM.sameCycle_iff).1 (ho.symm.trans h))
    exact fold_old_good hinv hI hlab hz hzg h0 hdis hs hC hno hno

end Fold

end SmallCancel.Diagram
