import QuiverMutation.Surfaces2.Hole

/-!
# Invariants of opening a puncture into a hole (SURF2, engine E3')

* flips at other arcs commute with `insC` (`insC_flip_inl`), isomorphisms lift (`Iso.insCIso`);
* boundary of `insC K w`: the boundary of `K` plus the new segment `inr 0` (`insC_bdry_iff`);
* if the end of `w` is a puncture (`EndPunct K w`), the marked points of `insC K w` are those of `K` (`numV_insC`),
  the boundary successor is unchanged (`bsucc_insC`), and the new segment is a one-segment component
  (`bsucc_insC_inr0`);
* connectivity in both directions, glued count `+ 2`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

section commute

variable (K : Gluing D) (w : D) (hw : K.α w ≠ w)

lemma insC_flippable_iff {e : D} (h1 : e ≠ w) (h2 : e ≠ K.α w) :
    (K.insC w hw).Flippable (Sum.inl e) ↔ K.Flippable e := by
  unfold Flippable Fold
  rw [insC_α_of K w hw h1 h2]
  simp

lemma insC_flipσ_inl {e : D} (h1 : e ≠ w) (h2 : e ≠ K.α w) (x : D ⊕ Fin 3) :
    (K.insC w hw).flipσ (Sum.inl e) x = Sum.elim (fun d => Sum.inl (K.flipσ e d)) (fun i => Sum.inr (hσ i)) x := by
  rcases x with d | i
  · unfold flipσ
    rw [insC_α_of K w hw h1 h2]
    simp only [insC_σ_inl, Sum.inl.injEq, Sum.elim_inl]
    split_ifs <;> rfl
  · unfold flipσ
    rw [insC_α_of K w hw h1 h2]
    simp

/-- Flips at arcs other than the opened arc commute with `insC`. -/
lemma insC_flip_inl {e : D} (h1 : e ≠ w) (h2 : e ≠ K.α w) :
    (K.insC w hw).flip (Sum.inl e) = (K.flip e).insC w hw := by
  refine Gluing.ext' ?_ rfl
  funext x
  by_cases hf : K.Flippable e
  · rw [flipCore_σ ((K.insC_flippable_iff w hw h1 h2).mpr hf), insC_flipσ_inl K w hw h1 h2]
    rcases x with d | i
    · show Sum.inl (K.flipσ e d) = Sum.inl ((K.flip e).σ d)
      rw [flipCore_σ hf]
    · rfl
  · rw [flip_of_not (fun h => hf ((K.insC_flippable_iff w hw h1 h2).mp h))]
    have hK : (K.flip e).σ = K.σ := by rw [flip_of_not hf]
    rcases x with d | i
    · show Sum.inl (K.σ d) = Sum.inl ((K.flip e).σ d)
      rw [hK]
    · rfl

end commute

/-- Isomorphisms lift through `insC`. -/
def Iso.insCIso {D2 : Type*} [Fintype D2] [DecidableEq D2] {K1 : Gluing D} {K2 : Gluing D2} (ψ : Iso K1 K2)
    (w : D) (hw : K1.α w ≠ w) :
    Iso (K1.insC w hw) (K2.insC (ψ.toEquiv w) (by rw [← ψ.map_α]; exact fun h => hw (ψ.toEquiv.injective h))) where
  toEquiv := Equiv.sumCongr ψ.toEquiv (Equiv.refl _)
  map_σ := by
    rintro (d | i)
    · show Sum.inl (ψ.toEquiv (K1.σ d)) = Sum.inl (K2.σ (ψ.toEquiv d))
      rw [ψ.map_σ]
    · rfl
  map_α := by
    rintro (d | i)
    · show Equiv.sumCongr ψ.toEquiv (Equiv.refl _) (K1.hαO w d) = K2.hαO (ψ.toEquiv w) (ψ.toEquiv d)
      unfold hαO
      simp only [← ψ.map_α, ψ.toEquiv.injective.eq_iff]
      split_ifs <;> simp [ψ.map_α]
    · fin_cases i <;> simp [insC_α_inr, hαN, ψ.map_α]

lemma Iso.insCIso_inl {D2 : Type*} [Fintype D2] [DecidableEq D2] {K1 : Gluing D} {K2 : Gluing D2}
    (ψ : Iso K1 K2) (w : D) (hw : K1.α w ≠ w) (d : D) :
    (ψ.insCIso w hw).toEquiv (Sum.inl d) = Sum.inl (ψ.toEquiv d) := rfl

lemma Iso.insCIso_inr {D2 : Type*} [Fintype D2] [DecidableEq D2] {K1 : Gluing D} {K2 : Gluing D2}
    (ψ : Iso K1 K2) (w : D) (hw : K1.α w ≠ w) (i : Fin 3) :
    (ψ.insCIso w hw).toEquiv (Sum.inr i) = Sum.inr i := rfl

/-! ### Boundary of the insertion -/

lemma insC_bdry_iff (K : Gluing D) (w : D) (hw : K.α w ≠ w) (x : D ⊕ Fin 3) :
    (K.insC w hw).α x = x ↔ x = Sum.inr 0 ∨ ∃ b, x = Sum.inl b ∧ K.α b = b := by
  rcases x with d | i
  · by_cases h1 : d = w
    · subst h1
      rw [insC_α_w]
      constructor
      · intro h; simp at h
      · rintro (h | ⟨b, hb, hbb⟩)
        · simp at h
        · cases hb; exact absurd hbb hw
    by_cases h2 : d = K.α w
    · subst h2
      rw [insC_α_αw]
      constructor
      · intro h; simp at h
      · rintro (h | ⟨b, hb, hbb⟩)
        · simp at h
        · cases hb
          exfalso; apply hw
          have := hbb; rw [K.α2] at this; exact this.symm
    · rw [insC_α_of K w hw h1 h2]
      constructor
      · intro h; exact Or.inr ⟨d, rfl, Sum.inl_injective h⟩
      · rintro (h | ⟨b, hb, hbb⟩)
        · simp at h
        · cases hb; rw [hbb]
  · fin_cases i
    · simp
    · simp
    · simp

lemma insC_inl_bdry_iff (K : Gluing D) (w : D) (hw : K.α w ≠ w) (d : D) :
    (K.insC w hw).α (Sum.inl d) = Sum.inl d ↔ K.α d = d := by
  rw [insC_bdry_iff]; simp

/-- The boundary segments of two insertions into gluings with the same gluing map correspond. -/
def bdryIdInsC (K K' : Gluing D) (hα : K'.α = K.α) (a a' : D) (ha : K.α a ≠ a) (ha' : K'.α a' ≠ a') :
    (K.insC a ha).Bdry ≃ (K'.insC a' ha').Bdry :=
  Equiv.subtypeEquivRight (fun x => by rw [insC_bdry_iff, insC_bdry_iff, hα])

lemma bdryIdInsC_val (K K' : Gluing D) (hα : K'.α = K.α) (a a' : D) (ha : K.α a ≠ a) (ha' : K'.α a' ≠ a')
    (b : (K.insC a ha).Bdry) : (bdryIdInsC K K' hα a a' ha ha' b).1 = b.1 := rfl

/-! ### Marked points -/

section vtx

variable (K : Gluing D) (w : D) (hw : K.α w ≠ w)

/-- The end of `w` is a puncture: no boundary segment starts at the vertex of `α w`. -/
def EndPunct : Prop := ∀ x, (⟦x⟧ : K.Vtx) = ⟦K.α w⟧ → K.α x ≠ x

/-- Projection of the darts of the insertion to darts of `K` with the same marked point. -/
def hπ (x : D ⊕ Fin 3) : D := Sum.elim id (fun i => ![K.α w, K.σ w, K.σ (K.α w)] i) x

include hw in
lemma vtx_αw_σw : (⟦K.α w⟧ : K.Vtx) = ⟦K.σ w⟧ := by
  have := K.vtx_step (d := K.α w) (by rw [K.α2]; exact Ne.symm hw)
  rw [K.α2] at this; exact this

lemma insC_rotStep_proj {x y : D ⊕ Fin 3} (h : (K.insC w hw).RotStep x y) :
    (⟦K.hπ w x⟧ : K.Vtx) = ⟦K.hπ w y⟧ := by
  obtain ⟨hx, rfl⟩ := h
  rcases x with d | i
  · by_cases h1 : d = w
    · subst h1; simp only [insC_α_w, insC_σ_inr, hσ1]
      exact K.vtx_step hw
    by_cases h2 : d = K.α w
    · subst h2; simp only [insC_α_αw, insC_σ_inr, hσ2]
      rfl
    · rw [insC_α_of K w hw h1 h2] at hx ⊢
      exact K.vtx_step (d := d) (fun h => hx (congrArg Sum.inl h))
  · fin_cases i
    · exact absurd rfl hx
    · rfl
    · rfl

lemma insC_eqv_proj {x y : D ⊕ Fin 3} (h : EqvGen (K.insC w hw).RotStep x y) :
    (⟦K.hπ w x⟧ : K.Vtx) = ⟦K.hπ w y⟧ := by
  induction h with
  | rel a b hab => exact K.insC_rotStep_proj w hw hab
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

lemma insC_vtx_proj (x : D ⊕ Fin 3) :
    (⟦x⟧ : (K.insC w hw).Vtx) = ⟦Sum.inl (K.hπ w x)⟧ := by
  rcases x with d | i
  · rfl
  · fin_cases i
    · -- `inl (α w) → inr 0`
      have := (K.insC w hw).vtx_step (d := Sum.inl (K.α w)) (by simp)
      simp only [insC_α_αw, insC_σ_inr, hσ2] at this
      exact this.symm
    · have := (K.insC w hw).vtx_step (d := Sum.inr 1) (by simp)
      simp only [insC_α_inr1, insC_σ_inl] at this
      exact this
    · have := (K.insC w hw).vtx_step (d := Sum.inr 2) (by simp)
      simp only [insC_α_inr2, insC_σ_inl] at this
      exact this

/-- A step of `K` other than the one starting at `α w` is an equivalence in the insertion. -/
lemma insC_step_lift {d : D} (hd : K.α d ≠ d) (hdw : d ≠ K.α w) :
    (⟦Sum.inl d⟧ : (K.insC w hw).Vtx) = ⟦Sum.inl (K.σ (K.α d))⟧ := by
  by_cases h1 : d = w
  · rw [h1]
    have e1 := (K.insC w hw).vtx_step (d := Sum.inl w) (by simp)
    simp only [insC_α_w, insC_σ_inr, hσ1] at e1
    have e2 := (K.insC w hw).vtx_step (d := Sum.inr 2) (by simp)
    simp only [insC_α_inr2, insC_σ_inl] at e2
    exact e1.trans e2
  · have := (K.insC w hw).vtx_step (d := Sum.inl d) (by rw [insC_α_of K w hw h1 hdw]; exact fun h => hd (Sum.inl_injective h))
    rw [insC_α_of K w hw h1 hdw] at this
    exact this

/-- `σ ∘ α` as a permutation. -/
def ρPerm : Equiv.Perm D := (Function.Involutive.toPerm K.α K.α2).trans K.σPerm

lemma ρPerm_apply (d : D) : K.ρPerm d = K.σ (K.α d) := rfl

lemma ρPerm_pow_succ (k : ℕ) (d : D) : (K.ρPerm ^ (k + 1)) d = K.ρPerm ((K.ρPerm ^ k) d) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

/-- At a puncture, the cycle of corners minus one step stays connected. -/
lemma insC_vtx_αw_σw (hP : K.EndPunct w) :
    (⟦Sum.inl (K.α w)⟧ : (K.insC w hw).Vtx) = ⟦Sum.inl (K.σ w)⟧ := by
  classical
  have hsc : (K.ρPerm).SameCycle (K.σ w) (K.α w) := by
    refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
    simp [ρPerm_apply, K.α2]
  have hex : ∃ k : ℕ, (K.ρPerm ^ k) (K.σ w) = K.α w := hsc.exists_nat_pow_eq
  let k := Nat.find hex
  have hk : (K.ρPerm ^ k) (K.σ w) = K.α w := Nat.find_spec hex
  have key : ∀ j, j ≤ k → (⟦(K.ρPerm ^ j) (K.σ w)⟧ : K.Vtx) = ⟦K.α w⟧ ∧
      (⟦Sum.inl ((K.ρPerm ^ j) (K.σ w))⟧ : (K.insC w hw).Vtx) = ⟦Sum.inl (K.σ w)⟧ := by
    intro j
    induction j with
    | zero => intro _; exact ⟨(K.vtx_αw_σw w hw).symm, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hne : (K.ρPerm ^ j) (K.σ w) ≠ K.α w := Nat.find_min hex (show j < k by omega)
      have hgl : K.α ((K.ρPerm ^ j) (K.σ w)) ≠ (K.ρPerm ^ j) (K.σ w) := hP _ ih1
      rw [ρPerm_pow_succ, ρPerm_apply]
      refine ⟨?_, ?_⟩
      · rw [← K.vtx_step hgl]; exact ih1
      · rw [← K.insC_step_lift w hw hgl hne]; exact ih2
  have := (key k le_rfl).2
  rw [hk] at this
  exact this

/-- Marked points of old darts in the insertion (at a puncture) are those of `K`. -/
lemma insC_vtx_inl_iff (hP : K.EndPunct w) (a b : D) :
    (⟦Sum.inl a⟧ : (K.insC w hw).Vtx) = ⟦Sum.inl b⟧ ↔ (⟦a⟧ : K.Vtx) = ⟦b⟧ := by
  constructor
  · intro h
    exact K.insC_eqv_proj w hw (Quotient.exact h)
  · intro h
    have key : ∀ a b, EqvGen K.RotStep a b → (⟦Sum.inl a⟧ : (K.insC w hw).Vtx) = ⟦Sum.inl b⟧ := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        obtain ⟨hx, rfl⟩ := hxy
        by_cases hxw : x = K.α w
        · rw [hxw, K.α2]
          exact K.insC_vtx_αw_σw w hw hP
        · exact K.insC_step_lift w hw hx hxw
      | refl => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact key a b (Quotient.exact h)

lemma insC_vtx_iff (hP : K.EndPunct w) (x y : D ⊕ Fin 3) :
    (⟦x⟧ : (K.insC w hw).Vtx) = ⟦y⟧ ↔ (⟦K.hπ w x⟧ : K.Vtx) = ⟦K.hπ w y⟧ := by
  rw [K.insC_vtx_proj w hw x, K.insC_vtx_proj w hw y, K.insC_vtx_inl_iff w hw hP]

lemma numV_insC (hP : K.EndPunct w) : (K.insC w hw).numV = K.numV := by
  classical
  let f : (K.insC w hw).Vtx → K.Vtx :=
    Quotient.lift (fun x => (⟦K.hπ w x⟧ : K.Vtx)) (fun a b hab => K.insC_eqv_proj w hw hab)
  have hbij : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun v => ?_⟩
    · induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      exact (K.insC_vtx_iff w hw hP _ _).mpr hpq
    · induction v using Quotient.inductionOn with
      | h d => exact ⟨⟦Sum.inl d⟧, rfl⟩
  exact Fintype.card_of_bijective hbij

/-- The insertion keeps the boundary successor of old boundary segments. -/
lemma bsucc_insC (hP : K.EndPunct w) {b : D} (hb : K.α b = b) :
    (K.insC w hw).bsucc (Sum.inl b) = Sum.inl (K.bsucc b) := by
  have hb' : (K.insC w hw).α (Sum.inl b) = Sum.inl b := (insC_inl_bdry_iff K w hw b).mpr hb
  have h1 := K.bsucc_spec hb
  rw [(K.insC w hw).bsucc_eq_iff hb' ((insC_inl_bdry_iff K w hw _).mpr h1.1)]
  show (⟦Sum.inl (K.bsucc b)⟧ : (K.insC w hw).Vtx) = ⟦Sum.inl (K.σ b)⟧
  rw [K.insC_vtx_inl_iff w hw hP]; exact h1.2

/-- The new boundary segment forms a boundary component with one marked point. -/
lemma bsucc_insC_inr0 (hP : K.EndPunct w) : (K.insC w hw).bsucc (Sum.inr 0) = Sum.inr 0 := by
  rw [(K.insC w hw).bsucc_eq_iff (by simp) (by simp)]
  show (⟦Sum.inr 0⟧ : (K.insC w hw).Vtx) = ⟦Sum.inr 1⟧
  rw [K.insC_vtx_iff w hw hP]
  exact K.vtx_αw_σw w hw

end vtx

/-! ### Connectivity and counts -/

lemma Connected.of_map {D2 : Type*} [Fintype D2] [DecidableEq D2] {G : Gluing D} {H : Gluing D2}
    (hG : G.Connected) (f : D → D2) (hf : Function.Surjective f)
    (hstep : ∀ x y, G.CStep x y → ReflTransGen H.CStep (f x) (f y)) : H.Connected := by
  intro a b
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  have := hG x y
  induction this with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)

section conn

variable (K : Gluing D) (w : D) (hw : K.α w ≠ w)

lemma cstep_σ (H : Gluing D) (x : D) : ReflTransGen H.CStep x (H.σ x) := ReflTransGen.single (Or.inl rfl)
lemma cstep_α (H : Gluing D) (x : D) : ReflTransGen H.CStep x (H.α x) := ReflTransGen.single (Or.inr rfl)

lemma connected_of_insC (h : (K.insC w hw).Connected) : K.Connected := by
  have sσ := fun x => cstep_σ K x
  have sα := fun x => cstep_α K x
  refine h.of_map (K.hπ w) (fun d => ⟨Sum.inl d, rfl⟩) ?_
  intro x y hxy
  rcases hxy with rfl | rfl
  · rcases x with d | i
    · exact sσ d
    · fin_cases i
      · -- `α w ⇝ σ w`
        show ReflTransGen K.CStep (K.α w) (K.σ w)
        exact (sα (K.α w)).trans (by rw [K.α2]; exact sσ w)
      · show ReflTransGen K.CStep (K.σ w) (K.σ (K.α w))
        have a1 := sσ (K.σ w); have a2 := sσ (K.σ (K.σ w)); rw [K.σ3] at a2
        exact a1.trans (a2.trans ((sα w).trans (sσ (K.α w))))
      · show ReflTransGen K.CStep (K.σ (K.α w)) (K.α w)
        have a1 := sσ (K.σ (K.α w)); have a2 := sσ (K.σ (K.σ (K.α w))); rw [K.σ3] at a2
        exact a1.trans a2
  · rcases x with d | i
    · by_cases h1 : d = w
      · subst h1; simp only [insC_α_w]; exact sσ d
      by_cases h2 : d = K.α w
      · subst h2; simp only [insC_α_αw]; exact sσ (K.α w)
      · rw [insC_α_of K w hw h1 h2]; exact sα d
    · fin_cases i
      · exact ReflTransGen.refl
      · show ReflTransGen K.CStep (K.σ w) w
        have a1 := sσ (K.σ w); have a2 := sσ (K.σ (K.σ w)); rw [K.σ3] at a2
        exact a1.trans a2
      · show ReflTransGen K.CStep (K.σ (K.α w)) (K.α w)
        have a1 := sσ (K.σ (K.α w)); have a2 := sσ (K.σ (K.σ (K.α w))); rw [K.σ3] at a2
        exact a1.trans a2

lemma connected_insC (hK : K.Connected) : (K.insC w hw).Connected := by
  let H := K.insC w hw
  have sσ : ∀ x, ReflTransGen H.CStep x (H.σ x) := fun x => cstep_σ H x
  have sα : ∀ x, ReflTransGen H.CStep x (H.α x) := fun x => cstep_α H x
  -- lift paths of `K`
  have lift : ∀ a b, ReflTransGen K.CStep a b → ReflTransGen H.CStep (Sum.inl a) (Sum.inl b) := by
    intro a b hab
    induction hab with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.trans ?_
      rename_i x y _
      rcases hbc with rfl | rfl
      · exact sσ (Sum.inl x)
      · by_cases h1 : x = w
        · subst h1
          have a1 := sα (Sum.inl x); simp only [H, insC_α_w] at a1
          have a2 := sσ (Sum.inr 1); simp only [H, insC_σ_inr, hσ1] at a2
          have a3 := sα (Sum.inr 2); simp only [H, insC_α_inr2] at a3
          exact a1.trans (a2.trans a3)
        by_cases h2 : x = K.α w
        · subst h2
          have a1 := sα (Sum.inl (K.α w)); simp only [H, insC_α_αw] at a1
          have a2 := sσ (Sum.inr 2); simp only [H, insC_σ_inr, hσ2] at a2
          have a3 := sσ (Sum.inr 0); simp only [H, insC_σ_inr, hσ0] at a3
          have a4 := sα (Sum.inr 1); simp only [H, insC_α_inr1] at a4
          rw [K.α2]
          exact a1.trans (a2.trans (a3.trans a4))
        · have a1 := sα (Sum.inl x); simp only [H, insC_α_of K w hw h1 h2] at a1
          exact a1
  -- every dart reaches some `inl` dart and is reached from one
  have toL : ∀ x, ∃ a, ReflTransGen H.CStep x (Sum.inl a) := by
    rintro (d | i)
    · exact ⟨d, ReflTransGen.refl⟩
    · fin_cases i
      · have a3 := sσ (Sum.inr 0); simp only [H, insC_σ_inr, hσ0] at a3
        have a4 := sα (Sum.inr 1); simp only [H, insC_α_inr1] at a4
        exact ⟨w, a3.trans a4⟩
      · exact ⟨w, by simpa [H] using sα (Sum.inr 1)⟩
      · exact ⟨K.α w, by simpa [H] using sα (Sum.inr 2)⟩
  have fromL : ∀ x, ∃ a, ReflTransGen H.CStep (Sum.inl a) x := by
    rintro (d | i)
    · exact ⟨d, ReflTransGen.refl⟩
    · fin_cases i
      · have a1 := sα (Sum.inl (K.α w)); simp only [H, insC_α_αw] at a1
        have a2 := sσ (Sum.inr 2); simp only [H, insC_σ_inr, hσ2] at a2
        exact ⟨K.α w, a1.trans a2⟩
      · exact ⟨w, by simpa [H] using sα (Sum.inl w)⟩
      · exact ⟨K.α w, by simpa [H] using sα (Sum.inl (K.α w))⟩
  intro x y
  obtain ⟨a, ha⟩ := toL x
  obtain ⟨b, hb⟩ := fromL y
  exact ha.trans ((lift a b (hK a b)).trans hb)

lemma gluedCount_insC : (K.insC w hw).gluedCount = K.gluedCount + 2 := by
  classical
  unfold gluedCount
  have hl : ∀ d, (K.insC w hw).α (Sum.inl d) ≠ Sum.inl d ↔ K.α d ≠ d := by
    intro d; rw [not_iff_not, insC_inl_bdry_iff]
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  have : ∀ i : Fin 3, (K.insC w hw).α (Sum.inr i) ≠ Sum.inr i ↔ i ≠ 0 := by
    intro i; fin_cases i <;> simp
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hl), Fintype.card_congr (Equiv.subtypeEquivRight this)]
  simp

lemma card_insC : Fintype.card (D ⊕ Fin 3) = Fintype.card D + 3 := by simp

end conn

end Gluing

end QuiverMutation.Surfaces
