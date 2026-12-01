import QuiverMutation.SmallCancel.Diagram.Labeled

/-!
# Removing an edge from its faces (diagram layer, part 9)

`removeEdge_spec`: the two darts of an edge are taken out of their face cycles and become a ghost (three swaps:
two φ-splits and one φ-merge of two fixed points which splits a vertex). Topologically this contracts the edge.
The faces of `a` and `rev a` lose these darts; all other faces are unchanged.
-/

namespace SmallCancel.Diagram

open Equiv

set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem Cyc.of_append' {D : Type*} [DecidableEq D] {π : Perm D} {x y : D} {X U W : List D}
    (h : Cyc π x X) (hX : x :: X = U ++ y :: W) : Cyc π y (W ++ U) := by
  cases U with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hX
    obtain ⟨rfl, rfl⟩ := hX
    simpa using h
  | cons u U' =>
    simp only [List.cons_append, List.cons.injEq] at hX
    obtain ⟨rfl, rfl⟩ := hX
    exact h.rotate

/-- Split off the first dart of a face as a fixed point. -/
theorem split_first {φ : Perm (E × Bool)} {a : E × Bool} {A : List (E × Bool)} (hA : Cyc φ a A)
    (he : Euler φ) : Euler (swap a (φ a) * φ) ∧ (swap a (φ a) * φ) a = a ∧
      (∀ x X, A = x :: X → Cyc (swap a (φ a) * φ) x X) ∧
      (∀ z C, Cyc φ z C → a ∉ z :: C → Cyc (swap a (φ a) * φ) z C) := by
  have hdis : ∀ z C, Cyc φ z C → a ∉ z :: C → φ a ∉ z :: C := by
    intro z C hz ha hφ
    exact ha ((hz.sameCycle_iff).1 (((hz.sameCycle_iff).2 hφ).trans
      (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)).symm))
  cases A with
  | nil =>
    have h1 : φ a = a := hA.apply_self
    rw [h1, swap_self, Perm.refl_mul]
    exact ⟨he, h1, fun x X h => absurd h (by simp), fun z C hz _ => hz⟩
  | cons x X =>
    have hx : φ a = x := hA.apply_head
    have hsp := Cyc.split (A := []) (B := X) (by simpa using hA)
    rw [hx]
    have hnd := hA.nodup
    have hax : a ≠ x := fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
    refine ⟨euler_swap_split hax ((hA.sameCycle_iff).2 (by simp)) he, hsp.1.apply_self, ?_, ?_⟩
    · intro x' X' h; obtain ⟨rfl, rfl⟩ := List.cons.inj h; exact hsp.2
    · intro z C hz ha
      exact hz.of_not_mem ha (fun h => hdis z C hz ha (hx ▸ h))

/-- **Removing an edge.** -/
theorem removeEdge_spec {φ : Perm (E × Bool)} (a : E × Bool) (he : Euler φ) :
    ∃ φ', Euler φ' ∧ ghost φ' a ∧
      (∀ z C, Cyc φ z C → a ∉ z :: C → rev a ∉ z :: C → Cyc φ' z C) ∧
      (∀ A B, Cyc φ a A → Cyc φ (rev a) B → rev a ∉ A →
        (∀ x X, A = x :: X → Cyc φ' x X) ∧ (∀ y Y, B = y :: Y → Cyc φ' y Y)) ∧
      (∀ A₁ A₂, Cyc φ a (A₁ ++ rev a :: A₂) → ∀ x X, A₂ ++ A₁ = x :: X → Cyc φ' x X) := by
  obtain ⟨A, hA⟩ := exists_cyc φ a
  obtain ⟨he₁, ha₁, hfirst₁, hkeep₁⟩ := split_first hA he
  set φ₁ := swap a (φ a) * φ
  obtain ⟨B₁, hB₁⟩ := exists_cyc φ₁ (rev a)
  obtain ⟨he₂, hb₂, hfirst₂, hkeep₂⟩ := split_first hB₁ he₁
  set φ₂ := swap (rev a) (φ₁ (rev a)) * φ₁
  have ha₂ : φ₂ a = a := by
    show swap (rev a) (φ₁ (rev a)) (φ₁ a) = a
    rw [ha₁]
    refine swap_apply_of_ne_of_ne (Ne.symm (rev_ne a)) (fun h => rev_ne a (φ₁.injective ?_))
    rw [← h, ha₁]
  have hca : Cyc φ₂ a [] := ⟨List.nodup_singleton a, by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]; exact ha₂⟩
  have hcb : Cyc φ₂ (rev a) [] := ⟨List.nodup_singleton _, by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]; exact hb₂⟩
  have hdis : (a :: []).Disjoint (rev a :: []) := by simp; exact rev_ne a
  have hm := hca.merge hcb hdis
  set φ₃ := swap a (rev a) * φ₂
  have he₃ : Euler φ₃ := by
    refine euler_swap_mergeSplit (Ne.symm (rev_ne a)) (fun h => ?_) ⟨1, by simp [hb₂]⟩ he₂
    rw [hca.sameCycle_iff] at h; exact rev_ne a (by simpa using h)
  have hkeep₃ : ∀ z C, Cyc φ₂ z C → a ∉ z :: C → rev a ∉ z :: C → Cyc φ₃ z C :=
    fun z C hz h1 h2 => hz.of_not_mem h1 h2
  have hgh : Cyc φ₃ a [rev a] := by simpa using hm
  refine ⟨φ₃, he₃, hgh.ghost, ?_, ?_, ?_⟩
  · intro z C hz h1 h2
    exact hkeep₃ z C (hkeep₂ z C (hkeep₁ z C hz h1) h2) h1 h2
  · intro A' B hA' hB hrA
    have hAA : A' = A := hA'.unique hA
    subst hAA
    refine ⟨fun x X hx => ?_, fun y Y hy => ?_⟩
    · have h1 := hfirst₁ x X hx
      have hra : rev a ∉ x :: X := by rw [← hx]; exact hrA
      have hax : a ∉ x :: X := by
        rw [← hx]; exact (List.nodup_cons.1 hA'.nodup).1
      exact hkeep₃ x X (hkeep₂ x X h1 hra) hax hra
    · -- the face of `rev a` is untouched by the first swap
      have hB₁' : Cyc φ₁ (rev a) B := by
        refine hkeep₁ (rev a) B hB fun h => hrA ?_
        have := (hB.sameCycle_iff).2 h
        rcases List.mem_cons.1 ((hA'.sameCycle_iff).1 this.symm) with h' | h'
        · exact absurd h' (rev_ne a)
        · exact h'
      have hBB : B₁ = B := hB₁.unique hB₁'
      subst hBB
      have h2 := hfirst₂ y Y hy
      have hra : rev a ∉ y :: Y := by rw [← hy]; exact (List.nodup_cons.1 hB.nodup).1
      have hax : a ∉ y :: Y := by
        intro h
        have h' : a ∈ B₁ := by rw [hy]; exact h
        have := (hB.sameCycle_iff).2 (List.mem_cons_of_mem _ h')
        exact hrA (by
          rcases List.mem_cons.1 ((hA'.sameCycle_iff).1 this.symm) with h'' | h''
          · exact absurd h'' (rev_ne a)
          · exact h'')
      exact hkeep₃ y Y h2 hax hra
  · intro A₁ A₂ hA' x X hx
    have hAA : A₁ ++ rev a :: A₂ = A := hA'.unique hA
    obtain ⟨x₀, X₀, hx₀⟩ : ∃ x₀ X₀, A = x₀ :: X₀ := by
      cases hh : A with
      | nil => rw [hh] at hAA; simp at hAA
      | cons x₀ X₀ => exact ⟨x₀, X₀, rfl⟩
    have h1 := hfirst₁ x₀ X₀ hx₀
    have h1' : Cyc φ₁ (rev a) (A₂ ++ A₁) := h1.of_append' (by rw [← hx₀, ← hAA])
    have hBB : B₁ = A₂ ++ A₁ := hB₁.unique h1'
    have h2 := hfirst₂ x X (by rw [hBB, hx])
    have hnd := hA'.nodup
    have hra : rev a ∉ x :: X := by
      rw [← hx]
      have hnd2 := (List.nodup_middle.1 (List.nodup_cons.1 hnd).2)
      intro h
      apply (List.nodup_cons.1 hnd2).1
      simp only [List.mem_append] at h ⊢
      tauto
    have hax : a ∉ x :: X := by
      rw [← hx]
      intro h
      have hnd' := (List.nodup_cons.1 hnd).1
      apply hnd'
      simp only [List.mem_append, List.mem_cons] at h ⊢
      tauto
    exact hkeep₃ x X h2 hax hra

end SmallCancel.Diagram
