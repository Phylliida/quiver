import QuiverMutation.SmallCancel.Corridor.Genus

/-!
# Deleting an edge with the same face on both sides (corridor layer, part 2)

`docs/collatz/BAND-BLUEPRINT.md`, §8. In a planar map (`Euler`) an edge whose two sides lie on the same face is a
bridge. **`split_spec`**: deleting it (two face-splitting swaps) splits the face `a A₁ ā A₂` into the faces `A₁`
and `A₂`, turns `{a, ā}` into a ghost, keeps every other face and the Euler invariant, and `A₁`, `A₂` lie in
**different components**. The proof counts `Qv`: both swaps split a face and a vertex, so `Qv` would rise by `8`
unless each swap also splits a component (`Qv_nonpos`).
-/

namespace SmallCancel.Diagram

open Equiv

section Comp

variable {D : Type*} [DecidableEq D] [Finite D] {π ρ : Perm D} {x y : D}

/-- If `x, y` are joined after the swap, the old components are coarser-or-equal. -/
theorem compSetoid_le_of_comp (hxy : compSetoid (swap x y * π) ρ x y) :
    compSetoid π ρ ≤ compSetoid (swap x y * π) ρ := by
  intro a b hab
  induction hab with
  | rel a b h =>
    rcases h with h | h
    · rcases sameCycle_le_link (π := π) (x := x) (y := y) (⟨1, by simp [h]⟩ : π.SameCycle a b) with
        h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact compSetoid_of_sameCycle h'
      · exact (compSetoid _ ρ).trans (compSetoid_of_sameCycle (show (swap x y * π).SameCycle a x from h1))
          ((compSetoid _ ρ).trans hxy (compSetoid_of_sameCycle (show (swap x y * π).SameCycle y b from h2)))
      · exact (compSetoid _ ρ).trans (compSetoid_of_sameCycle (show (swap x y * π).SameCycle a y from h1))
          ((compSetoid _ ρ).trans ((compSetoid _ ρ).symm hxy)
            (compSetoid_of_sameCycle (show (swap x y * π).SameCycle x b from h2)))
    · rw [← h]; exact compSetoid_rho a
  | refl => exact (compSetoid _ ρ).refl _
  | symm _ _ _ ih => exact (compSetoid _ ρ).symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact (compSetoid _ ρ).trans ih1 ih2

theorem comp_le_of_comp (hxy : compSetoid (swap x y * π) ρ x y) : comp (swap x y * π) ρ ≤ comp π ρ :=
  card_quot_le (compSetoid_le_of_comp hxy)

/-- If `x, y` are joined before the swap, the new components are finer-or-equal. -/
theorem compSetoid_swap_le (hxy : compSetoid π ρ x y) : compSetoid (swap x y * π) ρ ≤ compSetoid π ρ := by
  intro a b hab
  induction hab with
  | rel a b h =>
    rcases h with h | h
    · rw [← h]
      simp only [Perm.coe_mul, Function.comp_apply]
      have hstep : compSetoid π ρ a (π a) := Relation.EqvGen.rel _ _ (Or.inl rfl)
      by_cases h1 : π a = x
      · rw [h1, swap_apply_left]; exact (compSetoid π ρ).trans (h1 ▸ hstep) hxy
      · by_cases h2 : π a = y
        · rw [h2, swap_apply_right]; exact (compSetoid π ρ).trans (h2 ▸ hstep) ((compSetoid π ρ).symm hxy)
        · rw [swap_apply_of_ne_of_ne h1 h2]; exact hstep
    · rw [← h]; exact compSetoid_rho a
  | refl => exact (compSetoid π ρ).refl _
  | symm _ _ _ ih => exact (compSetoid π ρ).symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact (compSetoid π ρ).trans ih1 ih2

end Comp

variable {E : Type*} [Fintype E] [DecidableEq E] {φ : Perm (E × Bool)}

/-- **Deleting a bridge.** -/
theorem split_spec (he : Euler φ) {a h₁ h₂ : E × Bool} {B₁ B₂ : List (E × Bool)}
    (hc : Cyc φ a (h₁ :: B₁ ++ rev a :: h₂ :: B₂)) :
    ∃ φ', Euler φ' ∧ ghost φ' a ∧ Cyc φ' h₁ B₁ ∧ Cyc φ' h₂ B₂ ∧
      (∀ z C, Cyc φ z C → a ∉ z :: C → Cyc φ' z C) ∧ (∀ w, ghost φ w → ghost φ' w) ∧
      ¬ compSetoid φ' rev h₁ h₂ := by
  have hnd := hc.nodup
  -- step 1: split off `A₂`
  have hc1 : Cyc φ a ((h₁ :: B₁ ++ [rev a]) ++ h₂ :: B₂) := by simpa using hc
  obtain ⟨hA, hB2⟩ := hc1.split
  set φ₁ := swap a h₂ * φ with hφ₁
  -- step 2: split off `A₁`
  have hrot : Cyc φ₁ (rev a) ([a] ++ h₁ :: B₁) := by
    have := Cyc.rotate (A := h₁ :: B₁) (B := []) (by simpa using hA)
    simpa using this
  obtain ⟨hG, hB1⟩ := hrot.split
  set φ' := swap (rev a) h₁ * φ₁ with hφ'
  have hgh : ghost φ' a := (ghost_iff_rev a).2 (by
    have hG' : Cyc φ' (rev a) [rev (rev a)] := by rw [rev_rev]; exact hG
    exact hG'.ghost)
  -- unchanged faces
  have hface : ∀ w, w ∈ a :: (h₁ :: B₁ ++ rev a :: h₂ :: B₂) → φ.SameCycle a w := fun w hw =>
    (hc.sameCycle_iff).2 hw
  have hkeep : ∀ z C, Cyc φ z C → a ∉ z :: C → Cyc φ' z C := by
    intro z C hz ha
    have hout : ∀ w, φ.SameCycle a w → w ∉ z :: C := fun w hw hm =>
      ha ((hz.sameCycle_iff).1 (((hz.sameCycle_iff).2 hm).trans hw.symm))
    have h1 : Cyc φ₁ z C := hz.of_not_mem (hout a (Perm.SameCycle.refl _ _))
      (hout h₂ (hface h₂ (by simp)))
    exact h1.of_not_mem (hout (rev a) (hface _ (by simp))) (hout h₁ (hface h₁ (by simp)))
  -- the swapped pairs
  have hra : φ (rev a) = h₂ := by
    have := Cyc.rotate (A := h₁ :: B₁) (B := h₂ :: B₂) hc
    exact this.apply_head
  have h1a : φ₁ a = h₁ := hA.apply_head
  have hah2 : a ≠ h₂ := by
    intro e; rw [List.nodup_cons] at hnd; exact hnd.1 (e ▸ by simp)
  have hrh1 : rev a ≠ h₁ := by
    intro e; have := hnd; rw [List.nodup_cons] at this
    have h' := this.2; rw [List.cons_append, List.nodup_cons] at h'
    exact h'.1 (e ▸ by simp)
  have hsF1 : φ.SameCycle a h₂ := hface h₂ (by simp)
  have hsV1 : (φ * rev).SameCycle a h₂ := ⟨1, by simp [hra]⟩
  have hsF2 : φ₁.SameCycle (rev a) h₁ := (hrot.sameCycle_iff).2 (by simp)
  have hsV2 : (φ₁ * rev).SameCycle (rev a) h₁ := ⟨1, by simp [rev_rev, h1a]⟩
  have hF1 : numF φ₁ = numF φ + 1 := cyc_swap_split hah2 hsF1
  have hV1 : numV φ₁ = numV φ + 1 := by rw [hφ₁, numV_swap]; exact cyc_swap_split hah2 hsV1
  have hC1 : numC φ₁ ≤ numC φ + 1 := comp_swap_le
  have hF2 : numF φ' = numF φ₁ + 1 := cyc_swap_split hrh1 hsF2
  have hV2 : numV φ' = numV φ₁ + 1 := by rw [hφ', numV_swap]; exact cyc_swap_split hrh1 hsV2
  have hC2 : numC φ' ≤ numC φ₁ + 1 := comp_swap_le
  have hQ0 := Qv_eq_zero_of_euler he
  have hQ' := Qv_nonpos _ φ' rfl
  unfold Qv at hQ0 hQ'
  have hC1e : numC φ₁ = numC φ + 1 := by omega
  refine ⟨φ', ?_, hgh, hB1, ?_, hkeep, fun w hw => ?_, ?_⟩
  · unfold Euler; omega
  · have hn1 : ((h₁ :: B₁) ++ (rev a :: h₂ :: B₂)).Nodup := by
      have := (List.nodup_cons.1 hnd).2; exact this
    rw [List.nodup_append] at hn1
    refine hB2.of_not_mem (List.nodup_cons.1 hn1.2.1).1 (fun h => ?_)
    exact hn1.2.2 h₁ List.mem_cons_self h₁ (List.mem_cons_of_mem _ h) rfl
  · have hwa : a ∉ w :: [rev w] := by
      intro h
      have hag : ghost φ a := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hw
        · exact hw.rev_ghost
      have := hc.unique hag.cyc
      have hl := congrArg List.length this
      simp at hl
    exact (hkeep w [rev w] hw.cyc hwa).ghost
  · intro hcon
    have h1 : compSetoid φ₁ rev h₁ h₂ := compSetoid_swap_le (compSetoid_of_sameCycle hsF2) hcon
    have h2 : compSetoid φ₁ rev a h₁ := compSetoid_of_sameCycle ((hA.sameCycle_iff).2 (by simp))
    have h3 : compSetoid (swap a h₂ * φ) rev a h₂ := (compSetoid φ₁ rev).trans h2 h1
    have := comp_le_of_comp h3
    change numC φ₁ ≤ numC φ at this
    omega

end SmallCancel.Diagram
