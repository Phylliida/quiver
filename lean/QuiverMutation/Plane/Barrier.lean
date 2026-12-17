import QuiverMutation.Plane.Rank
/-! First-repetition barrier for reference priorities, adapted from DyadicDescent.TwoSweep. -/
namespace QuiverMutation.Plane
open Matrix DyadicDescent
variable {n : ℕ}
/-- **The facts about a completed sweep.** -/
structure Done (U : Mat n) (f : Fin n → ℕ) (st0 : Basis n) (x y : Fin n) (st' : Basis n) : Prop where
  low : ∀ l, f l < f y → st'.X l = st0.X l
  ychg : st'.X y = st0.X y - st0.contact U x y • st0.X x
  posx : pos st' x = pos st0 y
  poso : ∀ l, l ≠ x → pos st' l = shiftPos (pos st0 x) (pos st0 y) (pos st0 l)
  orth : ∀ z, f z < f y →
    (pos st0 x < pos st0 z ∧ pos st0 z < pos st0 y ∨ pos st0 y < pos st0 z ∧ pos st0 z < pos st0 x) →
    st0.contact U x z = 0
/-- **The two-sweep invariant.** -/
def Barrier (U : Mat n) (f : Fin n → ℕ) (st : Basis n) (comp : List (Fin n × Fin n)) : Prop :=
  comp = [] ∨ ∃ ys : Fin n,
    (∀ p ∈ comp, f p.2 ≤ f ys) ∧
    (∀ a b, a ≠ b → f a < f ys → f b < f ys → st.contact U a b ≤ 0) ∧
    (∀ x0, (x0, ys) ∈ comp → f x0 < f ys) ∧
    (∀ x0, (x0, ys) ∈ comp → st.contact U x0 ys < 0 ∨
      ∃ x', f x' < f ys ∧ Between st ys x' x0 ∧ st.contact U x0 x' < 0) ∧
    (∀ x0, (x0, ys) ∈ comp → ∀ x', f x' < f ys → Between st ys x' x0 → st.contact U x0 x' < 0 →
      (x', ys) ∈ comp)


section Step
variable {U : Mat n} {f : Fin n → ℕ} (inj : Function.Injective f) {st st' : Basis n}
  {x y : Fin n} (sel : Pick U f st x y) (hC : Done U f st x y st')
  (self : st.contact U x x = 2)
include sel
/-- `π(y) ≥ π(ys)` for the chosen label. -/
lemma chosen_ge {ys : Fin n}
    (hM2 : ∀ a b, a ≠ b → f a < f ys → f b < f ys → st.contact U a b ≤ 0) :
    f ys ≤ f y := by
  obtain ⟨hxy, hpos⟩ := And.intro sel.earlier sel.positive
  by_contra h; push Not at h
  have hne : x ≠ y := fun e => by rw [e] at hxy; exact lt_irrefl _ hxy
  have := hM2 x y hne (lt_trans hxy h) h
  omega

include inj hC
/-- **The guard never fires.** -/
theorem guard_valid {comp : List (Fin n × Fin n)} (hTI : Barrier U f st comp) : (x, y) ∉ comp := by
  intro hmem
  obtain ⟨hxy, hpos⟩ := And.intro sel.earlier sel.positive
  rcases hTI with h | ⟨ys, hM1, hM2, -, hJ1, -⟩
  · rw [h] at hmem; simp at hmem
  have hge := chosen_ge sel hM2
  have hle := hM1 _ hmem
  simp only at hle
  have hyys : y = ys := inj (le_antisymm hle hge)
  subst hyys
  rcases hJ1 x hmem with h | ⟨x', hx', hbtw, hneg⟩
  · omega
  · have := hC.orth x' hx' (by
      unfold Between at hbtw
      rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨h1, h2⟩
      · left; exact ⟨h1, h2⟩)
    omega

include self
/-- **The invariant passes to the next interval step.** -/
theorem barrier_step {comp : List (Fin n × Fin n)} (hTI : Barrier U f st comp) (hnm : (x, y) ∉ comp) :
    Barrier U f st' ((x, y) :: comp) := by
  obtain ⟨hxy, hpos⟩ := And.intro sel.earlier sel.positive
  have hne : x ≠ y := fun e => by rw [e] at hxy; exact lt_irrefl _ hxy
  have hlow := sel.low
  -- contacts of unchanged labels
  have hGlow : ∀ a b, f a < f y → f b < f y → st'.contact U a b = st.contact U a b := by
    intro a b ha hb; simp only [Basis.contact, hC.low a ha, hC.low b hb]
  have hGy : ∀ a, f a < f y → st'.contact U a y = st.contact U a y - st.contact U x y * st.contact U a x := by
    intro a ha
    have e : st.X y - st.contact U x y • st.X x = (1 : ℤ) • st.X y + (-(st.contact U x y)) • st.X x := by
      rw [one_smul, neg_smul, sub_eq_add_neg]
    unfold Basis.contact at ⊢; rw [hC.low a ha, hC.ychg, e, bil_lin2r]
    unfold Basis.contact; ring
  have hxy' : st'.contact U x y < 0 := by
    rw [hGy x hxy, self]; nlinarith
  have hpx : pos st x ≠ pos st y := fun h => hne (pos_inj h)
  have hpos' : ∀ l, l ≠ x → pos st' l = shiftPos (pos st x) (pos st y) (pos st l) := hC.poso
  have hbtw' : ∀ a b c, a ≠ x → b ≠ x → c ≠ x → (Between st' a b c ↔ Between st a b c) := by
    intro a b c ha hb hc
    unfold Between
    rw [hpos' a ha, hpos' b hb, hpos' c hc]
    exact btw_shift hpx (fun h => ha (pos_inj h)) (fun h => hb (pos_inj h)) (fun h => hc (pos_inj h))
  -- after the sweep nothing lies strictly between `y` and `x`
  have hadj : ∀ l, ¬ Between st' y l x := by
    intro l hl
    unfold Between at hl
    have hyx := hC.posx
    have hyy := hpos' y (Ne.symm hne)
    unfold shiftPos at hyy
    by_cases hlx : l = x
    · subst hlx; rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · by_cases hly : l = y
      · subst hly; rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hl' := hpos' l hlx
      have hlx' : pos st l ≠ pos st x := fun h => hlx (pos_inj h)
      have hly' : pos st l ≠ pos st y := fun h => hly (pos_inj h)
      unfold shiftPos at hl'
      split_ifs at hyy hl' <;> rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  -- the old `ys` (if any) has priority `≤ π(y)`; pairs with second component `y` are old only if `y = ys`
  have hold : ∀ x0, (x0, y) ∈ comp → (∃ ys, Barrier U f st comp ∧ ys = y ∧ (∀ p ∈ comp, f p.2 ≤ f ys) ∧
      (∀ a b, a ≠ b → f a < f ys → f b < f ys → st.contact U a b ≤ 0) ∧
      (∀ x0, (x0, ys) ∈ comp → f x0 < f ys) ∧
      (∀ x0, (x0, ys) ∈ comp → st.contact U x0 ys < 0 ∨
        ∃ x', f x' < f ys ∧ Between st ys x' x0 ∧ st.contact U x0 x' < 0) ∧
      (∀ x0, (x0, ys) ∈ comp → ∀ x', f x' < f ys → Between st ys x' x0 → st.contact U x0 x' < 0 →
        (x', ys) ∈ comp)) := by
    intro x0 hm
    rcases hTI with h | ⟨ys, hM1, hM2, hML, hJ1, hJ2⟩
    · rw [h] at hm; simp at hm
    · have hge := chosen_ge sel hM2
      have hle := hM1 _ hm
      simp only at hle
      have : y = ys := inj (le_antisymm hle hge)
      exact ⟨ys, Or.inr ⟨ys, hM1, hM2, hML, hJ1, hJ2⟩, this.symm, hM1, hM2, hML, hJ1, hJ2⟩
  right
  refine ⟨y, fun p hp => ?_, fun a b hab ha hb => ?_, fun x0 hm => ?_, fun x0 hm => ?_,
    fun x0 hm x' hx' hb' hneg => ?_⟩
  · -- (M1)
    rcases List.mem_cons.1 hp with rfl | hp
    · exact le_refl _
    · rcases hTI with h | ⟨ys, hM1, hM2, -, -, -⟩
      · rw [h] at hp; simp at hp
      · exact le_trans (hM1 p hp) (chosen_ge sel hM2)
  · -- (M2)
    rw [hGlow a b ha hb]; exact hlow a b hab ha hb
  · -- (Mlow)
    rcases List.mem_cons.1 hm with h | hm
    · simp only [Prod.mk.injEq] at h; rw [h.1]; exact hxy
    · obtain ⟨ys, -, rfl, -, -, hML, -, -⟩ := hold x0 hm
      exact hML x0 hm
  · -- (J1)
    rcases List.mem_cons.1 hm with h | hm
    · simp only [Prod.mk.injEq] at h; rw [h.1]; exact Or.inl hxy'
    · obtain ⟨ys, -, rfl, -, hM2, hML, hJ1, hJ2⟩ := hold x0 hm
      have hx0 := hML x0 hm
      have hx0x : x0 ≠ x := fun h => hnm (h ▸ hm)
      have hGx0x : st.contact U x0 x ≤ 0 := hM2 x0 x hx0x hx0 hxy
      rw [hGy x0 hx0]
      rcases lt_or_eq_of_le hGx0x with hlt | heq
      · -- `x` lands between `ys` and `x0`
        right
        refine ⟨x, hxy, ?_, by rw [hGlow x0 x hx0 hxy]; exact hlt⟩
        have h1 : ¬ Between st ys x x0 := fun h => hnm (hJ2 x0 hm x hxy h hlt)
        have h2 : ¬ ((pos st x < pos st x0 ∧ pos st x0 < pos st ys) ∨
            (pos st ys < pos st x0 ∧ pos st x0 < pos st x)) := fun h => by
          have := hC.orth x0 hx0 h
          rw [Basis.symm] at this; omega
        have hx0y : x0 ≠ ys := fun h => by rw [h] at hx0; exact lt_irrefl _ hx0
        have d1 : pos st x0 ≠ pos st ys := fun h => hx0y (pos_inj h)
        have d2 : pos st x0 ≠ pos st x := fun h => hx0x (pos_inj h)
        unfold Between at h1 ⊢
        rw [hC.posx, hpos' ys (Ne.symm hne), hpos' x0 hx0x]
        unfold shiftPos
        split_ifs <;> omega
      · rw [heq, mul_zero, sub_zero]
        rcases hJ1 x0 hm with h | ⟨x', hx', hbtw, hneg⟩
        · exact Or.inl h
        · have hx'x : x' ≠ x := fun h => by rw [h] at hneg; omega
          right
          refine ⟨x', hx', ?_, by rw [hGlow x0 x' hx0 hx']; exact hneg⟩
          rw [hbtw' ys x' x0 (Ne.symm hne) hx'x hx0x]; exact hbtw
  · -- (J2)
    rcases List.mem_cons.1 hm with h | hm
    · simp only [Prod.mk.injEq] at h; rw [h.1] at hb'; exact absurd hb' (hadj x')
    · obtain ⟨ys, -, rfl, -, -, hML, -, hJ2⟩ := hold x0 hm
      have hx0 := hML x0 hm
      have hx0x : x0 ≠ x := fun h => hnm (h ▸ hm)
      by_cases hx'x : x' = x
      · rw [hx'x]; exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        rw [hGlow x0 x' hx0 hx'] at hneg
        rw [hbtw' ys x' x0 (Ne.symm hne) hx'x hx0x] at hb'
        exact hJ2 x0 hm x' hx' hb' hneg

end Step

end QuiverMutation.Plane
