import QuiverMutation.DyadicDescent.SweepDone

/-!
# The two-sweep lemma: the repeated-pair guard never fires on valid frames (`DESCENT-PROOF.md` Lemma 5.5)

`TwoInv st comp`: `comp = []`, or for some label `ys` (the chosen label of the last completed sweep)
* (M1) every pair in `comp` has second component of priority `≤ π(ys)`;
* (M2) the labels of priority below `ys` are pairwise obtuse;
* (Mlow) every `(x0, ys) ∈ comp` has `π(x0) < π(ys)`;
* (J1) for `(x0, ys) ∈ comp`: `G(x0, ys) < 0`, or a lower-priority `x'` strictly between `ys` and `x0` has
  `G(x0, x') < 0`;
* (J2) every such `x'` has `(x', ys) ∈ comp`.

`guard_valid`: a completed sweep's pair is never in `comp`; `twoinv_step`: the invariant passes to
`(x, y) :: comp`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ} {U : Mat n} {φ : Fin n → ℝ} {w : Fin n → ℤ} {C : Chamber U φ}

/-- `b` lies strictly between `a` and `c` in slot order. -/
def Btw (st : FState n) (a b c : Fin n) : Prop :=
  (posZ st a < posZ st b ∧ posZ st b < posZ st c) ∨ (posZ st c < posZ st b ∧ posZ st b < posZ st a)

/-- **The two-sweep invariant.** -/
def TwoInv (st : FState n) (comp : List (Fin n × Fin n)) : Prop :=
  comp = [] ∨ ∃ ys : Fin n,
    (∀ p ∈ comp, prio st p.2 ≤ prio st ys) ∧
    (∀ a b, a ≠ b → prio st a < prio st ys → prio st b < prio st ys → st.G a b ≤ 0) ∧
    (∀ x0, (x0, ys) ∈ comp → prio st x0 < prio st ys) ∧
    (∀ x0, (x0, ys) ∈ comp → st.G x0 ys < 0 ∨
      ∃ x', prio st x' < prio st ys ∧ Btw st ys x' x0 ∧ st.G x0 x' < 0) ∧
    (∀ x0, (x0, ys) ∈ comp → ∀ x', prio st x' < prio st ys → Btw st ys x' x0 → st.G x0 x' < 0 →
      (x', ys) ∈ comp)

lemma shiftPos_lt {px py b1 b2 : ℤ} (hp : px ≠ py) (h1 : b1 ≠ px) (h2 : b2 ≠ px) :
    shiftPos px py b1 < shiftPos px py b2 ↔ b1 < b2 := by
  unfold shiftPos
  split_ifs <;> omega

lemma btw_shift {px py a b c : ℤ} (hp : px ≠ py) (ha : a ≠ px) (hb : b ≠ px) (hc : c ≠ px) :
    ((shiftPos px py a < shiftPos px py b ∧ shiftPos px py b < shiftPos px py c) ∨
      (shiftPos px py c < shiftPos px py b ∧ shiftPos px py b < shiftPos px py a)) ↔
    ((a < b ∧ b < c) ∨ (c < b ∧ b < a)) := by
  rw [shiftPos_lt hp ha hb, shiftPos_lt hp hb hc, shiftPos_lt hp hc hb, shiftPos_lt hp hb ha]

section Step

variable (hU : IsUnitri U) {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T)
  {x y : Fin n} (hnp : nextPairD st = some (x, y)) {st' : FState n} {T' : Fin n → Vec n}
  (hV' : VInv w C st' T') (hC : Completed st T x y st' T')
include hU hV hnp hV' hC

lemma prio_eq' : prio st' = prio st := prio_eq_of hC.bl

/-- `π(y) ≥ π(ys)` for the chosen label. -/
lemma chosen_ge {comp : List (Fin n × Fin n)} {ys : Fin n}
    (hM2 : ∀ a b, a ≠ b → prio st a < prio st ys → prio st b < prio st ys → st.G a b ≤ 0) :
    prio st ys ≤ prio st y := by
  obtain ⟨hxy, hpos⟩ := mem_partners.1 (nextPairD_some hnp).1
  by_contra h; push Not at h
  have hne : x ≠ y := fun e => by rw [e] at hxy; exact lt_irrefl _ hxy
  have := hM2 x y hne (lt_trans hxy h) h
  omega

/-- **The guard never fires.** -/
theorem guard_valid {comp : List (Fin n × Fin n)} (hTI : TwoInv st comp) : (x, y) ∉ comp := by
  intro hmem
  obtain ⟨hxy, hpos⟩ := mem_partners.1 (nextPairD_some hnp).1
  rcases hTI with h | ⟨ys, hM1, hM2, -, hJ1, -⟩
  · rw [h] at hmem; simp at hmem
  have hge := chosen_ge hU hV hnp hV' hC (comp := comp) hM2
  have hle := hM1 _ hmem
  simp only at hle
  have hyys : y = ys := prio_injective st (le_antisymm hle hge)
  subst hyys
  rcases hJ1 x hmem with h | ⟨x', hx', hbtw, hneg⟩
  · omega
  · have := hC.orth x' hx' (by
      unfold Btw at hbtw
      rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨h1, h2⟩
      · left; exact ⟨h1, h2⟩)
    omega

/-- **The invariant passes to the next interval step.** -/
theorem twoinv_step {comp : List (Fin n × Fin n)} (hTI : TwoInv st comp) (hnm : (x, y) ∉ comp) :
    TwoInv st' ((x, y) :: comp) := by
  obtain ⟨hxy, hpos⟩ := mem_partners.1 (nextPairD_some hnp).1
  have hne : x ≠ y := fun e => by rw [e] at hxy; exact lt_irrefl _ hxy
  have hpe := prio_eq' hU hV hnp hV' hC
  have hlow := nextPairD_low hV.g.G_symm hnp
  -- contacts of unchanged labels
  have hGlow : ∀ a b, prio st a < prio st y → prio st b < prio st y → st'.G a b = st.G a b := by
    intro a b ha hb; rw [hV'.g.G, hV.g.G, hC.low a ha, hC.low b hb]
  have hGy : ∀ a, prio st a < prio st y → st'.G a y = st.G a y - st.G x y * st.G a x := by
    intro a ha
    have e : T y - st.G x y • T x = (1 : ℤ) • T y + (-(st.G x y)) • T x := by
      rw [one_smul, neg_smul, sub_eq_add_neg]
    rw [hV'.g.G, hC.low a ha, hC.ychg, e, bil_lin2r, ← hV.g.G, ← hV.g.G]
    ring
  have hxy' : st'.G x y < 0 := by
    rw [hGy x hxy, hV.g.G x x, hV.g.S_self]; nlinarith
  have hpx : posZ st x ≠ posZ st y := fun h => hne (posZ_inj h)
  have hpos' : ∀ l, l ≠ x → posZ st' l = shiftPos (posZ st x) (posZ st y) (posZ st l) := hC.poso
  have hbtw' : ∀ a b c, a ≠ x → b ≠ x → c ≠ x → (Btw st' a b c ↔ Btw st a b c) := by
    intro a b c ha hb hc
    unfold Btw
    rw [hpos' a ha, hpos' b hb, hpos' c hc]
    exact btw_shift hpx (fun h => ha (posZ_inj h)) (fun h => hb (posZ_inj h)) (fun h => hc (posZ_inj h))
  -- after the sweep nothing lies strictly between `y` and `x`
  have hadj : ∀ l, ¬ Btw st' y l x := by
    intro l hl
    unfold Btw at hl
    have hyx := hC.posx
    have hyy := hpos' y (Ne.symm hne)
    unfold shiftPos at hyy
    by_cases hlx : l = x
    · subst hlx; rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · by_cases hly : l = y
      · subst hly; rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hl' := hpos' l hlx
      have hlx' : posZ st l ≠ posZ st x := fun h => hlx (posZ_inj h)
      have hly' : posZ st l ≠ posZ st y := fun h => hly (posZ_inj h)
      unfold shiftPos at hl'
      split_ifs at hyy hl' <;> rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  -- the old `ys` (if any) has priority `≤ π(y)`; pairs with second component `y` are old only if `y = ys`
  have hold : ∀ x0, (x0, y) ∈ comp → (∃ ys, TwoInv st comp ∧ ys = y ∧ (∀ p ∈ comp, prio st p.2 ≤ prio st ys) ∧
      (∀ a b, a ≠ b → prio st a < prio st ys → prio st b < prio st ys → st.G a b ≤ 0) ∧
      (∀ x0, (x0, ys) ∈ comp → prio st x0 < prio st ys) ∧
      (∀ x0, (x0, ys) ∈ comp → st.G x0 ys < 0 ∨
        ∃ x', prio st x' < prio st ys ∧ Btw st ys x' x0 ∧ st.G x0 x' < 0) ∧
      (∀ x0, (x0, ys) ∈ comp → ∀ x', prio st x' < prio st ys → Btw st ys x' x0 → st.G x0 x' < 0 →
        (x', ys) ∈ comp)) := by
    intro x0 hm
    rcases hTI with h | ⟨ys, hM1, hM2, hML, hJ1, hJ2⟩
    · rw [h] at hm; simp at hm
    · have hge := chosen_ge hU hV hnp hV' hC (comp := comp) hM2
      have hle := hM1 _ hm
      simp only at hle
      have : y = ys := prio_injective st (le_antisymm hle hge)
      exact ⟨ys, Or.inr ⟨ys, hM1, hM2, hML, hJ1, hJ2⟩, this.symm, hM1, hM2, hML, hJ1, hJ2⟩
  right
  refine ⟨y, fun p hp => ?_, fun a b hab ha hb => ?_, fun x0 hm => ?_, fun x0 hm => ?_,
    fun x0 hm x' hx' hb' hneg => ?_⟩
  · -- (M1)
    rw [hpe]
    rcases List.mem_cons.1 hp with rfl | hp
    · exact le_refl _
    · rcases hTI with h | ⟨ys, hM1, hM2, -, -, -⟩
      · rw [h] at hp; simp at hp
      · exact le_trans (hM1 p hp) (chosen_ge hU hV hnp hV' hC (comp := comp) hM2)
  · -- (M2)
    rw [hpe] at ha hb
    rw [hGlow a b ha hb]; exact hlow a b hab ha hb
  · -- (Mlow)
    rw [hpe]
    rcases List.mem_cons.1 hm with h | hm
    · simp only [Prod.mk.injEq] at h; rw [h.1]; exact hxy
    · obtain ⟨ys, -, rfl, -, -, hML, -, -⟩ := hold x0 hm
      exact hML x0 hm
  · -- (J1)
    rw [hpe]
    rcases List.mem_cons.1 hm with h | hm
    · simp only [Prod.mk.injEq] at h; rw [h.1]; exact Or.inl hxy'
    · obtain ⟨ys, -, rfl, -, hM2, hML, hJ1, hJ2⟩ := hold x0 hm
      have hx0 := hML x0 hm
      have hx0x : x0 ≠ x := fun h => hnm (h ▸ hm)
      have hGx0x : st.G x0 x ≤ 0 := hM2 x0 x hx0x hx0 hxy
      rw [hGy x0 hx0]
      rcases lt_or_eq_of_le hGx0x with hlt | heq
      · -- `x` lands between `ys` and `x0`
        right
        refine ⟨x, hxy, ?_, by rw [hGlow x0 x hx0 hxy]; exact hlt⟩
        have h1 : ¬ Btw st ys x x0 := fun h => hnm (hJ2 x0 hm x hxy h hlt)
        have h2 : ¬ ((posZ st x < posZ st x0 ∧ posZ st x0 < posZ st ys) ∨
            (posZ st ys < posZ st x0 ∧ posZ st x0 < posZ st x)) := fun h => by
          have := hC.orth x0 hx0 h
          rw [hV.g.G_symm] at this; omega
        have hx0y : x0 ≠ ys := fun h => by rw [h] at hx0; exact lt_irrefl _ hx0
        have d1 : posZ st x0 ≠ posZ st ys := fun h => hx0y (posZ_inj h)
        have d2 : posZ st x0 ≠ posZ st x := fun h => hx0x (posZ_inj h)
        unfold Btw at h1 ⊢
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
    rw [hpe] at hx'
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

end QuiverMutation.DyadicDescent
