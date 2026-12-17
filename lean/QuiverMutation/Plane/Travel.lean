import QuiverMutation.Plane.Rank
/-! Positions and unchanged columns along uninterrupted walks, adapted from `DyadicDescent.SweepValid`. -/
namespace QuiverMutation.Plane
open Matrix DyadicDescent
variable {n : ℕ}
/-- `l` has been passed by the traveller `t` after `m` steps. -/
def Past (st0 : Basis n) (t : Fin n) (right : Bool) (m : ℕ) (l : Fin n) : Prop :=
  l ≠ t ∧ 1 ≤ dirZ right * (pos st0 l - pos st0 t) ∧ dirZ right * (pos st0 l - pos st0 t) ≤ m

variable {U : Mat n} {f : Fin n → ℕ}

/-- Labels passed during the first m steps of an uninterrupted walk. -/
structure Travel (U : Mat n) (f : Fin n → ℕ) (st0 : Basis n) (t : Fin n)
    (right : Bool) (m : ℕ) (stc : Basis n) : Prop where
  trav : stc.X t = st0.X t
  unp : ∀ l, l ≠ t → ¬ Past st0 t right m l → stc.X l = st0.X l
  pas : ∀ l, Past st0 t right m l → (st0.contact U t l = 0 ∧ stc.X l = st0.X l) ∨
    (0 < st0.contact U t l ∧ stc.X l = st0.X l - st0.contact U t l • st0.X t ∧ f t < f l)
  post : pos stc t = pos st0 t + dirZ right * m
  posp : ∀ l, Past st0 t right m l → pos stc l = pos st0 l - dirZ right
  posu : ∀ l, l ≠ t → ¬ Past st0 t right m l → pos stc l = pos st0 l

lemma Travel.start {st0 : Basis n} (t : Fin n)
    (right : Bool) : Travel U f st0 t right 0 st0 := by
  refine ⟨rfl, fun _ _ _ => rfl, fun l hl => ?_, by simp, fun l hl => ?_,
    fun _ _ _ => rfl⟩ <;> (exfalso; have := hl.2.1; have := hl.2.2; push_cast at *; omega)

/-- The label at the next slot is the original label `d (m+1)` slots away; it has not been passed. -/
lemma Travel.next {st0 : Basis n} {t : Fin n} {right : Bool} {m : ℕ}
    {stc : Basis n} (hL : Travel U f st0 t right m stc) {q : Fin n}
    (hq : (q : ℤ) = pos st0 t + dirZ right * (m + 1)) :
    pos st0 (stc.order q) = pos st0 t + dirZ right * (m + 1) ∧ stc.order q ≠ t ∧
      ¬ Past st0 t right m (stc.order q) := by
  set z := stc.order q
  have hzq : pos stc z = q := by simp [pos, z]
  have hzt : z ≠ t := by
    intro h; rw [h, hL.post] at hzq; rw [hq] at hzq
    cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at hzq <;> omega
  by_cases hp : Past st0 t right m z
  · exfalso
    have h1 := hL.posp z hp
    rw [hzq, hq] at h1
    have h2 := hp.2.2
    cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at h1 h2 <;> omega
  · refine ⟨?_, hzt, hp⟩
    rw [← hL.posu z hzt hp, hzq, hq]

lemma passed_succ {st0 : Basis n} {t z : Fin n} {right : Bool} {m : ℕ}
    (hz : pos st0 z = pos st0 t + dirZ right * (m + 1)) (hzt : z ≠ t) (l : Fin n) :
    Past st0 t right (m + 1) l ↔ Past st0 t right m l ∨ l = z := by
  constructor
  · rintro ⟨hlt, h1, h2⟩
    by_cases hm : dirZ right * (pos st0 l - pos st0 t) ≤ m
    · exact Or.inl ⟨hlt, h1, hm⟩
    · right
      apply pos_inj (b := st0)
      push_cast at h2
      cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at hz h1 h2 hm ⊢ <;> omega
  · rintro (⟨hlt, h1, h2⟩ | rfl)
    · exact ⟨hlt, h1, by push_cast; omega⟩
    · refine ⟨hzt, ?_, ?_⟩ <;> rw [hz] <;>
        cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] <;> push_cast <;> omega

/-- **Advancing the loop invariant by one step** (both a plain exchange and a crossing with pivot `t`). -/
lemma Travel.advance {st0 : Basis n} {t : Fin n} {right : Bool} {m : ℕ}
    {stc : Basis n} (hL : Travel U f st0 t right m stc) {q : Fin n}
    (hq : (q : ℤ) = pos st0 t + dirZ right * (m + 1))
    {st' : Basis n}
    (ho : st'.order = (Equiv.swap (stc.order.symm t) q).trans stc.order)
    (ht : st'.X t = stc.X t) (hother : ∀ l, l ≠ t → l ≠ stc.order q → st'.X l = stc.X l)
    (hz : (st0.contact U t (stc.order q) = 0 ∧ st'.X (stc.order q) = stc.X (stc.order q)) ∨
      (0 < st0.contact U t (stc.order q) ∧
        st'.X (stc.order q) = stc.X (stc.order q) - st0.contact U t (stc.order q) • stc.X t ∧
        f t < f (stc.order q))) :
    Travel U f st0 t right (m + 1) st' := by
  obtain ⟨hzpos, hzt, hznp⟩ := hL.next hq
  set z := stc.order q
  have hzT : stc.X z = st0.X z := hL.unp z hzt hznp
  have hps := passed_succ hzpos hzt
  have hpos' : ∀ l, pos st' l = ((Equiv.swap (stc.order.symm t) q (stc.order.symm l) : Fin n) : ℤ) := by
    intro l; simp only [pos, ho, swap_symm_apply]
  have hpt : stc.order.symm t ≠ q := by
    intro h; have := hL.post; rw [pos, h, hq] at this
    cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at this <;> omega
  have hzq : stc.order.symm z = q := by simp [z]
  refine ⟨by rw [ht, hL.trav], fun l hlt hlp => ?_, fun l hlp => ?_, ?_, fun l hlp => ?_,
    fun l hlt hlp => ?_⟩
  · have hlz : l ≠ z := fun h => hlp ((hps l).2 (Or.inr h))
    have hlp' : ¬ Past st0 t right m l := fun h => hlp ((hps l).2 (Or.inl h))
    rw [hother l hlt hlz, hL.unp l hlt hlp']
  · rcases (hps l).1 hlp with hlp' | rfl
    · have hlz : l ≠ z := fun h => hznp (h ▸ hlp')
      rw [hother l hlp'.1 hlz]; exact hL.pas l hlp'
    · rw [hzT, hL.trav] at hz; exact hz
  · rw [hpos', Equiv.swap_apply_left, hq]; push_cast; ring
  · rcases (hps l).1 hlp with hlp' | rfl
    · have hlz : l ≠ z := fun h => hznp (h ▸ hlp')
      have hlq : stc.order.symm l ≠ q := fun h => hlz (by
        rw [show z = stc.order q from rfl, ← h, Equiv.apply_symm_apply])
      have hlt' : stc.order.symm l ≠ stc.order.symm t := fun h => hlp'.1 (stc.order.symm.injective h)
      rw [hpos', Equiv.swap_apply_of_ne_of_ne hlt' hlq, ← hL.posp l hlp']; rfl
    · rw [hpos', hzq, Equiv.swap_apply_right]
      have := hL.post; unfold pos at this; rw [this, hzpos]; simp only [pos]; ring
  · have hlz : l ≠ z := fun h => hlp ((hps l).2 (Or.inr h))
    have hlp' : ¬ Past st0 t right m l := fun h => hlp ((hps l).2 (Or.inl h))
    have hlq : stc.order.symm l ≠ q := fun h => hlz (by
        rw [show z = stc.order q from rfl, ← h, Equiv.apply_symm_apply])
    have hlt' : stc.order.symm l ≠ stc.order.symm t := fun h => hlt (stc.order.symm.injective h)
    rw [hpos', Equiv.swap_apply_of_ne_of_ne hlt' hlq, ← hL.posu l hlt hlp']; rfl


end QuiverMutation.Plane
