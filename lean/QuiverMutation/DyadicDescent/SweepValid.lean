import QuiverMutation.DyadicDescent.SweepPrep

/-!
# The sweep on a valid frame (`DESCENT-PROOF.md` Lemma 5.3)

Fix a valid state `st0` (ghost `T0`), `(x, y) = next_pair()`, and `shorter(x, y) = (t, g)`. The loop
invariant `LoopInv … m stc Tc` after `m` steps: the state is valid, the traveller `t` and the labels not yet
passed keep their vectors, a passed label either had contact `0` with `t` (unchanged) or positive contact and
became `T0 l - G0(t, l) T0 t` with `bitLen t < bitLen l`, bit lengths are unchanged, and positions moved by
one slot exactly for the passed labels. `loop_valid` proves it along `sweepLoop` and that the loop never
raises `Obstruction` (nor `MorePrecision` when all errors are `0`).
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ}

/-- The direction as an integer. -/
def dirZ (right : Bool) : ℤ := if right then 1 else -1

/-- The slot of a label, as an integer. -/
def posZ (st : FState n) (l : Fin n) : ℤ := ((st.order.symm l : Fin n) : ℕ)

lemma dirZ_sq (right : Bool) : dirZ right * dirZ right = 1 := by cases right <;> simp [dirZ]

lemma posZ_inj {st : FState n} {a b : Fin n} (h : posZ st a = posZ st b) : a = b := by
  unfold posZ at h
  exact st.order.symm.injective (Fin.ext (by exact_mod_cast h))

/-- `l` has been passed by the traveller `t` after `m` steps. -/
def Passed (st0 : FState n) (t : Fin n) (right : Bool) (m : ℕ) (l : Fin n) : Prop :=
  l ≠ t ∧ 1 ≤ dirZ right * (posZ st0 l - posZ st0 t) ∧ dirZ right * (posZ st0 l - posZ st0 t) ≤ m

section Loop

variable {U : Mat n} {φ : Fin n → ℝ} {w : Fin n → ℤ} {C : Chamber U φ}

/-- **The loop invariant.** -/
structure LoopInv (w : Fin n → ℤ) (C : Chamber U φ) (st0 : FState n) (T0 : Fin n → Vec n) (t : Fin n)
    (right : Bool) (m : ℕ) (stc : FState n) (Tc : Fin n → Vec n) : Prop where
  v : VInv w C stc Tc
  ez : (∀ l, st0.e l = 0) → ∀ l, stc.e l = 0
  bl : ∀ l, bitLen (stc.h l) = bitLen (st0.h l)
  trav : Tc t = T0 t
  unp : ∀ l, l ≠ t → ¬ Passed st0 t right m l → Tc l = T0 l
  pas : ∀ l, Passed st0 t right m l → (st0.G t l = 0 ∧ Tc l = T0 l) ∨
    (0 < st0.G t l ∧ Tc l = T0 l - st0.G t l • T0 t ∧ bitLen (st0.h t) < bitLen (st0.h l))
  post : posZ stc t = posZ st0 t + dirZ right * m
  posp : ∀ l, Passed st0 t right m l → posZ stc l = posZ st0 l - dirZ right
  posu : ∀ l, l ≠ t → ¬ Passed st0 t right m l → posZ stc l = posZ st0 l

lemma LoopInv.start {st0 : FState n} {T0 : Fin n → Vec n} (hV : VInv w C st0 T0) (t : Fin n)
    (right : Bool) : LoopInv w C st0 T0 t right 0 st0 T0 := by
  refine ⟨hV, fun h => h, fun _ => rfl, rfl, fun _ _ _ => rfl, fun l hl => ?_, by simp, fun l hl => ?_,
    fun _ _ _ => rfl⟩ <;> (exfalso; have := hl.2.1; have := hl.2.2; push_cast at *; omega)

/-- The label at the next slot is the original label `d (m+1)` slots away; it has not been passed. -/
lemma LoopInv.next {st0 : FState n} {T0 : Fin n → Vec n} {t : Fin n} {right : Bool} {m : ℕ}
    {stc : FState n} {Tc : Fin n → Vec n} (hL : LoopInv w C st0 T0 t right m stc Tc) {q : Fin n}
    (hq : (q : ℤ) = posZ st0 t + dirZ right * (m + 1)) :
    posZ st0 (stc.order q) = posZ st0 t + dirZ right * (m + 1) ∧ stc.order q ≠ t ∧
      ¬ Passed st0 t right m (stc.order q) := by
  set z := stc.order q
  have hzq : posZ stc z = q := by simp [posZ, z]
  have hzt : z ≠ t := by
    intro h; rw [h, hL.post] at hzq; rw [hq] at hzq
    cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at hzq <;> omega
  by_cases hp : Passed st0 t right m z
  · exfalso
    have h1 := hL.posp z hp
    rw [hzq, hq] at h1
    have h2 := hp.2.2
    cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at h1 h2 <;> omega
  · refine ⟨?_, hzt, hp⟩
    rw [← hL.posu z hzt hp, hzq, hq]

lemma passed_succ {st0 : FState n} {t z : Fin n} {right : Bool} {m : ℕ}
    (hz : posZ st0 z = posZ st0 t + dirZ right * (m + 1)) (hzt : z ≠ t) (l : Fin n) :
    Passed st0 t right (m + 1) l ↔ Passed st0 t right m l ∨ l = z := by
  constructor
  · rintro ⟨hlt, h1, h2⟩
    by_cases hm : dirZ right * (posZ st0 l - posZ st0 t) ≤ m
    · exact Or.inl ⟨hlt, h1, hm⟩
    · right
      apply posZ_inj (st := st0)
      push_cast at h2
      cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at hz h1 h2 hm ⊢ <;> omega
  · rintro (⟨hlt, h1, h2⟩ | rfl)
    · exact ⟨hlt, h1, by push_cast; omega⟩
    · refine ⟨hzt, ?_, ?_⟩ <;> rw [hz] <;>
        cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] <;> push_cast <;> omega

lemma swap_symm_apply (σ : Equiv.Perm (Fin n)) (a b : Fin n) (l : Fin n) :
    ((Equiv.swap a b).trans σ).symm l = Equiv.swap a b (σ.symm l) := by
  simp [Equiv.symm_trans_apply, Equiv.symm_swap]

/-- **Advancing the loop invariant by one step** (both a plain exchange and a crossing with pivot `t`). -/
lemma LoopInv.advance {st0 : FState n} {T0 : Fin n → Vec n} {t : Fin n} {right : Bool} {m : ℕ}
    {stc : FState n} {Tc : Fin n → Vec n} (hL : LoopInv w C st0 T0 t right m stc Tc) {q : Fin n}
    (hq : (q : ℤ) = posZ st0 t + dirZ right * (m + 1))
    {st' : FState n} {T' : Fin n → Vec n} (hV' : VInv w C st' T')
    (hez : (∀ l, st0.e l = 0) → ∀ l, st'.e l = 0) (hbl : ∀ l, bitLen (st'.h l) = bitLen (st0.h l))
    (ho : st'.order = (Equiv.swap (stc.order.symm t) q).trans stc.order)
    (ht : T' t = Tc t) (hother : ∀ l, l ≠ t → l ≠ stc.order q → T' l = Tc l)
    (hz : (st0.G t (stc.order q) = 0 ∧ T' (stc.order q) = Tc (stc.order q)) ∨
      (0 < st0.G t (stc.order q) ∧
        T' (stc.order q) = Tc (stc.order q) - st0.G t (stc.order q) • Tc t ∧
        bitLen (st0.h t) < bitLen (st0.h (stc.order q)))) :
    LoopInv w C st0 T0 t right (m + 1) st' T' := by
  obtain ⟨hzpos, hzt, hznp⟩ := hL.next hq
  set z := stc.order q
  have hzT : Tc z = T0 z := hL.unp z hzt hznp
  have hps := passed_succ hzpos hzt
  have hpos' : ∀ l, posZ st' l = ((Equiv.swap (stc.order.symm t) q (stc.order.symm l) : Fin n) : ℤ) := by
    intro l; simp only [posZ, ho, swap_symm_apply]
  have hpt : stc.order.symm t ≠ q := by
    intro h; have := hL.post; rw [posZ, h, hq] at this
    cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at this <;> omega
  have hzq : stc.order.symm z = q := by simp [z]
  refine ⟨hV', hez, hbl, by rw [ht, hL.trav], fun l hlt hlp => ?_, fun l hlp => ?_, ?_, fun l hlp => ?_,
    fun l hlt hlp => ?_⟩
  · have hlz : l ≠ z := fun h => hlp ((hps l).2 (Or.inr h))
    have hlp' : ¬ Passed st0 t right m l := fun h => hlp ((hps l).2 (Or.inl h))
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
      have := hL.post; unfold posZ at this; rw [this, hzpos]; simp only [posZ]; ring
  · have hlz : l ≠ z := fun h => hlp ((hps l).2 (Or.inr h))
    have hlp' : ¬ Passed st0 t right m l := fun h => hlp ((hps l).2 (Or.inl h))
    have hlq : stc.order.symm l ≠ q := fun h => hlz (by
        rw [show z = stc.order q from rfl, ← h, Equiv.apply_symm_apply])
    have hlt' : stc.order.symm l ≠ stc.order.symm t := fun h => hlt (stc.order.symm.injective h)
    rw [hpos', Equiv.swap_apply_of_ne_of_ne hlt' hlq, ← hL.posu l hlt hlp']; rfl

end Loop

end QuiverMutation.DyadicDescent
