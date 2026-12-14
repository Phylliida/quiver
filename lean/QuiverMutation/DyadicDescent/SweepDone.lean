import QuiverMutation.DyadicDescent.SweepLoop

/-!
# A whole sweep on a valid frame (`DESCENT-PROOF.md` Lemma 5.3)

`sweepD_valid`: for `(x, y) = next_pair()` on a valid state, `sweep(x, y)` never raises `Obstruction` (nor
`MorePrecision` with all errors `0`), keeps the valid invariant, and a **completed** sweep (`False`) satisfies
`Completed`: bit lengths unchanged, the traveller was `x`, labels of priority below `y` keep their vectors,
`y` became `T y - G(x, y) T x`, `x` moved to the old slot of `y` and the labels in between shifted by one,
and the lower-priority labels strictly between `x` and `y` were orthogonal to `x`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ} {U : Mat n} {φ : Fin n → ℝ} {w : Fin n → ℤ} {C : Chamber U φ}

/-- The new position of a label other than `x` after a completed sweep `x → y`. -/
def shiftPos (px py b : ℤ) : ℤ :=
  if px < py then (if px < b ∧ b ≤ py then b - 1 else b)
  else (if py ≤ b ∧ b < px then b + 1 else b)

/-- **The facts about a completed sweep.** -/
structure Completed (st0 : FState n) (T0 : Fin n → Vec n) (x y : Fin n) (st' : FState n)
    (T' : Fin n → Vec n) : Prop where
  bl : ∀ l, bitLen (st'.h l) = bitLen (st0.h l)
  low : ∀ l, prio st0 l < prio st0 y → T' l = T0 l
  ychg : T' y = T0 y - st0.G x y • T0 x
  posx : posZ st' x = posZ st0 y
  poso : ∀ l, l ≠ x → posZ st' l = shiftPos (posZ st0 x) (posZ st0 y) (posZ st0 l)
  orth : ∀ z, prio st0 z < prio st0 y →
    (posZ st0 x < posZ st0 z ∧ posZ st0 z < posZ st0 y ∨ posZ st0 y < posZ st0 z ∧ posZ st0 z < posZ st0 x) →
    st0.G x z = 0

theorem sweepD_valid (hU : IsUnitri U) {st0 : FState n} {T0 : Fin n → Vec n} (hV0 : VInv w C st0 T0)
    (hrad0 : (∃ l, st0.e l ≠ 0) → ∀ v : Vec n, (U + Uᵀ) *ᵥ v = 0 → ev φ v = 0)
    {x y : Fin n} (hnp : nextPairD st0 = some (x, y)) :
    sweepD st0 x y ≠ .error .obstruct ∧
    ((∀ l, st0.e l = 0) → sweepD st0 x y ≠ .error .more) ∧
    ∀ b st', sweepD st0 x y = .ok (b, st') → ∃ T', VInv w C st' T' ∧
      ((∀ l, st0.e l = 0) → ∀ l, st'.e l = 0) ∧ (b = false → Completed st0 T0 x y st' T') := by
  obtain ⟨hxy, hpos⟩ := mem_partners.1 (nextPairD_some hnp).1
  have hxy' : x ≠ y := fun h => by rw [h] at hxy; exact lt_irrefl _ hxy
  have hsv := shorterD_valid hU hV0 hrad0 hxy' hpos
  unfold sweepD
  cases hs : shorterD st0 x y with
  | error ex =>
    simp only
    refine ⟨fun h => ?_, fun h0 h => ?_, fun b st' h => by cases h⟩
    · cases h; exact hsv.1 hs
    · obtain ⟨x', y', h'⟩ := hsv.2 h0; rw [h'] at hs; cases hs
  | ok tg =>
    obtain ⟨t, g⟩ := tg
    simp only
    obtain ⟨htg, htg', hposg, hhtg, hshort, hprt, -, -⟩ := sweep_ctx hU hV0 hnp hs
    set right := decide (st0.order.symm t < st0.order.symm g) with hright
    set k0 := if right then (st0.order.symm g).val - (st0.order.symm t).val
      else (st0.order.symm t).val - (st0.order.symm g).val with hk0def
    have hne : (st0.order.symm t : Fin n) ≠ st0.order.symm g := fun h => htg (st0.order.symm.injective h)
    have hk0 : (k0 : ℤ) = dirZ right * (posZ st0 g - posZ st0 t) := by
      simp only [hk0def, hright, posZ, dirZ]
      by_cases hlt : st0.order.symm t < st0.order.symm g
      · simp only [hlt, decide_true, if_true]; rw [Fin.lt_def] at hlt; push_cast; omega
      · simp only [hlt, decide_false, Bool.false_eq_true, if_false]
        have : (st0.order.symm g : ℕ) < st0.order.symm t := by
          rw [Fin.lt_def] at hlt; push Not at hlt
          exact lt_of_le_of_ne hlt (fun h => hne (Fin.ext h).symm)
        push_cast; omega
    obtain ⟨h1, h2, h3⟩ := loop_valid hU hV0 hrad0 hnp hs right k0 hk0 k0 0 st0 T0 (by simp)
      (LoopInv.start hV0 t right)
    refine ⟨h1, h2, fun b st' hres => ?_⟩
    obtain ⟨T', hV', hez', hL⟩ := h3 b st' hres
    refine ⟨T', hV', hez', fun hb => ?_⟩
    have hL := hL hb
    have hk1 : 1 ≤ (k0 : ℤ) := by
      have : 1 ≤ k0 := by
        simp only [hk0def, hright]
        have hne' : (st0.order.symm t : ℕ) ≠ st0.order.symm g := fun h => hne (Fin.ext h)
        split_ifs with h
        · rw [decide_eq_true_eq, Fin.lt_def] at h; omega
        · rw [decide_eq_true_eq, Fin.lt_def] at h; omega
      exact_mod_cast this
    -- the goal label was passed with positive contact, so the traveller is `x`
    have hgp : Passed st0 t right k0 g := ⟨Ne.symm htg, by rw [← hk0]; exact hk1, by rw [← hk0]⟩
    have hgch : T' g = T0 g - st0.G t g • T0 t ∧ bitLen (st0.h t) < bitLen (st0.h g) := by
      rcases hL.pas g hgp with ⟨h0, -⟩ | ⟨-, h1, h2⟩
      · omega
      · exact ⟨h1, h2⟩
    have hxy2 : t = x ∧ g = y := by
      rcases htg' with h | ⟨rfl, rfl⟩
      · exact h
      · exfalso
        have := bitLen_le_of_prio_le (le_of_lt hxy)
        omega
    obtain ⟨rfl, rfl⟩ := hxy2
    -- passed labels: exactly the ones strictly between, and the goal
    have hpassed : ∀ l, Passed st0 t right k0 l ↔ l ≠ t ∧
        (if posZ st0 t < posZ st0 g then posZ st0 t < posZ st0 l ∧ posZ st0 l ≤ posZ st0 g
         else posZ st0 g ≤ posZ st0 l ∧ posZ st0 l < posZ st0 t) := by
      intro l
      unfold Passed
      constructor
      · rintro ⟨hl, h1, h2⟩
        refine ⟨hl, ?_⟩
        rw [hk0] at h2
        rcases Bool.eq_false_or_eq_true right with hr | hr <;> simp only [hr, dirZ, Bool.false_eq_true, if_false, if_true] at hk0 h1 h2 hk1 <;>
          split_ifs <;> constructor <;> omega
      · rintro ⟨hl, h⟩
        refine ⟨hl, ?_, ?_⟩ <;> rw [hk0] at * <;>
          rcases Bool.eq_false_or_eq_true right with hr | hr <;> simp only [hr, dirZ, Bool.false_eq_true, if_false, if_true] at hk0 hk1 ⊢ <;>
          split_ifs at h <;> omega
    refine ⟨hL.bl, fun l hl => ?_, ?_, ?_, fun l hl => ?_, fun z hz hbtw => ?_⟩
    · by_cases hlt : l = t
      · rw [hlt]; exact hL.trav
      by_cases hlp : Passed st0 t right k0 l
      · rcases hL.pas l hlp with ⟨-, h⟩ | ⟨h0, -, -⟩
        · exact h
        · exfalso
          have hlg : l ≠ g := fun h => by rw [h] at hl; exact lt_irrefl _ hl
          have hbtw : (st0.order.symm t < st0.order.symm l ∧ st0.order.symm l < st0.order.symm g) ∨
              (st0.order.symm g < st0.order.symm l ∧ st0.order.symm l < st0.order.symm t) := by
            have hpl := ((hpassed l).1 hlp).2
            have hlg' : posZ st0 l ≠ posZ st0 g := fun h => hlg (posZ_inj h)
            simp only [Fin.lt_def]
            unfold posZ at hpl hlg'
            split_ifs at hpl with hc <;> obtain ⟨hp1, hp2⟩ := hpl
            · left; constructor <;> omega
            · right; constructor <;> omega
          have := (interv hU hV0 hnp hs hbtw).2 hl
          omega
      · exact hL.unp l hlt hlp
    · rw [hgch.1]
    · rw [hL.post, hk0]; rcases Bool.eq_false_or_eq_true right with hr | hr <;> simp [hr, dirZ] <;> ring
    · by_cases hlp : Passed st0 t right k0 l
      · rw [hL.posp l hlp]
        have hpl := ((hpassed l).1 hlp).2
        unfold shiftPos
        rcases Bool.eq_false_or_eq_true right with hr | hr <;> simp only [hr, dirZ, Bool.false_eq_true, if_false, if_true] at hk0 hk1 ⊢ <;>
          split_ifs at hpl ⊢ <;> omega
      · rw [hL.posu l hl hlp]
        have hpl : ¬ (if posZ st0 t < posZ st0 g then posZ st0 t < posZ st0 l ∧ posZ st0 l ≤ posZ st0 g
            else posZ st0 g ≤ posZ st0 l ∧ posZ st0 l < posZ st0 t) := fun h => hlp ((hpassed l).2 ⟨hl, h⟩)
        unfold shiftPos
        split_ifs at hpl ⊢ <;> first | rfl | (exfalso; exact hpl ‹_›)
    · apply (interv hU hV0 hnp hs _).2 hz
      simp only [Fin.lt_def]
      unfold posZ at hbtw
      rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; constructor <;> omega
      · right; constructor <;> omega

end QuiverMutation.DyadicDescent
