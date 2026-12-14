import QuiverMutation.DyadicDescent.SweepValid

/-!
# The sweep loop on a valid frame (`DESCENT-PROOF.md` Lemma 5.3(2),(3))

`sweep_ctx`: the facts about `(x, y) = next_pair()` and `(t, g) = shorter(x, y)`; `interv`: every label
strictly between `t` and `g` has contact `≥ 0` with `t`, and `= 0` if it has priority below `y`;
`loop_valid`: the loop never raises `Obstruction` (nor `MorePrecision` with all errors `0`), keeps the valid
invariant, and a completed loop satisfies `LoopInv … k0`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ} {U : Mat n} {φ : Fin n → ℝ} {w : Fin n → ℤ} {C : Chamber U φ}

lemma crossCore_ne_obstruct (st : FState n) (x y : Fin n) : crossCore st x y ≠ .error .obstruct := by
  unfold crossCore
  generalize crossCoeffs (st.h x) (st.h y) (st.G x y) = tup
  obtain ⟨p, q, r, s, ct⟩ := tup
  simp only
  split_ifs <;> simp

section Ctx

variable (hU : IsUnitri U) {st0 : FState n} {T0 : Fin n → Vec n} (hV0 : VInv w C st0 T0)
  {x y t g : Fin n} (hnp : nextPairD st0 = some (x, y)) (hsh : shorterD st0 x y = .ok (t, g))
include hU hV0 hnp hsh

theorem sweep_ctx :
    t ≠ g ∧ ((t = x ∧ g = y) ∨ (t = y ∧ g = x)) ∧ 0 < st0.G t g ∧ st0.h t < st0.h g ∧
      ev φ (T0 t) < ev φ (T0 g) ∧ prio st0 t ≤ prio st0 y ∧ prio st0 x < prio st0 y ∧ 0 < st0.G x y := by
  obtain ⟨hxy, hpos⟩ := mem_partners.1 (nextPairD_some hnp).1
  obtain ⟨htg, hgap1, -⟩ := shorterD_ok hsh
  have hxy' : x ≠ y := fun h => by rw [h] at hxy; exact lt_irrefl _ hxy
  have hA := hV0.true_pos t
  have hB := hV0.true_pos g
  have hgap1' : (st0.e t : ℝ) + st0.e g < st0.h g - st0.h t := by exact_mod_cast hgap1
  refine ⟨?_, htg, ?_, by have := (hV0.g.e t).1; have := (hV0.g.e g).1; omega, by linarith, ?_, hxy, hpos⟩
  · rcases htg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hxy', hxy'.symm]
  · rcases htg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpos
    · rw [hV0.g.G_symm]; exact hpos
  · rcases htg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [le_of_lt hxy, le_refl _]

theorem interv {z : Fin n}
    (hbtw : (st0.order.symm t < st0.order.symm z ∧ st0.order.symm z < st0.order.symm g) ∨
      (st0.order.symm g < st0.order.symm z ∧ st0.order.symm z < st0.order.symm t)) :
    0 ≤ st0.G t z ∧ (prio st0 z < prio st0 y → st0.G t z = 0) := by
  obtain ⟨htg, htg', hpos, -, hshort, -, hxy, hpxy⟩ := sweep_ctx hU hV0 hnp hsh
  have h0 := route_contact hU hV0 hpos hshort hbtw
  refine ⟨h0, fun hz => le_antisymm ?_ h0⟩
  have hzt : z ≠ t := by rintro rfl; rcases hbtw with ⟨h1, -⟩ | ⟨-, h1⟩ <;> exact lt_irrefl _ h1
  have hzg : z ≠ g := by rintro rfl; rcases hbtw with ⟨-, h1⟩ | ⟨h1, -⟩ <;> exact lt_irrefl _ h1
  rcases htg' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact nextPairD_low hV0.g.G_symm hnp t z (Ne.symm hzt) hxy hz
  · by_contra hcon
    push Not at hcon
    apply nextPairD_nearest hnp z (mem_partners.2 ⟨hz, by rw [hV0.g.G_symm]; exact hcon⟩)
    simp only [slotDist]
    rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : ((st0.order.symm t : Fin n) : ℕ) < (st0.order.symm z : Fin n) := h1
      have h2' : ((st0.order.symm z : Fin n) : ℕ) < (st0.order.symm g : Fin n) := h2
      omega
    · have h1' : ((st0.order.symm g : Fin n) : ℕ) < (st0.order.symm z : Fin n) := h1
      have h2' : ((st0.order.symm z : Fin n) : ℕ) < (st0.order.symm t : Fin n) := h2
      omega

end Ctx

lemma bitLen_le_of_prio_le {st : FState n} {a b : Fin n} (h : prio st a ≤ prio st b) :
    bitLen (st.h a) ≤ bitLen (st.h b) := by
  unfold prio at h
  by_contra hc
  push Not at hc
  have ha := a.2
  have hb := b.2
  have : (bitLen (st.h b) + 1) * n ≤ bitLen (st.h a) * n := Nat.mul_le_mul_right _ hc
  nlinarith

lemma nbSlot_next {pos : Fin n} {right : Bool} {target : ℤ}
    (ht : target = (pos : ℤ) + dirZ right) (h0 : 0 ≤ target) (h1 : target < n) :
    ∃ q, nbSlot pos right = some q ∧ (q : ℤ) = target := by
  cases right
  · simp only [dirZ, Bool.false_eq_true, if_false] at ht
    have hp : 0 < pos.val := by omega
    refine ⟨⟨pos.val - 1, by omega⟩, by simp [nbSlot, hp], by simp; omega⟩
  · simp only [dirZ, if_true] at ht
    have hp : pos.val + 1 < n := by omega
    refine ⟨⟨pos.val + 1, hp⟩, by simp [nbSlot, hp], by simp; omega⟩

lemma crossCore_reorder (st : FState n) (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    crossCore { st with order := σ } x y =
      (crossCore st x y).map (fun r => (r.1, { r.2 with order := σ })) := by
  unfold crossCore
  dsimp only
  generalize crossCoeffs (st.h x) (st.h y) (st.G x y) = tup
  obtain ⟨p, q, r, s, ct⟩ := tup
  dsimp only
  split_ifs <;> rfl

section LoopThm

variable (hU : IsUnitri U) {st0 : FState n} {T0 : Fin n → Vec n} (hV0 : VInv w C st0 T0)
  (hrad0 : (∃ l, st0.e l ≠ 0) → ∀ v : Vec n, (U + Uᵀ) *ᵥ v = 0 → ev φ v = 0)
  {x y t g : Fin n} (hnp : nextPairD st0 = some (x, y)) (hsh : shorterD st0 x y = .ok (t, g))
  (right : Bool) (k0 : ℕ) (hk0 : (k0 : ℤ) = dirZ right * (posZ st0 g - posZ st0 t))
include hU hV0 hrad0 hnp hsh hk0

/-- **The sweep loop on a valid frame.** -/
theorem loop_valid : ∀ (k m : ℕ) (stc : FState n) (Tc : Fin n → Vec n), m + k = k0 →
    LoopInv w C st0 T0 t right m stc Tc →
    sweepLoop t right k stc ≠ .error .obstruct ∧
    ((∀ l, st0.e l = 0) → sweepLoop t right k stc ≠ .error .more) ∧
    ∀ b st', sweepLoop t right k stc = .ok (b, st') → ∃ T', VInv w C st' T' ∧
      ((∀ l, st0.e l = 0) → ∀ l, st'.e l = 0) ∧ (b = false → LoopInv w C st0 T0 t right k0 st' T') := by
  obtain ⟨htg, htg', hposg, hhtg, hshort, hprt, hpxy, hGxy⟩ := sweep_ctx hU hV0 hnp hsh
  intro k
  induction k with
  | zero =>
    intro m stc Tc hm hL
    simp only [Nat.add_zero] at hm
    subst hm
    simp only [sweepLoop]
    refine ⟨by simp, fun _ => by simp, fun b st' h => ?_⟩
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Tc, hL.v, hL.ez, fun _ => hL⟩
  | succ k ih =>
    intro m stc Tc hm hL
    have hrad' : (∃ l, stc.e l ≠ 0) → ∀ v : Vec n, (U + Uᵀ) *ᵥ v = 0 → ev φ v = 0 := by
      rintro ⟨l, hl⟩
      apply hrad0
      by_contra h0; push Not at h0
      exact hl (hL.ez h0 l)
    -- the next slot
    have hpost := hL.post
    have hq0 : (0 : ℤ) ≤ posZ st0 g ∧ posZ st0 g < n := by
      unfold posZ; exact ⟨by positivity, by exact_mod_cast (st0.order.symm g).2⟩
    have hp0 : (0 : ℤ) ≤ posZ st0 t ∧ posZ st0 t < n := by
      unfold posZ; exact ⟨by positivity, by exact_mod_cast (st0.order.symm t).2⟩
    obtain ⟨q, hnb, hq⟩ : ∃ q, nbSlot (stc.order.symm t) right = some q ∧
        (q : ℤ) = posZ st0 t + dirZ right * (m + 1) := by
      apply nbSlot_next
      · rw [show ((stc.order.symm t : Fin n) : ℤ) = posZ stc t from rfl, hpost]; ring
      · cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at hk0 ⊢ <;> omega
      · cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at hk0 ⊢ <;> omega
    obtain ⟨hzpos, hzt, hznp⟩ := hL.next hq
    set z := stc.order q with hzdef
    have hzT : Tc z = T0 z := hL.unp z hzt hznp
    have hc : stc.G t z = st0.G t z := by rw [hL.v.g.G, hV0.g.G, hL.trav, hzT]
    have hht : stc.h t = st0.h t := by rw [hL.v.g.h, hV0.g.h, hL.trav]
    have hhz : stc.h z = st0.h z := by rw [hL.v.g.h, hV0.g.h, hzT]
    -- the met label is intervening or the goal
    have hcases : (0 ≤ st0.G t z ∧ (prio st0 z < prio st0 y → st0.G t z = 0)) ∨ z = g := by
      by_cases hlast : m + 1 = k0
      · right; apply posZ_inj (st := st0); rw [hzpos]
        cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at hk0 ⊢ <;> omega
      · left
        apply interv hU hV0 hnp hsh
        have h1 : ((st0.order.symm z : Fin n) : ℤ) = posZ st0 z := rfl
        have h2 : ((st0.order.symm t : Fin n) : ℤ) = posZ st0 t := rfl
        have h3 : ((st0.order.symm g : Fin n) : ℤ) = posZ st0 g := rfl
        cases right <;> simp only [dirZ, Bool.false_eq_true, if_false, if_true] at hk0 hzpos
        · right; constructor <;> rw [Fin.lt_def] <;> omega
        · left; constructor <;> rw [Fin.lt_def] <;> omega
    have hc0 : 0 ≤ st0.G t z := by
      rcases hcases with h | h
      · exact h.1
      · rw [h]; exact le_of_lt hposg
    -- adjacent slots
    have hadj : q.val = (stc.order.symm t).val + 1 ∨ (stc.order.symm t).val = q.val + 1 := by
      rcases nbSlot_adj hnb with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    obtain ⟨lo, hi, hlh, hsw, hpq⟩ : ∃ lo hi : Fin n, hi.val = lo.val + 1 ∧
        Equiv.swap (stc.order.symm t) q = Equiv.swap lo hi ∧
        ((t = stc.order lo ∧ z = stc.order hi) ∨ (t = stc.order hi ∧ z = stc.order lo)) := by
      rcases hadj with h | h
      · exact ⟨_, q, h, rfl, Or.inl ⟨by simp, rfl⟩⟩
      · exact ⟨q, _, h, Equiv.swap_comm _ _, Or.inr ⟨by simp, rfl⟩⟩
    have hGlohi : stc.G (stc.order lo) (stc.order hi) = stc.G t z := by
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, hL.v.g.G_symm]
    simp only [sweepLoop, hnb]
    rw [if_neg (by rw [← hzdef, hc]; omega)]
    by_cases hp : 0 < stc.G t (stc.order q)
    · rw [if_pos hp]
      rw [← hzdef] at hp
      have htz : t ≠ z := fun h => hzt h.symm
      have hsv := shorterD_valid hU hL.v hrad' htz hp
      cases hcr : crossD { stc with order := (Equiv.swap (stc.order.symm t) q).trans stc.order } t z with
      | error ex =>
        have hex : ex ≠ .obstruct := by
          rintro rfl
          unfold crossD at hcr
          cases hs : shorterD { stc with order := (Equiv.swap (stc.order.symm t) q).trans stc.order } t z with
          | error ex' => rw [hs] at hcr; cases hcr; exact hsv.1 hs
          | ok xy =>
            obtain ⟨x', y'⟩ := xy; rw [hs] at hcr; exact crossCore_ne_obstruct _ _ _ hcr
        refine ⟨by simp [hex], fun he0 => ?_, by simp⟩
        exfalso
        have hz0 := hL.ez he0
        obtain ⟨x', y', hs'⟩ := hsv.2 hz0
        obtain ⟨-, hg1, -⟩ := shorterD_ok hs'
        obtain ⟨res, hres⟩ := crossCore_valid0 hU hL.v hz0 (x := x') (y := y') (by
          rw [hz0, hz0] at hg1; omega)
        have : shorterD { stc with order := (Equiv.swap (stc.order.symm t) q).trans stc.order } t z =
          .ok (x', y') := hs'
        have h2 : crossD { stc with order := (Equiv.swap (stc.order.symm t) q).trans stc.order } t z =
            crossCore { stc with order := (Equiv.swap (stc.order.symm t) q).trans stc.order } x' y' := by
          unfold crossD; rw [this]
        rw [h2, crossCore_reorder, hres] at hcr
        cases hcr
      | ok res =>
        obtain ⟨b2, st2⟩ := res
        obtain ⟨x', y', hs', hcc⟩ := crossD_ok hcr
        obtain ⟨hxy', hgap1', hgap'⟩ := shorterD_ok hs'
        obtain ⟨p, q', r, s, ct, hco, hx, hy, hb, ho, hh, he, hG⟩ := crossCore_ok hcc
        have hab : stc.h x' < stc.h y' := by
          have := (hL.v.g.e x').1; have := (hL.v.g.e y').1; simp only at hgap1'; omega
        have hxy2 : (x' = stc.order lo ∧ y' = stc.order hi) ∨ (x' = stc.order hi ∧ y' = stc.order lo) := by
          rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl ⟨h2, h1⟩
        have ho' : st2.order = (Equiv.swap lo hi).trans stc.order := by rw [ho, ← hsw]
        have hV2 := vinv_cross_core hU hL.v hlh hxy2 hab hco hx hy ho' hh he hG
        have hez2 : (∀ l, st0.e l = 0) → ∀ l, st2.e l = 0 := by
          intro h0 l
          have hz0 := hL.ez h0
          rw [he]
          by_cases hly : l = y'
          · subst hly; simp [hz0]
          · by_cases hlx : l = x'
            · subst hlx; simp [Function.update_of_ne hly, hz0]
            · simp [Function.update_of_ne hly, Function.update_of_ne hlx, hz0]
        cases b2 with
        | true =>
          refine ⟨by simp, fun _ => by simp, fun b st' h => ?_⟩
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, hV2, hez2, fun h => absurd h (by simp)⟩
        | false =>
          have hno : ¬ (bitLen (p * stc.h x' + q' * stc.h y') < bitLen (stc.h x') ∨
              bitLen (r * stc.h x' + s * stc.h y') < bitLen (stc.h y')) := by
            have := hb; simp only [Bool.false_eq, decide_eq_false_iff_not] at this; exact this
          have hcx : 0 < stc.G x' y' := by
            rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hp
            · rw [hL.v.g.G_symm]; exact hp
          obtain ⟨rfl, rfl, rfl, rfl, rfl, hbl⟩ := cross_noloss (hL.v.g.e x').1 (hL.v.g.e y').1 hab
            (hL.v.g.e x').2 hcx hgap' hco hx hy hno
          -- the pivot is the traveller
          have hxt : x' = t := by
            rcases hxy' with ⟨h1, -⟩ | ⟨h1, h2⟩
            · exact h1
            · exfalso
              rw [h1, h2] at hbl
              have hle : bitLen (stc.h t) ≤ bitLen (stc.h z) := by
                rcases hcases with ⟨-, hlow⟩ | hzg
                · rw [hL.bl, hL.bl]
                  apply bitLen_le_of_prio_le
                  refine le_trans hprt ?_
                  by_contra hlt; push Not at hlt
                  have := hlow hlt; rw [← hc] at this; omega
                · rw [hht, hhz, hzg]
                  exact bitLen_mono (le_of_lt (lt_of_le_of_lt (hV0.g.e t).1 (hV0.g.e t).2))
                    (le_of_lt hhtg)
              omega
          have hyz : y' = z := by
            rcases hxy' with ⟨-, h2⟩ | ⟨h1, -⟩
            · exact h2
            · exact absurd (hxt.symm.trans h1) htz
          subst hxt; subst hyz
          apply ih (m + 1) st2 _ (by omega)
          apply hL.advance hq hV2 hez2
          · intro l
            have := (cross_mono (HInv.swap ⟨hL.v.g.e, hL.v.g.G_symm⟩
              ((Equiv.swap (stc.order.symm x') q).trans stc.order)) htz hp hcr).2.2.2.1 rfl l
            rw [this]; exact hL.bl l
          · exact ho
          · exact crossT_x htz _ _ _ _ |>.trans (by simp)
          · intro l h1 h2; exact crossT_o Tc h1 h2 _ _ _ _
          · right
            refine ⟨by rw [← hc]; exact hp, ?_, ?_⟩
            · rw [crossT_y, hc]; ext i; simp; ring
            · rw [← hL.bl, ← hL.bl]; exact hbl
    · rw [if_neg hp]
      rw [← hzdef] at hp
      have hc00 : stc.G t z = 0 := by omega
      have hV1 := vinv_swap0 hL.v hlh (by rw [hGlohi]; exact hc00)
      rw [← hsw] at hV1
      apply ih (m + 1) _ Tc (by omega)
      apply hL.advance hq hV1 hL.ez hL.bl rfl rfl (fun _ _ _ => rfl)
      left; exact ⟨by rw [← hc]; exact hc00, rfl⟩

end LoopThm

end QuiverMutation.DyadicDescent
