import QuiverMutation.Paper.Descent.Table

/-!
# Paper §5.2: Proposition 5.4 (soundness on every input)

`famOf st`: the vectors in slot order. Every reached configuration has `famOf st` reached from the standard
basis by exchanges, divisions and sign changes (`DStep`): an interchange at contact `0` is an exchange, a
reflection is an exchange followed possibly by a sign change, a division is the operation of Lemma 2.4.
At the end no contact is positive, so Lemma 2.9 applies.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ}

/-- The vectors in slot order. -/
def famOf (st : DState n) : Fin n → Vec n := fun a => st.v (st.slot a)

lemma famOf_pos (st : DState n) (ℓ : Fin n) : famOf st (st.pos ℓ) = st.v ℓ := by
  simp [famOf]

lemma outW_eq (st : DState n) : outW st = colMat (famOf st) := rfl

/-! ### Neighbouring slots -/

lemma nbSlot_adj {p g : Fin n} (h : p ≠ g) :
    (nbSlot p g).val = p.val + 1 ∨ p.val = (nbSlot p g).val + 1 := by
  unfold nbSlot
  split_ifs with h1 h2
  · left; rfl
  · right; simp only; omega
  · exact absurd (Fin.ext (by omega)) h

lemma nbSlot_ne {p g : Fin n} (h : p ≠ g) : nbSlot p g ≠ p := by
  intro e; have := nbSlot_adj h; rw [e] at this; omega

lemma pos_swapSlots_left (st : DState n) (p q : Fin n) : (st.swapSlots p q).pos p = st.pos q := by
  simp [swapSlots, DState.pos, Equiv.swap_apply_left]

lemma pos_swapSlots_right (st : DState n) (p q : Fin n) : (st.swapSlots p q).pos q = st.pos p := by
  simp [swapSlots, DState.pos, Equiv.swap_apply_right]

lemma pos_swapSlots_other (st : DState n) {p q ℓ : Fin n} (hp : ℓ ≠ p) (hq : ℓ ≠ q) :
    (st.swapSlots p q).pos ℓ = st.pos ℓ := by
  have h1 : st.pos ℓ ≠ st.pos p := fun h => hp (st.slot.symm.injective h)
  have h2 : st.pos ℓ ≠ st.pos q := fun h => hq (st.slot.symm.injective h)
  simp only [swapSlots, DState.pos, Equiv.symm_trans_apply]
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

/-- The family after interchanging the slots of `p` and `q` and replacing the vectors by `v'` (equal to the
old ones outside `p, q`). -/
lemma famOf_swap_update (st : DState n) {p q : Fin n} (hpq : p ≠ q) (v' : Fin n → Vec n)
    (hv' : ∀ ℓ, ℓ ≠ p → ℓ ≠ q → v' ℓ = st.v ℓ) :
    famOf ⟨(st.swapSlots p q).slot, v'⟩ =
      Function.update (Function.update (famOf st) (st.pos p) (v' q)) (st.pos q) (v' p) := by
  have hne : st.pos p ≠ st.pos q := fun h => hpq (st.slot.symm.injective h)
  funext a
  simp only [famOf, swapSlots, Equiv.trans_apply]
  by_cases haq : a = st.pos q
  · subst haq; simp [Equiv.swap_apply_right]
  · by_cases hap : a = st.pos p
    · subst hap; simp [Equiv.swap_apply_left, hne]
    · rw [Equiv.swap_apply_of_ne_of_ne hap haq, Function.update_of_ne haq, Function.update_of_ne hap]
      apply hv'
      · intro h; apply hap; rw [← h, pos_slot]
      · intro h; apply haq; rw [← h, pos_slot]

/-! ### Every step is a sequence of descent steps -/

lemma rtg_neg {U : Mat n} {F : Fin n → Vec n} (a : Fin n) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    Relation.ReflTransGen (DStep U) F (Function.update F a (ε • F a)) := by
  rcases hε with rfl | rfl
  · rw [one_smul, Function.update_eq_self]
  · rw [neg_one_smul]; exact Relation.ReflTransGen.single (DStep.neg F a)

/-- An interchange of neighbours with contact `0` is an exchange. -/
lemma dstep_swap0 {U : Mat n} (st : DState n) {t z : Fin n} (htz : t ≠ z)
    (hadj : (st.pos z).val = (st.pos t).val + 1 ∨ (st.pos t).val = (st.pos z).val + 1)
    (h0 : st.con U t z = 0) :
    Relation.ReflTransGen (DStep U) (famOf st) (famOf (st.swapSlots t z)) := by
  have hF := famOf_swap_update st htz st.v (fun _ _ _ => rfl)
  have hfam : famOf (st.swapSlots t z) = famOf ⟨(st.swapSlots t z).slot, st.v⟩ := rfl
  have hne : st.pos t ≠ st.pos z := fun e => htz (st.slot.symm.injective e)
  rw [hfam, hF]
  apply Relation.ReflTransGen.single
  rcases hadj with h | h
  · have := DStep.exch (Exch.left (U := U) (famOf st) (st.pos t) (st.pos z) h)
    rw [famOf_pos, famOf_pos, sv, show pair U (st.v t) (st.v z) = 0 from h0, zero_smul,
      sub_zero] at this
    exact this
  · have := DStep.exch (Exch.left (U := U) (famOf st) (st.pos z) (st.pos t) h)
    rw [famOf_pos, famOf_pos, sv, show pair U (st.v z) (st.v t) = 0 by rw [pair_comm]; exact h0,
      zero_smul, sub_zero, Function.update_comm hne.symm] at this
    exact this

/-- The state formed by a crossing that passes (5.1) is reached by exchanges, divisions and sign changes. -/
lemma dstep_crossCand {U : Mat n} {w : Vec n} (st : DState n) {t z : Fin n} (htz : t ≠ z)
    (hadj : (st.pos z).val = (st.pos t).val + 1 ∨ (st.pos t).val = (st.pos z).val + 1)
    (hg : gapOK (st.ht w (crossU w st t z)) (st.ht w (crossV w st t z))
      (st.con U (crossU w st t z) (crossV w st t z))) :
    Relation.ReflTransGen (DStep U) (famOf st) (famOf (crossCand U w st t z)) := by
  have hfam : famOf (crossCand U w st t z) = famOf ⟨(st.swapSlots t z).slot,
      crossVecs U w st (crossU w st t z) (crossV w st t z)⟩ := rfl
  rw [hfam]
  clear hfam
  generalize hu : crossU w st t z = u at hg
  generalize hv : crossV w st t z = v at hg
  have huv : u ≠ v := by rw [← hu, ← hv]; exact crossU_ne_crossV w st htz
  have hpq : (u = t ∧ v = z) ∨ (u = z ∧ v = t) := by rw [← hu, ← hv]; exact crossUV_cases w st
  have hslot : (st.swapSlots t z).slot = (st.swapSlots u v).slot := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; simp only [swapSlots]; rw [Equiv.swap_comm]
  have hadj' : (st.pos v).val = (st.pos u).val + 1 ∨ (st.pos u).val = (st.pos v).val + 1 := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hadj
    · rw [h1, h2]; exact hadj.symm
  have hne : st.pos u ≠ st.pos v := fun e => huv (st.slot.symm.injective e)
  obtain ⟨-, -, hO⟩ := crossVecs_heights (U := U) (w := w) (st := st) huv
  rw [hslot, famOf_swap_update st huv _ hO]
  set a := st.ht w u
  set b := st.ht w v
  set c := st.con U u v
  by_cases hd : IsDiv a b c
  · -- a division: Lemma 2.4
    rw [crossVecs_div huv hd]
    simp only [Function.update_self, Function.update_of_ne huv]
    have hk0 : 0 ≤ a / (b - a) := Int.ediv_nonneg (by have := hd.2; have := hg.1; omega)
      (by have := hg.1; omega)
    set k := a / (b - a)
    have hdiv := DStep.div (U := U) (famOf st) (st.pos u) (st.pos v) hadj'
      (by rw [famOf_pos, famOf_pos]; exact hd.1) k.toNat
    have hk : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    have hA : st.v u - ((k.toNat : ℕ) : ℤ) • (st.v v - st.v u) = (k + 1) • st.v u - k • st.v v := by
      rw [hk]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hB : (st.v v - st.v u) - ((k + 1) • st.v u - k • st.v v) =
        (k + 1) • st.v v - (k + 2) • st.v u := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [divFam, famOf_pos, famOf_pos, hA, hB, Function.update_comm hne.symm] at hdiv
    exact Relation.ReflTransGen.single hdiv
  · -- a reflection: an exchange followed possibly by a sign change
    rw [crossVecs_refl hd]
    simp only [Function.update_self, Function.update_of_ne huv]
    have hη : eta a b c = 1 ∨ eta a b c = -1 := by unfold eta; split_ifs <;> simp
    have hsv : sv U (st.v u) (st.v v) = st.v v - c • st.v u := rfl
    rcases hadj' with h | h
    · have hex := DStep.exch (Exch.left (U := U) (famOf st) (st.pos u) (st.pos v) h)
      rw [famOf_pos, famOf_pos, hsv] at hex
      refine (Relation.ReflTransGen.single hex).trans ?_
      have := rtg_neg (U := U) (F := Function.update (Function.update (famOf st) (st.pos u)
        (st.v v - c • st.v u)) (st.pos v) (st.v u)) (st.pos u) (eta a b c) hη
      rw [Function.update_of_ne hne, Function.update_self, Function.update_comm hne.symm,
        Function.update_idem] at this
      exact this
    · have hex := DStep.exch (Exch.right (U := U) (famOf st) (st.pos v) (st.pos u) h)
      rw [famOf_pos, famOf_pos, hsv] at hex
      refine (Relation.ReflTransGen.single hex).trans ?_
      have := rtg_neg (U := U) (F := Function.update (Function.update (famOf st) (st.pos v)
        (st.v u)) (st.pos u) (st.v v - c • st.v u)) (st.pos u) (eta a b c) hη
      rw [Function.update_self, Function.update_idem] at this
      rw [Function.update_comm hne]
      exact this

/-- A crossing that does not fail is a sequence of descent steps. -/
lemma dstep_cross {U : Mat n} {w : Vec n} (st : DState n) {t z : Fin n} (htz : t ≠ z)
    (hadj : (st.pos z).val = (st.pos t).val + 1 ∨ (st.pos t).val = (st.pos z).val + 1)
    {st' : DState n} (h : crossing U w st t z = some st') :
    Relation.ReflTransGen (DStep U) (famOf st) (famOf st') := by
  obtain ⟨hg, rfl, -, -⟩ := crossing_some h
  exact dstep_crossCand st htz hadj hg

/-- The initial family is reached from the standard basis by sign changes. -/
lemma dstep_init {U : Mat n} (w : Vec n) (hw : ∀ ℓ, w ℓ ≠ 0) :
    Relation.ReflTransGen (DStep U) simple (famOf (initState w)) := by
  have key : ∀ l : List (Fin n), Relation.ReflTransGen (DStep U) simple
      (fun a => if a ∈ l then Int.sign (w a) • simple a else simple a) := by
    intro l
    induction l with
    | nil => exact Relation.ReflTransGen.refl
    | cons b l ih =>
      by_cases hb : b ∈ l
      · convert ih using 2 with a
        by_cases hab : a = b
        · subst hab; simp [hb]
        · simp [hab]
      · refine ih.trans ?_
        have hs : Int.sign (w b) = 1 ∨ Int.sign (w b) = -1 := by
          rcases lt_or_gt_of_ne (hw b) with h | h
          · right; exact Int.sign_eq_neg_one_of_neg h
          · left; exact Int.sign_eq_one_of_pos h
        convert rtg_neg (U := U) b (Int.sign (w b)) hs using 1
        funext a
        by_cases hab : a = b
        · subst hab; simp [hb]
        · simp [hab]
  convert key (List.finRange n) using 2 with a
  simp [famOf, initState]

/-- One move keeps the family reachable by descent steps. -/
lemma moveRes_dstep {U : Mat n} {w : Vec n} {t g : Fin n} {st st' : DState n}
    (h : moveRes U w t g st = .next st' ∨ moveRes U w t g st = .stop st') :
    Relation.ReflTransGen (DStep U) (famOf st) (famOf st') := by
  unfold moveRes at h
  by_cases hg : st.pos t = g
  · simp [hg] at h
  simp only [hg, if_false] at h
  set z := st.slot (nbSlot (st.pos t) g)
  have hz : st.pos z = nbSlot (st.pos t) g := by simp [z]
  have hadj : (st.pos z).val = (st.pos t).val + 1 ∨ (st.pos t).val = (st.pos z).val + 1 := by
    rw [hz]; exact nbSlot_adj hg
  have htz : t ≠ z := by
    intro e; have := nbSlot_ne hg; rw [← hz, ← e] at this; exact this rfl
  by_cases hneg : st.con U t z < 0
  · simp [hneg] at h
  simp only [hneg, if_false] at h
  by_cases h0 : st.con U t z = 0
  · simp only [h0, if_true] at h
    rcases h with h | h <;> cases h
    exact dstep_swap0 st htz hadj h0
  simp only [h0, if_false] at h
  have hc : 0 < st.con U t z := by omega
  rcases hcr : crossing U w st t z with _ | st''
  · simp [hcr] at h
  · simp only [hcr] at h
    have : st' = st'' := by split_ifs at h <;> simp_all
    subst this
    exact dstep_cross st htz hadj hcr

/-- Along the run, the vectors in slot order are reached from the standard basis by exchanges, divisions and
sign changes. -/
theorem reach_dstep {U : Mat n} {w : Vec n} (hw : ∀ ℓ, w ℓ ≠ 0) {c : Cfg n} (hc : Reach U w c) :
    match c with
    | .choose st => Relation.ReflTransGen (DStep U) simple (famOf st)
    | .sweep st _ _ => Relation.ReflTransGen (DStep U) simple (famOf st)
    | .done W => ∃ st, W = outW st ∧ Relation.ReflTransGen (DStep U) simple (famOf st) ∧
        ∀ y, ¬ HasPartner U w st y
    | .fail => True := by
  induction hc with
  | refl => exact dstep_init w hw
  | tail _ hs ih =>
    obtain ⟨e, hs⟩ := hs
    cases hs with
    | stop st hn => exact ⟨st, rfl, ih, hn⟩
    | startFail => trivial
    | start => exact ih
    | complete => exact ih
    | moveFail => trivial
    | moveNext st st' t g h => exact ih.trans (moveRes_dstep (Or.inl h))
    | moveStop st st' t g h => exact ih.trans (moveRes_dstep (Or.inr h))

/-- `LowerPrio` is a strict total order on distinct labels. -/
lemma lowerPrio_total (w : Vec n) (st : DState n) {ℓ ℓ' : Fin n} (h : ℓ ≠ ℓ') :
    LowerPrio w st ℓ ℓ' ∨ LowerPrio w st ℓ' ℓ := by
  unfold LowerPrio
  rcases lt_trichotomy (bitLen (st.ht w ℓ)) (bitLen (st.ht w ℓ')) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_gt_of_ne h with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

/-- If no label has a partner, no two labels have positive contact. -/
lemma con_nonpos_of_noPartner {U : Mat n} {w : Vec n} {st : DState n} (h : ∀ y, ¬ HasPartner U w st y)
    {ℓ ℓ' : Fin n} (hne : ℓ ≠ ℓ') : st.con U ℓ ℓ' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  rcases lowerPrio_total w st hne with h1 | h1
  · exact h ℓ' ⟨ℓ, h1, hpos⟩
  · exact h ℓ ⟨ℓ', h1, by rw [con_comm]; exact hpos⟩

/-- **Proposition 5.4** (`prop:sound`). If Algorithm 5.2 outputs `W` (on `U` upper unitriangular and `w`
with no zero entry), then `V = WᵀUW` is obtuse and `(V, W⁻¹)` is a frame for `U`. -/
theorem prop_5_4 {U : Mat n} (hU : IsUnitri U) {w : Vec n} (hw : ∀ ℓ, w ℓ ≠ 0) {W : Mat n}
    (h : Outputs U w W) : IsObtuse (Wᵀ * U * W) ∧ IsFrame U (Wᵀ * U * W) W⁻¹ := by
  obtain ⟨st, rfl, hreach, hn⟩ := reach_dstep hw h
  rw [outW_eq]
  have hob : IsObtuse ((colMat (famOf st))ᵀ * U * colMat (famOf st)) := by
    intro a b hab
    obtain ⟨hF, -⟩ := descent_inv hU hreach
    rw [← gram_eq_mul, gram_apply]
    have hlow : chi U (famOf st b) (famOf st a) = 0 := hF.lower b a hab
    have hne : st.slot a ≠ st.slot b := fun e => (ne_of_lt hab) (st.slot.injective e)
    have := con_nonpos_of_noPartner hn hne
    unfold con at this
    rw [pair_eq_chi_add] at this
    simp only [famOf] at hlow ⊢
    omega
  exact ⟨hob, lemma_2_9 hU hreach hob⟩

end QuiverMutation.Paper
