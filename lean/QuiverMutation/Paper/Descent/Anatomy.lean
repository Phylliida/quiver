import QuiverMutation.Paper.Descent.Sound

/-!
# Paper §5.2: Lemma 5.6 (anatomy of a sweep), on every input

Fix a state `st0` at step 2, the chosen pair `(x, y)`, the traveller `t` and the goal label `g`, and the goal
slot `goal = pos g`. Labels of lower priority than `y` are *low*, of higher priority *high*.

* `anat_a`, `anat_b`: parts (a), (b);
* `SweepPath st0 j st`: `st` is reached from `st0` by `j` moves that neither fail nor interrupt;
* `SInv`: the loop invariant after `j` moves (positions, unchanged vectors, passed labels, bit lengths);
* `sinv_step`: one move keeps it; parts (c), (d) follow.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen bitLen_mono)

variable {n : ℕ}

/-! ### Priority -/

lemma lowerPrio_irrefl (w : Vec n) (st : DState n) (ℓ : Fin n) : ¬ LowerPrio w st ℓ ℓ := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

lemma lowerPrio_asymm {w : Vec n} {st : DState n} {ℓ ℓ' : Fin n} (h : LowerPrio w st ℓ ℓ') :
    ¬ LowerPrio w st ℓ' ℓ := by
  unfold LowerPrio at *
  rintro (h' | ⟨h1, h2⟩) <;> rcases h with h | ⟨h3, h4⟩
  · omega
  · omega
  · omega
  · exact absurd (lt_trans h2 h4) (lt_irrefl _)

lemma lowerPrio_trans {w : Vec n} {st : DState n} {a b c : Fin n} (h1 : LowerPrio w st a b)
    (h2 : LowerPrio w st b c) : LowerPrio w st a c := by
  unfold LowerPrio at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨h1.trans h2, lt_trans h1' h2'⟩

lemma lowerPrio_bitLen_le {w : Vec n} {st : DState n} {a b : Fin n} (h : LowerPrio w st a b) :
    bitLen (st.ht w a) ≤ bitLen (st.ht w b) := by
  rcases h with h | ⟨h, -⟩ <;> omega

lemma lowerPrio_of_bitLen_lt {w : Vec n} {st : DState n} {a b : Fin n}
    (h : bitLen (st.ht w a) < bitLen (st.ht w b)) : LowerPrio w st a b := Or.inl h

/-- Priority depends only on bit lengths. -/
lemma lowerPrio_congr {w : Vec n} {st st' : DState n} (h : ∀ ℓ, bitLen (st'.ht w ℓ) = bitLen (st.ht w ℓ))
    (a b : Fin n) : LowerPrio w st' a b ↔ LowerPrio w st a b := by
  unfold LowerPrio; rw [h a, h b]

/-! ### Slots as integers -/

/-- The slot of a label, as an integer. -/
def posZ (st : DState n) (ℓ : Fin n) : ℤ := ((st.pos ℓ : Fin n) : ℕ)

lemma posZ_inj {st : DState n} {a b : Fin n} (h : posZ st a = posZ st b) : a = b := by
  unfold posZ at h
  exact st.slot.symm.injective (Fin.ext (by exact_mod_cast h))

lemma posZ_nonneg (st : DState n) (ℓ : Fin n) : 0 ≤ posZ st ℓ := by unfold posZ; omega

lemma posZ_lt (st : DState n) (ℓ : Fin n) : posZ st ℓ < n := by
  unfold posZ; have := (st.pos ℓ).isLt; omega

/-- `z` lies strictly between the slots of `a` and `b`. -/
def Between (st : DState n) (a b z : Fin n) : Prop :=
  (posZ st a < posZ st z ∧ posZ st z < posZ st b) ∨ (posZ st b < posZ st z ∧ posZ st z < posZ st a)

/-! ### Parts (a) and (b) -/

section AB

variable {U : Mat n} {w : Vec n} {st0 : DState n} {x y : Fin n}

lemma Chosen.partner (h : Chosen U w st0 x y) : IsPartner U w st0 x y := h.1

lemma Chosen.x_lt (h : Chosen U w st0 x y) : LowerPrio w st0 x y := h.1.1

lemma Chosen.x_ne (h : Chosen U w st0 x y) : x ≠ y := by
  intro e; subst e; exact lowerPrio_irrefl w st0 x h.x_lt

/-- A label of lower priority than `y` has no partner. -/
lemma Chosen.low_noPartner (h : Chosen U w st0 x y) {ℓ : Fin n} (hℓ : LowerPrio w st0 ℓ y) :
    ¬ HasPartner U w st0 ℓ := by
  intro hp
  rcases h.2.1 ℓ hp with e | h'
  · subst e; exact lowerPrio_irrefl w st0 ℓ hℓ
  · exact lowerPrio_asymm hℓ h'

/-- **Lemma 5.6(a).** Any two distinct low labels have contact `≤ 0`. -/
theorem anat_a (h : Chosen U w st0 x y) {a b : Fin n} (ha : LowerPrio w st0 a y)
    (hb : LowerPrio w st0 b y) (hab : a ≠ b) : st0.con U a b ≤ 0 := by
  by_contra hpos
  push Not at hpos
  rcases lowerPrio_total w st0 hab with h1 | h1
  · exact h.low_noPartner hb ⟨a, h1, hpos⟩
  · exact h.low_noPartner ha ⟨b, h1, by rw [con_comm]; exact hpos⟩

lemma trav_cases (st : DState n) (x y : Fin n) :
    (trav w st x y = x ∧ goalL w st x y = y) ∨ (trav w st x y = y ∧ goalL w st x y = x) := by
  unfold trav goalL; split_ifs <;> simp

lemma dist_eq_natAbs (st : DState n) (a b : Fin n) :
    (st.dist a b : ℤ) = |posZ st a - posZ st b| := by
  unfold DState.dist posZ; simp

/-- **Lemma 5.6(b).** Every low label `z` whose slot lies strictly between those of `t` and `g` has
`c(t, z) ≤ 0`. -/
theorem anat_b (h : Chosen U w st0 x y) {z : Fin n} (hz : LowerPrio w st0 z y)
    (hbet : Between st0 (trav w st0 x y) (goalL w st0 x y) z) :
    st0.con U (trav w st0 x y) z ≤ 0 := by
  rcases trav_cases (w := w) st0 x y with ⟨ht, hg⟩ | ⟨ht, hg⟩ <;> rw [ht] <;> rw [ht, hg] at hbet
  · have hzx : x ≠ z := by
      intro e; subst e; rcases hbet with ⟨h1, -⟩ | ⟨-, h1⟩ <;> exact lt_irrefl _ h1
    exact anat_a h h.x_lt hz hzx
  · by_contra hpos
    push Not at hpos
    have hp : IsPartner U w st0 z y := ⟨hz, by rw [con_comm]; exact hpos⟩
    have hzx : z ≠ x := by
      intro e; subst e; rcases hbet with ⟨-, h1⟩ | ⟨h1, -⟩ <;> exact lt_irrefl _ h1
    have hd : st0.dist z y < st0.dist x y := by
      have e1 := dist_eq_natAbs st0 z y
      have e2 := dist_eq_natAbs st0 x y
      have : (st0.dist z y : ℤ) < st0.dist x y := by
        rw [e1, e2]; rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos (by omega), abs_of_pos (by omega)]; omega
        · rw [abs_of_neg (by omega), abs_of_neg (by omega)]; omega
      exact_mod_cast this
    rcases h.2.2 z hp with e | h1 | ⟨h1, -⟩
    · exact hzx e
    · omega
    · omega

end AB

/-! ### The loop of a sweep -/

/-- `st` is reached from `st0` by `j` moves of the traveller `t` towards the slot `goal` that do not fail
(the configurations `sweep st t goal` of the run). -/
inductive SweepPath (U : Mat n) (w : Vec n) (t goal : Fin n) (st0 : DState n) : ℕ → DState n → Prop
  | refl : SweepPath U w t goal st0 0 st0
  | step {j : ℕ} {st st' : DState n} : SweepPath U w t goal st0 j st →
      moveRes U w t goal st = .next st' → SweepPath U w t goal st0 (j + 1) st'

/-- An *unmarked* piece of a sweep: `j` moves that do not fail, none of which decreases a bit length. -/
inductive NLPath (U : Mat n) (w : Vec n) (t goal : Fin n) (st0 : DState n) : ℕ → DState n → Prop
  | refl : NLPath U w t goal st0 0 st0
  | step {j : ℕ} {st st' : DState n} : NLPath U w t goal st0 j st →
      moveRes U w t goal st = .next st' → ¬ BitLoss w st st' → NLPath U w t goal st0 (j + 1) st'

lemma NLPath.sweepPath {U : Mat n} {w : Vec n} {t goal : Fin n} {st0 st : DState n} {j : ℕ}
    (h : NLPath U w t goal st0 j st) : SweepPath U w t goal st0 j st := by
  induction h with
  | refl => exact .refl
  | step _ hm _ ih => exact ih.step hm

/-- The direction of the sweep. -/
def dirZ (st0 : DState n) (t goal : Fin n) : ℤ := if (st0.pos t).val < goal.val then 1 else -1

lemma dirZ_sq (st0 : DState n) (t goal : Fin n) : dirZ st0 t goal * dirZ st0 t goal = 1 := by
  unfold dirZ; split_ifs <;> norm_num

/-- `ℓ` has been passed by the traveller after `j` moves. -/
def Passed (st0 : DState n) (t goal : Fin n) (j : ℕ) (ℓ : Fin n) : Prop :=
  ℓ ≠ t ∧ 1 ≤ dirZ st0 t goal * (posZ st0 ℓ - posZ st0 t) ∧
    dirZ st0 t goal * (posZ st0 ℓ - posZ st0 t) ≤ j

/-- **The loop invariant** after `j` moves. -/
structure SInv (U : Mat n) (w : Vec n) (st0 : DState n) (t goal : Fin n) (j : ℕ) (st : DState n) :
    Prop where
  len : (j : ℤ) ≤ dirZ st0 t goal * ((goal : ℕ) - posZ st0 t)
  post : posZ st t = posZ st0 t + dirZ st0 t goal * j
  posp : ∀ ℓ, Passed st0 t goal j ℓ → posZ st ℓ = posZ st0 ℓ - dirZ st0 t goal
  posu : ∀ ℓ, ℓ ≠ t → ¬ Passed st0 t goal j ℓ → posZ st ℓ = posZ st0 ℓ
  vt : st.v t = st0.v t
  unp : ∀ ℓ, ℓ ≠ t → ¬ Passed st0 t goal j ℓ → st.v ℓ = st0.v ℓ
  pas : ∀ ℓ, Passed st0 t goal j ℓ → (st0.con U t ℓ = 0 ∧ st.v ℓ = st0.v ℓ) ∨
    (0 < st0.con U t ℓ ∧ st.v ℓ = st0.v ℓ - st0.con U t ℓ • st0.v t ∧
      bitLen (st0.ht w t) < bitLen (st0.ht w ℓ))
  bl : ∀ ℓ, bitLen (st.ht w ℓ) = bitLen (st0.ht w ℓ)

section Loop

variable {U : Mat n} {w : Vec n} {st0 : DState n} {t goal : Fin n}

lemma sinv_start : SInv U w st0 t goal 0 st0 := by
  refine ⟨?_, by simp, fun ℓ hℓ => ?_, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, fun ℓ hℓ => ?_,
    fun _ => rfl⟩
  · unfold dirZ posZ; split_ifs with h <;> push_cast <;> omega
  all_goals (exfalso; have := hℓ.2.1; have := hℓ.2.2; push_cast at *; omega)

lemma posZ_slot (st : DState n) (a : Fin n) : posZ st (st.slot a) = (a : ℕ) := by simp [posZ]

/-- The label in the next slot has not been passed and sits `j + 1` slots from the start. -/
lemma SInv.next {j : ℕ} {st : DState n} (hI : SInv U w st0 t goal j st) (hne : st.pos t ≠ goal) :
    let z := st.slot (nbSlot (st.pos t) goal)
    (j + 1 : ℤ) ≤ dirZ st0 t goal * ((goal : ℕ) - posZ st0 t) ∧
      posZ st0 z = posZ st0 t + dirZ st0 t goal * (j + 1) ∧ z ≠ t ∧ ¬ Passed st0 t goal j z ∧
      posZ st z = posZ st t + dirZ st0 t goal := by
  intro z
  have hlen := hI.len
  have hpost := hI.post
  have hne' : posZ st t ≠ (goal : ℕ) := by
    intro e; apply hne; apply Fin.ext; unfold posZ at e; exact_mod_cast e
  -- the step towards the goal
  have hlen1 : (j + 1 : ℤ) ≤ dirZ st0 t goal * ((goal : ℕ) - posZ st0 t) := by
    unfold dirZ at hlen hpost ⊢
    split_ifs at hlen hpost ⊢ with h
    · simp only [one_mul] at hlen hpost ⊢; omega
    · simp only [neg_one_mul, neg_mul] at hlen hpost ⊢; omega
  have hz : posZ st z = posZ st t + dirZ st0 t goal := by
    have : posZ st z = ((nbSlot (st.pos t) goal : Fin n) : ℕ) := posZ_slot st _
    rw [this]
    unfold nbSlot dirZ
    have hp : posZ st t = ((st.pos t : Fin n) : ℕ) := rfl
    unfold dirZ at hlen hpost
    split_ifs at hlen hpost ⊢ with h1 h2 h3 h3 <;> push_cast <;> simp only [one_mul, neg_one_mul, neg_mul] at hlen hpost <;> omega
  have hzt : z ≠ t := by
    intro e; rw [e] at hz
    unfold dirZ at hz; split_ifs at hz <;> omega
  have hnp : ¬ Passed st0 t goal j z := by
    intro hp
    have h1 := hI.posp z hp
    have h2 := hp.2.1
    have h3 := hp.2.2
    rw [hz, hpost] at h1
    unfold dirZ at h1 h2 h3; split_ifs at h1 h2 h3 <;> push_cast at * <;> omega
  refine ⟨hlen1, ?_, hzt, hnp, hz⟩
  rw [← hI.posu z hzt hnp, hz, hpost]; ring

lemma passed_succ_iff {j : ℕ} {z : Fin n}
    (hz : posZ st0 z = posZ st0 t + dirZ st0 t goal * (j + 1)) (hzt : z ≠ t) (ℓ : Fin n) :
    Passed st0 t goal (j + 1) ℓ ↔ Passed st0 t goal j ℓ ∨ ℓ = z := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h4 : dirZ st0 t goal * (posZ st0 ℓ - posZ st0 t) ≤ j
    · exact Or.inl ⟨h1, h2, h4⟩
    · right
      apply posZ_inj (st := st0)
      have hsq := dirZ_sq st0 t goal
      have : dirZ st0 t goal * (posZ st0 ℓ - posZ st0 t) = j + 1 := by push_cast at h3; omega
      unfold dirZ at this hz hsq; split_ifs at this hz hsq <;> omega
  · rintro (⟨h1, h2, h3⟩ | rfl)
    · exact ⟨h1, h2, by push_cast; omega⟩
    · have hsq := dirZ_sq st0 t goal
      refine ⟨hzt, ?_, ?_⟩ <;> rw [hz] <;> unfold dirZ at hsq ⊢ <;> split_ifs <;> push_cast <;> omega

end Loop

/-! ### One move -/

section Step

variable {U : Mat n} {w : Vec n} {st0 : DState n} {t goal : Fin n}

lemma posZ_eq_of_slot {st st' : DState n} (h : st'.slot = st.slot) (ℓ : Fin n) :
    posZ st' ℓ = posZ st ℓ := by
  simp [posZ, DState.pos, h]

/-- Extending the invariant by one move that interchanges `t` with the next label `z` and changes at most
the vector of `z`. -/
lemma sinv_extend {j : ℕ} {st st' : DState n} (hI : SInv U w st0 t goal j st) (hne : st.pos t ≠ goal)
    (hslot : st'.slot = (st.swapSlots t (st.slot (nbSlot (st.pos t) goal))).slot)
    (hbl : ∀ ℓ, bitLen (st'.ht w ℓ) = bitLen (st.ht w ℓ)) (hvt : st'.v t = st.v t)
    (hvo : ∀ ℓ, ℓ ≠ st.slot (nbSlot (st.pos t) goal) → st'.v ℓ = st.v ℓ)
    (hvz : let z := st.slot (nbSlot (st.pos t) goal)
      (st0.con U t z = 0 ∧ st'.v z = st0.v z) ∨
      (0 < st0.con U t z ∧ st'.v z = st0.v z - st0.con U t z • st0.v t ∧
        bitLen (st0.ht w t) < bitLen (st0.ht w z))) :
    SInv U w st0 t goal (j + 1) st' := by
  obtain ⟨hlen1, hz0, hzt, hnp, hzs⟩ := hI.next hne
  set z := st.slot (nbSlot (st.pos t) goal) with hzdef
  have hPs := passed_succ_iff hz0 hzt
  have hp' : ∀ ℓ, posZ st' ℓ = posZ (st.swapSlots t z) ℓ := posZ_eq_of_slot hslot
  have hpt : posZ st' t = posZ st z := by rw [hp']; simp [posZ, pos_swapSlots_left]
  have hpz : posZ st' z = posZ st t := by rw [hp']; simp [posZ, pos_swapSlots_right]
  have hpo : ∀ ℓ, ℓ ≠ t → ℓ ≠ z → posZ st' ℓ = posZ st ℓ := by
    intro ℓ h1 h2; rw [hp']; simp [posZ, pos_swapSlots_other st h1 h2]
  refine ⟨by exact_mod_cast hlen1, ?_, fun ℓ hℓ => ?_, fun ℓ hℓt hℓ => ?_, ?_, fun ℓ hℓt hℓ => ?_,
    fun ℓ hℓ => ?_, fun ℓ => ?_⟩
  · rw [hpt, hzs, hI.post]; push_cast; ring
  · rcases (hPs ℓ).1 hℓ with hℓ | rfl
    · have hℓz : ℓ ≠ z := fun e => hnp (e ▸ hℓ)
      rw [hpo ℓ hℓ.1 hℓz, hI.posp ℓ hℓ]
    · rw [hpz, hI.post, hz0]; ring
  · have h1 : ¬ Passed st0 t goal j ℓ := fun h => hℓ ((hPs ℓ).2 (Or.inl h))
    have h2 : ℓ ≠ z := fun e => hℓ ((hPs ℓ).2 (Or.inr e))
    rw [hpo ℓ hℓt h2, hI.posu ℓ hℓt h1]
  · rw [hvt, hI.vt]
  · have h1 : ¬ Passed st0 t goal j ℓ := fun h => hℓ ((hPs ℓ).2 (Or.inl h))
    have h2 : ℓ ≠ z := fun e => hℓ ((hPs ℓ).2 (Or.inr e))
    rw [hvo ℓ h2, hI.unp ℓ hℓt h1]
  · rcases (hPs ℓ).1 hℓ with hℓ | rfl
    · have hℓz : ℓ ≠ z := fun e => hnp (e ▸ hℓ)
      rw [hvo ℓ hℓz]; exact hI.pas ℓ hℓ
    · exact hvz
  · rw [hbl, hI.bl]

/-- A crossing of `t` with the next label `z` that decreases no bit length, when `bl(h_t) ≤ bl(h_z)`, is the
reflection `v_z ← v_z - c v_t`. -/
lemma cross_noloss_z {st st'' : DState n} {z : Fin n} (htz : t ≠ z) (hc : 0 < st.con U t z)
    (hcr : crossing U w st t z = some st'') (hno : ¬ BitLoss w st st'')
    (hle : bitLen (st.ht w t) ≤ bitLen (st.ht w z)) :
    st''.v = Function.update st.v z (st.v z - st.con U t z • st.v t) ∧
      bitLen (st.ht w t) < bitLen (st.ht w z) ∧ st''.slot = (st.swapSlots t z).slot ∧
      ∀ ℓ, bitLen (st''.ht w ℓ) = bitLen (st.ht w ℓ) := by
  have h55 := lemma_5_5 htz hc hcr
  obtain ⟨-, -, -, hmono, hno'⟩ := h55
  obtain ⟨-, -, hv, hlt⟩ := hno' hno
  obtain ⟨-, rfl, -, hpb⟩ := crossing_some hcr
  have hcc := con_crossUV U w st (p := t) (q := z)
  rcases crossUV_cases w st (p := t) (q := z) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hv hlt
    rw [h2] at hpb
    refine ⟨hv, hlt, rfl, fun ℓ => ?_⟩
    by_cases hℓ : ℓ = z
    · subst hℓ
      have hle' := hmono ℓ
      have hm := bitLen_mono (le_of_lt hpb) hle'
      have : ¬ bitLen ((crossCand U w st t ℓ).ht w ℓ) < bitLen (st.ht w ℓ) := fun h => hno ⟨ℓ, h⟩
      omega
    · show bitLen (w ⬝ᵥ (crossCand U w st t z).v ℓ) = _
      rw [hv, Function.update_of_ne hℓ]; rfl
  · rw [h1, h2] at hlt; omega

/-- After a move that does not fail and does not arrive, the slots of `t` and of the next label are
interchanged. -/
lemma moveRes_next_slot {st st' : DState n} (hm : moveRes U w t goal st = .next st') :
    st.pos t ≠ goal ∧ st'.slot = (st.swapSlots t (st.slot (nbSlot (st.pos t) goal))).slot := by
  unfold moveRes at hm
  by_cases hg : st.pos t = goal
  · rw [if_pos hg] at hm; cases hm
  rw [if_neg hg] at hm
  simp only at hm
  refine ⟨hg, ?_⟩
  by_cases h1 : st.con U t (st.slot (nbSlot (st.pos t) goal)) < 0
  · rw [if_pos h1] at hm; cases hm
  rw [if_neg h1] at hm
  by_cases h2 : st.con U t (st.slot (nbSlot (st.pos t) goal)) = 0
  · rw [if_pos h2] at hm; cases hm; rfl
  rw [if_neg h2] at hm
  rcases hcr : crossing U w st t (st.slot (nbSlot (st.pos t) goal)) with _ | st''
  · rw [hcr] at hm; cases hm
  · rw [hcr] at hm; cases hm
    obtain ⟨-, rfl, -, -⟩ := crossing_some hcr
    rfl

/-- The positional part of the loop invariant; it holds along every sweep path (marked or not). -/
structure PInv (st0 : DState n) (t goal : Fin n) (j : ℕ) (st : DState n) : Prop where
  len : (j : ℤ) ≤ dirZ st0 t goal * ((goal : ℕ) - posZ st0 t)
  post : posZ st t = posZ st0 t + dirZ st0 t goal * j

lemma pinv_step {j : ℕ} {st st' : DState n} (hI : PInv st0 t goal j st)
    (hm : moveRes U w t goal st = .next st') : PInv st0 t goal (j + 1) st' := by
  obtain ⟨hne, hslot⟩ := moveRes_next_slot hm
  have hne' : posZ st t ≠ (goal : ℕ) := by
    intro e; apply hne; apply Fin.ext; unfold posZ at e; exact_mod_cast e
  have hpt : posZ st' t = ((nbSlot (st.pos t) goal : Fin n) : ℕ) := by
    rw [posZ_eq_of_slot hslot]; simp [posZ, pos_swapSlots_left]
  have hlen := hI.len
  have hpost := hI.post
  have hp : posZ st t = ((st.pos t : Fin n) : ℕ) := rfl
  constructor
  · unfold dirZ at hlen hpost ⊢
    split_ifs at hlen hpost ⊢ with h
    · simp only [one_mul] at hlen hpost ⊢; push_cast; omega
    · simp only [neg_one_mul, neg_mul] at hlen hpost ⊢; push_cast; omega
  · rw [hpt]
    unfold nbSlot dirZ
    unfold dirZ at hlen hpost
    split_ifs at hlen hpost ⊢ with h1 h2 h3 h3 <;> push_cast <;>
      simp only [one_mul, neg_one_mul, neg_mul] at hlen hpost ⊢ <;> omega

/-- The positional invariant along every sweep path. -/
lemma pinv_path {j : ℕ} {st : DState n} (hp : SweepPath U w t goal st0 j st) : PInv st0 t goal j st := by
  induction hp with
  | refl =>
    refine ⟨?_, by simp⟩
    unfold dirZ posZ; split_ifs with h <;> push_cast <;> omega
  | step _ hm ih => exact pinv_step ih hm

end Step

/-! ### The sweep of the chosen pair -/

section Sweep

variable {U : Mat n} {w : Vec n} {st0 : DState n} {x y : Fin n}

lemma trav_ne_goal (hxy : st0.ht w x ≠ st0.ht w y) : trav w st0 x y ≠ goalL w st0 x y := by
  intro e; apply hxy
  unfold trav goalL at e; split_ifs at e with h
  · exact (congrArg (st0.ht w) e).symm
  · exact congrArg (st0.ht w) e

lemma ht_trav_lt (hxy : st0.ht w x ≠ st0.ht w y) :
    st0.ht w (trav w st0 x y) < st0.ht w (goalL w st0 x y) := by
  unfold trav goalL; split_ifs with h
  · exact h
  · omega

/-- The traveller has bit length at most that of `y`. -/
lemma Chosen.bitLen_trav (h : Chosen U w st0 x y) :
    bitLen (st0.ht w (trav w st0 x y)) ≤ bitLen (st0.ht w y) := by
  rcases trav_cases (w := w) st0 x y with ⟨ht, -⟩ | ⟨ht, -⟩ <;> rw [ht]
  · exact lowerPrio_bitLen_le h.x_lt

lemma goal_posZ (st0 : DState n) (g : Fin n) : ((st0.pos g : Fin n) : ℕ) = posZ st0 g := rfl

/-- In the sweep of the chosen pair, a label met with positive contact has bit length at least that of the
traveller. -/
lemma Chosen.bitLen_met (h : Chosen U w st0 x y) (hxy : st0.ht w x ≠ st0.ht w y)
    (hpos : ∀ ℓ, 0 < st0.ht w ℓ) {j : ℕ} {z : Fin n}
    (hz0 : posZ st0 z = posZ st0 (trav w st0 x y) +
      dirZ st0 (trav w st0 x y) (st0.pos (goalL w st0 x y)) * (j + 1))
    (hlen : (j + 1 : ℤ) ≤ dirZ st0 (trav w st0 x y) (st0.pos (goalL w st0 x y)) *
      (((st0.pos (goalL w st0 x y) : Fin n) : ℕ) - posZ st0 (trav w st0 x y)))
    (hzt : z ≠ trav w st0 x y) (hc : 0 < st0.con U (trav w st0 x y) z) :
    bitLen (st0.ht w (trav w st0 x y)) ≤ bitLen (st0.ht w z) := by
  set t := trav w st0 x y
  set g := goalL w st0 x y
  by_cases hzg : z = g
  · rw [hzg]
    exact bitLen_mono (le_of_lt (hpos t)) (le_of_lt (ht_trav_lt hxy))
  · -- `z` lies strictly between `t` and `g`
    have hlt : (j + 1 : ℤ) < dirZ st0 t (st0.pos g) * (posZ st0 g - posZ st0 t) := by
      rw [goal_posZ] at hlen
      rcases lt_or_eq_of_le hlen with h1 | h1
      · exact h1
      · exfalso; apply hzg; apply posZ_inj (st := st0)
        have hsq := dirZ_sq st0 t (st0.pos g)
        rw [hz0, h1]
        unfold dirZ at hsq ⊢; split_ifs <;> ring
    have hbet : Between st0 t g z := by
      unfold Between
      unfold dirZ at hz0 hlt; split_ifs at hz0 hlt <;> push_cast at hz0 hlt
      · left; constructor <;> omega
      · right; constructor <;> omega
    have hzx : z ≠ x ∧ z ≠ y := by
      rcases trav_cases (w := w) st0 x y with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun e => hzt (e.trans h1.symm), fun e => hzg (e.trans h2.symm)⟩
      · exact ⟨fun e => hzg (e.trans h2.symm), fun e => hzt (e.trans h1.symm)⟩
    have hhigh : LowerPrio w st0 y z := by
      rcases lowerPrio_total w st0 hzx.2 with h1 | h1
      · exact absurd (anat_b h h1 hbet) (not_le.2 hc)
      · exact h1
    exact (h.bitLen_trav).trans (lowerPrio_bitLen_le hhigh)

/-- **One move of the sweep keeps the invariant** (on every input with positive heights). -/
theorem sinv_step (h : Chosen U w st0 x y) (hxy : st0.ht w x ≠ st0.ht w y) (hpos : ∀ ℓ, 0 < st0.ht w ℓ)
    {j : ℕ} {st st' : DState n}
    (hI : SInv U w st0 (trav w st0 x y) (st0.pos (goalL w st0 x y)) j st)
    (hm : moveRes U w (trav w st0 x y) (st0.pos (goalL w st0 x y)) st = .next st')
    (hloss : ¬ BitLoss w st st') :
    SInv U w st0 (trav w st0 x y) (st0.pos (goalL w st0 x y)) (j + 1) st' := by
  set t := trav w st0 x y
  set goal := st0.pos (goalL w st0 x y)
  have hne : st.pos t ≠ goal := by intro e; simp [moveRes, e] at hm
  obtain ⟨hlen1, hz0, hzt, hnp, hzs⟩ := hI.next hne
  set z := st.slot (nbSlot (st.pos t) goal) with hzdef
  have hvz : st.v z = st0.v z := hI.unp z hzt hnp
  have hcon : st.con U t z = st0.con U t z := by simp only [con, hI.vt, hvz]
  unfold moveRes at hm
  rw [if_neg hne] at hm
  simp only [← hzdef] at hm
  by_cases hneg : st.con U t z < 0
  · rw [if_pos hneg] at hm; cases hm
  rw [if_neg hneg] at hm
  by_cases h0 : st.con U t z = 0
  · rw [if_pos h0] at hm
    cases hm
    refine sinv_extend hI hne rfl (fun _ => rfl) rfl (fun _ _ => rfl) (Or.inl ⟨?_, hvz⟩)
    rw [← hcon]; exact h0
  rw [if_neg h0] at hm
  have hc : 0 < st.con U t z := by omega
  rcases hcr : crossing U w st t z with _ | st''
  · rw [hcr] at hm; cases hm
  rw [hcr] at hm
  simp only [MRes.next.injEq] at hm
  subst hm
  have hle : bitLen (st.ht w t) ≤ bitLen (st.ht w z) := by
    rw [show st.ht w t = st0.ht w t by simp [ht, hI.vt], show st.ht w z = st0.ht w z by simp [ht, hvz]]
    exact h.bitLen_met hxy hpos hz0 hlen1 hzt (by rw [← hcon]; exact hc)
  obtain ⟨hv, hlt, hslot, hbl⟩ := cross_noloss_z (Ne.symm hzt) hc hcr hloss hle
  refine sinv_extend hI hne hslot hbl ?_ ?_ (Or.inr ⟨by rw [← hcon]; exact hc, ?_, ?_⟩)
  · rw [hv, Function.update_of_ne (Ne.symm hzt)]
  · intro ℓ hℓ; rw [hv, Function.update_of_ne hℓ]
  · rw [hv, Function.update_self, hvz, hcon, hI.vt]
  · rw [show st.ht w t = st0.ht w t by simp [ht, hI.vt], show st.ht w z = st0.ht w z by simp [ht, hvz]]
      at hlt
    exact hlt

/-- The invariant along the sweep. -/
theorem sinv_path (h : Chosen U w st0 x y) (hxy : st0.ht w x ≠ st0.ht w y) (hpos : ∀ ℓ, 0 < st0.ht w ℓ)
    {j : ℕ} {st : DState n}
    (hp : NLPath U w (trav w st0 x y) (st0.pos (goalL w st0 x y)) st0 j st) :
    SInv U w st0 (trav w st0 x y) (st0.pos (goalL w st0 x y)) j st := by
  induction hp with
  | refl => exact sinv_start
  | step _ hm hl ih => exact sinv_step h hxy hpos ih hm hl

end Sweep

/-! ### Completion of a sweep -/

section Complete

variable {U : Mat n} {w : Vec n} {st0 : DState n} {x y : Fin n}

lemma moveRes_arrive_iff {t goal : Fin n} {st : DState n} :
    moveRes U w t goal st = .arrive ↔ st.pos t = goal := by
  unfold moveRes
  constructor
  · intro h; by_contra hne; rw [if_neg hne] at h
    simp only at h
    split_ifs at h
    · split at h <;> cases h
  · intro h; rw [if_pos h]

/-- At arrival, the passed labels are those strictly between `t` and `g` at the start, and `g`. -/
lemma dirZ_cases (st0 : DState n) (t g : Fin n) (htg : t ≠ g) :
    (posZ st0 t < posZ st0 g ∧ dirZ st0 t (st0.pos g) = 1) ∨
      (posZ st0 g < posZ st0 t ∧ dirZ st0 t (st0.pos g) = -1) := by
  have hne : posZ st0 t ≠ posZ st0 g := fun e => htg (posZ_inj e)
  unfold dirZ; split_ifs with h
  · left; exact ⟨by unfold posZ; exact_mod_cast h, rfl⟩
  · right; refine ⟨?_, rfl⟩
    have : ¬ posZ st0 t < posZ st0 g := by unfold posZ; exact_mod_cast h
    omega

lemma passed_arrive {t g : Fin n} {j : ℕ} {st1 : DState n} (htg : t ≠ g)
    (hI : SInv U w st0 t (st0.pos g) j st1) (harr : st1.pos t = st0.pos g) (ℓ : Fin n) :
    Passed st0 t (st0.pos g) j ℓ ↔ Between st0 t g ℓ ∨ ℓ = g := by
  have hG : posZ st1 t = posZ st0 g := by simp only [posZ, harr]
  have hpost : posZ st0 g = posZ st0 t + dirZ st0 t (st0.pos g) * j := hG ▸ hI.post
  have hlg : ℓ = g ↔ posZ st0 ℓ = posZ st0 g := ⟨fun e => e ▸ rfl, posZ_inj⟩
  have hlt : ℓ ≠ t ↔ posZ st0 ℓ ≠ posZ st0 t := ⟨fun h e => h (posZ_inj e), fun h e => h (e ▸ rfl)⟩
  unfold Passed Between
  rw [hlg, hlt]
  rcases dirZ_cases st0 t g htg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at hpost ⊢ <;> omega

/-- **A completed sweep** (Lemma 5.6(d)), with all the facts used later. -/
theorem sweep_complete (h : Chosen U w st0 x y) (hxy : st0.ht w x ≠ st0.ht w y)
    (hpos : ∀ ℓ, 0 < st0.ht w ℓ) {j : ℕ} {st1 : DState n}
    (hp : NLPath U w (trav w st0 x y) (st0.pos (goalL w st0 x y)) st0 j st1)
    (harr : moveRes U w (trav w st0 x y) (st0.pos (goalL w st0 x y)) st1 = .arrive) :
    trav w st0 x y = x ∧ goalL w st0 x y = y ∧
    (∀ ℓ, LowerPrio w st0 ℓ y → st1.v ℓ = st0.v ℓ) ∧
    (∀ ℓ, st1.v ℓ ≠ st0.v ℓ → ℓ = y ∨ LowerPrio w st0 y ℓ) ∧
    st1.v y = st0.v y - st0.con U x y • st0.v x ∧
    (∀ ℓ, LowerPrio w st0 ℓ y → Between st0 x y ℓ → st0.con U x ℓ = 0) ∧
    posZ st1 x = posZ st0 y ∧
    (∀ ℓ, ℓ ≠ x → (Between st0 x y ℓ ∨ ℓ = y) →
      posZ st1 ℓ = posZ st0 ℓ - dirZ st0 x (st0.pos y)) ∧
    (∀ ℓ, ℓ ≠ x → ¬ (Between st0 x y ℓ ∨ ℓ = y) → posZ st1 ℓ = posZ st0 ℓ) ∧
    dirZ st0 x (st0.pos y) * (posZ st0 y - posZ st0 x) > 0 ∧
    (∀ ℓ, bitLen (st1.ht w ℓ) = bitLen (st0.ht w ℓ)) := by
  have hI := sinv_path h hxy hpos hp
  have htg := trav_ne_goal hxy
  have harr' := moveRes_arrive_iff.1 harr
  have hPa := passed_arrive htg hI harr'
  have tc := trav_cases (w := w) st0 x y
  have hb_all : ∀ z, LowerPrio w st0 z y → Between st0 (trav w st0 x y) (goalL w st0 x y) z →
      st0.con U (trav w st0 x y) z ≤ 0 := fun z h1 h2 => anat_b h h1 h2
  generalize trav w st0 x y = t at hI htg harr' hPa tc hb_all ⊢
  generalize goalL w st0 x y = g at hI htg harr' hPa tc hb_all ⊢
  have hcxy : 0 < st0.con U t g := by
    rcases tc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.1.2
    · rw [con_comm]; exact h.1.2
  -- `g` was passed with positive contact
  have hgP : Passed st0 t (st0.pos g) j g := (hPa g).2 (Or.inr rfl)
  rcases hI.pas g hgP with ⟨h0, -⟩ | ⟨-, hvg, hblg⟩
  · omega
  -- so `t = x`, `g = y`
  have htx : t = x ∧ g = y := by
    rcases tc with h1 | ⟨rfl, rfl⟩
    · exact h1
    · exfalso; exact lowerPrio_asymm (lowerPrio_of_bitLen_lt hblg) h.x_lt
  obtain ⟨rfl, rfl⟩ := htx
  -- low labels between are orthogonal to `x`, and keep their vectors
  have hlowpass : ∀ ℓ, LowerPrio w st0 ℓ g → Passed st0 t (st0.pos g) j ℓ →
      st0.con U t ℓ = 0 ∧ st1.v ℓ = st0.v ℓ := by
    intro ℓ hℓ hP
    have hbet : Between st0 t g ℓ := by
      rcases (hPa ℓ).1 hP with hb | rfl
      · exact hb
      · exact absurd hℓ (lowerPrio_irrefl w st0 _)
    rcases hI.pas ℓ hP with ⟨h0, hv⟩ | ⟨hc, -, -⟩
    · exact ⟨h0, hv⟩
    · exact absurd (hb_all ℓ hℓ hbet) (not_le.2 hc)
  refine ⟨rfl, rfl, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, hvg, fun ℓ hℓ hb => ?_, ?_, fun ℓ hℓx hb => ?_,
    fun ℓ hℓx hb => ?_, ?_, hI.bl⟩
  · by_cases hℓt : ℓ = t
    · rw [hℓt]; exact hI.vt
    · by_cases hP : Passed st0 t (st0.pos g) j ℓ
      · exact (hlowpass ℓ hℓ hP).2
      · exact hI.unp ℓ hℓt hP
  · by_cases hℓy : ℓ = g
    · exact Or.inl hℓy
    · right
      have hℓt : ℓ ≠ t := fun e => hℓ (e ▸ hI.vt)
      rcases lowerPrio_total w st0 hℓy with h1 | h1
      · exfalso
        by_cases hP : Passed st0 t (st0.pos g) j ℓ
        · exact hℓ (hlowpass ℓ h1 hP).2
        · exact hℓ (hI.unp ℓ hℓt hP)
      · exact h1
  · exact (hlowpass ℓ hℓ ((hPa ℓ).2 (Or.inl hb))).1
  · simp only [posZ, harr']
  · rw [hI.posp ℓ ((hPa ℓ).2 hb)]
  · exact hI.posu ℓ hℓx (fun hP => hb ((hPa ℓ).1 hP))
  · rcases dirZ_cases st0 t g htg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> omega

end Complete

/-! ### Lemma 5.6 -/

section Lemma56

variable {U : Mat n} {w : Vec n} {st0 : DState n} {x y : Fin n}

/-- The next label met by the traveller, if it is not `g`, lies strictly between `t` and `g`. -/
lemma between_of_next {t g z : Fin n} {j : ℕ} (htg : t ≠ g)
    (hz0 : posZ st0 z = posZ st0 t + dirZ st0 t (st0.pos g) * (j + 1))
    (hlen : (j + 1 : ℤ) ≤ dirZ st0 t (st0.pos g) * (((st0.pos g : Fin n) : ℕ) - posZ st0 t))
    (hzg : z ≠ g) : Between st0 t g z := by
  have hg' : ((st0.pos g : Fin n) : ℕ) = posZ st0 g := rfl
  rw [hg'] at hlen
  have hzg' : posZ st0 z ≠ posZ st0 g := fun e => hzg (posZ_inj e)
  unfold Between
  rcases dirZ_cases st0 t g htg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at hz0 hlen <;> omega

/-- `c(x, y)` after a completed sweep: `-c`, using `(v_x, v_x) = 2`. -/
lemma con_after_complete {st1 : DState n} (hvx : st1.v x = st0.v x)
    (hvy : st1.v y = st0.v y - st0.con U x y • st0.v x) (hnorm : pair U (st0.v x) (st0.v x) = 2) :
    st1.con U x y = -st0.con U x y := by
  simp only [con, hvx, hvy, pair_sub_right, pair_smul_right, hnorm]
  ring

/-- **Lemma 5.6** (`lem:anatomy`, anatomy of a sweep), on every input. Let step 2 choose the pair `(x, y)` at
a state `st0` with positive heights, let `t` be the traveller and `g` the goal label (`h_x ≠ h_y`, otherwise
the sweep fails at once). Low = lower priority than `y`, high = higher priority than `y`.
(a) Any two distinct low labels have contact `≤ 0`.
(b) Every low label strictly between `t` and `g` has `c(t, z) ≤ 0`.
(c) Until `t` meets `g`, or the sweep fails, or a crossing decreases a bit length (`NLPath`: `j` moves that
do not fail and decrease no bit length), the vector of `t` and the vectors of the labels not yet passed keep
their values from the start; in particular `t` passes a low label other than `g` only if their contact is `0`
(the move is then an interchange).
(d) If the sweep is completed and *unmarked* (no crossing of it decreases a bit length: an `NLPath` ending
with the arrival of `t`), then `t = x`, only `y` and high labels change their vectors, the last change is
`v_y ← v_y - c v_x` with `c = c(x, y)`, after which `c(x, y) = -c < 0` (when `(v_x, v_x) = 2`, which holds
along every run, `norm_two_of_reach`); the slot order changes only by moving `x` from its slot to the slot
just beyond `y`; and no priority changes. -/
theorem lemma_5_6 (h : Chosen U w st0 x y) (hxy : st0.ht w x ≠ st0.ht w y)
    (hpos : ∀ ℓ, 0 < st0.ht w ℓ) :
    -- (a)
    (∀ a b, LowerPrio w st0 a y → LowerPrio w st0 b y → a ≠ b → st0.con U a b ≤ 0) ∧
    -- (b)
    (∀ z, LowerPrio w st0 z y → Between st0 (trav w st0 x y) (goalL w st0 x y) z →
      st0.con U (trav w st0 x y) z ≤ 0) ∧
    -- (c)
    (∀ j st, NLPath U w (trav w st0 x y) (st0.pos (goalL w st0 x y)) st0 j st →
      st.v (trav w st0 x y) = st0.v (trav w st0 x y) ∧
      (∀ ℓ, ℓ ≠ trav w st0 x y → ¬ Passed st0 (trav w st0 x y) (st0.pos (goalL w st0 x y)) j ℓ →
        st.v ℓ = st0.v ℓ) ∧
      (st.pos (trav w st0 x y) ≠ st0.pos (goalL w st0 x y) →
        moveRes U w (trav w st0 x y) (st0.pos (goalL w st0 x y)) st ≠ .fail →
        LowerPrio w st0 (st.slot (nbSlot (st.pos (trav w st0 x y)) (st0.pos (goalL w st0 x y)))) y →
        st.slot (nbSlot (st.pos (trav w st0 x y)) (st0.pos (goalL w st0 x y))) ≠ goalL w st0 x y →
        st.con U (trav w st0 x y)
          (st.slot (nbSlot (st.pos (trav w st0 x y)) (st0.pos (goalL w st0 x y)))) = 0)) ∧
    -- (d)
    (∀ j st1, NLPath U w (trav w st0 x y) (st0.pos (goalL w st0 x y)) st0 j st1 →
      moveRes U w (trav w st0 x y) (st0.pos (goalL w st0 x y)) st1 = .arrive →
      trav w st0 x y = x ∧
      (∀ ℓ, st1.v ℓ ≠ st0.v ℓ → ℓ = y ∨ LowerPrio w st0 y ℓ) ∧
      st1.v y = st0.v y - st0.con U x y • st0.v x ∧
      (pair U (st0.v x) (st0.v x) = 2 → st1.con U x y = -st0.con U x y ∧ st1.con U x y < 0) ∧
      posZ st1 x = posZ st0 y ∧
      (∀ ℓ, ℓ ≠ x → (Between st0 x y ℓ ∨ ℓ = y) →
        posZ st1 ℓ = posZ st0 ℓ - dirZ st0 x (st0.pos y)) ∧
      (∀ ℓ, ℓ ≠ x → ¬ (Between st0 x y ℓ ∨ ℓ = y) → posZ st1 ℓ = posZ st0 ℓ) ∧
      (∀ a b, LowerPrio w st1 a b ↔ LowerPrio w st0 a b)) := by
  refine ⟨fun a b ha hb hab => anat_a h ha hb hab, fun z hz hb => anat_b h hz hb,
    fun j st hp => ?_, fun j st1 hp harr => ?_⟩
  · have hI := sinv_path h hxy hpos hp
    refine ⟨hI.vt, hI.unp, fun hne hnf hlow hzg => ?_⟩
    obtain ⟨hlen1, hz0, hzt, hnp, -⟩ := hI.next hne
    have hvz := hI.unp _ hzt hnp
    have hcon : st.con U (trav w st0 x y) (st.slot (nbSlot (st.pos (trav w st0 x y))
        (st0.pos (goalL w st0 x y)))) = st0.con U (trav w st0 x y)
        (st.slot (nbSlot (st.pos (trav w st0 x y)) (st0.pos (goalL w st0 x y)))) := by
      simp only [con, hI.vt, hvz]
    have hb := anat_b h hlow (between_of_next (trav_ne_goal hxy) hz0 hlen1 hzg)
    rw [hcon]
    by_contra h0
    apply hnf
    unfold moveRes
    rw [if_neg hne]
    simp only
    rw [if_pos (by rw [hcon]; omega)]
  · obtain ⟨htx, -, hlow, hchg, hvy, -, hpx, hpb, hpo, -, hbl⟩ := sweep_complete h hxy hpos hp harr
    have hvx : st1.v x = st0.v x := hlow x h.x_lt
    refine ⟨htx, hchg, hvy, fun hnorm => ?_, hpx, hpb, hpo, lowerPrio_congr hbl⟩
    have := con_after_complete hvx hvy hnorm
    exact ⟨this, by rw [this]; have := h.1.2; omega⟩

end Lemma56

end QuiverMutation.Paper
