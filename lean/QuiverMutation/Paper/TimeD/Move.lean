import QuiverMutation.Paper.TimeD.Cross

/-!
# Step 2 and one move of the costed descent compute those of Algorithm 5.2

* `pickPair_none`, `pickPair_chosen`: step 2 on the kept state chooses the pair of Algorithm 5.2 (`Chosen`).
* `moveC_rel`: one costed move from the kept state of `st` is related (`MRel`) to the move `moveRes` of the
  relation: the same outcome, with the kept state of the new basis; `abandon` only under a cap, when the new basis
  has an entry or a contact above the cap.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits addC subC)
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-! ### Step 2 -/

lemma partnerB_iff (st : DState n) (x y : Fin n) :
    partnerB (st.ht w) (st.con U) x y = true ↔ IsPartner U w st x y := by
  unfold partnerB IsPartner
  rw [decide_eq_true_iff, lowerPrio_iff_prioN]
  rfl

lemma prioK_eq (st : DState n) : prioK (st.ht w) = prioN w st := rfl

lemma mem_partners (st : DState n) (y : Fin n) :
    y ∈ (List.finRange n).filter (fun y => (List.finRange n).any fun x => partnerB (st.ht w) (st.con U) x y) ↔
      HasPartner U w st y := by
  simp only [List.mem_filter, List.mem_finRange, true_and, List.any_eq_true, partnerB_iff]
  rfl

/-- Step 2 stops exactly when no label has a partner. -/
theorem pickPair_none (st : DState n) :
    pickPair st (st.ht w) (st.con U) = none ↔ ∀ y, ¬ HasPartner U w st y := by
  constructor
  · intro h y hy
    unfold pickPair at h
    rcases hA : ((List.finRange n).filter fun y => (List.finRange n).any fun x =>
        partnerB (st.ht w) (st.con U) x y).argmin (prioK (st.ht w)) with _ | y₁
    · rw [List.argmin_eq_none] at hA
      have := (mem_partners st y).2 hy
      rw [hA] at this; simp at this
    · rw [hA] at h
      simp only at h
      have hy₁ : HasPartner U w st y₁ := (mem_partners st y₁).1 (List.argmin_mem hA)
      obtain ⟨x₁, hx₁⟩ := hy₁
      have hx₁m : x₁ ∈ (List.finRange n).filter fun x => partnerB (st.ht w) (st.con U) x y₁ := by
        simp [partnerB_iff, hx₁]
      rcases hB : ((List.finRange n).filter fun x => partnerB (st.ht w) (st.con U) x y₁).argmin
          (fun x => st.dist x y₁) with _ | x₀
      · rw [List.argmin_eq_none] at hB; rw [hB] at hx₁m; simp at hx₁m
      · rw [hB] at h
        simp only at h
        have hx₀ : x₀ ∈ (List.finRange n).filter fun x => partnerB (st.ht w) (st.con U) x y₁ :=
          List.argmin_mem hB
        have hx₀m : x₀ ∈ (List.finRange n).filter fun x =>
            partnerB (st.ht w) (st.con U) x y₁ && st.dist x y₁ == st.dist x₀ y₁ := by
          simp only [List.mem_filter] at hx₀ ⊢
          simp [hx₀.2]
        rcases hC : ((List.finRange n).filter fun x =>
            partnerB (st.ht w) (st.con U) x y₁ && st.dist x y₁ == st.dist x₀ y₁).argmin (prioK (st.ht w)) with
          _ | x
        · rw [List.argmin_eq_none] at hC; rw [hC] at hx₀m; simp at hx₀m
        · rw [hC] at h; simp at h
  · intro h
    unfold pickPair
    have hA : ((List.finRange n).filter fun y => (List.finRange n).any fun x =>
        partnerB (st.ht w) (st.con U) x y).argmin (prioK (st.ht w)) = none := by
      rw [List.argmin_eq_none, List.eq_nil_iff_forall_not_mem]
      intro y hy
      exact h y ((mem_partners st y).1 hy)
    rw [hA]

/-- Step 2 chooses the pair of Algorithm 5.2. -/
theorem pickPair_chosen (st : DState n) {x y : Fin n} (h : pickPair st (st.ht w) (st.con U) = some (x, y)) :
    Chosen U w st x y := by
  unfold pickPair at h
  rcases hA : ((List.finRange n).filter fun y => (List.finRange n).any fun x =>
      partnerB (st.ht w) (st.con U) x y).argmin (prioK (st.ht w)) with _ | y₁
  · rw [hA] at h; simp at h
  rw [hA] at h
  simp only at h
  rcases hB : ((List.finRange n).filter fun x => partnerB (st.ht w) (st.con U) x y₁).argmin
      (fun x => st.dist x y₁) with _ | x₀
  · rw [hB] at h; simp at h
  rw [hB] at h
  simp only at h
  rcases hC : ((List.finRange n).filter fun x =>
      partnerB (st.ht w) (st.con U) x y₁ && st.dist x y₁ == st.dist x₀ y₁).argmin (prioK (st.ht w)) with
    _ | x₁
  · rw [hC] at h; simp at h
  rw [hC] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hxm := List.argmin_mem hC
  simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq, partnerB_iff] at hxm
  obtain ⟨hxP, hxd⟩ := hxm
  refine ⟨hxP, fun y' hy' => ?_, fun x' hx' => ?_⟩
  · have hm := List.not_lt_of_mem_argmin ((mem_partners st y').2 hy') hA
    rw [prioK_eq] at hm
    rcases lt_or_eq_of_le (not_lt.1 hm) with h1 | h1
    · exact Or.inr (lowerPrio_iff_prioN.2 h1)
    · exact Or.inl (prioN_injective st h1).symm
  · have hx'B : x' ∈ (List.finRange n).filter fun x => partnerB (st.ht w) (st.con U) x y₁ := by
      simp [partnerB_iff, hx']
    have hd := not_lt.1 (List.not_lt_of_mem_argmin hx'B hB)
    rcases lt_or_eq_of_le hd with h1 | h1
    · right; left; omega
    · have hx'C : x' ∈ (List.finRange n).filter fun x =>
          partnerB (st.ht w) (st.con U) x y₁ && st.dist x y₁ == st.dist x₀ y₁ := by
        simp [partnerB_iff, hx', h1]
      have hm := not_lt.1 (List.not_lt_of_mem_argmin hx'C hC)
      rw [prioK_eq] at hm
      rcases lt_or_eq_of_le hm with h2 | h2
      · right; right; exact ⟨by omega, lowerPrio_iff_prioN.2 h2⟩
      · left; exact (prioN_injective st h2).symm

/-! ### One move -/

/-- No vector entry and no contact of the basis `st` exceeds `K` in absolute value. -/
def Within (U : Mat n) (K : ℕ) (st : DState n) : Prop :=
  (∀ ℓ i, |st.v ℓ i| ≤ K) ∧ ∀ ℓ ℓ', |st.con U ℓ ℓ'| ≤ K

/-- A costed move (left) and the move of Algorithm 5.2 (right) from the basis `st`: the same outcome, on the kept
state of the new basis; under a cap `K`, the property `Within K` passes to the new basis; `abandon` only under a cap
`K`, when the new basis is not `Within K`. -/
inductive MRel (U : Mat n) (w : Vec n) (cap : Option ℕ) (st : DState n) : MResC n → MRes n → Prop
  | arrive : MRel U w cap st .arrive .arrive
  | fail : MRel U w cap st .fail .fail
  | next (st' : DState n) : (∀ K, cap = some K → Within U K st → Within U K st') →
      MRel U w cap st (.next (liftT U w st')) (.next st')
  | stop (st' : DState n) : (∀ K, cap = some K → Within U K st → Within U K st') →
      MRel U w cap st (.stop (liftT U w st')) (.stop st')
  | abandonNext (K : ℕ) (st' : DState n) : cap = some K → ¬ Within U K st' →
      MRel U w cap st .abandon (.next st')
  | abandonStop (K : ℕ) (st' : DState n) : cap = some K → ¬ Within U K st' →
      MRel U w cap st .abandon (.stop st')

lemma crossCand_v_of_ne (st : DState n) {p q ℓ : Fin n} (hp : ℓ ≠ p) (hq : ℓ ≠ q) :
    (crossCand U w st p q).v ℓ = st.v ℓ := by
  have hu : ℓ ≠ crossU w st p q := by unfold crossU; split_ifs <;> assumption
  have hv : ℓ ≠ crossV w st p q := by unfold crossV; split_ifs <;> assumption
  simp only [crossCand, crossVecs]
  split_ifs <;> simp [Function.update_of_ne hu, Function.update_of_ne hv]

/-- After a crossing of `p, q`, the cap test on the vectors and contacts of `p, q` gives `Within K`. -/
lemma within_crossing {st st' : DState n} {p q : Fin n} {K : ℕ} (h : crossing U w st p q = some st')
    (hW : Within U K st)
    (hchk : ∀ i, |st'.v p i| ≤ K ∧ |st'.v q i| ≤ K ∧ |st'.con U p i| ≤ K ∧ |st'.con U q i| ≤ K ∧
      |st'.con U i p| ≤ K ∧ |st'.con U i q| ≤ K) : Within U K st' := by
  obtain ⟨-, rfl, -, -⟩ := crossing_some h
  refine ⟨fun ℓ i => ?_, fun ℓ ℓ' => ?_⟩
  · by_cases hp : ℓ = p
    · subst hp; exact (hchk i).1
    by_cases hq : ℓ = q
    · subst hq; exact (hchk i).2.1
    rw [crossCand_v_of_ne st hp hq]; exact hW.1 ℓ i
  · by_cases hp : ℓ = p
    · subst hp; exact (hchk ℓ').2.2.1
    by_cases hq : ℓ = q
    · subst hq; exact (hchk ℓ').2.2.2.1
    by_cases hp' : ℓ' = p
    · subst hp'; exact (hchk ℓ).2.2.2.2.1
    by_cases hq' : ℓ' = q
    · subst hq'; exact (hchk ℓ).2.2.2.2.2
    have : (crossCand U w st p q).con U ℓ ℓ' = st.con U ℓ ℓ' := by
      simp only [DState.con, crossCand_v_of_ne st hp hq, crossCand_v_of_ne st hp' hq']
    rw [this]; exact hW.2 ℓ ℓ'

lemma liftT_swap (st : DState n) (t z : Fin n) :
    (⟨st.swapSlots t z, st.ht w, st.con U⟩ : TSt n) = liftT U w (st.swapSlots t z) := rfl

lemma within_swap {K : ℕ} {st : DState n} (t z : Fin n) (h : Within U K st) :
    Within U K (st.swapSlots t z) := h

@[simp] lemma val_capChkC_none (T : TSt n) (p q : Fin n) : (capChkC none T p q).val = true := rfl

lemma val_capChkC_some (K : ℕ) (T : TSt n) (p q : Fin n) :
    (capChkC (some K) T p q).val = decide (∀ i, |T.st.v p i| ≤ K ∧ |T.st.v q i| ≤ K ∧ |T.C p i| ≤ K ∧
      |T.C q i| ≤ K ∧ |T.C i p| ≤ K ∧ |T.C i q| ≤ K) := rfl

lemma val_lossC (st st' : DState n) :
    (lossC (st.ht w) (st'.ht w)).val = decide (BitLoss w st st') := by
  unfold lossC BitLoss
  exact decide_eq_decide.mpr Iff.rfl

/-- **One costed move is a move of Algorithm 5.2.** -/
theorem moveC_rel (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) (t g : Fin n) (st : DState n) :
    MRel U w cap st (moveC mb cap t g (liftT U w st)).val (moveRes U w t g st) := by
  unfold moveC moveRes
  simp only [Costed.val_bind]
  by_cases hg : st.pos t = g
  · simp only [liftT, hg, if_true]; exact MRel.arrive
  have htz := nb_ne hg
  simp only [liftT, hg, if_false, val_ltT, val_eqT, Costed.val_bind]
  set z := st.slot (nbSlot (st.pos t) g)
  by_cases hneg : st.con U t z < 0
  · simp only [hneg, decide_true, if_true]; exact MRel.fail
  simp only [hneg, decide_false, Bool.false_eq_true, if_false, Costed.val_bind, val_eqT]
  by_cases h0 : st.con U t z = 0
  · simp only [h0, decide_true, if_true, Costed.val_pure]
    rw [liftT_swap]
    exact MRel.next _ fun K _ hW => within_swap t z hW
  simp only [h0, decide_false, Bool.false_eq_true, if_false, Costed.val_bind]
  have hc := crossC_val U w st mb htz
  simp only [liftT] at hc
  rw [hc]
  rcases hcr : crossing U w st t z with _ | st'
  · simp only [Option.map_none, Costed.val_pure]; exact MRel.fail
  simp only [Option.map_some, Costed.val_bind]
  have hl := val_lossC (w := w) st st'
  have hlt : (liftT U w st').h = st'.ht w := rfl
  rw [hlt]
  cases cap with
  | none =>
    simp only [val_capChkC_none, if_true, Costed.val_bind, hl]
    by_cases hb : BitLoss w st st'
    · simp only [hb, decide_true, if_true, Costed.val_pure]
      exact MRel.stop _ fun K hK => by cases hK
    · simp only [hb, decide_false, Bool.false_eq_true, if_false, Costed.val_pure]
      exact MRel.next _ fun K hK => by cases hK
  | some K =>
    by_cases hchk : ∀ i, |st'.v t i| ≤ K ∧ |st'.v z i| ≤ K ∧ |st'.con U t i| ≤ K ∧ |st'.con U z i| ≤ K ∧
        |st'.con U i t| ≤ K ∧ |st'.con U i z| ≤ K
    · have hchk' : (capChkC (some K) (liftT U w st') t z).val = true := by
        rw [val_capChkC_some]; exact decide_eq_true hchk
      rw [hchk']
      simp only [if_true, Costed.val_bind, hl]
      have hprop : ∀ K', some K = some K' → Within U K' st → Within U K' st' := by
        intro K' hK' hW; cases hK'; exact within_crossing hcr hW hchk
      by_cases hb : BitLoss w st st'
      · simp only [hb, decide_true, if_true, Costed.val_pure]
        exact MRel.stop _ hprop
      · simp only [hb, decide_false, Bool.false_eq_true, if_false, Costed.val_pure]
        exact MRel.next _ hprop
    · have hchk' : (capChkC (some K) (liftT U w st') t z).val = false := by
        rw [val_capChkC_some]; exact decide_eq_false hchk
      rw [hchk']
      simp only [Bool.false_eq_true, if_false, Costed.val_pure]
      have hnw : ¬ Within U K st' := fun hW => hchk fun i =>
        ⟨hW.1 t i, hW.1 z i, hW.2 t i, hW.2 z i, hW.2 i t, hW.2 i z⟩
      by_cases hb : BitLoss w st st'
      · simp only [hb, if_true]; exact MRel.abandonStop K st' rfl hnw
      · simp only [hb, if_false]; exact MRel.abandonNext K st' rfl hnw

end QuiverMutation.Paper
