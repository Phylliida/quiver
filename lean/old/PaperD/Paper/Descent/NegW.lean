import QuiverMutation.Paper.Descent.Thm58

/-!
# Paper §5.2: the remark "replacing `w` by `-w` changes nothing"

Replacing `w` by `-w` changes nothing except that all vectors are negated: the heights and the contacts are
the same, and so is the output `WᵀUW` (`neg_w`).
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-- Negate all vectors. -/
def negSt (st : DState n) : DState n := ⟨st.slot, fun ℓ => -st.v ℓ⟩

/-- Negate all vectors of a configuration (and the output). -/
def negC : Cfg n → Cfg n
  | .choose st => .choose (negSt st)
  | .sweep st t g => .sweep (negSt st) t g
  | .done W => .done (-W)
  | .fail => .fail

@[simp] lemma negSt_negSt (st : DState n) : negSt (negSt st) = st := by
  cases st; simp [negSt]

@[simp] lemma negC_negC (c : Cfg n) : negC (negC c) = c := by
  cases c <;> simp [negC]

@[simp] lemma ht_negSt (st : DState n) (ℓ : Fin n) : (negSt st).ht (-w) ℓ = st.ht w ℓ := by
  simp [negSt, DState.ht]

@[simp] lemma con_negSt (st : DState n) (a b : Fin n) : (negSt st).con U a b = st.con U a b := by
  simp [negSt, DState.con, pair_neg_left, pair_neg_right]

@[simp] lemma pos_negSt (st : DState n) (ℓ : Fin n) : (negSt st).pos ℓ = st.pos ℓ := rfl

@[simp] lemma slot_negSt (st : DState n) : (negSt st).slot = st.slot := rfl

lemma lowerPrio_negSt (st : DState n) (a b : Fin n) :
    LowerPrio (-w) (negSt st) a b ↔ LowerPrio w st a b := by
  simp [LowerPrio]

lemma isPartner_negSt (st : DState n) (a b : Fin n) :
    IsPartner U (-w) (negSt st) a b ↔ IsPartner U w st a b := by
  simp [IsPartner, lowerPrio_negSt]

lemma hasPartner_negSt (st : DState n) (y : Fin n) :
    HasPartner U (-w) (negSt st) y ↔ HasPartner U w st y := by
  simp [HasPartner, isPartner_negSt]

lemma dist_negSt (st : DState n) (a b : Fin n) : (negSt st).dist a b = st.dist a b := rfl

lemma chosen_negSt (st : DState n) (x y : Fin n) :
    Chosen U (-w) (negSt st) x y ↔ Chosen U w st x y := by
  simp only [Chosen, isPartner_negSt, hasPartner_negSt, lowerPrio_negSt, dist_negSt]

lemma crossU_negSt (st : DState n) (p q : Fin n) : crossU (-w) (negSt st) p q = crossU w st p q := by
  simp [crossU]

lemma crossV_negSt (st : DState n) (p q : Fin n) : crossV (-w) (negSt st) p q = crossV w st p q := by
  simp [crossV]

lemma trav_negSt (st : DState n) (x y : Fin n) : trav (-w) (negSt st) x y = trav w st x y := by
  simp [trav]

lemma goalL_negSt (st : DState n) (x y : Fin n) : goalL (-w) (negSt st) x y = goalL w st x y := by
  simp [goalL]

lemma crossVecs_negSt (st : DState n) (u v : Fin n) :
    crossVecs U (-w) (negSt st) u v = fun ℓ => -crossVecs U w st u v ℓ := by
  funext ℓ
  unfold crossVecs
  simp only [ht_negSt, con_negSt]
  split_ifs
  · simp only [Function.update_apply, negSt]
    split_ifs <;> simp [smul_neg, neg_sub, sub_neg_eq_add] <;> abel
  · simp only [Function.update_apply, negSt]
    split_ifs <;> simp [smul_neg, smul_sub] <;> abel

lemma crossCand_negSt (st : DState n) (p q : Fin n) :
    crossCand U (-w) (negSt st) p q = negSt (crossCand U w st p q) := by
  rw [crossCand, crossCand, crossU_negSt, crossV_negSt, crossVecs_negSt]; rfl

lemma crossing_negSt (st : DState n) (p q : Fin n) :
    crossing U (-w) (negSt st) p q = (crossing U w st p q).map negSt := by
  unfold crossing
  simp only [crossU_negSt, crossV_negSt, ht_negSt, con_negSt, crossCand_negSt]
  split_ifs <;> simp

lemma bitLoss_negSt (st st' : DState n) : BitLoss (-w) (negSt st) (negSt st') ↔ BitLoss w st st' := by
  simp [BitLoss]

lemma swapSlots_negSt (st : DState n) (p q : Fin n) :
    (negSt st).swapSlots p q = negSt (st.swapSlots p q) := rfl

/-- The map induced on move results. -/
def MRes.neg : MRes n → MRes n
  | .arrive => .arrive
  | .fail => .fail
  | .next st => .next (negSt st)
  | .stop st => .stop (negSt st)

lemma moveRes_negSt (t g : Fin n) (st : DState n) :
    moveRes U (-w) t g (negSt st) = (moveRes U w t g st).neg := by
  unfold moveRes
  simp only [pos_negSt, slot_negSt, con_negSt, swapSlots_negSt, crossing_negSt]
  split_ifs <;> try rfl
  rcases crossing U w st t (st.slot (nbSlot (st.pos t) g)) with _ | st''
  · rfl
  · simp only [Option.map_some, bitLoss_negSt]
    split_ifs <;> rfl

lemma initState_neg (w : Vec n) : initState (-w) = negSt (initState w) := by
  simp [initState, negSt, Int.sign_neg, neg_smul]

lemma outW_negSt (st : DState n) : outW (negSt st) = -outW st := by
  ext i a; simp [outW, negSt, colMat]

lemma step_negC {c c' : Cfg n} {e : Ev} (h : Step U w c e c') : Step U (-w) (negC c) e (negC c') := by
  cases h with
  | stop st hn =>
    simp only [negC]
    rw [← outW_negSt]
    exact Step.stop _ fun y hy => hn y ((hasPartner_negSt st y).1 hy)
  | startFail st x y hch heq =>
    exact Step.startFail _ x y ((chosen_negSt st x y).2 hch) (by simpa using heq)
  | start st x y hch hne =>
    have := Step.start (U := U) (w := -w) (negSt st) x y ((chosen_negSt st x y).2 hch) (by simpa using hne)
    simpa [negC, trav_negSt, goalL_negSt] using this
  | complete st t g hm =>
    exact Step.complete _ _ _ (by rw [moveRes_negSt, hm]; rfl)
  | moveFail st t g hm =>
    exact Step.moveFail _ _ _ (by rw [moveRes_negSt, hm]; rfl)
  | moveNext st st' t g hm =>
    exact Step.moveNext _ _ _ _ (by rw [moveRes_negSt, hm]; rfl)
  | moveStop st st' t g hm =>
    exact Step.moveStop _ _ _ _ (by rw [moveRes_negSt, hm]; rfl)

lemma reach_negC {c : Cfg n} (h : Reach U w c) : Reach U (-w) (negC c) := by
  induction h with
  | refl =>
    show Reach U (-w) (negC (initCfg w))
    simp only [negC, initCfg]
    rw [← initState_neg]
    exact Relation.ReflTransGen.refl
  | tail _ hs ih => obtain ⟨e, hs⟩ := hs; exact ih.tail ⟨e, step_negC hs⟩

lemma reach_negC_iff {c : Cfg n} : Reach U (-w) (negC c) ↔ Reach U w c := by
  constructor
  · intro h
    have := reach_negC (w := -w) h
    simpa using this
  · exact reach_negC

/-- **Remark after Theorem 5.8.** Replacing `w` by `-w` changes nothing except that all vectors are negated:
the run on `-w` is the run on `w` with all vectors negated, the heights and the contacts are the same, it
fails iff the run on `w` fails, it outputs `-W` iff the run on `w` outputs `W`, and the output `WᵀUW` is the
same. -/
theorem neg_w :
    (∀ c, Reach U (-w) (negC c) ↔ Reach U w c) ∧
    (∀ st ℓ, (negSt st).ht (-w) ℓ = st.ht w ℓ) ∧ (∀ st a b, (negSt st).con U a b = st.con U a b) ∧
    (Fails U (-w) ↔ Fails U w) ∧ (∀ W, Outputs U (-w) (-W) ↔ Outputs U w W) ∧
    (∀ W : Mat n, (-W)ᵀ * U * (-W) = Wᵀ * U * W) := by
  refine ⟨fun c => reach_negC_iff, ht_negSt, con_negSt, ?_, fun W => ?_, fun W => by simp⟩
  · exact reach_negC_iff (c := .fail)
  · exact reach_negC_iff (c := .done W)

end QuiverMutation.Paper
