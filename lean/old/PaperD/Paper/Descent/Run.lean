import QuiverMutation.Paper.Descent.Anatomy

/-!
# Paper §5.2: invariants of the run, and the run sweep by sweep

* `reach_inv`: along every run (U upper unitriangular, `w` without zero entries) all heights are positive and
  every vector has `(v, v)_U = 2`;
* `CompSweep st (x, y) st'`: from step 2 at `st`, the pair `(x, y)` is chosen and its sweep is completed with
  state `st'`; `CompRun st ps st'`: consecutive completed sweeps with pairs `ps`;
* `compSweep_reach`: completed sweeps are pieces of the run.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ}

/-! ### Positive heights and norm two along the run -/

lemma ht_initState (w : Vec n) (ℓ : Fin n) : (initState w).ht w ℓ = |w ℓ| := by
  simp only [ht, initState, dotProduct_smul, smul_eq_mul]
  rw [show w ⬝ᵥ simple ℓ = w ℓ by simp [simple, dotProduct, Pi.single_apply]]
  rw [Int.sign_mul_self_eq_abs]

lemma ht_swapSlots (w : Vec n) (st : DState n) (p q : Fin n) (ℓ : Fin n) :
    (st.swapSlots p q).ht w ℓ = st.ht w ℓ := rfl

/-- A crossing that does not fail keeps all heights positive. -/
lemma crossing_pos {U : Mat n} {w : Vec n} {st st' : DState n} {p q : Fin n} (hpq : p ≠ q)
    (hpos : ∀ ℓ, 0 < st.ht w ℓ) (h : crossing U w st p q = some st') : ∀ ℓ, 0 < st'.ht w ℓ := by
  obtain ⟨-, rfl, hpa, hpb⟩ := crossing_some h
  intro ℓ
  by_cases hu : ℓ = crossU w st p q
  · rw [hu]; exact hpa
  by_cases hv : ℓ = crossV w st p q
  · rw [hv]; exact hpb
  obtain ⟨-, -, hO⟩ := crossVecs_heights (U := U) (w := w) (st := st) (crossU_ne_crossV w st hpq)
  show 0 < w ⬝ᵥ crossVecs U w st _ _ ℓ
  rw [hO ℓ hu hv]; exact hpos ℓ

/-- One move keeps all heights positive. -/
lemma moveRes_pos {U : Mat n} {w : Vec n} {t g : Fin n} {st st' : DState n}
    (hpos : ∀ ℓ, 0 < st.ht w ℓ)
    (h : moveRes U w t g st = .next st' ∨ moveRes U w t g st = .stop st') : ∀ ℓ, 0 < st'.ht w ℓ := by
  unfold moveRes at h
  by_cases hg : st.pos t = g
  · simp [hg] at h
  simp only [hg, if_false] at h
  set z := st.slot (nbSlot (st.pos t) g)
  have hz : st.pos z = nbSlot (st.pos t) g := by simp [z]
  have htz : t ≠ z := by
    intro e; have := nbSlot_ne hg; rw [← hz, ← e] at this; exact this rfl
  by_cases hneg : st.con U t z < 0
  · simp [hneg] at h
  simp only [hneg, if_false] at h
  by_cases h0 : st.con U t z = 0
  · simp only [h0, if_true] at h
    rcases h with h | h <;> cases h
    exact hpos
  simp only [h0, if_false] at h
  rcases hcr : crossing U w st t z with _ | st''
  · simp [hcr] at h
  · simp only [hcr] at h
    have : st' = st'' := by split_ifs at h <;> simp_all
    subst this
    exact crossing_pos htz hpos hcr

/-- The state of a configuration (if any). -/
def Cfg.state : Cfg n → Option (DState n)
  | .choose st => some st
  | .sweep st _ _ => some st
  | _ => none

/-- **Invariants of the run** (every input): heights are positive integers, and `(v_ℓ, v_ℓ)_U = 2`. -/
theorem reach_inv {U : Mat n} (hU : IsUnitri U) {w : Vec n} (hw : ∀ ℓ, w ℓ ≠ 0) {c : Cfg n}
    (hc : Reach U w c) {st : DState n} (hst : c.state = some st) :
    (∀ ℓ, 0 < st.ht w ℓ) ∧ ∀ ℓ, pair U (st.v ℓ) (st.v ℓ) = 2 := by
  constructor
  · induction hc generalizing st with
    | refl =>
      cases hst
      intro ℓ; rw [ht_initState]; exact abs_pos.2 (hw ℓ)
    | tail hr hs ih =>
      obtain ⟨e, hs⟩ := hs
      cases hs with
      | stop => cases hst
      | startFail => cases hst
      | start st0 x y => cases hst; exact ih rfl
      | complete st0 t g => cases hst; exact ih rfl
      | moveFail => cases hst
      | moveNext st0 st' t g hm => cases hst; exact moveRes_pos (ih rfl) (Or.inl hm)
      | moveStop st0 st' t g hm => cases hst; exact moveRes_pos (ih rfl) (Or.inr hm)
  · intro ℓ
    have hreach := reach_dstep hw hc
    have hF : Relation.ReflTransGen (DStep U) simple (famOf st) := by
      cases c with
      | choose st0 => cases hst; exact hreach
      | sweep st0 t g => cases hst; exact hreach
      | done => cases hst
      | fail => cases hst
    have hu := (descent_inv hU hF).1
    have h1 : chi U (famOf st (st.pos ℓ)) (famOf st (st.pos ℓ)) = 1 := hu.diag (st.pos ℓ)
    rw [famOf_pos] at h1
    rw [pair_self, h1]; rfl

/-! ### Sweeps of the run -/

/-- From step 2 at `st`, the pair `p = (x, y)` is chosen and its sweep is completed, with state `st'`. -/
def CompSweep (U : Mat n) (w : Vec n) (st : DState n) (p : Fin n × Fin n) (st' : DState n) : Prop :=
  Chosen U w st p.1 p.2 ∧ st.ht w p.1 ≠ st.ht w p.2 ∧
    ∃ j, SweepPath U w (trav w st p.1 p.2) (st.pos (goalL w st p.1 p.2)) st j st' ∧
      moveRes U w (trav w st p.1 p.2) (st.pos (goalL w st p.1 p.2)) st' = .arrive

/-- Consecutive completed sweeps, with the list of their pairs. -/
inductive CompRun (U : Mat n) (w : Vec n) : DState n → List (Fin n × Fin n) → DState n → Prop
  | nil (st : DState n) : CompRun U w st [] st
  | cons {st st' st'' : DState n} {p : Fin n × Fin n} {ps : List (Fin n × Fin n)} :
      CompSweep U w st p st' → CompRun U w st' ps st'' → CompRun U w st (p :: ps) st''

lemma sweepPath_reach {U : Mat n} {w : Vec n} {t g : Fin n} {st0 st : DState n} {j : ℕ}
    (hp : SweepPath U w t g st0 j st) (h0 : Reach U w (.sweep st0 t g)) : Reach U w (.sweep st t g) := by
  induction hp with
  | refl => exact h0
  | step _ hm ih => exact ih.tail ⟨_, Step.moveNext _ _ _ _ hm⟩

/-- A completed sweep is a piece of the run. -/
lemma compSweep_reach {U : Mat n} {w : Vec n} {st st' : DState n} {p : Fin n × Fin n}
    (h : CompSweep U w st p st') (h0 : Reach U w (.choose st)) : Reach U w (.choose st') := by
  obtain ⟨hch, hne, j, hp, harr⟩ := h
  have h1 : Reach U w (.sweep st (trav w st p.1 p.2) (st.pos (goalL w st p.1 p.2))) :=
    h0.tail ⟨_, Step.start _ _ _ hch hne⟩
  exact (sweepPath_reach hp h1).tail ⟨_, Step.complete _ _ _ harr⟩

end QuiverMutation.Paper
