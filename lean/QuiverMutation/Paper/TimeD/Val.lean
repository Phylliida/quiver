import QuiverMutation.Paper.TimeD.Move

/-!
# The costed descent computes Algorithm 5.2; its fuel is never exhausted

* `sweepC_sim`, `loopC_sim`, `descentG_sim`: the costed run follows the run of the relation `Step`; the fuel
  (`n` moves per sweep, `Ω + 1` rounds) is never exhausted, by the counters of Theorem 5.8 (`runC_bounds`:
  at most `n - 1` moves per sweep, at most `Φ₀ + 1 ≤ Ω` sweeps).
* `descentC_val`: `descentC U w` outputs `W` iff Algorithm 5.2 outputs `W`, and `none` iff it fails.
* `descentVC_val`: `descentVC` also returns `V = WᵀUW`, read off the contacts, at the same cost.
* `descentCapC_sound`, `descentCapC_val`: the abandoning variant of Remark 8.4 only outputs outputs of
  Algorithm 5.2, and agrees with it when no reached state has an entry or contact above the cap.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits addC subC)
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-- Under the cap `K`, the run reaches a basis with an entry or a contact above `K`. -/
def Abandoned (U : Mat n) (w : Vec n) (cap : Option ℕ) : Prop :=
  ∃ K, cap = some K ∧ ∃ c st, Reach U w c ∧ c.state = some st ∧ ¬ Within U K st

/-- The cap invariant of the visited states. -/
def CapInv (U : Mat n) (cap : Option ℕ) (st : DState n) : Prop := ∀ K, cap = some K → Within U K st

/-! ### Sweeps -/

theorem sweepC_sim (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) (t g : Fin n) :
    ∀ f st s m k, RunC U w (.sweep st t g) s m k → n ≤ k + f → CapInv U cap st →
      (∃ st', (sweepC mb cap t g f (liftT U w st)).val = some (liftT U w st') ∧
        (∃ m' k', RunC U w (.choose st') s m' k') ∧ CapInv U cap st') ∨
      ((sweepC mb cap t g f (liftT U w st)).val = none ∧
        ((∃ m' k', RunC U w .fail s m' k') ∨ Abandoned U w cap)) := by
  intro f
  induction f with
  | zero =>
    intro st s m k hr hk _
    obtain ⟨-, hk', -⟩ := runC_bounds hU hw hr
    have : 0 < n := t.pos
    omega
  | succ f ih =>
    intro st s m k hr hk hcap
    have hrel := moveC_rel (U := U) (w := w) mb cap t g st
    simp only [sweepC, Costed.val_bind]
    generalize hx : (moveC mb cap t g (liftT U w st)).val = x at hrel
    generalize hy : moveRes U w t g st = y at hrel
    cases hrel with
    | arrive =>
      left
      exact ⟨st, rfl, ⟨m, k, hr.other (Step.complete _ _ _ hy) (by decide) (by decide)⟩, hcap⟩
    | fail =>
      right
      exact ⟨rfl, Or.inl ⟨m + 1, k + 1, hr.move (Step.moveFail _ _ _ hy)⟩⟩
    | next st' hprop =>
      have hr' := hr.move (Step.moveNext _ _ _ _ hy)
      exact ih st' s (m + 1) (k + 1) hr' (by omega) fun K hK => hprop K hK (hcap K hK)
    | stop st' hprop =>
      left
      exact ⟨st', rfl, ⟨m + 1, k + 1, hr.move (Step.moveStop _ _ _ _ hy)⟩, fun K hK => hprop K hK (hcap K hK)⟩
    | abandonNext K st' hK hnw =>
      right
      exact ⟨rfl, Or.inr ⟨K, hK, _, st', runC_reach (hr.move (Step.moveNext _ _ _ _ hy)), rfl, hnw⟩⟩
    | abandonStop K st' hK hnw =>
      right
      exact ⟨rfl, Or.inr ⟨K, hK, _, st', runC_reach (hr.move (Step.moveStop _ _ _ _ hy)), rfl, hnw⟩⟩

/-! ### Rounds -/

lemma chooseC_val (st : DState n) :
    (chooseC (liftT U w st)).val = pickPair st (st.ht w) (st.con U) := rfl

theorem loopC_sim (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) :
    ∀ f st s m k, RunC U w (.choose st) s m k → Omega w + 1 ≤ s + f → CapInv U cap st →
      (∃ st', (loopC mb cap f (liftT U w st)).val = some (liftT U w st') ∧ Reach U w (.choose st') ∧
        ∀ y, ¬ HasPartner U w st' y) ∨
      ((loopC mb cap f (liftT U w st)).val = none ∧ (Fails U w ∨ Abandoned U w cap)) := by
  intro f
  induction f with
  | zero =>
    intro st s m k hr hf _
    obtain ⟨hs, -, -⟩ := runC_bounds hU hw hr
    have := phi0_le w
    omega
  | succ f ih =>
    intro st s m k hr hf hcap
    simp only [loopC, Costed.val_bind, chooseC_val]
    rcases hp : pickPair st (st.ht w) (st.con U) with _ | ⟨x, y⟩
    · left
      exact ⟨st, rfl, runC_reach hr, (pickPair_none st).1 hp⟩
    have hch := pickPair_chosen st hp
    simp only [liftT, val_eqT, Costed.val_bind]
    by_cases he : st.ht w x = st.ht w y
    · right
      simp only [he, decide_true, if_true, Costed.val_pure]
      exact ⟨by simp, Or.inl (runC_reach (hr.start (Step.startFail st x y hch he)))⟩
    simp only [he, decide_false, Bool.false_eq_true, if_false, Costed.val_bind, val_ltT]
    have hr1 := hr.start (Step.start st x y hch he)
    have key : ∀ t₀ g₀ : Fin n, trav w st x y = t₀ → goalL w st x y = g₀ →
        (∃ st', (match (sweepC mb cap t₀ (st.pos g₀) n ⟨st, st.ht w, st.con U⟩).val with
            | none => pure none
            | some T' => loopC mb cap f T').val = some ⟨st', st'.ht w, st'.con U⟩ ∧
          Reach U w (Cfg.choose st') ∧ ∀ y, ¬ HasPartner U w st' y) ∨
        ((match (sweepC mb cap t₀ (st.pos g₀) n ⟨st, st.ht w, st.con U⟩).val with
            | none => pure none
            | some T' => loopC mb cap f T').val = none ∧ (Fails U w ∨ Abandoned U w cap)) := by
      intro t₀ g₀ e3 e4
      rw [e3, e4] at hr1
      have hsw := sweepC_sim hU hw mb cap t₀ (st.pos g₀) n st (s + 1) m 0 hr1 (by omega) hcap
      rcases hsw with ⟨st', hv, ⟨m', k', hr'⟩, hcap'⟩ | ⟨hv, hres⟩
      · have hv' : (sweepC mb cap t₀ (st.pos g₀) n ⟨st, st.ht w, st.con U⟩).val = some (liftT U w st') := hv
        rw [hv']
        exact ih st' (s + 1) m' k' hr' (by omega) hcap'
      · have hv' : (sweepC mb cap t₀ (st.pos g₀) n ⟨st, st.ht w, st.con U⟩).val = none := hv
        rw [hv']
        right
        refine ⟨by simp, ?_⟩
        rcases hres with ⟨m', k', hr'⟩ | hab
        · exact Or.inl (runC_reach hr')
        · exact Or.inr hab
    split_ifs with hs
    · have hs' : st.ht w y < st.ht w x := by simpa using hs
      exact key y x (by simp [trav, hs']) (by simp [goalL, hs'])
    · have hs' : ¬ st.ht w y < st.ht w x := by simpa using hs
      exact key x y (by simp [trav, hs']) (by simp [goalL, hs'])

/-! ### The whole run -/

lemma initC_con (U : Mat n) (w : Vec n) (i j : Fin n) :
    Int.sign (w i) * Int.sign (w j) * (U i j + U j i) = (initState w).con U i j := by
  simp only [DState.con, initState, pair, simple]
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, Matrix.mulVec_single_one,
    single_dotProduct]
  simp only [col_apply, Matrix.add_apply, transpose_apply]
  ring

lemma initC_val_T (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) (U : Mat n) (w : Vec n) :
    (initC mb cap U w).val =
      if (capAllC cap (liftT U w (initState w))).val then some (liftT U w (initState w)) else none := by
  have hT : (⟨initState w, fun ℓ => |w ℓ|, arrMat (matArr (fun i j =>
      Int.sign (w i) * Int.sign (w j) * (U i j + U j i)))⟩ : TSt n) = liftT U w (initState w) := by
    simp only [liftT, arrMat_matArr]
    congr 1
    · funext ℓ; rw [ht_initState]
    · funext i j; exact initC_con U w i j
  simp only [initC, Costed.val_bind, val_famC, LinAlg.val_addC, val_mulT]
  rw [hT]
  split <;> rfl

lemma within_init_of_capAll {K : ℕ} (h : (capAllC (some K) (liftT U w (initState w))).val = true) :
    Within U K (initState w) := by
  simp only [capAllC, liftT, decide_eq_true_eq] at h
  exact h

lemma not_within_init_of_capAll {K : ℕ} (h : (capAllC (some K) (liftT U w (initState w))).val = false) :
    ¬ Within U K (initState w) := by
  simp only [capAllC, liftT, decide_eq_false_iff_not] at h
  exact h

theorem descentG_sim (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) :
    (∃ st', (descentG mb cap U w).val = some (liftT U w st') ∧ Reach U w (.choose st') ∧
        ∀ y, ¬ HasPartner U w st' y) ∨
      ((descentG mb cap U w).val = none ∧ (Fails U w ∨ Abandoned U w cap)) := by
  simp only [descentG, Costed.val_bind, initC_val_T]
  by_cases hc : (capAllC cap (liftT U w (initState w))).val = true
  · simp only [hc, if_true]
    have hcap : CapInv U cap (initState w) := by
      intro K hK; subst hK; exact within_init_of_capAll hc
    exact loopC_sim hU hw mb cap (Omega w + 1) (initState w) 0 0 0 RunC.init (by omega) hcap
  · simp only [hc, Bool.false_eq_true, if_false, Costed.val_pure]
    right
    refine ⟨by simp, Or.inr ?_⟩
    cases cap with
    | none => exact absurd rfl hc
    | some K =>
      exact ⟨K, rfl, initCfg w, initState w, Relation.ReflTransGen.refl, rfl,
        not_within_init_of_capAll (by simpa using hc)⟩

/-! ### Uniqueness of the outcome -/

lemma step'_rightUnique : Relator.RightUnique (Step' U w) := by
  intro a b c ⟨e1, h1⟩ ⟨e2, h2⟩
  exact (step_det h1 h2).1

lemma terminal_eq {c c' : Cfg n} (h : Relation.ReflTransGen (Step' U w) c c')
    (hc : c = .fail ∨ ∃ W, c = .done W) : c = c' := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨d, ⟨e, hs⟩, -⟩
  · exact h
  · rcases hc with rfl | ⟨W, rfl⟩
    · exact absurd hs terminal_fail
    · exact absurd hs terminal_done

/-- Two terminal configurations reached by the run are equal. -/
lemma reach_terminal_unique {c c' : Cfg n} (h : Reach U w c) (h' : Reach U w c')
    (hc : c = .fail ∨ ∃ W, c = .done W) (hc' : c' = .fail ∨ ∃ W, c' = .done W) : c = c' := by
  rcases Relation.ReflTransGen.total_of_right_unique step'_rightUnique h h' with h1 | h1
  · exact terminal_eq h1 hc
  · exact (terminal_eq h1 hc').symm

lemma outputs_unique {W W' : Mat n} (h : Outputs U w W) (h' : Outputs U w W') : W = W' := by
  have := reach_terminal_unique h h' (Or.inr ⟨W, rfl⟩) (Or.inr ⟨W', rfl⟩)
  cases this; rfl

lemma not_outputs_fails {W : Mat n} (h : Outputs U w W) (h' : Fails U w) : False := by
  have := reach_terminal_unique h h' (Or.inr ⟨W, rfl⟩) (Or.inl rfl)
  cases this

lemma outputs_of_stop {st : DState n} (hr : Reach U w (.choose st)) (hn : ∀ y, ¬ HasPartner U w st y) :
    Outputs U w (outW st) :=
  hr.tail ⟨_, Step.stop st hn⟩

/-! ### Headline value statements -/

lemma not_abandoned_none : ¬ Abandoned U w none := by
  rintro ⟨K, hK, -⟩; cases hK

lemma descentCB_val (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (mb : ℕ → ℕ → ℕ) :
    (∀ W, (descentCB mb U w).val = some W ↔ Outputs U w W) ∧ ((descentCB mb U w).val = none ↔ Fails U w) := by
  simp only [descentCB, Costed.val_bind, Costed.val_pure]
  rcases descentG_sim hU hw mb none with ⟨st', hv, hr, hn⟩ | ⟨hv, hres⟩
  · rw [hv]
    have ho := outputs_of_stop hr hn
    simp only [Option.map_some, liftT, Option.some.injEq, reduceCtorEq, false_iff]
    refine ⟨fun W => ⟨fun h => h ▸ ho, fun h => outputs_unique ho h⟩, fun h => not_outputs_fails ho h⟩
  · rw [hv]
    have hf : Fails U w := hres.resolve_right not_abandoned_none
    simp only [Option.map_none, reduceCtorEq, false_iff, true_iff]
    exact ⟨fun W h => not_outputs_fails h hf, hf⟩

/-- **Algorithm 5.2 with bit costs computes Algorithm 5.2.** For `U` upper unitriangular and `w` without zero
entry, `descentC U w` outputs `W` exactly when Algorithm 5.2 (the relation `Step`, no counter, no cap, no
repeated-pair guard) outputs `W`, and returns `none` exactly when it fails. -/
theorem descentC_val (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) :
    (∀ W, (descentC U w).val = some W ↔ Outputs U w W) ∧ ((descentC U w).val = none ↔ Fails U w) :=
  descentCB_val hU hw mulBill

/-- `V` read off the contacts of a reached state is `WᵀUW` (Proposition 2.3: the matrix of `χ_U` in the current
basis is upper unitriangular, its entries above the diagonal are the contacts). -/
lemma vOfT_eq (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {st : DState n} (hr : Reach U w (.choose st)) :
    vOfT (liftT U w st) = (outW st)ᵀ * U * outW st := by
  have hreach := reach_dstep hw hr
  simp only at hreach
  obtain ⟨hF, -⟩ := descent_inv hU hreach
  rw [outW_eq, ← gram_eq_mul]
  ext a b
  simp only [vOfT, liftT, Matrix.of_apply, gram_apply]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_pos hab]
    have hlow : chi U (famOf st b) (famOf st a) = 0 := hF.lower b a hab
    have := pair_eq_chi_add U (famOf st a) (famOf st b)
    simp only [famOf] at hlow this ⊢
    simp only [DState.con]
    omega
  · simp only [lt_irrefl, if_false, if_true]
    exact (hF.diag a).symm
  · rw [if_neg (not_lt.2 hab.le), if_neg (ne_of_gt hab)]
    exact (hF.lower a b hab).symm

/-- **`descentVC`**: the same run, also returning `V = WᵀUW` read off the contact matrix (no extra cost). -/
theorem descentVC_val (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) :
    (descentVC U w).val = (descentC U w).val.map (fun W => (W, Wᵀ * U * W)) ∧
      (descentVC U w).cost = (descentC U w).cost := by
  refine ⟨?_, by simp [descentVC, descentC, descentCB]⟩
  simp only [descentVC, descentC, descentCB, Costed.val_bind, Costed.val_pure]
  rcases descentG_sim hU hw mulBill none with ⟨st', hv, hr, -⟩ | ⟨hv, -⟩
  · rw [hv]
    simp only [Option.map_some]
    rw [vOfT_eq hU hw hr]
    rfl
  · rw [hv]; rfl

/-- **The abandoning variant is sound**: it only outputs outputs of Algorithm 5.2. -/
theorem descentCapC_sound (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (K : ℕ) {W : Mat n}
    (h : (descentCapC U w K).val = some W) : Outputs U w W := by
  simp only [descentCapC, descentCapCB, Costed.val_bind, Costed.val_pure] at h
  rcases descentG_sim hU hw mulBill (some K) with ⟨st', hv, hr, hn⟩ | ⟨hv, -⟩
  · rw [hv] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact outputs_of_stop hr hn
  · rw [hv] at h; cases h

/-- **The abandoning variant agrees with Algorithm 5.2** when no reached state has a vector entry or a contact
above the cap `K`. -/
theorem descentCapC_val (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (K : ℕ)
    (hK : ∀ c, Reach U w c → ∀ st, c.state = some st →
      (∀ ℓ i, |st.v ℓ i| ≤ K) ∧ ∀ ℓ ℓ', |st.con U ℓ ℓ'| ≤ K) :
    (descentCapC U w K).val = (descentC U w).val := by
  have hval := descentC_val hU hw
  have hcap : ∀ W, (descentCapC U w K).val = some W → (descentC U w).val = some W := fun W h =>
    (hval.1 W).2 (descentCapC_sound hU hw K h)
  rcases hd : (descentCapC U w K).val with _ | W
  · simp only [descentCapC, descentCapCB, Costed.val_bind, Costed.val_pure] at hd
    rcases descentG_sim hU hw mulBill (some K) with ⟨st', hv, -, -⟩ | ⟨hv, hres⟩
    · rw [hv] at hd; cases hd
    rcases hres with hf | ⟨K', hK', c, st, hc, hst, hnw⟩
    · exact (hval.2.2 hf).symm
    · cases hK'; exact absurd (hK c hc st hst) hnw
  · exact (hcap W hd).symm

end QuiverMutation.Paper
