import QuiverMutation.LinN.StrategyN
import QuiverMutation.LinN.PhaseCost

/-!
# Theorem N, assembly step B: projecting a fold window to batched witnessed folding

`docs/lean-ug/LINN-BLUEPRINT.md`, "Assembly", step B. In a window `[s, e)` of calm fold steps of one root `ℓ`,
the lower set `S = low ℓ` and its roots are frozen (`window_frozen`), so the views `bcfg (g t) ℓ` form a run of the
pairing-level model `LinN.BRun` with the fixed matrix `AS (g s).st ℓ` (`brun_window`). This transports Lemma 1.1
and Lemma 2.2 to the state level:

* `phase_costN`: a phase (a window from fresh control with no completed reset before its last step) has at most
  `6n²` counted steps (`LinN.phase_cost_six`; counted fold steps are the macro kinds, `counted_kind`);
* `phase_back`: every calm fold step lies in a phase: walking back, the steps are calm fold steps of `ℓ` down to a
  phase start, which is `phStart` (`phStart_eq`);
* `reset_props`: a completed reset at `t` has its phase `[phStart, t + 1)` of calm fold steps of `ℓ` with frozen
  lower roots, its reset round `lastRound` (failed PSD test on `testSet`), its pattern `resetPat` (connected
  witness of the pattern lemma, `Lin28.PattProps`), every node of the tested set fired in the phase
  (`LinN.fired_inv`, `LinN.batch_fires`), and **fairness** (`LinN.fairness`).
-/

namespace QuiverMutation.LinN

open Matrix Kac Accel Finset
open Lin28 (pr lg bin Bad WBad Clean FoldRoot Blocked low PSDsel fireV moveV Setting FireStep MoveStep binsum)

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

/-! ### The kind and node of a fold step -/

section Kinds

variable (hmin) in
open Classical in
/-- The kind of the fold step of `ℓ` at time `t` (a chosen one; it is unique, `fold_kind_unique`). -/
noncomputable def kkN (g : ℕ → CfgN B φ) (ℓ : Fin n) (t : ℕ) : Kind :=
  if h : ∃ k σ, FoldStep hmin (g t) (g (t + 1)) ℓ k σ then h.choose else .round

variable (hmin) in
open Classical in
/-- The node of the fold step of `ℓ` at time `t`. -/
noncomputable def nnN (g : ℕ → CfgN B φ) (ℓ : Fin n) (t : ℕ) : Fin n :=
  if h : ∃ k σ, FoldStep hmin (g t) (g (t + 1)) ℓ k σ then h.choose_spec.choose else ℓ

lemma foldStep_kk {g : ℕ → CfgN B φ} {ℓ : Fin n} {t : ℕ} (h : ∃ k σ, FoldStep hmin (g t) (g (t + 1)) ℓ k σ) :
    FoldStep hmin (g t) (g (t + 1)) ℓ (kkN hmin g ℓ t) (nnN hmin g ℓ t) := by
  unfold kkN nnN; rw [dif_pos h, dif_pos h]; exact h.choose_spec.choose_spec

open Classical in
/-- The kind of a firing from a view, determined by the view and the node. -/
noncomputable def kindOf (A : Matrix (Fin n) (Fin n) ℤ) (d : BCfg (Fin n)) (σ : Fin n) : Kind :=
  if d.B.Nonempty then .batch else if d.aff.isSome then .affCont
  else if PDon A (compOf A d.I σ) then .fold else .affStart

lemma BStep.kind_eq {A : Matrix (Fin n) (Fin n) ℤ} {hα : Fin n → ℝ} {d d' : BCfg (Fin n)} {k : Kind} {σ : Fin n}
    (hd : Good A d) (h : BStep A hα d k σ d') (hk : k ≠ .round) : k = kindOf A d σ := by
  unfold kindOf
  cases h with
  | round => exact absurd rfl hk
  | batch hσ => rw [if_pos ⟨σ, hσ⟩]
  | fold hB haff hT hσ hpos hpd => rw [hB, haff, if_neg (by simp), if_neg (by simp), if_pos hpd]
  | affStart hB haff hT hσ hpos hnpd => rw [hB, haff, if_neg (by simp), if_neg (by simp), if_neg hnpd]
  | affCont haff =>
    rw [(hd.aff _ haff).1, haff, if_neg (by simp), if_pos (by simp)]

variable (hs : Setting B φ w0 hmin)
include hs

/-- **A fold step determines its kind** (and, for a firing, its node). -/
lemma fold_kind_unique {c c' : CfgN B φ} {y σ σ' : Fin n} {k k' : Kind} (h : FoldStep hmin c c' y k σ)
    (h' : FoldStep hmin c c' y k' σ') : k = k' ∧ (k ≠ .round → σ = σ') := by
  by_cases hk : k = .round
  · subst hk
    by_cases hk' : k' = .round
    · exact ⟨hk'.symm, fun h => absurd rfl h⟩
    · have := Lin28.fire_ht_lt (fold_fire hs h' hk').2
      simp only [CfgN.base, fold_round h] at this; exact absurd this (lt_irrefl _)
  · by_cases hk' : k' = .round
    · subst hk'
      have := Lin28.fire_ht_lt (fold_fire hs h hk).2
      simp only [CfgN.base, fold_round h'] at this; exact absurd this (lt_irrefl _)
    · have hσ : σ = σ' := Lin28.pivot_unique hs (fold_fire hs h hk).2 (fold_fire hs h' hk').2
      subst hσ
      obtain ⟨-, -, d1, hb1, -⟩ := h
      obtain ⟨-, -, d2, hb2, -⟩ := h'
      have hg := (bcfg_goodN (hmin := hmin) c y).good
      exact ⟨(hb1.kind_eq hg hk).trans (hb2.kind_eq hg hk').symm, fun _ => rfl⟩

/-- A counted step that is a calm fold step of `ℓ` has a macro kind. -/
lemma counted_kind {g : ℕ → CfgN B φ} {ℓ : Fin n} {t : ℕ} (hcf : CalmFold hmin g ℓ t)
    (hc : CountedN hmin (g t) (g (t + 1))) : IsMacro (kkN hmin g ℓ t) := by
  have hf := foldStep_kk hcf.1
  rcases hc with ⟨-, hb, hth, hst, -⟩ | ⟨-, -, hij, -, hp, hlt, hth, hst, -⟩ | ⟨hf', hm⟩
  · exact absurd hcf.2 (move_not_calmN hs (Lin28.blocked_move (c := (g t).base) (c' := (g (t + 1)).base) hs hb hth hst))
  · exact absurd hcf.2 (move_not_calmN hs (g := g) (t := t) ⟨⟨hij, hp, hlt⟩, hth, hst⟩)
  · rename_i y σ k
    have hy : y = ℓ := foldRoot_unique hf'.1 hf.1
    subst hy
    rw [← (fold_kind_unique hs hf' hf).1]; exact hm

/-- A firing of `ℓ` at `u` determines `u`. -/
lemma firesAt_unique {g : ℕ → CfgN B φ} {ℓ u u' : Fin n} {t : ℕ} (h : FiresAt hmin g ℓ u t)
    (h' : FiresAt hmin g ℓ u' t) : u = u' := by
  obtain ⟨k, hk, hf⟩ := h
  obtain ⟨k', -, hf'⟩ := h'
  exact (fold_kind_unique hs hf hf').2 hk

/-- **The data of a firing of `ℓ` at `u`**: `u` is a lower position, the amplitude `pr ℓ u` is positive and
`amp · h(u) < h(ℓ)`, the new root is `γ_ℓ − amp · γ_u`, and no other position moves. -/
lemma firesAt_data {g : ℕ → CfgN B φ} {ℓ u : Fin n} {t : ℕ} (h : FiresAt hmin g ℓ u t) :
    FoldRoot hmin (g t).st ℓ ∧ u ∈ low hmin (g t).st ℓ ∧ 0 < pr (g t).st ℓ u ∧
      (pr (g t).st ℓ u : ℝ) * ev φ ((g t).st.1 u) < ev φ ((g t).st.1 ℓ) ∧
      (g (t + 1)).st.1 ℓ = (g t).st.1 ℓ - pr (g t).st ℓ u • (g t).st.1 u ∧
      ∀ j, j ≠ ℓ → (g (t + 1)).st.1 j = (g t).st.1 j := by
  obtain ⟨k, hk, hf⟩ := h
  obtain ⟨hm, -, hp, hlt, hst⟩ := fold_fire hs hf hk
  refine ⟨hf.1, hm, hp, hlt, ?_, fun j hj => fold_other hs hf hj⟩
  exact (congrFun hst ℓ).trans (Lin28.fireV_self _ _ _)

end Kinds

/-! ### Fold windows -/

section Window

variable (hs : Setting B φ w0 hmin)
include hs

/-- **Frozen lower roots in a fold window.** -/
lemma window_frozen {g : ℕ → CfgN B φ} {ℓ : Fin n} {s e : ℕ} (hw : ∀ t, s ≤ t → t < e → CalmFold hmin g ℓ t) :
    ∀ t, s ≤ t → t ≤ e → (∀ k, bin hmin (g t).st k = bin hmin (g s).st k) ∧
      ∀ k ∈ low hmin (g s).st ℓ, (g t).st.1 k = (g s).st.1 k := by
  intro t h1 h2
  induction t, h1 using Nat.le_induction with
  | base => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | succ t ht ih =>
    obtain ⟨hb, hfix⟩ := ih (by omega)
    obtain ⟨⟨k, σ, hf⟩, hc⟩ := hw t ht (by omega)
    refine ⟨fun j => (hc j).trans (hb j), fun j hj => ?_⟩
    have hjℓ : j ≠ ℓ := fun e => not_mem_low_self (g s).st ℓ (e ▸ hj)
    rw [fold_other hs hf hjℓ, hfix j hj]

lemma window_low {g : ℕ → CfgN B φ} {ℓ : Fin n} {s e : ℕ} (hw : ∀ t, s ≤ t → t < e → CalmFold hmin g ℓ t)
    {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ e) : low hmin (g t).st ℓ = low hmin (g s).st ℓ :=
  low_congr (window_frozen hs hw t h1 h2).1

lemma window_AS {g : ℕ → CfgN B φ} {ℓ : Fin n} {s e : ℕ} (hw : ∀ t, s ≤ t → t < e → CalmFold hmin g ℓ t)
    {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ e) : AS hmin (g t).st ℓ = AS hmin (g s).st ℓ :=
  AS_congr (window_frozen hs hw t h1 h2).1 (window_frozen hs hw t h1 h2).2

lemma window_hαS {g : ℕ → CfgN B φ} {ℓ : Fin n} {s e : ℕ} (hw : ∀ t, s ≤ t → t < e → CalmFold hmin g ℓ t)
    {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ e) : hαS hmin (g t).st ℓ = hαS hmin (g s).st ℓ :=
  hαS_congr (window_frozen hs hw t h1 h2).1 (window_frozen hs hw t h1 h2).2

/-- **A fold window is a run of batched witnessed folding.** -/
theorem brun_window {g : ℕ → CfgN B φ} {ℓ : Fin n} {s e : ℕ} (hw : ∀ t, s ≤ t → t < e → CalmFold hmin g ℓ t) :
    BRun (AS hmin (g s).st ℓ) (hαS hmin (g s).st ℓ) (fun t => bcfg hmin (g t) ℓ) (kkN hmin g ℓ) (nnN hmin g ℓ)
      s e := by
  intro t h1 h2
  have hf := foldStep_kk (hw t h1 h2).1
  have hc := (hw t h1 h2).2
  obtain ⟨-, -, -, hbs⟩ := fold_view hs hf (hc ℓ)
  have hv := (bcfg_of_fold hs hf (hc ℓ)).2.1
  rw [window_AS hs hw h1 h2.le, window_hαS hs hw h1 h2.le] at hbs
  show BStep _ _ _ _ _ (bcfg hmin (g (t + 1)) ℓ)
  rw [hv]; exact hbs

lemma good_window {g : ℕ → CfgN B φ} {ℓ : Fin n} {s e : ℕ} (hw : ∀ t, s ≤ t → t < e → CalmFold hmin g ℓ t) :
    ∀ t, s ≤ t → t ≤ e → Good (AS hmin (g s).st ℓ) (bcfg hmin (g t) ℓ) := by
  intro t h1 h2
  rw [← window_AS hs hw h1 h2]; exact (bcfg_goodN (g t) ℓ).good

lemma gcm_window {g : ℕ → CfgN B φ} {ℓ : Fin n} {s e : ℕ} (hw : ∀ t, s ≤ t → t < e → CalmFold hmin g ℓ t)
    (hse : s < e) : UGFinite.GCM (AS hmin (g s).st ℓ) :=
  AS_gcm hs (g s).st ℓ (hw s le_rfl hse).1.choose_spec.choose_spec.1.2.1

/-- In a window, the view after a calm fold step is the actual control. -/
lemma window_view {g : ℕ → CfgN B φ} {ℓ : Fin n} {s e : ℕ} (hw : ∀ t, s ≤ t → t < e → CalmFold hmin g ℓ t)
    {t : ℕ} (h1 : s < t) (h2 : t ≤ e) : bcfg hmin (g t) ℓ = view hmin (g t) ℓ := by
  obtain ⟨⟨k, σ, hf⟩, hc⟩ := hw (t - 1) (by omega) (by omega)
  have hf' : FoldStep hmin (g (t - 1)) (g t) ℓ k σ := by
    rw [show t = t - 1 + 1 by omega]; exact hf
  have hc' : bin hmin (g t).st ℓ = bin hmin (g (t - 1)).st ℓ := by
    have := hc ℓ; rwa [show t - 1 + 1 = t by omega] at this
  exact (bcfg_of_fold hs hf' hc').2.1

/-- A firing recorded by the projected run is a firing of `ℓ`. -/
lemma firesAt_of_kk {g : ℕ → CfgN B φ} {ℓ : Fin n} {t : ℕ} (hcf : CalmFold hmin g ℓ t)
    (hk : kkN hmin g ℓ t ≠ .round) : FiresAt hmin g ℓ (nnN hmin g ℓ t) t :=
  ⟨_, hk, foldStep_kk hcf.1⟩

open Classical in
/-- **Lemma 2.2 at the state level.** A phase window (fresh control at its start, no completed reset before its
last step) has at most `6n²` counted steps. -/
theorem phase_costN {g : ℕ → CfgN B φ} {ℓ : Fin n} {s e : ℕ} (hw : ∀ t, s ≤ t → t < e → CalmFold hmin g ℓ t)
    (hI0 : (bcfg hmin (g s) ℓ).I = ∅) (hph : ∀ t, s ≤ t → t + 1 < e → ¬ ResetDone hmin g ℓ t) :
    ((Ico s e).filter fun t => CountedN hmin (g t) (g (t + 1))).card ≤ 6 * n ^ 2 := by
  classical
  rcases le_or_gt e s with hes | hse
  · rw [Ico_eq_empty_of_le hes]; simp
  have hA := gcm_window hs hw hse
  have hr := brun_window hs hw
  have hg := good_window hs hw
  -- `n ≥ 2`: the fold root pairs positively with a lower position
  have hn : 2 ≤ Fintype.card (Fin n) := by
    obtain ⟨j, hj, -⟩ := (hw s le_rfl hse).1.choose_spec.choose_spec.1.1
    rw [Fintype.card_fin]
    have hjℓ : j ≠ ℓ := fun e => by rw [e] at hj; exact lt_irrefl _ hj
    have := Fintype.card_le_of_injective _ (Function.injective_id (α := Fin n))
    by_contra hlt; push Not at hlt
    have : ∀ a b : Fin n, a = b := fun a b => by
      apply Fin.ext; have := a.2; have := b.2; omega
    exact hjℓ (this j ℓ)
  have hph' : ∀ t, s ≤ t → t + 1 < e → ¬ ((bcfg hmin (g t) ℓ).rst = true ∧ (bcfg hmin (g (t + 1)) ℓ).B = ∅) := by
    rintro t h1 h2 ⟨hr1, hr2⟩
    refine hph t h1 h2 ⟨hw t h1 (by omega), hr1, ?_⟩
    rw [window_view hs hw (by omega) (by omega)] at hr2; exact hr2
  have hcost := phase_cost_six hA hr (hg s le_rfl hse.le) hI0 hph' hn
  rw [Fintype.card_fin] at hcost
  refine le_trans (card_le_card fun t ht => ?_) hcost
  obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
  obtain ⟨h1, h2⟩ := mem_Ico.1 ht1
  exact mem_filter.2 ⟨ht1, counted_kind hs (hw t h1 h2) ht2⟩

end Window

/-! ### Phases and completed resets -/

section Resets

/-- After a completed reset the control is fresh-like. -/
lemma BStep.batch_done {A : Matrix (Fin n) (Fin n) ℤ} {hα : Fin n → ℝ} {d d' : BCfg (Fin n)} {k : Kind}
    {σ : Fin n} (hd : Good A d) (h : BStep A hα d k σ d') (hr : d.rst = true) (hB : d'.B = ∅) :
    d'.I = ∅ ∧ d'.aff = none := by
  have hne := hd.rstB hr
  cases h with
  | round hB0 => rw [hB0] at hne; simp at hne
  | batch hσ hT hp hh hB' haff' hdone hcont =>
    exact ⟨(hdone (hB' ▸ hB) hr).1, haff'⟩
  | fold hB0 => rw [hB0] at hne; simp at hne
  | affStart hB0 => rw [hB0] at hne; simp at hne
  | affCont haff => rw [(hd.aff _ haff).1] at hne; simp at hne

/-- A reset flag after a firing was already set before it. -/
lemma BStep.rst_back {A : Matrix (Fin n) (Fin n) ℤ} {hα : Fin n → ℝ} {d d' : BCfg (Fin n)} {k : Kind}
    {σ : Fin n} (h : BStep A hα d k σ d') (hk : k ≠ .round) (hr : d'.rst = true) : d.rst = true := by
  cases h with
  | round => exact absurd rfl hk
  | batch hσ hT hp hh hB' haff' hdone hcont =>
    by_cases hq : d.B.erase σ = ∅ ∧ d.rst = true
    · exact hq.2
    · rw [(hcont hq).2] at hr; exact hr
  | fold hB haff hT hσ hpos hpd hp hh hI' hB' hrst' => rw [← hrst']; exact hr
  | affStart hB haff hT hσ hpos hnpd hp hh hI' hB' hrst' => rw [← hrst']; exact hr
  | affCont haff hT hσ hpos hp hh hI' hB' hrst' => rw [← hrst']; exact hr

/-- A round that sets the reset flag: the PSD test failed, `I` is kept, the batch is `J`, and `I ∩ J = ∅`. -/
lemma BStep.round_rst {A : Matrix (Fin n) (Fin n) ℤ} {hα : Fin n → ℝ} {d d' : BCfg (Fin n)} {σ : Fin n}
    (h : BStep A hα d .round σ d') (hr : d'.rst = true) :
    ¬ UGStrategy.PSDon A (d.I ∪ posSet d.p) ∧ d'.I = d.I ∧ d'.B = posSet d.p ∧ Disjoint d.I (posSet d.p) := by
  have hdis := round_disjoint h
  cases h with
  | round hB haff hI hT hp hh hB' haff' hpsd hrst =>
    have hq : ¬ UGStrategy.PSDon A (d.I ∪ posSet d.p) := fun hq => by rw [(hpsd hq).2] at hr; simp at hr
    exact ⟨hq, (hrst hq).1, hB', hdis⟩

/-- The PSD set stays inside a set containing the positive nodes. -/
lemma BStep.I_sub {A : Matrix (Fin n) (Fin n) ℤ} {hα : Fin n → ℝ} {d d' : BCfg (Fin n)} {k : Kind} {σ : Fin n}
    (h : BStep A hα d k σ d') {L : Finset (Fin n)} (hI : d.I ⊆ L) (hP : posSet d.p ⊆ L) : d'.I ⊆ L := by
  cases h with
  | round hB haff hI' hT hp hh hB' haff' hpsd hrst =>
    by_cases hq : UGStrategy.PSDon A (d.I ∪ posSet d.p)
    · rw [(hpsd hq).1]; exact union_subset hI hP
    · rw [(hrst hq).1]; exact hI
  | batch hσ hT hp hh hB' haff' hdone hcont =>
    by_cases hq : d.B.erase σ = ∅ ∧ d.rst = true
    · rw [(hdone hq.1 hq.2).1]; exact empty_subset _
    · rw [(hcont hq).1]; exact hI
  | fold hB haff hT hσ hpos hpd hp hh hI' => rw [hI']; exact hI
  | affStart hB haff hT hσ hpos hnpd hp hh hI' => rw [hI']; exact hI
  | affCont haff hT hσ hpos hp hh hI' => rw [hI']; exact hI

lemma posSet_pS_sub (Γ : St B φ) (y : Fin n) : posSet (pS hmin Γ y) ⊆ low hmin Γ y := fun _ hτ =>
  (pS_pos (mem_posSet.1 hτ)).1

/-- The PSD test of the strategy agrees with Lin28's `PSDsel` on subsets of `S`. -/
lemma psdOn_AS_of_psdSel {Γ : St B φ} {y : Fin n} {P : Finset (Fin n)} (hP : P ⊆ low hmin Γ y)
    (h : PSDsel hmin Γ y P) : UGStrategy.PSDon (AS hmin Γ y) P := by
  classical
  intro x hx
  set S := low hmin Γ y with hS
  let x' : S → ℤ := fun a => x a
  have hsub : subM (AS hmin Γ y) S = Accel.gram Γ S := by
    funext a b
    simp only [subM, AS, Accel.gram, pr, ← hS, a.2, b.2, and_self, if_true]
  have hext : extZ S x' = x := by
    funext i
    by_cases hi : i ∈ S
    · simp [extZ, hi, x']
    · simp only [extZ, hi, dif_neg, not_false_eq_true]
      exact (hx i fun h' => hi (hP h')).symm
  have := Q_subM (A := AS hmin Γ y) S x'
  rw [hext, hsub] at this
  rw [← this]
  exact h x' fun a ha => hx a fun h' => ha (mem_subtype.2 h')

variable (hs : Setting B φ w0 hmin)
include hs

/-- **After a completed reset** the view is fresh-like. -/
lemma fresh_after_reset {g : ℕ → CfgN B φ} {ℓ : Fin n} {u : ℕ} (hR : ResetDone hmin g ℓ u) :
    (bcfg hmin (g (u + 1)) ℓ).I = ∅ ∧ (bcfg hmin (g (u + 1)) ℓ).B = ∅ ∧ (bcfg hmin (g (u + 1)) ℓ).aff = none := by
  obtain ⟨⟨⟨k, σ, hf⟩, hc⟩, hr, hB⟩ := hR
  obtain ⟨-, -, -, hbs⟩ := fold_view hs hf (hc ℓ)
  have hv := (bcfg_of_fold hs hf (hc ℓ)).2.1
  have hd := hbs.batch_done (bcfg_goodN (hmin := hmin) (g u) ℓ).good hr hB
  rw [hv]
  exact ⟨hd.1, hB, hd.2⟩

/-- **Every calm fold step lies in a phase**: walking back from `t`, the steps are calm fold steps of `ℓ` down to a
phase start, with no phase start in between. -/
theorem phase_back {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) (h0 : (g 0).cur = none) {ℓ : Fin n} :
    ∀ t ≤ T, CalmFold hmin g ℓ t → ∃ s ≤ t, PhaseStart hmin g ℓ s ∧
      (∀ u, s ≤ u → u ≤ t → CalmFold hmin g ℓ u) ∧ ∀ u, s < u → u ≤ t → ¬ PhaseStart hmin g ℓ u := by
  intro t
  induction t with
  | zero =>
    intro _ hcf
    refine ⟨0, le_rfl, ⟨hcf, ?_⟩, fun u h1 h2 => by rw [show u = 0 by omega]; exact hcf,
      fun u h1 h2 => absurd h2 (by omega)⟩
    rw [bcfg_of_ne (by rw [h0]; simp)]
    exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    intro ht hcf
    by_cases hfl : (bcfg hmin (g (t + 1)) ℓ).I = ∅ ∧ (bcfg hmin (g (t + 1)) ℓ).B = ∅ ∧
        (bcfg hmin (g (t + 1)) ℓ).aff = none
    · exact ⟨t + 1, le_rfl, ⟨hcf, hfl⟩, fun u h1 h2 => by rw [show u = t + 1 by omega]; exact hcf,
        fun u h1 h2 => absurd h2 (by omega)⟩
    · have hcur : (g (t + 1)).cur = some ℓ := by
        by_contra hne
        rw [bcfg_of_ne hne] at hfl
        exact hfl ⟨rfl, rfl, rfl⟩
      have hcf' := calmFold_of_cur hs (hrun t (by omega)) hcur
      obtain ⟨s, hst, hps, hall, hno⟩ := ih (by omega) hcf'
      refine ⟨s, by omega, hps, fun u h1 h2 => ?_, fun u h1 h2 => ?_⟩
      · rcases Nat.lt_or_ge u (t + 1) with hlt | hge
        · exact hall u h1 (by omega)
        · rw [show u = t + 1 by omega]; exact hcf
      · rcases Nat.lt_or_ge u (t + 1) with hlt | hge
        · exact hno u h1 (by omega)
        · rw [show u = t + 1 by omega]; exact fun h => hfl h.2

omit hs in
/-- The phase start of `phase_back` is `phStart`. -/
lemma phStart_eq {g : ℕ → CfgN B φ} {ℓ : Fin n} {s t : ℕ} (hst : s ≤ t) (hps : PhaseStart hmin g ℓ s)
    (hno : ∀ u, s < u → u ≤ t → ¬ PhaseStart hmin g ℓ u) : phStart hmin g ℓ t = s := by
  classical
  unfold phStart
  rw [Nat.findGreatest_eq_iff]
  exact ⟨hst, fun _ => hps, fun u h1 h2 => hno u h1 h2⟩

omit hs in
/-- **The data of a completed reset** at step `t`, with phase start `s` and reset round `r`. -/
structure ResetData (hmin : ℝ) (g : ℕ → CfgN B φ) (ℓ : Fin n) (t s r : ℕ) : Prop where
  sr : s ≤ r
  rt : r < t
  start : PhaseStart hmin g ℓ s
  calm : ∀ u, s ≤ u → u ≤ t → CalmFold hmin g ℓ u
  nostart : ∀ u, s < u → u ≤ t → ¬ PhaseStart hmin g ℓ u
  noreset : ∀ u, s ≤ u → u < t → ¬ ResetDone hmin g ℓ u
  bins : ∀ u, s ≤ u → u ≤ t + 1 → ∀ k, bin hmin (g u).st k = bin hmin (g s).st k
  fix : ∀ u, s ≤ u → u ≤ t + 1 → ∀ k ∈ low hmin (g s).st ℓ, (g u).st.1 k = (g s).st.1 k
  round : ∃ σ, FoldStep hmin (g r) (g (r + 1)) ℓ .round σ
  test_low : testSet hmin (g r) ℓ ⊆ low hmin (g r).st ℓ
  nopsd : ¬ PSDsel hmin (g r).st ℓ (testSet hmin (g r) ℓ)
  patt : Lin28.PattProps (g r).st hmin ℓ (testSet hmin (g r) ℓ) (resetPat hmin g ℓ t)
  fired : ∀ u ∈ testSet hmin (g r) ℓ, ∃ x, s ≤ x ∧ x ≤ t ∧ FiresAt hmin g ℓ u x
  fair : ∀ u, 0 < pS hmin (g s).st ℓ u →
    ∃ x, s ≤ x ∧ x ≤ t ∧ FiresAt hmin g ℓ u x ∧ pS hmin (g s).st ℓ u ≤ pr (g x).st ℓ u

/-- **A completed reset**: its phase `[phStart, t + 1)` of calm fold steps of `ℓ` with frozen lower roots, its
reset round `lastRound` with a failed PSD test, its pattern (`Lin28.PattProps`), the firing of every tested node in
the phase, and fairness. -/
theorem reset_data {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) (h0 : (g 0).cur = none) {ℓ : Fin n}
    {t : ℕ} (ht : t < T) (hR : ResetDone hmin g ℓ t) :
    ResetData hmin g ℓ t (phStart hmin g ℓ t) (lastRound hmin g ℓ t) := by
  classical
  obtain ⟨s, hst, hps, hall, hno⟩ := phase_back hs hrun h0 t ht.le hR.1
  rw [phStart_eq hst hps hno]
  -- the window `[s, t + 1)`
  have hw : ∀ u, s ≤ u → u < t + 1 → CalmFold hmin g ℓ u := fun u h1 h2 => hall u h1 (by omega)
  set A := AS hmin (g s).st ℓ with hAdef
  set G : ℕ → BCfg (Fin n) := fun u => bcfg hmin (g u) ℓ with hG
  have hA := gcm_window hs hw (by omega)
  have hr := brun_window hs hw
  have hg := good_window hs hw
  have hfz := window_frozen hs hw
  obtain ⟨-, hI0, hB0, haff0⟩ := hps
  have hrst0 := bcfg_freshlike hI0 hB0
  -- step `s` is a round
  have hround_s : kkN hmin g ℓ s = .round := by
    by_contra hk
    have := (hr s le_rfl (by omega)).mem_I (hg s le_rfl (by omega)) hk hrst0
    rw [hI0] at this
    simp at this
  have hPs : ∃ σ, FoldStep hmin (g s) (g (s + 1)) ℓ .round σ :=
    ⟨nnN hmin g ℓ s, hround_s ▸ foldStep_kk (hw s le_rfl (by omega)).1⟩
  set r := lastRound hmin g ℓ t with hrdef
  have hsr : s ≤ r := by rw [hrdef]; unfold lastRound; exact Nat.le_findGreatest hst hPs
  have hrt' : r ≤ t := by rw [hrdef]; unfold lastRound; exact Nat.findGreatest_le t
  have hPr : ∃ σ, FoldStep hmin (g r) (g (r + 1)) ℓ .round σ := by
    rw [hrdef]; unfold lastRound
    exact Nat.findGreatest_spec (P := fun r => ∃ σ, FoldStep hmin (g r) (g (r + 1)) ℓ .round σ) hst hPs
  have hnr : ∀ u, r < u → u ≤ t → ¬ ∃ σ, FoldStep hmin (g u) (g (u + 1)) ℓ .round σ := by
    intro u h1 h2; rw [hrdef] at h1; unfold lastRound at h1; exact Nat.findGreatest_is_greatest h1 h2
  have hkk : ∀ u, s ≤ u → u ≤ t → ((∃ σ, FoldStep hmin (g u) (g (u + 1)) ℓ .round σ) ↔ kkN hmin g ℓ u = .round) := by
    intro u h1 h2
    have hf := foldStep_kk (hw u h1 (by omega)).1
    constructor
    · rintro ⟨σ, hσ⟩; exact (fold_kind_unique hs hσ hf).1.symm
    · intro hk; exact ⟨_, hk ▸ hf⟩
  -- step `t` is a batch firing, so `r < t`
  have hBt : (G t).B.Nonempty := (hg t (by omega) (by omega)).rstB hR.2.1
  have hrt : r < t := by
    rcases Nat.lt_or_ge r t with h | h
    · exact h
    · exfalso
      have hrt : r = t := le_antisymm hrt' h
      obtain ⟨σ, hσ⟩ := hPr
      rw [hrt] at hσ
      obtain ⟨-, -, d', hbs, -⟩ := hσ
      have := (BStep.round_B hbs).1
      rw [this] at hBt; simp at hBt
  -- the reset flag is set from `r + 1` to `t`
  have hrst : ∀ d, ∀ u, u + d = t → r + 1 ≤ u → (G u).rst = true := by
    intro d
    induction d with
    | zero => intro u hu _; rw [show u = t by omega]; exact hR.2.1
    | succ d ih =>
      intro u hu hru
      have h1 := ih (u + 1) (by omega) (by omega)
      have hk : kkN hmin g ℓ u ≠ .round := fun hk =>
        hnr u (by omega) (by omega) ((hkk u (by omega) (by omega)).2 hk)
      exact (hr u (by omega) (by omega)).rst_back hk h1
  have hrst1 : (G (r + 1)).rst = true := hrst (t - (r + 1)) (r + 1) (by omega) le_rfl
  have hkr : kkN hmin g ℓ r = .round := (hkk r hsr hrt.le).1 hPr
  have hstep_r := hr r hsr (by omega)
  rw [hkr] at hstep_r
  obtain ⟨hnpsd, hIr, hBr, hdis⟩ := hstep_r.round_rst hrst1
  -- the tested set lies in `S`
  have hIsub : ∀ u, s ≤ u → u ≤ t + 1 → (G u).I ⊆ low hmin (g s).st ℓ := by
    intro u h1 h2
    induction u, h1 using Nat.le_induction with
    | base => show (bcfg hmin (g s) ℓ).I ⊆ _; rw [hI0]; exact empty_subset _
    | succ u hu ih =>
      refine (hr u hu (by omega)).I_sub (ih (by omega)) ?_
      show posSet (bcfg hmin (g u) ℓ).p ⊆ _
      rw [bcfg_p, ← window_low hs hw hu (by omega)]; exact posSet_pS_sub _ _
  have hlow_r := window_low hs hw hsr (by omega)
  have htest : testSet hmin (g r) ℓ = (G r).I ∪ posSet (G r).p := by
    simp only [testSet, hG, bcfg_p]
  have htest_low : testSet hmin (g r) ℓ ⊆ low hmin (g r).st ℓ := by
    rw [htest, hlow_r]
    refine union_subset (hIsub r hsr (by omega)) ?_
    show posSet (bcfg hmin (g r) ℓ).p ⊆ _
    rw [bcfg_p, ← hlow_r]; exact posSet_pS_sub _ _
  have hnopsd : ¬ PSDsel hmin (g r).st ℓ (testSet hmin (g r) ℓ) := by
    intro hsel
    have := psdOn_AS_of_psdSel htest_low hsel
    rw [window_AS hs hw hsr (by omega), htest] at this
    exact hnpsd this
  have hcl : Clean hmin (g r).st (bin hmin (g r).st ℓ) := hPr.choose_spec.1.2.1
  -- the batch is exhausted at `t + 1`
  have hBe : (G (t + 1)).B = ∅ := by
    show (bcfg hmin (g (t + 1)) ℓ).B = ∅
    rw [window_view hs hw (by omega) le_rfl]; exact hR.2.2
  refine ⟨hsr, hrt, ⟨hall s le_rfl hst, hI0, hB0, haff0⟩, hall, hno, fun u h1 h2 hRu => ?_,
    fun u h1 h2 => (hfz u h1 h2).1, fun u h1 h2 => (hfz u h1 h2).2, hPr, htest_low, hnopsd,
    Lin28.pattAt_props hs hcl hnopsd, fun u hu => ?_, fun u hu => ?_⟩
  · -- no completed reset strictly inside the phase
    have hfr := fresh_after_reset hs hRu
    exact hno (u + 1) (by omega) (by omega) ⟨hall (u + 1) (by omega) (by omega), hfr⟩
  · -- every tested node fires in the phase
    rw [htest, mem_union] at hu
    rcases hu with hu | hu
    · have huI : u ∈ (G (r + 1)).I := by rw [hIr]; exact hu
      have huB : u ∉ (G (r + 1)).B := by
        rw [hBr]; exact fun h => disjoint_left.1 hdis hu h
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := fired_inv hr (fun v h1 h2 => hg v h1 h2) hI0 (r + 1) (by omega)
        (by omega) u huI huB
      exact ⟨x, hx1, by omega, hx4 ▸ firesAt_of_kk hs (hw x hx1 (by omega)) (by rw [hx3]; decide)⟩
    · have huB : u ∈ (G (r + 1)).B := by rw [hBr]; exact hu
      obtain ⟨x, hx1, hx2, hx3, hx4, -⟩ := batch_fires hA hr (fun v h1 h2 => hg v h1 h2) (by omega : s ≤ r + 1)
        huB (by omega : r + 1 ≤ t + 1) le_rfl hBe
      exact ⟨x, by omega, by omega, hx4 ▸ firesAt_of_kk hs (hw x (by omega) (by omega)) (by rw [hx3]; decide)⟩
  · -- fairness
    have hu' : 0 < (G s).p u := by show 0 < (bcfg hmin (g s) ℓ).p u; rw [bcfg_p]; exact hu
    obtain ⟨x, hx1, hx2, hx3, hx4, hx5⟩ := fairness hA hr (hg s le_rfl (by omega)) hI0 hB0 haff0
      (by omega : s < t + 1) le_rfl hBe hu'
    refine ⟨x, hx1, by omega, hx4 ▸ firesAt_of_kk hs (hw x hx1 (by omega)) (by rw [hx3]; decide), ?_⟩
    have hm : u ∈ low hmin (g x).st ℓ := by
      rw [window_low hs hw hx1 (by omega)]; exact (pS_pos hu).1
    have e1 : (G s).p u = pS hmin (g s).st ℓ u := by show (bcfg hmin (g s) ℓ).p u = _; rw [bcfg_p]
    have e2 : (G x).p u = pr (g x).st ℓ u := by
      show (bcfg hmin (g x) ℓ).p u = _; rw [bcfg_p, pS_of_mem hm]
    rw [← e1, ← e2]; exact hx5

end Resets

end QuiverMutation.LinN
