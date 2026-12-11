import QuiverMutation.SkewUG.AccelS
import QuiverMutation.SkewUG.UGRelS

/-!
# ACCEL-R with honest reductions for skew-symmetrizable `B` (SKEWAFF3)

Symmetrizable version of `AccelUG.lean`. A macro-firing of a reduction of `y` modulo `S` is a **PSD macro**
(`MacroUGS`): a nonempty play of `y` against a set `P ⊆ S` whose Gram matrix `(γ_σ, γ_τ)` (`= D·A` for the firing
matrix `A_{στ} = ⟨γ_σ^∨, γ_τ⟩`, `gramS`) is positive semidefinite, stopping at the first T-position or when no vector of
`P` pairs positively with `y`.

* `stepS`/`runS`: the strategy of UG with the PSD test on `D·A` (a copy of `UGStrategy.step`); its steps are steps of
  the relational strategy `RelS.Step` (`stepS_spec`), so `ug_relS` counts its selections.
* `red_ugS`: the strategy reduces `y` modulo an obtuse set `S` with at most `ubdS |S| B` PSD macros,
  `ubdS r B = r + (r+1)·((r+1)^10·(2·mexp 2310 B + 2))`, where `h(y) ≤ h_min·B`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP UGStrategy

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-! ### The strategy with the PSD test on `S` -/

section Strategy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A Sm : Matrix ι ι ℤ) (hα : ι → ℝ)

open Classical in
/-- One step of the strategy, PSD test on `Sm` (identity at T-positions). -/
noncomputable def stepS [Nonempty ι] (c : Cfg ι) : Cfg ι :=
  if TPos hα c.p c.h then c
  else
    let i := node c
    let p' := UGCharge.fire A c.p i
    let h' := c.h - (c.p i : ℝ) * hα i
    if isSel c then
      if PSDon Sm (insert i c.P) then ⟨p', h', insert i c.P, true⟩ else ⟨p', h', ∅, false⟩
    else ⟨p', h', c.P, true⟩

/-- The run of the strategy. -/
noncomputable def runS [Nonempty ι] (c0 : Cfg ι) : ℕ → Cfg ι
  | 0 => c0
  | t + 1 => stepS A Sm hα (runS c0 t)

lemma stepS_spec [Nonempty ι] {c : Cfg ι} (hT : ¬ TPos hα c.p c.h) :
    SkewUG.RelS.Step A Sm hα c (node c) (stepS A Sm hα c) := by
  classical
  refine ⟨hT, node_pos hα hT, ?_, ?_, ?_, ?_⟩
  · unfold stepS; rw [if_neg hT]; dsimp only; split_ifs <;> rfl
  · unfold stepS; rw [if_neg hT]; dsimp only; split_ifs <;> rfl
  · intro hs
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · unfold stepS; rw [if_neg hT]; dsimp only; rw [if_pos hs, if_pos hp]; exact ⟨rfl, rfl⟩
    · unfold stepS; rw [if_neg hT]; dsimp only; rw [if_pos hs, if_neg hp]; exact ⟨rfl, rfl⟩
  · intro hs
    refine ⟨node_mem_of_not_sel hs, ?_⟩
    unfold stepS; rw [if_neg hT]; dsimp only; rw [if_neg hs]; exact ⟨rfl, rfl⟩

lemma stepS_TPos [Nonempty ι] {c : Cfg ι} (hT : TPos hα c.p c.h) : stepS A Sm hα c = c := by
  unfold stepS; rw [if_pos hT]

/-- The run reaches a T-position. -/
theorem runS_terminates [Nonempty ι] {m : ℝ} (hm : 0 < m) (hmin : ∀ i, m ≤ hα i) (c0 : Cfg ι)
    (hc0 : 0 < c0.h) : ∃ T : ℕ, TPos hα (runS A Sm hα c0 T).p (runS A Sm hα c0 T).h ∧
      ∀ t < T, ¬ TPos hα (runS A Sm hα c0 t).p (runS A Sm hα c0 t).h := by
  classical
  have hpos : ∀ t, 0 < (runS A Sm hα c0 t).h := by
    intro t; induction t with
    | zero => exact hc0
    | succ t ih =>
      show 0 < (stepS A Sm hα (runS A Sm hα c0 t)).h
      by_cases hT : TPos hα (runS A Sm hα c0 t).p (runS A Sm hα c0 t).h
      · rw [stepS_TPos A Sm hα hT]; exact ih
      · rw [(stepS_spec A Sm hα hT).h']; linarith [(stepS_spec A Sm hα hT).allowed]
  have hdrop : ∀ t, (∀ s < t, ¬ TPos hα (runS A Sm hα c0 s).p (runS A Sm hα c0 s).h) →
      (runS A Sm hα c0 t).h ≤ c0.h - t * m := by
    intro t
    induction t with
    | zero => intro _; simp [runS]
    | succ t ih =>
      intro hs
      have h1 := ih (fun s hs' => hs s (by omega))
      have hT := hs t (Nat.lt_succ_self t)
      have hst := stepS_spec A Sm hα hT
      have hp1 : (1 : ℝ) ≤ (runS A Sm hα c0 t).p (node (runS A Sm hα c0 t)) := by exact_mod_cast hst.pos
      have hm2 := hmin (node (runS A Sm hα c0 t))
      show (stepS A Sm hα (runS A Sm hα c0 t)).h ≤ _
      rw [hst.h']; push_cast; nlinarith
  have hex : ∃ t, TPos hα (runS A Sm hα c0 t).p (runS A Sm hα c0 t).h := by
    by_contra hno; push Not at hno
    obtain ⟨t, ht⟩ := exists_nat_gt (c0.h / m)
    have := hdrop t (fun s _ => hno s)
    have := hpos t
    have : c0.h < t * m := by rwa [div_lt_iff₀ hm] at ht
    linarith
  exact ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩

end Strategy

/-! ### PSD macros -/

section Defs

variable {φ : Fin n → ℝ}

/-- The firing matrix `A_{στ} = ⟨γ_σ^∨, γ_τ⟩` of the vectors of `S`. -/
def gramS (Γ : StS d B φ) (S : Finset (Fin n)) : Matrix S S ℤ :=
  fun σ τ => cpS d B (Γ.1 σ) (Γ.1 τ)

/-- The lengths `ℓ(γ_σ)` (a symmetrizer of `gramS`). -/
def lenS (Γ : StS d B φ) (S : Finset (Fin n)) : S → ℤ := fun σ => rootLen d B (Γ.1 σ)

variable (d B φ) in
/-- A firing from a position that is not a T-position (modulo `S`), against a vector of `J`. -/
def FireNTS (S J : Finset (Fin n)) (y : Fin n) (Γ Γ' : StS d B φ) : Prop :=
  ¬ TPosS d B φ S y Γ ∧ FireS d B φ J y Γ Γ'

variable (d B φ) in
/-- **PSD macros** (symmetrizable). -/
def MacroUGS (S : Finset (Fin n)) (y : Fin n) (Γ Γ' : StS d B φ) : Prop :=
  ∃ P : Finset S, PSDon (DA (gramS Γ S) (lenS Γ S)) P ∧
    Relation.TransGen (FireNTS d B φ S (P.map (Function.Embedding.subtype _)) y) Γ Γ' ∧
    (TPosS d B φ S y Γ' ∨ ∀ σ ∈ P, cpS d B (Γ'.1 σ) (Γ'.1 y) ≤ 0)

variable (d B φ) in
/-- ACCEL-R whose reductions are sequences of PSD macros. -/
noncomputable def sysUGS : Accel.Sys (StS d B φ) (Fin n) where
  pos := (sysS d B φ).pos
  hasThick := (sysS d B φ).hasThick
  thick := (sysS d B φ).thick
  top := (sysS d B φ).top
  red S y Γ Γ' k := Accel.Steps (MacroUGS d B φ S y) k Γ Γ' ∧ TPosS d B φ S y Γ'

lemma fireS_subset {J S : Finset (Fin n)} (hJS : J ⊆ S) {y : Fin n} {Γ Γ' : StS d B φ}
    (h : FireS d B φ J y Γ Γ') : FireS d B φ S y Γ Γ' := by
  obtain ⟨σ, hσ, h1, h2, h3⟩ := h; exact ⟨σ, hJS hσ, h1, h2, h3⟩

lemma macroUGS_tg {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : StS d B φ} (h : MacroUGS d B φ S y Γ Γ') :
    Relation.TransGen (FireS d B φ S y) Γ Γ' := by
  obtain ⟨P, -, htg, -⟩ := h
  refine Relation.TransGen.mono (fun a b hf => fireS_subset ?_ hf.2) htg
  intro τ hτ
  simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hτ
  obtain ⟨a, -, rfl⟩ := hτ
  exact a.2

/-- Runs with PSD-macro reductions are runs of `sysS`, with the same counts. -/
lemma call_mapS {U : ℕ → ℕ} {I : Finset (Fin n)} {Γ Γ' : StS d B φ} {c t e : ℕ} {s : Bool}
    (h : Accel.Call (sysUGS d B φ) U I Γ Γ' c t e s) : Accel.Call (sysS d B φ) U I Γ Γ' c t e s := by
  induction h with
  | done hp => exact .done hp
  | thick hth _ ih => exact .thick hth ih
  | episode hp hnt htop hy hcard _ hr hk _ ih1 ih2 =>
    exact .episode hp hnt htop hy hcard ih1
      ⟨Accel.steps_mono (fun _ _ => macroUGS_tg) hr.1, hr.2⟩ hk ih2

end Defs

/-- The UG bound on the number of PSD macros of a reduction modulo `r` vectors (pattern constant `2310`). -/
def ubdS (r Bn : ℕ) : ℕ := r + (r + 1) * ((r + 1) ^ 10 * (2 * UGStrategy.mexp 2310 Bn + 2))

lemma psdOn_singleS {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hdiag : ∀ i, 0 ≤ M i i) (a : ι) : PSDon M {a} := by
  intro x hx
  have hx' : ∀ i, i ≠ a → x i = 0 := fun i hi => hx i (by simpa using hi)
  have : UGFinite.Q M x x = M a a * (x a * x a) := by
    unfold UGFinite.Q
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [hx' i hi]) (by simp)]
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [hx' i hi]) (by simp)]
    ring
  rw [this]; exact mul_nonneg (hdiag a) (mul_self_nonneg _)

lemma cpS_sub_smul (h : IsSymz d B) {u : Vec n} (hu : IsRealRoot (cartan B) u) (x w : Vec n) (c : ℤ) :
    cpS d B u (x - c • w) = cpS d B u x - c * cpS d B u w := by
  have hl := realRoot_rootLen_pos h hu
  refine mul_left_cancel₀ hl.ne' ?_
  rw [cpS_mul h hu, bil_symz_sub_smul_right, mul_sub, ← cpS_mul h hu x, ← cpS_mul h hu w]
  ring

/-- A firing keeps the state valid. -/
lemma fire_validS (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {Γ : Fin n → Vec n}
    (hinv : DInvS d B φ Γ) {y σ : Fin n} (hσy : σ ≠ y)
    (hall : (cpS d B (Γ σ) (Γ y) : ℝ) * ev φ (Γ σ) < ev φ (Γ y)) :
    DInvS d B φ (Function.update Γ y (Γ y - cpS d B (Γ σ) (Γ y) • Γ σ)) := by
  have hv := inv_update_refl h hgen hinv (Ne.symm hσy)
  rw [refl_eq h (hinv.pos σ).1] at hv
  have hn : normPos φ (Γ y - cpS d B (Γ σ) (Γ y) • Γ σ) = Γ y - cpS d B (Γ σ) (Γ y) • Γ σ := by
    unfold normPos; rw [if_neg (by rw [ev_sub_smul']; linarith)]
  rwa [hn] at hv

/-! ### The bridge: reductions by the strategy of UG -/

section Bridge

variable {φ : Fin n → ℝ}

/-- Node heights. -/
def hgtS (Γ : StS d B φ) (S : Finset (Fin n)) : S → ℝ := fun σ => ev φ (Γ.1 σ)

/-- The starting configuration of the strategy for the reduction of `y` modulo `S`. -/
def cfg0S (Γ : StS d B φ) (S : Finset (Fin n)) (y : Fin n) : Cfg S :=
  ⟨fun σ => cpS d B (Γ.1 σ) (Γ.1 y), ev φ (Γ.1 y), ∅, false⟩

/-- The vector `y` along a strategy run. -/
noncomputable def ySeqS (Γ : StS d B φ) (y : Fin n) {S : Finset (Fin n)} (c : ℕ → Cfg S) (j : ℕ → S) :
    ℕ → Vec n
  | 0 => Γ.1 y
  | t + 1 => ySeqS Γ y c j t - (c t).p (j t) • Γ.1 (j t)

lemma sgcm_gramS (h : IsSymz d B) (Γ : StS d B φ) (S : Finset (Fin n))
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (symz d B) (Γ.1 σ) (Γ.1 τ) ≤ 0) :
    SGCM (gramS Γ S) (lenS Γ S) where
  diag σ := cpS_self h (Γ.2.pos σ).1
  off σ τ hστ := (cpS_nonpos_iff h (Γ.2.pos σ).1 _).2 (hS σ σ.2 τ τ.2 (fun e => hστ (Subtype.ext e)))
  pos σ := realRoot_rootLen_pos h (Γ.2.pos σ).1
  sym σ τ := by
    simp only [lenS, gramS]
    rw [cpS_mul h (Γ.2.pos σ).1, cpS_mul h (Γ.2.pos τ).1, bil_symz_comm h]

/-- **The bridge** (symmetrizable). The strategy of the proof of UG reduces `y` modulo a set `S` with pairwise
nonpositive pairings using at most `ubdS |S| B` PSD macros (pattern lemma `pattern_lemmaS` inside `ug_relS`). -/
theorem red_ugS (h : IsSymz d B) (hgen : Generic B φ) {hmin : ℝ} (hm : 0 < hmin)
    (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β)
    (Γ1 : StS d B φ) (S : Finset (Fin n)) (y : Fin n) (hyS : y ∉ S)
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (symz d B) (Γ1.1 σ) (Γ1.1 τ) ≤ 0)
    {Bn : ℕ} (hBn : ev φ (Γ1.1 y) ≤ hmin * Bn) :
    ∃ (L : ℕ) (g : ℕ → StS d B φ), g 0 = Γ1 ∧ (∀ t < L, FireS d B φ S y (g t) (g (t + 1))) ∧
      TPosS d B φ S y (g L) ∧ ∃ k, Accel.Steps (MacroUGS d B φ S y) k Γ1 (g L) ∧ k ≤ ubdS S.card Bn := by
  classical
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · subst hSe
    exact ⟨0, fun _ => Γ1, rfl, fun t ht => absurd ht (Nat.not_lt_zero _),
      Or.inl fun σ hσ => absurd hσ (Finset.notMem_empty σ), 0, .zero _, Nat.zero_le _⟩
  haveI : Nonempty S := ⟨⟨_, hSne.choose_spec⟩⟩
  set A := gramS Γ1 S with hAdef
  set Sm := DA A (lenS Γ1 S) with hSmdef
  set hα := hgtS Γ1 S with hαdef
  set c0 := cfg0S Γ1 S y with hc0def
  have hA : SGCM A (lenS Γ1 S) := sgcm_gramS h Γ1 S hS
  have hmin' : ∀ σ : S, hmin ≤ hα σ := fun σ => hmle _ (Γ1.2.pos σ)
  have hc0 : 0 < c0.h := (Γ1.2.pos y).2
  obtain ⟨T, hTT, hT⟩ := runS_terminates A Sm hα hm hmin' c0 hc0
  set rn := runS A Sm hα c0 with hrn
  set jj : ℕ → S := fun t => node (rn t) with hjj
  have hrun : SkewUG.RelS.Run A Sm hα rn jj T := fun t ht => stepS_spec A Sm hα (hT t ht)
  have hsel : ((Finset.range T).filter fun t => isSel (rn t)).card ≤ ubdS S.card Bn := by
    have := SkewUG.RelS.ug_relS hA hrun hm hmin' rfl hc0 hBn
    simpa [ubdS, Fintype.card_coe] using this
  set Y := ySeqS Γ1 y rn jj with hY
  have hσy : ∀ σ : S, (σ : Fin n) ≠ y := fun σ e => hyS (e ▸ σ.2)
  -- the pairings and the height of `y` follow the strategy
  have hinv : ∀ t ≤ T, (∀ σ : S, cpS d B (Γ1.1 σ) (Y t) = (rn t).p σ) ∧ ev φ (Y t) = (rn t).h := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun σ => rfl, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hst := stepS_spec A Sm hα (hT t (by omega))
      have hYs : Y (t + 1) = Y t - (rn t).p (jj t) • Γ1.1 (jj t) := rfl
      have hr1 : rn (t + 1) = stepS A Sm hα (rn t) := rfl
      refine ⟨fun σ => ?_, ?_⟩
      · rw [hYs, cpS_sub_smul h (Γ1.2.pos σ).1, ih1, hr1, hst.p']
        simp only [UGCharge.fire, jj, A, gramS]; ring
      · rw [hYs, hr1, hst.h', ev_sub_smul', ih2]; rfl
  -- the states
  set R : ℕ → (Fin n → Vec n) := fun t => Function.update Γ1.1 y (Y t) with hR
  have hRy : ∀ t, R t y = Y t := fun t => Function.update_self _ _ _
  have hRσ : ∀ t (σ : S), R t σ = Γ1.1 σ := fun t σ => Function.update_of_ne (hσy σ) _ _
  have hpos : ∀ t < T, 0 < cpS d B (R t (jj t)) (R t y) := fun t ht => by
    rw [hRy, hRσ, (hinv t ht.le).1]; exact node_pos hα (hT t ht)
  have hall : ∀ t < T, (cpS d B (R t (jj t)) (R t y) : ℝ) * ev φ (R t (jj t)) < ev φ (R t y) :=
    fun t ht => by
      rw [hRy, hRσ, (hinv t ht.le).1, (hinv t ht.le).2]; exact node_allowed hα (hT t ht)
  have hRsucc : ∀ t < T, R (t + 1) =
      Function.update (R t) y (R t y - cpS d B (R t (jj t)) (R t y) • R t (jj t)) := by
    intro t ht
    rw [hRy, hRσ, (hinv t ht.le).1]
    simp only [hR, Function.update_idem]
    rfl
  have hRval : ∀ t ≤ T, DInvS d B φ (R t) := by
    intro t
    induction t with
    | zero => intro _; simp only [hR, show Y 0 = Γ1.1 y from rfl, Function.update_eq_self]; exact Γ1.2
    | succ t ih =>
      intro ht
      rw [hRsucc t (by omega)]
      exact fire_validS h hgen (ih (by omega)) (hσy (jj t)) (hall t (by omega))
  set g : ℕ → StS d B φ := fun t => ⟨R (min t T), hRval _ (min_le_right _ _)⟩ with hg
  have hg1 : ∀ t ≤ T, (g t).1 = R t := fun t ht => by simp only [hg, min_eq_left ht]
  have hgS : ∀ t (σ : S), (g t).1 σ = Γ1.1 σ := fun t σ => hRσ _ σ
  have hgram : ∀ t, DA (gramS (g t) S) (lenS (g t) S) = Sm := fun t => by
    funext σ τ; simp only [DA, gramS, lenS, hgS, hSmdef, hAdef]
  have hpair : ∀ t ≤ T, ∀ σ : S, cpS d B ((g t).1 σ) ((g t).1 y) = (rn t).p σ :=
    fun t ht σ => by rw [hg1 t ht, hRy, hRσ, (hinv t ht).1]
  have hev : ∀ t ≤ T, ev φ ((g t).1 y) = (rn t).h := fun t ht => by
    rw [hg1 t ht, hRy, (hinv t ht).2]
  have hfireJ : ∀ t < T, ∀ J : Finset (Fin n), ((jj t : S) : Fin n) ∈ J →
      FireS d B φ J y (g t) (g (t + 1)) := by
    intro t ht J hJ
    refine ⟨jj t, hJ, ?_, ?_, ?_⟩
    · rw [hg1 t ht.le]; exact hpos t ht
    · rw [hg1 t ht.le]; exact hall t ht
    · rw [hg1 t ht.le, hg1 (t + 1) ht]; exact hRsucc t ht
  have htpos : ∀ t ≤ T, (TPosS d B φ S y (g t) ↔ TPos hα (rn t).p (rn t).h) := by
    intro t ht
    unfold TPosS TPos
    constructor
    · rintro (hh | ⟨σ, hσ, h1, h2⟩)
      · exact Or.inl fun σ => (hpair t ht σ) ▸ hh σ σ.2
      · refine Or.inr ⟨⟨σ, hσ⟩, ?_, ?_⟩
        · rw [← hpair t ht ⟨σ, hσ⟩]; exact h1
        · rw [← hev t ht]
          have := hpair t ht ⟨σ, hσ⟩
          simp only at this
          rw [← this]
          simpa only [hgS t ⟨σ, hσ⟩, hα, hgtS] using h2
    · rintro (hh | ⟨σ, h1, h2⟩)
      · exact Or.inl fun σ hσ => (hpair t ht ⟨σ, hσ⟩) ▸ hh ⟨σ, hσ⟩
      · refine Or.inr ⟨σ, σ.2, ?_, ?_⟩
        · rw [hpair t ht σ]; exact h1
        · rw [hev t ht, hpair t ht σ, hgS t σ]; exact h2
  have hdiag : ∀ σ : S, 0 ≤ Sm σ σ := fun σ => by
    simp only [hSmdef, DA, hA.diag]; exact mul_nonneg (hA.pos σ).le (by norm_num)
  -- grouping into PSD macros
  have hsteps : Accel.Steps (MacroUGS d B φ S y) ((Finset.range T).filter fun t => isSel (rn t)).card
      (g 0) (g T) := by
    refine Accel.group_steps g (fun t => isSel (rn t)) T (fun _ => by simp [hrn, runS, hc0def, cfg0S, isSel]) ?_
    intro s t hst htT hs hnone hend
    have hTs := hT s (by omega)
    have hsp := stepS_spec A Sm hα hTs
    by_cases hpsd : PSDon Sm (insert (jj s) (rn s).P)
    · -- a selection into a PSD set, followed by a macro block inside it
      set P' := insert (jj s) (rn s).P with hP'
      have hblk : ∀ u, s < u → u ≤ t → (rn u).P = P' ∧ (rn u).mac = true := by
        intro u hu1 hu2
        induction u, hu1 using Nat.le_induction with
        | base => exact (hsp.sel hs).1 hpsd
        | succ u hu ih =>
          obtain ⟨ih1, ih2⟩ := ih (by omega)
          have hns : ¬ isSel (rn u) := hnone u (by omega) (by omega)
          obtain ⟨-, h1, h2⟩ := (stepS_spec A Sm hα (hT u (by omega))).mac hns
          exact ⟨h1.trans ih1, h2⟩
      have hmem : ∀ u, s ≤ u → u < t → jj u ∈ P' := by
        intro u hu1 hu2
        rcases Nat.eq_or_lt_of_le hu1 with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · rw [← (hblk u hlt hu2.le).1]
          exact node_mem_of_not_sel (hnone u hlt hu2)
      refine ⟨P', by rw [hgram]; exact hpsd, ?_, ?_⟩
      · have key := Accel.play_tg (R := FireNTS d B φ S (P'.map (Function.Embedding.subtype _)) y)
          (g := fun k => g (s + k)) (t - s) (by omega) (fun k hk => by
            refine ⟨fun hh => hT (s + k) (by omega) ((htpos (s + k) (by omega)).1 hh), ?_⟩
            refine hfireJ (s + k) (by omega) _ ?_
            simp only [Finset.mem_map, Function.Embedding.coe_subtype]
            exact ⟨_, hmem (s + k) (by omega) (by omega), rfl⟩)
        simpa [show s + (t - s) = t by omega] using key
      · rcases hend with rfl | hsel_t
        · exact Or.inl ((htpos t le_rfl).2 hTT)
        · right
          intro σ hσ
          obtain ⟨hPt, hmac⟩ := hblk t hst le_rfl
          rw [hpair t htT]
          unfold isSel at hsel_t
          push Not at hsel_t
          exact hsel_t hmac σ (hPt ▸ hσ)
    · -- a reset: one firing, against `{j s}`
      obtain ⟨hrP, hrm⟩ := (hsp.sel hs).2 hpsd
      have ht1 : t = s + 1 := by
        by_contra hne
        have hsel1 : isSel (rn (s + 1)) := by
          unfold isSel; rw [show rn (s + 1) = stepS A Sm hα (rn s) from rfl, hrm]; simp
        exact hnone (s + 1) (by omega) (by omega) hsel1
      subst ht1
      refine ⟨{jj s}, by rw [hgram]; exact psdOn_singleS hdiag _, ?_, ?_⟩
      · exact .single ⟨fun hh => hTs ((htpos s (by omega)).1 hh), hfireJ s (by omega) _ (by simp)⟩
      · right
        intro σ hσ
        rw [Finset.mem_singleton] at hσ
        subst hσ
        rw [hpair (s + 1) htT, show rn (s + 1) = stepS A Sm hα (rn s) from rfl, hsp.p']
        show (rn s).p (jj s) - A (jj s) (jj s) * (rn s).p (jj s) ≤ 0
        rw [hA.diag]
        have : 0 < (rn s).p (jj s) := hsp.pos
        linarith
  have hg0 : g 0 = Γ1 := Subtype.ext (by
    rw [hg1 0 (Nat.zero_le _)]; simp only [hR, show Y 0 = Γ1.1 y from rfl, Function.update_eq_self])
  exact ⟨T, g, hg0, fun t ht => hfireJ t ht S (jj t).2, (htpos T le_rfl).2 hTT, _, hg0 ▸ hsteps, hsel⟩

end Bridge

end QuiverMutation.SkewUG.AccS
