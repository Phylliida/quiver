import QuiverMutation.AccelRun
import QuiverMutation.UGStrategy

/-!
# ACCEL-R with honest reductions (the bridge to Conjecture UG)

In `AccelRun.lean` a reduction may count a whole maximal play as one macro-firing, so the count of
`accelr` says nothing about running time there. Here a macro-firing of a reduction modulo `S` is a
**PSD macro** (`MacroUG`): a nonempty play of `y` against a set `P ⊆ S` whose Gram matrix is positive
semidefinite, stopping at the first T-position or when no vector of `P` pairs positively with `y`. Single
firings are the case `P = {σ}`. On a positive definite `P` such a play has at most `(|P|+1)³` firings
(`UGFinite.play_length`); on an affine `P` it is the closed-form affine macro.

* `sysUG`: ACCEL-R whose reductions are sequences of PSD macros; `call_map` maps its runs to runs of `sys`,
  so `accelr` applies to them.
* `group_steps`: a play cut at selection times is a chain of segments.
* `red_ug`: the strategy of the proof of UG (`UGStrategy`) reduces `y` modulo `S` with at most
  `ubd |S| B` PSD macros, where `h(y) ≤ h_min·B`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

section Defs

variable {B : Mat n} {φ : Fin n → ℝ}

/-- The Gram matrix of the vectors of `S`, indexed by `S`. -/
def gram (Γ : St B φ) (S : Finset (Fin n)) : Matrix S S ℤ :=
  fun σ τ => bil (cartan B) (Γ.1 σ) (Γ.1 τ)

/-- A firing from a position that is not a T-position (modulo `S`), against a vector of `J`. -/
def FireNT (S J : Finset (Fin n)) (y : Fin n) (Γ Γ' : St B φ) : Prop :=
  ¬ TPos B φ S y Γ ∧ Fire B φ J y Γ Γ'

/-- **PSD macros**, the macro-firings of Conjecture UG. -/
def MacroUG (S : Finset (Fin n)) (y : Fin n) (Γ Γ' : St B φ) : Prop :=
  ∃ P : Finset S, UGStrategy.PSDon (gram Γ S) P ∧
    Relation.TransGen (FireNT S (P.map (Function.Embedding.subtype _)) y) Γ Γ' ∧
    (TPos B φ S y Γ' ∨ ∀ σ ∈ P, bil (cartan B) (Γ'.1 y) (Γ'.1 σ) ≤ 0)

variable (B φ) in
/-- ACCEL-R whose reductions are sequences of PSD macros. -/
noncomputable def sysUG : Sys (St B φ) (Fin n) where
  pos := (sys B φ).pos
  hasThick := (sys B φ).hasThick
  thick := (sys B φ).thick
  top := (sys B φ).top
  red S y Γ Γ' k := Steps (MacroUG S y) k Γ Γ' ∧ TPos B φ S y Γ'

lemma macroUG_tg {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : St B φ} (h : MacroUG S y Γ Γ') :
    Relation.TransGen (Fire B φ S y) Γ Γ' := by
  obtain ⟨P, -, htg, -⟩ := h
  refine Relation.TransGen.mono (fun a b hf => fire_subset ?_ hf.2) htg
  intro τ hτ
  simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hτ
  obtain ⟨a, -, rfl⟩ := hτ
  exact a.2

/-- Runs with PSD-macro reductions are runs of `sys`, with the same counts. -/
lemma call_map {U : ℕ → ℕ} {I : Finset (Fin n)} {Γ Γ' : St B φ} {c t d : ℕ} {s : Bool}
    (h : Call (sysUG B φ) U I Γ Γ' c t d s) : Call (sys B φ) U I Γ Γ' c t d s := by
  induction h with
  | done hp => exact .done hp
  | thick hth _ ih => exact .thick hth ih
  | episode hp hnt htop hy hcard _ hr hk _ ih1 ih2 =>
    exact .episode hp hnt htop hy hcard ih1 ⟨steps_mono (fun _ _ => macroUG_tg) hr.1, hr.2⟩ hk ih2

end Defs

/-! ### Cutting a play into segments -/

/-- A sequence cut at the times where `sel` holds (with `sel 0`) is a chain of `#sel` segments, if every
segment from a cut to the next cut (or to the end `T`) is a `Q`-step. -/
lemma group_steps {α : Type*} {Q : α → α → Prop} (g : ℕ → α) (sel : ℕ → Prop) [DecidablePred sel]
    (T : ℕ) (h0 : 0 < T → sel 0)
    (hseg : ∀ s t, s < t → t ≤ T → sel s → (∀ u, s < u → u < t → ¬ sel u) → (t = T ∨ sel t) →
      Q (g s) (g t)) :
    Steps Q ((Finset.range T).filter sel).card (g 0) (g T) := by
  classical
  suffices H : ∀ m s, T - s = m → s ≤ T → (s = T ∨ sel s) →
      Steps Q ((Finset.Ico s T).filter sel).card (g s) (g T) by
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT; simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]; exact .zero _
    · have := H (T - 0) 0 rfl (Nat.zero_le _) (Or.inr (h0 hT))
      rwa [Finset.range_eq_Ico]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s hm hsT hs
  rcases Nat.eq_or_lt_of_le hsT with rfl | hlt
  · simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty]; exact .zero _
  have hsel : sel s := hs.resolve_left (by omega)
  have hex : ∃ t, s < t ∧ (t = T ∨ sel t) := ⟨T, hlt, Or.inl rfl⟩
  set t := Nat.find hex with ht
  obtain ⟨hst, htT'⟩ := Nat.find_spec hex
  have htT : t ≤ T := Nat.find_min' hex ⟨hlt, Or.inl rfl⟩
  have hnone : ∀ u, s < u → u < t → ¬ sel u := fun u h1 h2 hu =>
    Nat.find_min hex h2 ⟨h1, Or.inr hu⟩
  have hQ := hseg s t hst htT hsel hnone htT'
  have hrest := ih (T - t) (by omega) t rfl htT htT'
  have hcount : (Finset.Ico s T).filter sel = insert s ((Finset.Ico t T).filter sel) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨?_, h2⟩, h3⟩
        by_contra hc; push Not at hc; exact hnone u h1' hc h3
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨le_rfl, hlt⟩, hsel⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  rw [hcount, Finset.card_insert_of_notMem (by simp; omega)]
  exact .succ hQ hrest

/-! ### The bridge: reductions by the strategy of UG -/

section Bridge

variable {B : Mat n} {φ : Fin n → ℝ}

/-- The UG bound on the number of PSD macros of a reduction modulo `r` vectors:
`r + (r+1)·(r+1)^10·(2m+2)`, `m = 231·(⌊log₂(231·B)⌋+1)`, where `h(y) ≤ h_min·B`. -/
def ubd (r Bn : ℕ) : ℕ := r + (r + 1) * ((r + 1) ^ 10 * (2 * UGStrategy.mexp 231 Bn + 2))

/-- Node heights. -/
def hgt (Γ : St B φ) (S : Finset (Fin n)) : S → ℝ := fun σ => ev φ (Γ.1 σ)

/-- The starting configuration of the strategy for the reduction of `y` modulo `S`. -/
def cfg0 (Γ : St B φ) (S : Finset (Fin n)) (y : Fin n) : UGStrategy.Cfg S :=
  ⟨fun σ => bil (cartan B) (Γ.1 y) (Γ.1 σ), ev φ (Γ.1 y), ∅, false⟩

/-- The vector `y` along a strategy run. -/
noncomputable def ySeq (Γ : St B φ) (y : Fin n) {S : Finset (Fin n)} (c : ℕ → UGStrategy.Cfg S)
    (j : ℕ → S) : ℕ → Vec n
  | 0 => Γ.1 y
  | t + 1 => ySeq Γ y c j t - (c t).p (j t) • Γ.1 (j t)

lemma psdOn_single {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}
    (hdiag : ∀ i, A i i = 2) (a : ι) : UGStrategy.PSDon A {a} := by
  intro x hx
  have hx' : ∀ i, i ≠ a → x i = 0 := fun i hi => hx i (by simpa using hi)
  have : UGFinite.Q A x x = 2 * x a * x a := by
    unfold UGFinite.Q
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [hx' i hi]) (by simp)]
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [hx' i hi]) (by simp)]
    rw [hdiag]; ring
  rw [this]; nlinarith [sq_nonneg (x a)]

variable (hB : IsSkew B) (hgen : Generic B φ)
include hB hgen

open UGStrategy in
/-- **The bridge.** The strategy of the proof of UG reduces `y` modulo a set `S` with pairwise
nonpositive pairings using at most `ubd |S| B` PSD macros. The pattern hypothesis is the classification-free
pattern lemma (`UGPattern.pattern_lemma`). -/
theorem red_ug {hmin : ℝ} (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β)
    (Γ1 : St B φ) (S : Finset (Fin n)) (y : Fin n) (hyS : y ∉ S)
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ1.1 σ) (Γ1.1 τ) ≤ 0)
    (hPat : ∀ P, ¬ PSDon (gram Γ1 S) P →
      ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ 10 ∧ ∃ v, UGCharge.Witness (gram Γ1 S) K v ((231 : ℕ) : ℤ))
    {Bn : ℕ} (hBn : ev φ (Γ1.1 y) ≤ hmin * Bn) :
    ∃ (L : ℕ) (g : ℕ → St B φ), g 0 = Γ1 ∧ (∀ t < L, Fire B φ S y (g t) (g (t + 1))) ∧
      TPos B φ S y (g L) ∧ ∃ k, Steps (MacroUG S y) k Γ1 (g L) ∧ k ≤ ubd S.card Bn := by
  classical
  have hSc := isCartanLike_cartan hB
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · subst hSe
    exact ⟨0, fun _ => Γ1, rfl, fun t ht => absurd ht (Nat.not_lt_zero _),
      Or.inl fun σ hσ => absurd hσ (Finset.notMem_empty σ), 0, .zero _, Nat.zero_le _⟩
  haveI : Nonempty S := ⟨⟨_, hSne.choose_spec⟩⟩
  set A := gram Γ1 S with hAdef
  set hα := hgt Γ1 S with hαdef
  set c0 := cfg0 Γ1 S y with hc0def
  have hdiag : ∀ σ : S, A σ σ = 2 := fun σ => (Γ1.2.pos σ).1.bil_self hSc
  have hoff : UGCharge.OffNonpos A := fun σ τ hστ =>
    hS σ σ.2 τ τ.2 (fun h => hστ (Subtype.ext h))
  have hmin' : ∀ σ : S, hmin ≤ hα σ := fun σ => hmle _ (Γ1.2.pos σ)
  have hc0 : 0 < c0.h := (Γ1.2.pos y).2
  obtain ⟨T, hTT, hT, hsel, -⟩ :=
    ug_strategy A hα c0 hoff hdiag hm hmin' (d := 10) (M := 231) (by norm_num) hPat rfl hc0 hBn
  set rn := run A hα c0 with hrn
  set jj := UGStrategy.j A hα c0 with hjj
  set Y := ySeq Γ1 y rn jj with hY
  have hσy : ∀ σ : S, (σ : Fin n) ≠ y := fun σ h => hyS (h ▸ σ.2)
  -- the pairings and the height of `y` follow the strategy
  have hinv : ∀ t ≤ T, (∀ σ : S, bil (cartan B) (Y t) (Γ1.1 σ) = (rn t).p σ) ∧
      ev φ (Y t) = (rn t).h := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun σ => rfl, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hTt := hT t (by omega)
      have hrun : rn (t + 1) = step A hα (rn t) := rfl
      have hYs : Y (t + 1) = Y t - (rn t).p (jj t) • Γ1.1 (jj t) := rfl
      refine ⟨fun σ => ?_, ?_⟩
      · rw [hYs, bil_sub_smul_left, ih1, hrun, step_p A hα hTt]
        have : bil (cartan B) (Γ1.1 (jj t)) (Γ1.1 σ) = A σ (jj t) := bil_comm hSc _ _
        rw [this]
        simp only [UGCharge.fire, jj, UGStrategy.j]
        ring
      · rw [hYs, hrun, step_h A hα hTt]
        simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul, ih2]
        rfl
  -- the states
  set R : ℕ → (Fin n → Vec n) := fun t => Function.update Γ1.1 y (Y t) with hR
  have hRy : ∀ t, R t y = Y t := fun t => Function.update_self _ _ _
  have hRσ : ∀ t (σ : S), R t σ = Γ1.1 σ := fun t σ => Function.update_of_ne (hσy σ) _ _
  have hpos : ∀ t < T, 0 < bil (cartan B) (R t y) (R t (jj t)) := fun t ht => by
    rw [hRy, hRσ, (hinv t ht.le).1]; exact node_pos hα (hT t ht)
  have hall : ∀ t < T, (bil (cartan B) (R t y) (R t (jj t)) : ℝ) * ev φ (R t (jj t)) < ev φ (R t y) :=
    fun t ht => by
      rw [hRy, hRσ, (hinv t ht.le).1, (hinv t ht.le).2]; exact node_allowed hα (hT t ht)
  have hRsucc : ∀ t < T, R (t + 1) =
      Function.update (R t) y (R t y - bil (cartan B) (R t y) (R t (jj t)) • R t (jj t)) := by
    intro t ht
    rw [hRy, hRσ, (hinv t ht.le).1]
    simp only [hR, Function.update_idem]
    rfl
  have hRval : ∀ t ≤ T, Valid B φ (R t) := by
    intro t
    induction t with
    | zero => intro _; simp only [hR, show Y 0 = Γ1.1 y from rfl, Function.update_eq_self]; exact Γ1.2
    | succ t ih =>
      intro ht
      rw [hRsucc t (by omega)]
      exact fire_valid hB hgen (ih (by omega)) (hσy (jj t)) (hpos t (by omega)) (hall t (by omega))
  set g : ℕ → St B φ := fun t => ⟨R (min t T), hRval _ (min_le_right _ _)⟩ with hg
  have hg1 : ∀ t ≤ T, (g t).1 = R t := fun t ht => by simp only [hg, min_eq_left ht]
  have hgS : ∀ t (σ : S), (g t).1 σ = Γ1.1 σ := fun t σ => hRσ _ σ
  have hgram : ∀ t, gram (g t) S = A := fun t => by
    funext σ τ; simp only [gram, hgS, hAdef]
  have hpair : ∀ t ≤ T, ∀ σ : S, bil (cartan B) ((g t).1 y) ((g t).1 σ) = (rn t).p σ :=
    fun t ht σ => by rw [hg1 t ht, hRy, hRσ, (hinv t ht).1]
  have hev : ∀ t ≤ T, ev φ ((g t).1 y) = (rn t).h := fun t ht => by
    rw [hg1 t ht, hRy, (hinv t ht).2]
  have hfireJ : ∀ t < T, ∀ J : Finset (Fin n), ((jj t : S) : Fin n) ∈ J →
      Fire B φ J y (g t) (g (t + 1)) := by
    intro t ht J hJ
    refine ⟨jj t, hJ, ?_, ?_, ?_⟩
    · rw [hg1 t ht.le]; exact hpos t ht
    · rw [hg1 t ht.le]; exact hall t ht
    · rw [hg1 t ht.le, hg1 (t + 1) ht]; exact hRsucc t ht
  have htpos : ∀ t ≤ T, (TPos B φ S y (g t) ↔ UGStrategy.TPos hα (rn t).p (rn t).h) := by
    intro t ht
    unfold TPos UGStrategy.TPos
    constructor
    · rintro (h | ⟨σ, hσ, h1, h2⟩)
      · exact Or.inl fun σ => (hpair t ht σ) ▸ h σ σ.2
      · refine Or.inr ⟨⟨σ, hσ⟩, ?_, ?_⟩
        · rw [← hpair t ht ⟨σ, hσ⟩]; exact h1
        · rw [← hev t ht]
          have := hpair t ht ⟨σ, hσ⟩
          simp only at this
          rw [← this]
          simpa only [hgS t ⟨σ, hσ⟩, hα, hgt] using h2
    · rintro (h | ⟨σ, h1, h2⟩)
      · exact Or.inl fun σ hσ => (hpair t ht ⟨σ, hσ⟩) ▸ h ⟨σ, hσ⟩
      · refine Or.inr ⟨σ, σ.2, ?_, ?_⟩
        · rw [hpair t ht σ]; exact h1
        · rw [hev t ht, hpair t ht σ, hgS t σ]; exact h2
  -- grouping into PSD macros
  have hsteps : Steps (MacroUG S y) ((Finset.range T).filter fun t => isSel (rn t)).card (g 0) (g T) := by
    refine group_steps g (fun t => isSel (rn t)) T (fun _ => isSel_zero A hα c0 rfl) ?_
    intro s t hst htT hs hnone hend
    have hTs := hT s (by omega)
    by_cases hr : IsReset A hα (rn s)
    · -- a reset: one firing, against `{j s}`
      have hrs := step_reset A hα hTs hs hr.2.2
      have ht1 : t = s + 1 := by
        by_contra hne
        have hsel1 : isSel (rn (s + 1)) := by
          unfold isSel; rw [show rn (s + 1) = step A hα (rn s) from rfl, hrs.2]; simp
        exact hnone (s + 1) (by omega) (by omega) hsel1
      subst ht1
      refine ⟨{jj s}, by rw [hgram]; exact psdOn_single hdiag _, ?_, ?_⟩
      · exact .single ⟨fun h => hTs ((htpos s (by omega)).1 h),
          hfireJ s (by omega) _ (by simp)⟩
      · right
        intro σ hσ
        rw [Finset.mem_singleton] at hσ
        subst hσ
        rw [hpair (s + 1) htT, show rn (s + 1) = step A hα (rn s) from rfl, step_p A hα hTs]
        show (rn s).p (jj s) - A (jj s) (jj s) * (rn s).p (jj s) ≤ 0
        rw [hdiag]
        have : 0 < (rn s).p (jj s) := node_pos hα hTs
        linarith
    · -- a selection into a PSD set, followed by a macro block inside it
      have hpsd : PSDon A (insert (node (rn s)) (rn s).P) := by
        by_contra hc; exact hr ⟨hTs, hs, hc⟩
      set P' := insert (node (rn s)) (rn s).P with hP'
      have hblk : ∀ u, s < u → u ≤ t → (rn u).P = P' ∧ (rn u).mac = true := by
        intro u hu1 hu2
        induction u, hu1 using Nat.le_induction with
        | base =>
          exact step_sel_psd A hα hTs hs hpsd
        | succ u hu ih =>
          obtain ⟨ih1, ih2⟩ := ih (by omega)
          have hns : ¬ isSel (rn u) := hnone u (by omega) (by omega)
          obtain ⟨h1, h2⟩ := step_nonsel A hα (hT u (by omega)) hns
          exact ⟨h1.trans ih1, h2⟩
      have hmem : ∀ u, s ≤ u → u < t → jj u ∈ P' := by
        intro u hu1 hu2
        rcases Nat.eq_or_lt_of_le hu1 with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · rw [← (hblk u hlt hu2.le).1]
          exact node_mem_of_not_sel (hnone u hlt hu2)
      refine ⟨P', by rw [hgram]; exact hpsd, ?_, ?_⟩
      · have key := play_tg (R := FireNT S (P'.map (Function.Embedding.subtype _)) y)
          (g := fun k => g (s + k)) (t - s) (by omega) (fun k hk => by
            refine ⟨fun h => hT (s + k) (by omega) ((htpos (s + k) (by omega)).1 h), ?_⟩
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
  have hg0 : g 0 = Γ1 := Subtype.ext (by
    rw [hg1 0 (Nat.zero_le _)]; simp only [hR, show Y 0 = Γ1.1 y from rfl, Function.update_eq_self])
  refine ⟨T, g, hg0, fun t ht => hfireJ t ht S (jj t).2, (htpos T le_rfl).2 hTT, _, hg0 ▸ hsteps, ?_⟩
  simpa [ubd, Fintype.card_coe] using hsel

end Bridge

/-! ### Positive definite macros are short -/

section PD

variable {B : Mat n} {φ : Fin n → ℝ}

/-- **Positive definite macros are short.** Every play of `y` against a set `P` of vectors with pairwise
nonpositive pairings and positive definite Gram matrix has at most `(|P|+1)³` firings. So a PSD macro on a
positive definite set is computed by simulation (`UGFinite.play_length`). -/
theorem pd_play_length (hB : IsSkew B) {P : Finset (Fin n)} {y : Fin n} (hyP : y ∉ P)
    {L : ℕ} {g : ℕ → St B φ} (hplay : ∀ t < L, Fire B φ P y (g t) (g (t + 1)))
    (hnp : ∀ σ ∈ P, ∀ τ ∈ P, σ ≠ τ → bil (cartan B) ((g 0).1 σ) ((g 0).1 τ) ≤ 0)
    (hpd : UGFinite.PosDefZ (gram (g 0) P)) : L ≤ (P.card + 1) ^ 3 := by
  classical
  have hSc := isCartanLike_cartan hB
  have hfr : ∀ t ≤ L, ∀ k, k ≠ y → (g t).1 k = (g 0).1 k := by
    intro t
    induction t with
    | zero => intro _ _ _; rfl
    | succ t ih =>
      intro ht k hk
      rw [(fire_frame (hplay t (by omega))).1 k hk, ih (by omega) k hk]
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · subst hPe
    rcases Nat.eq_zero_or_pos L with hL | hL
    · rw [hL]; exact Nat.zero_le _
    · obtain ⟨σ, hσ, -⟩ := hplay 0 hL; simp at hσ
  haveI : Nonempty P := ⟨⟨_, hPne.choose_spec⟩⟩
  have hσy : ∀ σ : P, (σ : Fin n) ≠ y := fun σ h => hyP (h ▸ σ.2)
  set A := gram (g 0) P with hA
  let j : ℕ → P := fun t => if h : t < L then
    ⟨Classical.choose (hplay t h), (Classical.choose_spec (hplay t h)).1⟩ else Classical.arbitrary _
  have hj : ∀ t (h : t < L), 0 < bil (cartan B) ((g t).1 y) ((g t).1 (j t)) ∧
      (g (t + 1)).1 = Function.update (g t).1 y
        ((g t).1 y - bil (cartan B) ((g t).1 y) ((g t).1 (j t)) • (g t).1 (j t)) := by
    intro t h
    have hs := Classical.choose_spec (hplay t h)
    simp only [j, dif_pos h]
    exact ⟨hs.2.1, hs.2.2.2⟩
  let p : ℕ → P → ℤ := fun t σ => bil (cartan B) ((g t).1 y) ((g t).1 σ)
  have hGCM : UGFinite.GCM A :=
    ⟨fun σ => ((g 0).2.pos σ).1.bil_self hSc,
     fun σ τ hστ => hnp σ σ.2 τ τ.2 (fun h => hστ (Subtype.ext h)),
     fun σ τ => bil_comm hSc _ _⟩
  have hstep : ∀ t < L, p (t + 1) = UGCharge.fire A (p t) (j t) := by
    intro t ht
    funext τ
    obtain ⟨-, he⟩ := hj t ht
    simp only [p, UGCharge.fire, hA, gram]
    rw [he, Function.update_self, Function.update_of_ne (hσy τ), bil_sub_smul_left,
      hfr t ht.le τ (hσy τ), hfr t ht.le (j t) (hσy (j t)), bil_comm hSc ((g 0).1 (j t))]
    ring
  have hleg : ∀ t < L, 0 < p t (j t) := fun t ht => (hj t ht).1
  have := UGFinite.play_length hGCM hpd hstep hleg
  simpa [Fintype.card_coe] using this

end PD

/-! ### Termination and the polynomial count -/

section Term

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) {hmin : ℝ} (hm : 0 < hmin)
  (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (H0 : ℝ) {Bn : ℕ} (hBn : H0 ≤ hmin * Bn)
  (hPat : ∀ (Γ : St B φ) (S : Finset (Fin n)),
    (∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ.1 σ) (Γ.1 τ) ≤ 0) →
    ∀ P, ¬ UGStrategy.PSDon (gram Γ S) P →
      ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ 10 ∧ ∃ v, UGCharge.Witness (gram Γ S) K v ((231 : ℕ) : ℤ))

include hB hgen hw0 hP hm hmle hBn hPat

/-- **ACCEL-R terminates with honest reductions**: from every valid state, a call on any index set has a
complete run in which every reduction modulo `r` vectors is a sequence of at most `ubd r B` PSD macros.
Moreover the run either does nothing or lowers the measure. -/
theorem accel_exists_ug (hF : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite) :
    ∀ (I : Finset (Fin n)) (Γ : St B φ), (∀ i, ev φ (Γ.1 i) ≤ H0) →
      ∃ (Γ' : St B φ) (c t d : ℕ) (s : Bool), Call (sysUG B φ) (fun r => ubd r Bn) I Γ Γ' c t d s ∧
        (Γ' = Γ ∨ meas H0 hF Γ' < meas H0 hF Γ) := by
  have hS := isCartanLike_cartan hB
  intro I
  induction hI : I.card using Nat.strong_induction_on generalizing I with
  | _ m ihI =>
  intro Γ
  induction hN : meas H0 hF Γ using Nat.strong_induction_on generalizing Γ with
  | _ N ihN =>
  intro hH
  by_cases hpos : (sys B φ).pos I Γ
  swap
  · exact ⟨Γ, 0, 0, 0, false, .done hpos, Or.inl rfl⟩
  by_cases hth : (sys B φ).hasThick I Γ
  · obtain ⟨i, hi, j, hj, hpp, ht⟩ := hth
    set Γ1 : St B φ := ⟨_, macro_valid hB hgen Γ.2 hpp ht⟩
    obtain ⟨hij, hα, hlt⟩ := hpp
    have hne : Γ.1 i ≠ Γ.1 j := ne_of_unimod Γ.2.unimod hij
    have hα' : 0 < bil (cartan B) (Γ.1 j) (Γ.1 i) := by rw [bil_comm hS]; exact hα
    obtain ⟨m1, m2⟩ := macro_le hB hgen hw0 hP (Γ.2.pos i) (Γ.2.pos j) hne hα' hlt
    have hi1 : Γ1.1 i = (macroNew B φ (Γ.1 i) (Γ.1 j)).1 := by
      show Function.update (Function.update Γ.1 i _) j _ i = _
      rw [Function.update_of_ne hij, Function.update_self]
    have hj1 : Γ1.1 j = (macroNew B φ (Γ.1 i) (Γ.1 j)).2 := by
      show Function.update (Function.update Γ.1 i _) j _ j = _
      rw [Function.update_self]
    have hk1 : ∀ k, k ≠ i → k ≠ j → Γ1.1 k = Γ.1 k := fun k hki hkj => by
      show Function.update (Function.update Γ.1 i _) j _ k = _
      rw [Function.update_of_ne hkj, Function.update_of_ne hki]
    have hle1 : ∀ k, ev φ (Γ1.1 k) ≤ ev φ (Γ.1 k) := fun k => by
      by_cases hkj : k = j
      · subst hkj; rw [hj1]; exact m2
      by_cases hki : k = i
      · subst hki; rw [hi1]; exact m1
      rw [hk1 k hki hkj]
    have hlt1 : meas H0 hF Γ1 < meas H0 hF Γ := by
      by_cases hs : ev φ (Γ1.1 j) < ev φ (Γ.1 j)
      · exact meas_lt H0 hF hle1 hH hs
      · have hs' : ev φ (Γ1.1 i) < ev φ (Γ.1 i) := by
          by_contra hc
          have e1 : ev φ (Γ1.1 i) = ev φ (Γ.1 i) := le_antisymm (hle1 i) (not_lt.1 hc)
          have e2 : ev φ (Γ1.1 j) = ev φ (Γ.1 j) := le_antisymm (hle1 j) (not_lt.1 hs)
          unfold IsThick at ht
          rw [← hi1, ← hj1, e1, e2] at ht
          have := mul_pos (Γ.2.pos i).2 (Γ.2.pos j).2
          linarith
        exact meas_lt H0 hF hle1 hH hs'
    obtain ⟨Γ', c, t, d, s, hrun, -⟩ := ihN _ (hN ▸ hlt1) Γ1 rfl
      (fun k => (hle1 k).trans (hH k))
    have hthick : (sys B φ).thick I Γ Γ1 := ⟨i, hi, j, hj, ⟨hij, hα, hlt⟩, ht, rfl⟩
    refine ⟨Γ', c + 1, t + 1, d, false, .thick hthick hrun, Or.inr ?_⟩
    exact lt_of_le_of_lt (meas_le H0 hF (call_frame hB hgen hw0 hP (call_map hrun)).2) (hN ▸ hlt1)
  · -- an episode
    have hIne : I.Nonempty := by obtain ⟨i, hi, -⟩ := hpos; exact ⟨i, hi⟩
    obtain ⟨y, hy, htop⟩ := Finset.exists_max_image I (fun k => ev φ (Γ.1 k)) hIne
    have hcard : 2 ≤ I.card := by
      obtain ⟨i, hi, j, hj, hij, -⟩ := hpos
      exact Finset.one_lt_card.2 ⟨i, hi, j, hj, hij⟩
    have hlt : (I.erase y).card < m := by rw [Finset.card_erase_of_mem hy]; omega
    obtain ⟨Γ1, c1, t1, d1, s1, hsub, hprog⟩ := ihI _ hlt (I.erase y) rfl Γ hH
    obtain ⟨hfr1, hle1⟩ := call_frame hB hgen hw0 hP (call_map hsub)
    have hH1 : ∀ k, ev φ (Γ1.1 k) ≤ H0 := fun k => (hle1 k).trans (hH k)
    have hyS : y ∉ I.erase y := Finset.notMem_erase y I
    have hSnp : ∀ σ ∈ I.erase y, ∀ τ ∈ I.erase y, σ ≠ τ → bil (cartan B) (Γ1.1 σ) (Γ1.1 τ) ≤ 0 := by
      intro σ hσ τ hτ hστ
      by_contra hc; push Not at hc
      exact hsub.end_done ⟨σ, hσ, τ, hτ, hστ, hc⟩
    obtain ⟨Lp, g, hg0, hplay, hT, kr, hks, hkr⟩ := red_ug hB hgen hm hmle Γ1 (I.erase y) y hyS hSnp
      (hPat Γ1 (I.erase y) hSnp) ((hH1 y).trans hBn)
    -- the play changes only `y` and never raises heights
    have hgfr : ∀ t, t ≤ Lp → (∀ k, k ≠ y → (g t).1 k = Γ1.1 k) ∧ ev φ ((g t).1 y) ≤ ev φ (Γ1.1 y) := by
      intro t
      induction t with
      | zero => intro _; rw [hg0]; exact ⟨fun _ _ => rfl, le_rfl⟩
      | succ t ih =>
        intro ht
        obtain ⟨f1, f2⟩ := fire_frame (hplay t (by omega))
        obtain ⟨g1, g2⟩ := ih (by omega)
        exact ⟨fun k hk => (f1 k hk).trans (g1 k hk), f2.trans g2⟩
    set Γ2 := g Lp
    have hle2 : ∀ k, ev φ (Γ2.1 k) ≤ ev φ (Γ1.1 k) := fun k => by
      by_cases hk : k = y
      · subst hk; exact (hgfr Lp le_rfl).2
      · rw [(hgfr Lp le_rfl).1 k hk]
    have hH2 : ∀ k, ev φ (Γ2.1 k) ≤ H0 := fun k => (hle2 k).trans (hH1 k)
    have hred : (sysUG B φ).red (I.erase y) y Γ1 Γ2 kr := ⟨hks, hT⟩
    have hkk : kr ≤ ubd (I.card - 1) Bn := by rwa [Finset.card_erase_of_mem hy] at hkr
    -- progress
    have hprog2 : meas H0 hF Γ2 < meas H0 hF Γ := by
      rcases hprog with he | hlt1
      · by_cases hL : Lp = 0
        · exfalso
          have hΓ2 : Γ2 = Γ := by simp only [Γ2, hL, hg0, he]
          have hT' : TPos B φ (I.erase y) y Γ := by rw [← hΓ2]; exact hT
          have hdone := hsub.end_done
          rw [he] at hdone
          obtain ⟨σ0, hσ0, hpσ0⟩ : ∃ σ ∈ I.erase y, 0 < bil (cartan B) (Γ.1 y) (Γ.1 σ) := by
            obtain ⟨i, hi, j, hj, hij, hp⟩ := hpos
            by_cases hiy : i = y
            · subst hiy; exact ⟨j, Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩, hp⟩
            by_cases hjy : j = y
            · subst hjy; exact ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, by rw [bil_comm hS]; exact hp⟩
            exact absurd ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, j, Finset.mem_erase.2 ⟨hjy, hj⟩, hij, hp⟩
              hdone
          obtain ⟨σ, hσ, hpσ, hge⟩ : ∃ σ ∈ I.erase y, 0 < bil (cartan B) (Γ.1 y) (Γ.1 σ) ∧
              ev φ (Γ.1 y) ≤ (bil (cartan B) (Γ.1 y) (Γ.1 σ) : ℝ) * ev φ (Γ.1 σ) := by
            rcases hT' with hall | h
            · exact absurd (hall σ0 hσ0) (not_le.2 hpσ0)
            · exact h
          have hσy : σ ≠ y := (Finset.mem_erase.1 hσ).1
          have hσI : σ ∈ I := (Finset.mem_erase.1 hσ).2
          have hz := Γ.2.pos σ
          have hx := Γ.2.pos y
          have hxz : Γ.1 y ≠ Γ.1 σ := ne_of_unimod Γ.2.unimod (Ne.symm hσy)
          have hne := heights_ne hB hw0 hP hgen hz hx (Ne.symm hxz) hpσ
          have hsl : ev φ (Γ.1 σ) < ev φ (Γ.1 y) := lt_of_le_of_ne (htop σ hσI) hne
          have hroot : IsRealRoot (cartan B) (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 σ) • Γ.1 σ) := by
            have := (hz.1.reflMat_isW hS).isRealRoot hx.1
            rwa [reflMat_mulVec, bil_comm hS] at this
          have hev : ev φ (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 σ) • Γ.1 σ) =
              ev φ (Γ.1 y) - bil (cartan B) (Γ.1 y) (Γ.1 σ) * ev φ (Γ.1 σ) := by
            simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
          have hneg : ev φ (Γ.1 y) - bil (cartan B) (Γ.1 y) (Γ.1 σ) * ev φ (Γ.1 σ) < 0 := by
            have h0 := hgen _ hroot
            rw [hev] at h0
            exact lt_of_le_of_ne (by linarith) h0
          have hp' : 0 < bil (cartan B) (Γ.1 σ) (Γ.1 y) := by rw [bil_comm hS]; exact hpσ
          exact hth ⟨σ, hσI, y, hy, ⟨hσy, hp', hsl⟩,
            thick_of_case2 hB hgen hw0 hP hz hx (Ne.symm hxz) hpσ hsl hneg⟩
        · have hstrict : ev φ (Γ2.1 y) < ev φ (Γ1.1 y) := by
            have h1 := fire_drop hmle (hplay 0 (by omega))
            rw [hg0] at h1
            have h2 := (hgfr Lp le_rfl).2
            have h3 : ev φ (Γ2.1 y) ≤ ev φ ((g 1).1 y) := by
              obtain ⟨-, h⟩ : (∀ k, k ≠ y → (g Lp).1 k = (g 1).1 k) ∧
                  ev φ ((g Lp).1 y) ≤ ev φ ((g 1).1 y) := by
                have key : ∀ t, 1 ≤ t → t ≤ Lp → (∀ k, k ≠ y → (g t).1 k = (g 1).1 k) ∧
                    ev φ ((g t).1 y) ≤ ev φ ((g 1).1 y) := by
                  intro t ht1 htL
                  induction t, ht1 using Nat.le_induction with
                  | base => exact ⟨fun _ _ => rfl, le_rfl⟩
                  | succ t ht ih =>
                    obtain ⟨f1, f2⟩ := fire_frame (hplay t (by omega))
                    obtain ⟨g1, g2⟩ := ih (by omega)
                    exact ⟨fun k hk => (f1 k hk).trans (g1 k hk), f2.trans g2⟩
                exact key Lp (by omega) le_rfl
              exact h
            linarith
          rw [he] at hstrict hle2
          exact meas_lt H0 hF hle2 hH hstrict
      · exact lt_of_le_of_lt (meas_le H0 hF hle2) hlt1
    obtain ⟨Γ3, c2, t2, d2, s2, hrest, -⟩ := ihN _ (hN ▸ hprog2) Γ2 rfl hH2
    refine ⟨Γ3, c1 + kr + c2, t1 + t2, d1 + d2 + if s2 then 1 else 0, true,
      .episode hpos hth htop hy hcard hsub hred (by simpa using hkk) hrest, Or.inr ?_⟩
    exact lt_of_le_of_lt (meas_le H0 hF (call_frame hB hgen hw0 hP (call_map hrest)).2) (hN ▸ hprog2)


/-- **ACCEL-R runs to completion in polynomially many macro-steps.** From every valid state with heights
`≤ H₀`, ACCEL-R with PSD-macro reductions has a complete run; it ends at the simple system `Π_φ`, and it
uses at most `nX + Σ_{r=1}^{n-1} ubd(r, B)·(nX + 1)` macro-steps, `X = log₂(H₀/h_min)`, `H₀ ≤ h_min·B`. -/
theorem accel_run_ug (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    ∃ (Γ' : St B φ) (c t d : ℕ) (s : Bool),
      Call (sysUG B φ) (fun r => ubd r Bn) Finset.univ Γ Γ' c t d s ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * L hmin H0 + usum (fun r => ubd r Bn) n * (n * L hmin H0 + 1) := by
  obtain ⟨Γ', c, t, d, s, h, -⟩ := accel_exists_ug hB hgen hw0 hP hm hmle H0 hBn hPat
    (finite_low hw0 hP H0) Finset.univ Γ hH
  refine ⟨Γ', c, t, d, s, h, accel_end hB hw0 hP (call_map h), ?_⟩
  have := accelr hB hgen hw0 hP hm hmle (call_map h) hH
  simpa [Finset.card_univ, Fintype.card_fin] using this

end Term

/-! ### The polynomial count from simple-root heights -/

section Poly

variable {B : Mat n}

/-- Positive roots of `wΔ⁺` have height at least the least simple-root height. -/
lemma height_ge_of_simple (hB : IsSkew B) {w : Mat n} {φ : Fin n → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hsimple : ∀ i, h ≤ ev φ (w *ᵥ simple i)) : ∀ β ∈ WPos B w, h ≤ ev φ β := by
  rintro β ⟨u, ⟨hr, hu⟩, rfl⟩
  have hne := realRoot_ne_zero hB hr
  obtain ⟨i0, hi0⟩ : ∃ i, u i ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hi1 : (1 : ℝ) ≤ u i0 := by
    have := hu i0; exact_mod_cast (show (1 : ℤ) ≤ u i0 by omega)
  rw [mulVec_eq_sum_simple, ev_sum_smul]
  calc h ≤ (u i0 : ℝ) * h := by nlinarith
    _ ≤ (u i0 : ℝ) * ev φ (w *ᵥ simple i0) :=
        mul_le_mul_of_nonneg_left (hsimple i0) (by linarith)
    _ ≤ ∑ i, (u i : ℝ) * ev φ (w *ᵥ simple i) :=
        Finset.single_le_sum (f := fun i => (u i : ℝ) * ev φ (w *ᵥ simple i))
          (fun i _ => mul_nonneg (by exact_mod_cast hu i) (hh.trans (hsimple i))) (Finset.mem_univ i0)

lemma ubd_mono {r r' : ℕ} (h : r ≤ r') (Bn : ℕ) : ubd r Bn ≤ ubd r' Bn := by
  unfold ubd; gcongr

lemma usum_ubd_le (m Bn : ℕ) : usum (fun r => ubd r Bn) m ≤ m * ubd m Bn := by
  unfold usum
  calc ∑ r ∈ Finset.Ico 1 m, ubd r Bn ≤ ∑ _r ∈ Finset.Ico 1 m, ubd m Bn :=
        Finset.sum_le_sum fun r hr => ubd_mono (Finset.mem_Ico.1 hr).2.le Bn
    _ = (m - 1) * ubd m Bn := by simp
    _ ≤ m * ubd m Bn := Nat.mul_le_mul_right _ (Nat.sub_le m 1)

variable {φ : Fin n → ℝ} {w0 : Mat n}

/-- **ACCEL-R in polynomially many macro-steps.** Suppose the simple roots `w₀ e_i` of the chamber of `φ`
have heights `≥ h > 0`, and the initial heights are in `(0, H₀]` with `H₀ ≤ h·B`. Then ACCEL-R with PSD-macro
reductions reaches `Π_φ` within `n·log₂ B + n·ubd(n, B)·(n·log₂ B + 1)` macro-steps, where
`ubd(n, B) = n + (n+1)^11·(462·(⌊log₂(231·B)⌋ + 1) + 2)` is polynomial in `n` and `log B`. The hypothesis
`hPat` is the pattern lemma. -/
theorem accel_poly (hB : IsSkew B) (hgen : Generic B φ) (hw0 : IsW (cartan B) w0)
    (hP : PosSys B φ = WPos B w0) {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i))
    {H0 : ℝ} (hH0 : 0 < H0) {Bn : ℕ} (hBn : H0 ≤ h * Bn)
    (hPat : ∀ (Γ : St B φ) (S : Finset (Fin n)),
      (∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ.1 σ) (Γ.1 τ) ≤ 0) →
      ∀ P, ¬ UGStrategy.PSDon (gram Γ S) P →
        ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ 10 ∧ ∃ v, UGCharge.Witness (gram Γ S) K v ((231 : ℕ) : ℤ))
    (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    ∃ (Γ' : St B φ) (c t d : ℕ) (s : Bool),
      Call (sysUG B φ) (fun r => ubd r Bn) Finset.univ Γ Γ' c t d s ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * ubd n Bn * (n * Real.logb 2 Bn + 1) := by
  have hmle : ∀ β ∈ PosSys B φ, h ≤ ev φ β := by
    rw [hP]; exact height_ge_of_simple hB hh.le hsimple
  obtain ⟨Γ', c, t, d, s, hcall, hend, hc⟩ :=
    accel_run_ug hB hgen hw0 hP hh hmle H0 hBn hPat Γ hH
  refine ⟨Γ', c, t, d, s, hcall, hend, hc.trans ?_⟩
  have hL : L h H0 ≤ Real.logb 2 Bn := by
    unfold L
    have hq : 0 < H0 / h := div_pos hH0 hh
    exact Real.logb_le_logb_of_le (by norm_num) hq ((div_le_iff₀ hh).2 (by linarith))
  have hU : (usum (fun r => ubd r Bn) n : ℝ) ≤ n * ubd n Bn := by exact_mod_cast usum_ubd_le n Bn
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hU0 : (0 : ℝ) ≤ usum (fun r => ubd r Bn) n := Nat.cast_nonneg _
  have h1 : (n : ℝ) * L h H0 ≤ n * Real.logb 2 Bn := mul_le_mul_of_nonneg_left hL hn
  have h2 : (n : ℝ) * L h H0 + 1 ≤ n * Real.logb 2 Bn + 1 := by linarith
  have hLnn : 0 ≤ (n : ℝ) * L h H0 + 1 := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · simp [hn0]
    · obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
      have hγ := hmle _ (Γ.2.pos i)
      have : 0 ≤ L h H0 := L_nonneg hh (hγ.trans (hH i))
      positivity
  calc (n : ℝ) * L h H0 + usum (fun r => ubd r Bn) n * (n * L h H0 + 1)
      ≤ n * Real.logb 2 Bn + n * ubd n Bn * (n * L h H0 + 1) := by
        gcongr
    _ ≤ n * Real.logb 2 Bn + n * ubd n Bn * (n * Real.logb 2 Bn + 1) := by
        gcongr

end Poly

end Accel

end QuiverMutation
