import QuiverMutation.SkewUG.RedCS
import QuiverMutation.SkewUG.MComplete4S
import QuiverMutation.SkewUG.R2CorrectS

/-!
# Computable symmetrizable REDUCE: partial runs of the strategy (SKEWAFF4)

Species version of the first half of `AccelReduceProof.lean`. A partial run (`PRunS`) records valid states and
the strategy configurations (`cfgOfS`: positions `⟨(Γσ)^∨, Γy⟩`, height of `y`, set `P`, mode) with a step of the
relational strategy `RelS.Step` (firing matrix `gramS Γ₀ S`, PSD test on `D·A`) at every single firing.

* `step_of_fireS`: a legal firing is a strategy step (given the bookkeeping of the set and the mode);
* `append_reach`: a legal play of `y` inside `P` (`MPlayS.ReachS`, the output of the affine macro) extends the run
  with block steps (no selections) and is a chain of firings `FireNTS`;
* `psdSpan_iff`, `frame_ofS`: the hypotheses of `affMacroFS_spec` from the PSD test and the state.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP Accel UGStrategy

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n} {φ : Fin n → ℝ}

/-- The strategy configuration of a reduction state. -/
def cfgOfS (Γ : StS d B φ) (S : Finset (Fin n)) (y : Fin n) (P : Finset S) (mac : Bool) : Cfg S :=
  ⟨fun σ => cpS d B (Γ.1 σ) (Γ.1 y), ev φ (Γ.1 y), P, mac⟩

lemma posS_eq (h : IsSymz d B) (Γ : StS d B φ) (y σ : Fin n) :
    posS (symz d B) Γ.1 y σ = cpS d B (Γ.1 σ) (Γ.1 y) := copG_symz h (Γ.2.pos σ).1 _

lemma fireAtS_eq (h : IsSymz d B) (Γ : StS d B φ) (y σ : Fin n) :
    fireAtS (symz d B) Γ.1 y σ = Function.update Γ.1 y (Γ.1 y - cpS d B (Γ.1 σ) (Γ.1 y) • Γ.1 σ) := by
  rw [fireAtS, posS_eq h]

lemma tposS_iff (h : IsSymz d B) (S : Finset (Fin n)) (y : Fin n) (Γ : StS d B φ) :
    SkewUG.TPosS (symz d B) φ S y Γ.1 ↔ AccS.TPosS d B φ S y Γ := by
  unfold SkewUG.TPosS AccS.TPosS
  simp only [posS_eq h]

variable (S : Finset (Fin n)) (y : Fin n) (Γ0 : StS d B φ)

/-- A partial run of the strategy from `Γ₀` (with `P = ∅`), at the level of states. -/
structure PRunS where
  L : ℕ
  G : ℕ → StS d B φ
  jj : ℕ → S
  PP : ℕ → Finset S
  mm : ℕ → Bool
  g0 : G 0 = Γ0
  p0 : PP 0 = ∅
  step : ∀ t < L, SkewUG.RelS.Step (gramS Γ0 S) (DA (gramS Γ0 S) (lenS Γ0 S)) (hgtS Γ0 S)
    (cfgOfS (G t) S y (PP t) (mm t)) (jj t) (cfgOfS (G (t + 1)) S y (PP (t + 1)) (mm (t + 1)))
  fire : ∀ t < L, (G (t + 1)).1 = Function.update (G t).1 y
    ((G t).1 y - cpS d B ((G t).1 (jj t)) ((G t).1 y) • (G t).1 (jj t))

variable {S y Γ0}

open Classical in
/-- The number of selections of a partial run. -/
noncomputable def PRunS.sel (R : PRunS S y Γ0) : ℕ :=
  ((Finset.range R.L).filter fun t => isSel (cfgOfS (R.G t) S y (R.PP t) (R.mm t))).card

/-- The empty run (`s0` is a default node). -/
def PRunS.nil (s0 : S) : PRunS S y Γ0 :=
  ⟨0, fun _ => Γ0, fun _ => s0, fun _ => ∅, fun _ => false, rfl, rfl,
    fun t ht => absurd ht (Nat.not_lt_zero _), fun t ht => absurd ht (Nat.not_lt_zero _)⟩

lemma PRunS.sel_nil (s0 : S) : (PRunS.nil s0 : PRunS S y Γ0).sel = 0 := by simp [PRunS.sel, PRunS.nil]

/-- **Extension by one legal step.** -/
def PRunS.snoc (R : PRunS S y Γ0) (Γ' : StS d B φ) (i : S) (P' : Finset S) (m' : Bool)
    (hst : SkewUG.RelS.Step (gramS Γ0 S) (DA (gramS Γ0 S) (lenS Γ0 S)) (hgtS Γ0 S)
      (cfgOfS (R.G R.L) S y (R.PP R.L) (R.mm R.L)) i (cfgOfS Γ' S y P' m'))
    (hfi : Γ'.1 = Function.update (R.G R.L).1 y
      ((R.G R.L).1 y - cpS d B ((R.G R.L).1 i) ((R.G R.L).1 y) • (R.G R.L).1 i)) :
    PRunS S y Γ0 where
  L := R.L + 1
  G t := if t ≤ R.L then R.G t else Γ'
  jj t := if t < R.L then R.jj t else i
  PP t := if t ≤ R.L then R.PP t else P'
  mm t := if t ≤ R.L then R.mm t else m'
  g0 := by simp [R.g0]
  p0 := by simp [R.p0]
  step t ht := by
    rcases Nat.lt_or_ge t R.L with h | h
    · simp only [if_pos h.le, if_pos h, if_pos (show t + 1 ≤ R.L by omega)]
      exact R.step t h
    · have : t = R.L := by omega
      subst this
      simp only [le_refl, if_true, lt_irrefl, if_false, show ¬ (R.L + 1 ≤ R.L) by omega]
      exact hst
  fire t ht := by
    rcases Nat.lt_or_ge t R.L with h | h
    · simp only [if_pos h.le, if_pos h, if_pos (show t + 1 ≤ R.L by omega)]
      exact R.fire t h
    · have : t = R.L := by omega
      subst this
      simp only [le_refl, if_true, lt_irrefl, if_false, show ¬ (R.L + 1 ≤ R.L) by omega]
      exact hfi

@[simp] lemma PRunS.snoc_L (R : PRunS S y Γ0) (Γ' : StS d B φ) (i : S) (P' : Finset S) (m' : Bool) (hst hfi) :
    (R.snoc Γ' i P' m' hst hfi).L = R.L + 1 := rfl

@[simp] lemma PRunS.snoc_G_end (R : PRunS S y Γ0) (Γ' : StS d B φ) (i : S) (P' : Finset S) (m' : Bool)
    (hst hfi) : (R.snoc Γ' i P' m' hst hfi).G (R.L + 1) = Γ' := by simp [PRunS.snoc]

@[simp] lemma PRunS.snoc_PP_end (R : PRunS S y Γ0) (Γ' : StS d B φ) (i : S) (P' : Finset S) (m' : Bool)
    (hst hfi) : (R.snoc Γ' i P' m' hst hfi).PP (R.L + 1) = P' := by simp [PRunS.snoc]

@[simp] lemma PRunS.snoc_mm_end (R : PRunS S y Γ0) (Γ' : StS d B φ) (i : S) (P' : Finset S) (m' : Bool)
    (hst hfi) : (R.snoc Γ' i P' m' hst hfi).mm (R.L + 1) = m' := by simp [PRunS.snoc]

open Classical in
lemma PRunS.sel_snoc (R : PRunS S y Γ0) (Γ' : StS d B φ) (i : S) (P' : Finset S) (m' : Bool) (hst hfi) :
    (R.snoc Γ' i P' m' hst hfi).sel =
      R.sel + if isSel (cfgOfS (R.G R.L) S y (R.PP R.L) (R.mm R.L)) then 1 else 0 := by
  unfold PRunS.sel
  simp only [PRunS.snoc_L]
  rw [Finset.range_add_one, Finset.filter_insert]
  have hcongr : ((Finset.range R.L).filter fun t =>
      isSel (cfgOfS ((R.snoc Γ' i P' m' hst hfi).G t) S y ((R.snoc Γ' i P' m' hst hfi).PP t)
        ((R.snoc Γ' i P' m' hst hfi).mm t))) =
      (Finset.range R.L).filter fun t => isSel (cfgOfS (R.G t) S y (R.PP t) (R.mm t)) := by
    refine Finset.filter_congr fun t ht => ?_
    simp only [Finset.mem_range] at ht
    simp only [PRunS.snoc, if_pos ht.le]
  have hend : cfgOfS ((R.snoc Γ' i P' m' hst hfi).G R.L) S y ((R.snoc Γ' i P' m' hst hfi).PP R.L)
      ((R.snoc Γ' i P' m' hst hfi).mm R.L) = cfgOfS (R.G R.L) S y (R.PP R.L) (R.mm R.L) := by
    simp [PRunS.snoc]
  rw [hend, hcongr]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-! ### Steps of the strategy from firings -/

variable (S Γ0) in
/-- The vectors of `S` agree with those of `Γ₀`. -/
def SameSS (Γ : StS d B φ) : Prop := ∀ σ ∈ S, Γ.1 σ = Γ0.1 σ

lemma sameS_fire {Γ Γ' : StS d B φ} (hyS : y ∉ S) (hs : SameSS S Γ0 Γ) {σ : Fin n}
    (hfi : Γ'.1 = Function.update Γ.1 y (Γ.1 y - cpS d B (Γ.1 σ) (Γ.1 y) • Γ.1 σ)) : SameSS S Γ0 Γ' := by
  intro τ hτ
  have hτy : τ ≠ y := fun e => hyS (e ▸ hτ)
  rw [hfi, Function.update_of_ne hτy]; exact hs τ hτ

lemma tpos_iffS {Γ : StS d B φ} (hs : SameSS S Γ0 Γ) (P : Finset S) (m : Bool) :
    AccS.TPosS d B φ S y Γ ↔ UGStrategy.TPos (hgtS Γ0 S) (cfgOfS Γ S y P m).p (cfgOfS Γ S y P m).h := by
  have hα : ∀ σ : S, hgtS Γ0 S σ = ev φ (Γ.1 σ) := fun σ => by simp only [hgtS, hs σ σ.2]
  unfold AccS.TPosS UGStrategy.TPos
  constructor
  · rintro (h1 | ⟨σ, hσ, h1, h2⟩)
    · exact Or.inl fun σ => h1 σ σ.2
    · exact Or.inr ⟨⟨σ, hσ⟩, h1, by rw [hα]; exact h2⟩
  · rintro (h1 | ⟨σ, h1, h2⟩)
    · exact Or.inl fun σ hσ => h1 ⟨σ, hσ⟩
    · refine Or.inr ⟨σ, σ.2, h1, ?_⟩
      rw [hα] at h2; exact h2

/-- **A legal firing is a step of the strategy**, given the bookkeeping of the set and the mode. -/
lemma step_of_fireS (h : IsSymz d B) {Γ Γ' : StS d B φ} (hyS : y ∉ S) (hs : SameSS S Γ0 Γ) {σ : Fin n}
    (hσ : σ ∈ S) (hT : ¬ AccS.TPosS d B φ S y Γ) (hp : 0 < cpS d B (Γ.1 σ) (Γ.1 y))
    (hfi : Γ'.1 = Function.update Γ.1 y (Γ.1 y - cpS d B (Γ.1 σ) (Γ.1 y) • Γ.1 σ))
    {P P' : Finset S} {m m' : Bool}
    (hsel : isSel (cfgOfS Γ S y P m) →
      (PSDon (DA (gramS Γ0 S) (lenS Γ0 S)) (insert ⟨σ, hσ⟩ P) → P' = insert ⟨σ, hσ⟩ P ∧ m' = true) ∧
      (¬ PSDon (DA (gramS Γ0 S) (lenS Γ0 S)) (insert ⟨σ, hσ⟩ P) → P' = ∅ ∧ m' = false))
    (hmac : ¬ isSel (cfgOfS Γ S y P m) → ⟨σ, hσ⟩ ∈ P ∧ P' = P ∧ m' = true) :
    SkewUG.RelS.Step (gramS Γ0 S) (DA (gramS Γ0 S) (lenS Γ0 S)) (hgtS Γ0 S) (cfgOfS Γ S y P m) ⟨σ, hσ⟩
      (cfgOfS Γ' S y P' m') := by
  have hσy : ∀ τ : S, (τ : Fin n) ≠ y := fun τ e => hyS (e ▸ τ.2)
  refine ⟨fun h' => hT ((tpos_iffS hs P m).2 h'), hp, ?_, ?_, hsel, hmac⟩
  · funext τ
    simp only [cfgOfS, UGCharge.fire, gramS]
    rw [hfi, Function.update_self, Function.update_of_ne (hσy τ), cpS_sub_smul h (Γ.2.pos τ).1,
      ← hs τ τ.2, ← hs σ hσ]
    ring
  · simp only [cfgOfS, hgtS]
    rw [hfi, Function.update_self, ← hs σ hσ, ev_sub_smul']

/-- A block step: the mode is on and the fired node is positive in `P`, so the step is not a selection. -/
lemma not_sel_of_blockS {Γ : StS d B φ} {P : Finset S} {σ : S} (hσ : σ ∈ P)
    (hp : 0 < cpS d B (Γ.1 σ) (Γ.1 y)) : ¬ isSel (cfgOfS Γ S y P true) := by
  unfold isSel; push Not; exact ⟨rfl, σ, hσ, hp⟩

lemma mem_subtype_iffS {P : Finset (Fin n)} {σ : Fin n} (hσ : σ ∈ S) :
    (⟨σ, hσ⟩ : S) ∈ P.subtype (· ∈ S) ↔ σ ∈ P := by simp [Finset.mem_subtype]

/-- **Appending a legal play inside `P'`** to a partial run: no selections are added, and the play is a chain of
firings from non-T-positions against vectors of `P'`. -/
lemma append_reach (h : IsSymz d B) (hgen : Generic B φ) (hyS : y ∉ S) {P' : Finset (Fin n)} (hP'S : P' ⊆ S)
    {Γr Γ'' : Fin n → Vec n} (hr : ReachS (symz d B) φ S y P' Γr Γ'') :
    ∀ R : PRunS S y Γ0, (R.G R.L).1 = Γr → R.PP R.L = P'.subtype (· ∈ S) → R.mm R.L = true →
      SameSS S Γ0 (R.G R.L) →
      ∃ R' : PRunS S y Γ0, (R'.G R'.L).1 = Γ'' ∧ R'.PP R'.L = P'.subtype (· ∈ S) ∧ R'.mm R'.L = true ∧
        R'.sel = R.sel ∧ SameSS S Γ0 (R'.G R'.L) ∧
        Relation.ReflTransGen (FireNTS d B φ S P' y) (R.G R.L) (R'.G R'.L) := by
  induction hr with
  | refl Γ => intro R hG hPP hmm hs; exact ⟨R, hG, hPP, hmm, rfl, hs, .refl⟩
  | @step Γ Γ' σ hT hσ hp hrest ih =>
    intro R hG hPP hmm hs
    have hσS := hP'S hσ
    have hT' : ¬ AccS.TPosS d B φ S y (R.G R.L) := by rw [← tposS_iff h, hG]; exact hT
    have hp' : 0 < cpS d B ((R.G R.L).1 σ) ((R.G R.L).1 y) := by rw [← posS_eq h, hG]; exact hp
    have hσy : σ ≠ y := fun e => hyS (e ▸ hσS)
    have hall : (cpS d B ((R.G R.L).1 σ) ((R.G R.L).1 y) : ℝ) * ev φ ((R.G R.L).1 σ) < ev φ ((R.G R.L).1 y) := by
      by_contra hc; push Not at hc; exact hT' (Or.inr ⟨σ, hσS, hp', hc⟩)
    set Γ1 : StS d B φ := ⟨_, fire_validS h hgen (R.G R.L).2 hσy hall⟩ with hΓ1
    have hfi : Γ1.1 = Function.update (R.G R.L).1 y
        ((R.G R.L).1 y - cpS d B ((R.G R.L).1 σ) ((R.G R.L).1 y) • (R.G R.L).1 σ) := rfl
    have hmemS : (⟨σ, hσS⟩ : S) ∈ R.PP R.L := by rw [hPP, mem_subtype_iffS]; exact hσ
    have hns : ¬ isSel (cfgOfS (R.G R.L) S y (R.PP R.L) (R.mm R.L)) := by
      rw [hmm]; exact not_sel_of_blockS hmemS hp'
    have hst := step_of_fireS h hyS hs hσS hT' hp' hfi (P := R.PP R.L) (P' := R.PP R.L)
      (m := R.mm R.L) (m' := true) (fun h' => absurd h' hns) (fun _ => ⟨hmemS, rfl, rfl⟩)
    set R1 := R.snoc Γ1 ⟨σ, hσS⟩ (R.PP R.L) true hst hfi with hR1
    have hR1G : R1.G R1.L = Γ1 := by simp [hR1]
    have hG1 : (R1.G R1.L).1 = fireAtS (symz d B) Γ y σ := by
      rw [hR1G, hfi, ← fireAtS_eq h, hG]
    obtain ⟨R', h1, h2, h3, h4, h5, h6⟩ := ih R1 hG1 (by simp [hR1, hPP]) (by simp [hR1])
      (by rw [hR1G]; exact sameS_fire hyS hs hfi)
    refine ⟨R', h1, h2, h3, ?_, h5, ?_⟩
    · rw [h4, hR1, PRunS.sel_snoc, if_neg hns]; rfl
    · refine Relation.ReflTransGen.head ?_ (hR1G ▸ h6)
      exact ⟨hT', σ, hσ, hp', hall, hfi⟩

/-- Heights only drop along a partial run. -/
lemma PRunS.height_le (R : PRunS S y Γ0) : ∀ t ≤ R.L, ∀ i, ev φ ((R.G t).1 i) ≤ ev φ (Γ0.1 i) := by
  intro t
  induction t with
  | zero => intro _ i; rw [R.g0]
  | succ t ih =>
    intro ht i
    have hst := R.step t (by omega)
    have hfi := R.fire t (by omega)
    by_cases hi : i = y
    · rw [hi]
      have hh := hst.h'
      have hp := hst.pos
      simp only [cfgOfS] at hh hp
      have hpos : 0 < hgtS Γ0 S (R.jj t) := (Γ0.2.pos _).2
      have hp' : (0 : ℝ) < (cpS d B ((R.G t).1 (R.jj t)) ((R.G t).1 y) : ℝ) := by exact_mod_cast hp
      have := ih (by omega) y
      rw [hh]
      nlinarith
    · rw [hfi, Function.update_of_ne hi]; exact ih (by omega) i

end QuiverMutation.SkewUG.AccS
