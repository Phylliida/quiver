import QuiverMutation.AccelReduce

/-!
# Correctness of the computable REDUCE (stage B7), part 1: specifications and partial runs

* `val_tposC`: the T-position test is exact.
* `selC_some`, `selC_none`: the selection.
* `fire_st`: a firing at a non-T-position with positive pairing is a valid `Fire`.
* `PRun`: a partial run of the UG strategy at the level of states (the data of `red_rel`), and
  `PRun.snoc`: extension by one legal step.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

variable {B : Mat n} {φ : Fin n → ℝ} (O : Oracle φ) {cap : (Fin n → Vec n) → Bool}

lemma val_tposC (S : Finset (Fin n)) (y : Fin n) (Γ : St B φ) :
    (tposC O (cartan B) S y Γ.1).val = true ↔ TPos B φ S y Γ := by
  unfold tposC
  simp only [Costed.val_bind]
  by_cases hall : ∀ σ ∈ S, posR (cartan B) Γ.1 y σ ≤ 0
  · rw [if_pos hall]; simp only [Costed.val_pure, true_iff]; exact Or.inl hall
  · rw [if_neg hall, val_anyC, List.any_eq_true]
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Costed.val_bind,
      Costed.val_pure, O.lin_spec, ne_eq, sign_eq_neg_iff', not_lt, ev_sub', ev_smul, sub_nonneg]
    unfold TPos
    constructor
    · rintro ⟨σ, ⟨h1, h2⟩, h3⟩; exact Or.inr ⟨σ, h1, h2, h3⟩
    · rintro (h | ⟨σ, h1, h2, h3⟩)
      · exact absurd h hall
      · exact ⟨σ, ⟨h1, h2⟩, h3⟩

lemma selC_some {T : Finset (Fin n)} {y : Fin n} {Γ : Fin n → Vec n} {σ : Fin n}
    (h : selC (cartan B) T y Γ = some σ) : σ ∈ T ∧ 0 < posR (cartan B) Γ y σ := by
  have := List.find?_some h
  simpa using this

lemma selC_none {T : Finset (Fin n)} {y : Fin n} {Γ : Fin n → Vec n}
    (h : selC (cartan B) T y Γ = none) : ∀ σ ∈ T, posR (cartan B) Γ y σ ≤ 0 := by
  intro σ hσ
  have := List.find?_eq_none.1 h σ (List.mem_finRange σ)
  simp only [decide_eq_true_eq, not_and, not_lt] at this
  exact this hσ

/-- A firing at a non-T-position with positive pairing is a valid firing. -/
lemma fire_st (hB : IsSkew B) (hgen : Generic B φ) (Γ : St B φ) {S : Finset (Fin n)} {y σ : Fin n}
    (hyS : y ∉ S) (hσ : σ ∈ S) (hT : ¬ TPos B φ S y Γ) (hp : 0 < posR (cartan B) Γ.1 y σ) :
    ∃ Γ' : St B φ, Γ'.1 = fireAt (cartan B) Γ.1 y σ ∧ ∀ J : Finset (Fin n), σ ∈ J → Fire B φ J y Γ Γ' := by
  have hσy : σ ≠ y := fun h => hyS (h ▸ hσ)
  have hh : (bil (cartan B) (Γ.1 y) (Γ.1 σ) : ℝ) * ev φ (Γ.1 σ) < ev φ (Γ.1 y) := by
    by_contra hc; push Not at hc
    exact hT (Or.inr ⟨σ, hσ, hp, hc⟩)
  exact ⟨⟨_, fire_valid hB hgen Γ.2 hσy hp hh⟩, rfl, fun J hJ => ⟨σ, hJ, hp, hh, rfl⟩⟩

/-! ### Partial runs -/

variable (S : Finset (Fin n)) (y : Fin n) (Γ0 : St B φ)

/-- A partial run of the UG strategy from `Γ₀` (with `P = ∅`), at the level of states. -/
structure PRun where
  L : ℕ
  G : ℕ → St B φ
  jj : ℕ → S
  PP : ℕ → Finset S
  mm : ℕ → Bool
  g0 : G 0 = Γ0
  p0 : PP 0 = ∅
  step : ∀ t < L, UGRel.Step (gram Γ0 S) (hgt Γ0 S) (cfgOf (G t) S y (PP t) (mm t)) (jj t)
    (cfgOf (G (t + 1)) S y (PP (t + 1)) (mm (t + 1)))
  fire : ∀ t < L, (G (t + 1)).1 = Function.update (G t).1 y
    ((G t).1 y - bil (cartan B) ((G t).1 y) ((G t).1 (jj t)) • (G t).1 (jj t))

variable {S y Γ0}

open Classical in
/-- The number of selections of a partial run. -/
noncomputable def PRun.sel (R : PRun S y Γ0) : ℕ :=
  ((Finset.range R.L).filter fun t => UGStrategy.isSel (cfgOf (R.G t) S y (R.PP t) (R.mm t))).card

/-- The empty run (`s0` is a default node). -/
def PRun.nil (s0 : S) : PRun S y Γ0 :=
  ⟨0, fun _ => Γ0, fun _ => s0, fun _ => ∅, fun _ => false, rfl, rfl,
    fun t ht => absurd ht (Nat.not_lt_zero _), fun t ht => absurd ht (Nat.not_lt_zero _)⟩

lemma PRun.sel_nil (s0 : S) : (PRun.nil s0 : PRun S y Γ0).sel = 0 := by simp [PRun.sel, PRun.nil]

/-- **Extension by one legal step.** -/
def PRun.snoc (R : PRun S y Γ0) (Γ' : St B φ) (i : S) (P' : Finset S) (m' : Bool)
    (hst : UGRel.Step (gram Γ0 S) (hgt Γ0 S) (cfgOf (R.G R.L) S y (R.PP R.L) (R.mm R.L)) i
      (cfgOf Γ' S y P' m'))
    (hfi : Γ'.1 = Function.update (R.G R.L).1 y
      ((R.G R.L).1 y - bil (cartan B) ((R.G R.L).1 y) ((R.G R.L).1 i) • (R.G R.L).1 i)) :
    PRun S y Γ0 where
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

@[simp] lemma PRun.snoc_L (R : PRun S y Γ0) (Γ' : St B φ) (i : S) (P' : Finset S) (m' : Bool) (hst hfi) :
    (R.snoc Γ' i P' m' hst hfi).L = R.L + 1 := rfl

@[simp] lemma PRun.snoc_G_end (R : PRun S y Γ0) (Γ' : St B φ) (i : S) (P' : Finset S) (m' : Bool) (hst hfi) :
    (R.snoc Γ' i P' m' hst hfi).G (R.L + 1) = Γ' := by simp [PRun.snoc]

@[simp] lemma PRun.snoc_PP_end (R : PRun S y Γ0) (Γ' : St B φ) (i : S) (P' : Finset S) (m' : Bool) (hst hfi) :
    (R.snoc Γ' i P' m' hst hfi).PP (R.L + 1) = P' := by simp [PRun.snoc]

@[simp] lemma PRun.snoc_mm_end (R : PRun S y Γ0) (Γ' : St B φ) (i : S) (P' : Finset S) (m' : Bool) (hst hfi) :
    (R.snoc Γ' i P' m' hst hfi).mm (R.L + 1) = m' := by simp [PRun.snoc]

open Classical in
lemma PRun.sel_snoc (R : PRun S y Γ0) (Γ' : St B φ) (i : S) (P' : Finset S) (m' : Bool) (hst hfi) :
    (R.snoc Γ' i P' m' hst hfi).sel =
      R.sel + if UGStrategy.isSel (cfgOf (R.G R.L) S y (R.PP R.L) (R.mm R.L)) then 1 else 0 := by
  unfold PRun.sel
  simp only [PRun.snoc_L]
  rw [Finset.range_add_one, Finset.filter_insert]
  have hcongr : ((Finset.range R.L).filter fun t =>
      UGStrategy.isSel (cfgOf ((R.snoc Γ' i P' m' hst hfi).G t) S y ((R.snoc Γ' i P' m' hst hfi).PP t)
        ((R.snoc Γ' i P' m' hst hfi).mm t))) =
      (Finset.range R.L).filter fun t => UGStrategy.isSel (cfgOf (R.G t) S y (R.PP t) (R.mm t)) := by
    refine Finset.filter_congr fun t ht => ?_
    simp only [Finset.mem_range] at ht
    simp only [PRun.snoc, if_pos ht.le]
  have hend : cfgOf ((R.snoc Γ' i P' m' hst hfi).G R.L) S y ((R.snoc Γ' i P' m' hst hfi).PP R.L)
      ((R.snoc Γ' i P' m' hst hfi).mm R.L) = cfgOf (R.G R.L) S y (R.PP R.L) (R.mm R.L) := by
    simp [PRun.snoc]
  rw [hend, hcongr]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-! ### Steps of the strategy from firings -/

/-- The vectors of `S` agree with those of `Γ₀`. -/
def SameS (Γ : St B φ) : Prop := ∀ σ ∈ S, Γ.1 σ = Γ0.1 σ

lemma sameS_fireAt {Γ Γ' : St B φ} (hyS : y ∉ S) (h : SameS (S := S) (Γ0 := Γ0) Γ) {σ : Fin n}
    (hfi : Γ'.1 = fireAt (cartan B) Γ.1 y σ) : SameS (S := S) (Γ0 := Γ0) Γ' := by
  intro τ hτ
  have hτy : τ ≠ y := fun e => hyS (e ▸ hτ)
  rw [hfi, fireAt, Function.update_of_ne hτy]; exact h τ hτ

lemma tpos_iff {Γ : St B φ} (h : SameS (S := S) (Γ0 := Γ0) Γ) (P : Finset S) (m : Bool) :
    TPos B φ S y Γ ↔ UGStrategy.TPos (hgt Γ0 S) (cfgOf Γ S y P m).p (cfgOf Γ S y P m).h := by
  have hα : ∀ σ : S, hgt Γ0 S σ = ev φ (Γ.1 σ) := fun σ => by simp only [hgt, h σ σ.2]
  unfold TPos UGStrategy.TPos
  constructor
  · rintro (h1 | ⟨σ, hσ, h1, h2⟩)
    · exact Or.inl fun σ => h1 σ σ.2
    · exact Or.inr ⟨⟨σ, hσ⟩, h1, by rw [hα]; exact h2⟩
  · rintro (h1 | ⟨σ, h1, h2⟩)
    · exact Or.inl fun σ hσ => h1 ⟨σ, hσ⟩
    · refine Or.inr ⟨σ, σ.2, h1, ?_⟩
      rw [hα] at h2; exact h2

/-- **A legal firing is a step of the strategy**, given the bookkeeping of the set and the mode. -/
lemma step_of_fire {Γ Γ' : St B φ} (hSc : IsCartanLike (cartan B)) (hyS : y ∉ S)
    (hsame : SameS (S := S) (Γ0 := Γ0) Γ) {σ : Fin n} (hσ : σ ∈ S) (hT : ¬ TPos B φ S y Γ)
    (hp : 0 < posR (cartan B) Γ.1 y σ) (hfi : Γ'.1 = fireAt (cartan B) Γ.1 y σ) {P P' : Finset S} {m m' : Bool}
    (hsel : UGStrategy.isSel (cfgOf Γ S y P m) →
      (UGStrategy.PSDon (gram Γ0 S) (insert ⟨σ, hσ⟩ P) → P' = insert ⟨σ, hσ⟩ P ∧ m' = true) ∧
      (¬ UGStrategy.PSDon (gram Γ0 S) (insert ⟨σ, hσ⟩ P) → P' = ∅ ∧ m' = false))
    (hmac : ¬ UGStrategy.isSel (cfgOf Γ S y P m) → ⟨σ, hσ⟩ ∈ P ∧ P' = P ∧ m' = true) :
    UGRel.Step (gram Γ0 S) (hgt Γ0 S) (cfgOf Γ S y P m) ⟨σ, hσ⟩ (cfgOf Γ' S y P' m') := by
  have hσy : ∀ τ : S, (τ : Fin n) ≠ y := fun τ e => hyS (e ▸ τ.2)
  refine ⟨fun h => hT ((tpos_iff hsame P m).2 h), hp, ?_, ?_, hsel, hmac⟩
  · funext τ
    simp only [cfgOf, UGCharge.fire, gram]
    rw [hfi, fireAt, Function.update_self, Function.update_of_ne (hσy τ), bil_sub_smul_left,
      ← hsame τ τ.2, ← hsame σ hσ, bil_comm hSc (Γ.1 τ)]
    simp only [posR]; ring
  · simp only [cfgOf, hgt]
    rw [hfi, fireAt, Function.update_self, ← hsame σ hσ]
    simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul, posR]

/-! ### Appending a block -/

/-- A block step: the mode is on and the fired node is positive in `P`, so the step is not a selection. -/
lemma not_sel_of_block {Γ : St B φ} {P : Finset S} {σ : S} (hσ : σ ∈ P)
    (hp : 0 < posR (cartan B) Γ.1 y σ) : ¬ UGStrategy.isSel (cfgOf Γ S y P true) := by
  unfold UGStrategy.isSel; push Not; exact ⟨rfl, σ, hσ, hp⟩

lemma mem_subtype_iff {P : Finset (Fin n)} {σ : Fin n} (hσ : σ ∈ S) :
    (⟨σ, hσ⟩ : S) ∈ P.subtype (· ∈ S) ↔ σ ∈ P := by simp [Finset.mem_subtype]

/-- **Appending a played block** to a partial run: no selections are added. -/
lemma append_block (hSc : IsCartanLike (cartan B)) (hyS : y ∉ S) (P' : Finset (Fin n)) (hP'S : P' ⊆ S) :
    ∀ (L' : ℕ) (R : PRun S y Γ0) (G' : ℕ → St B φ) (σs : ℕ → Fin n),
      R.PP R.L = P'.subtype (· ∈ S) → R.mm R.L = true → SameS (S := S) (Γ0 := Γ0) (R.G R.L) →
      G' 0 = R.G R.L →
      (∀ t < L', ¬ TPos B φ S y (G' t) ∧ σs t ∈ P' ∧ 0 < posR (cartan B) (G' t).1 y (σs t) ∧
        (G' (t + 1)).1 = fireAt (cartan B) (G' t).1 y (σs t)) →
      ∃ R' : PRun S y Γ0, R'.G R'.L = G' L' ∧ R'.PP R'.L = P'.subtype (· ∈ S) ∧ R'.mm R'.L = true ∧
        R'.sel = R.sel ∧ SameS (S := S) (Γ0 := Γ0) (R'.G R'.L) := by
  intro L'
  induction L' with
  | zero => intro R G' σs hPP hmm hsame hG0 _; exact ⟨R, hG0.symm, hPP, hmm, rfl, hsame⟩
  | succ L ih =>
    intro R G' σs hPP hmm hsame hG0 hplay
    obtain ⟨R1, hG1, hPP1, hmm1, hsel1, hsame1⟩ :=
      ih R G' σs hPP hmm hsame hG0 (fun t ht => hplay t (by omega))
    obtain ⟨hT, hmem, hp, hfi⟩ := hplay L (by omega)
    have hσS := hP'S hmem
    rw [← hG1] at hT hp hfi
    have hmemS : (⟨σs L, hσS⟩ : S) ∈ R1.PP R1.L := by rw [hPP1, mem_subtype_iff]; exact hmem
    have hns : ¬ UGStrategy.isSel (cfgOf (R1.G R1.L) S y (R1.PP R1.L) (R1.mm R1.L)) := by
      rw [hmm1]; exact not_sel_of_block hmemS hp
    have hst := step_of_fire hSc hyS hsame1 hσS hT hp hfi (P := R1.PP R1.L) (P' := R1.PP R1.L)
      (m := R1.mm R1.L) (m' := true) (fun h => absurd h hns) (fun _ => ⟨hmemS, rfl, rfl⟩)
    refine ⟨R1.snoc (G' (L + 1)) ⟨σs L, hσS⟩ (R1.PP R1.L) true hst hfi, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hPP1]
    · simp
    · rw [PRun.sel_snoc, if_neg hns, hsel1]; rfl
    · simp only [PRun.snoc_L, PRun.snoc_G_end]
      exact sameS_fireAt hyS hsame1 hfi

/-- Heights only drop along a partial run. -/
lemma PRun.height_le (R : PRun S y Γ0) : ∀ t ≤ R.L, ∀ i, ev φ ((R.G t).1 i) ≤ ev φ (Γ0.1 i) := by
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
      simp only [cfgOf] at hh hp
      have hpos : 0 < hgt Γ0 S (R.jj t) := (Γ0.2.pos _).2
      have hp' : (0 : ℝ) < (bil (cartan B) ((R.G t).1 y) ((R.G t).1 (R.jj t)) : ℝ) := by exact_mod_cast hp
      have := ih (by omega) y
      rw [hh]
      nlinarith
    · rw [hfi, Function.update_of_ne hi]; exact ih (by omega) i

/-! ### The simulated block -/

/-- **The simulated block extends the run** by block steps; when it reports completion, the end is a
T-position or exhausts `P'`. -/
lemma simBlock_spec (hB : IsSkew B) (hgen : Generic B φ) (hyS : y ∉ S) (P' : Finset (Fin n))
    (hP'S : P' ⊆ S) (hcapR : ∀ R : PRun S y Γ0, cap (R.G R.L).1 = true) :
    ∀ (fuel : ℕ) (R : PRun S y Γ0), R.PP R.L = P'.subtype (· ∈ S) → R.mm R.L = true →
      SameS (S := S) (Γ0 := Γ0) (R.G R.L) →
      ∃ R' : PRun S y Γ0, (R'.G R'.L).1 = (simBlock O (cartan B) cap S P' y fuel (R.G R.L).1).val.1 ∧
        R'.PP R'.L = P'.subtype (· ∈ S) ∧ R'.mm R'.L = true ∧ R'.sel = R.sel ∧
        SameS (S := S) (Γ0 := Γ0) (R'.G R'.L) ∧
        ((simBlock O (cartan B) cap S P' y fuel (R.G R.L).1).val.2 = true →
          TPos B φ S y (R'.G R'.L) ∨ ∀ σ ∈ P', posR (cartan B) (R'.G R'.L).1 y σ ≤ 0) := by
  have hSc := isCartanLike_cartan hB
  intro fuel
  induction fuel with
  | zero =>
    intro R hPP hmm hsame
    exact ⟨R, rfl, hPP, hmm, rfl, hsame, fun h => by simp [simBlock, hcapR R] at h⟩
  | succ f ih =>
    intro R hPP hmm hsame
    have hcR : (!cap (R.G R.L).1) = false := by simp [hcapR R]
    have htp := val_tposC O S y (R.G R.L)
    by_cases hT : TPos B φ S y (R.G R.L)
    · have ht : (tposC O (cartan B) S y (R.G R.L).1).val = true := htp.2 hT
      refine ⟨R, ?_, hPP, hmm, rfl, hsame, fun _ => Or.inl hT⟩
      simp [simBlock, Costed.val_bind, ht, hcR]
    · have ht : (tposC O (cartan B) S y (R.G R.L).1).val = false := by
        rcases h : (tposC O.toRawO (cartan B) S y (R.G R.L).1).val with _ | _
        · rfl
        · exact absurd (htp.1 h) hT
      rcases hs : selC (cartan B) P' y (R.G R.L).1 with _ | σ
      · refine ⟨R, ?_, hPP, hmm, rfl, hsame, fun _ => Or.inr (selC_none hs)⟩
        simp [simBlock, Costed.val_bind, ht, hs, hcR]
      · obtain ⟨hσP, hp⟩ := selC_some hs
        have hσS := hP'S hσP
        obtain ⟨Γ', hΓ', -⟩ := fire_st hB hgen (R.G R.L) hyS hσS hT hp
        have hmemS : (⟨σ, hσS⟩ : S) ∈ R.PP R.L := by rw [hPP, mem_subtype_iff]; exact hσP
        have hns : ¬ UGStrategy.isSel (cfgOf (R.G R.L) S y (R.PP R.L) (R.mm R.L)) := by
          rw [hmm]; exact not_sel_of_block hmemS hp
        have hst := step_of_fire hSc hyS hsame hσS hT hp hΓ' (P := R.PP R.L) (P' := R.PP R.L)
          (m := R.mm R.L) (m' := true) (fun h => absurd h hns) (fun _ => ⟨hmemS, rfl, rfl⟩)
        set R1 := R.snoc Γ' ⟨σ, hσS⟩ (R.PP R.L) true hst hΓ' with hR1
        have hR1G : R1.G R1.L = Γ' := by simp [hR1]
        obtain ⟨R', h1, h2, h3, h4, h5, h6⟩ := ih R1 (by simp [hR1, hPP]) (by simp [hR1])
          (by rw [hR1G]; exact sameS_fireAt hyS hsame hΓ')
        have hval : (simBlock O (cartan B) cap S P' y (f + 1) (R.G R.L).1).val =
            (simBlock O (cartan B) cap S P' y f (R1.G R1.L).1).val := by
          simp only [simBlock, hcR, Costed.val_bind, ht, hs, Bool.false_eq_true, if_false, hR1G, hΓ']
        refine ⟨R', ?_, h2, h3, ?_, h5, ?_⟩
        · rw [hval]; exact h1
        · rw [h4, hR1, PRun.sel_snoc, if_neg hns]; rfl
        · rw [hval]; exact h6

/-! ### The main loop -/

variable (S y Γ0) in
/-- **The specification of the affine macro**: on a PSD set `P`, it returns the end state of a legal play
inside `P` that stops at its first T-position or when `P` is exhausted. -/
def AffSpec (affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)) : Prop :=
  ∀ (Γ : St B φ) (P : Finset (Fin n)), P ⊆ S → SameS (S := S) (Γ0 := Γ0) Γ →
    UGStrategy.PSDon (gram Γ0 S) (P.subtype (· ∈ S)) →
    ∃ (L : ℕ) (G : ℕ → St B φ) (σs : ℕ → Fin n), G 0 = Γ ∧ (G L).1 = (affM Γ.1 P).val ∧
      (∀ t < L, ¬ TPos B φ S y (G t) ∧ σs t ∈ P ∧ 0 < posR (cartan B) (G t).1 y (σs t) ∧
        (G (t + 1)).1 = fireAt (cartan B) (G t).1 y (σs t)) ∧
      (TPos B φ S y (G L) ∨ ∀ σ ∈ P, posR (cartan B) (G L).1 y σ ≤ 0)

variable (S y Γ0) in
/-- `AffSpec` on the states whose `y`-height is at most `H`. REDUCE calls the affine macro only on ends of partial
runs, whose heights only drop (`PRun.height_le`), so `H = φ(Γ₀ y)` suffices (`reduce_spec`). -/
def AffSpecH (H : ℝ) (affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)) : Prop :=
  ∀ (Γ : St B φ) (P : Finset (Fin n)), P ⊆ S → SameS (S := S) (Γ0 := Γ0) Γ →
    UGStrategy.PSDon (gram Γ0 S) (P.subtype (· ∈ S)) → ev φ (Γ.1 y) ≤ H →
    ∃ (L : ℕ) (G : ℕ → St B φ) (σs : ℕ → Fin n), G 0 = Γ ∧ (G L).1 = (affM Γ.1 P).val ∧
      (∀ t < L, ¬ TPos B φ S y (G t) ∧ σs t ∈ P ∧ 0 < posR (cartan B) (G t).1 y (σs t) ∧
        (G (t + 1)).1 = fireAt (cartan B) (G t).1 y (σs t)) ∧
      (TPos B φ S y (G L) ∨ ∀ σ ∈ P, posR (cartan B) (G L).1 y σ ≤ 0)

lemma AffSpec.toH {affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)}
    (h : AffSpec S y Γ0 affM) (H : ℝ) : AffSpecH S y Γ0 H affM :=
  fun Γ P hPS hsame hpsd _ => h Γ P hPS hsame hpsd

lemma subtype_insert' {i : Fin n} (hi : i ∈ S) (P : Finset (Fin n)) :
    (insert i P).subtype (· ∈ S) = insert ⟨i, hi⟩ (P.subtype (· ∈ S)) := by
  ext ⟨τ, hτ⟩
  simp [Finset.mem_subtype, Finset.mem_insert, Subtype.ext_iff]

lemma psd_iff (hA : UGFinite.GCM (gram Γ0 S)) {Γ : St B φ} (hsame : SameS (S := S) (Γ0 := Γ0) Γ)
    {i : Fin n} (hi : i ∈ S) (P : Finset (Fin n)) :
    UGTest.psdTest (gramR (cartan B) Γ.1 S) ((insert i P).subtype (· ∈ S)) = true ↔
      UGStrategy.PSDon (gram Γ0 S) (insert ⟨i, hi⟩ (P.subtype (· ∈ S))) := by
  have hg : gramR (cartan B) Γ.1 S = gram Γ0 S := by
    funext σ τ; simp only [gramR, gram, hsame σ σ.2, hsame τ τ.2]
  rw [hg, subtype_insert' hi]
  exact UGTest.psdTest_iff hA _

/-- **The main loop of REDUCE.** If the budget runs out, some partial run has at least `R.sel + b`
selections. If it returns `(Γ', k')`, some run ends at the T-position `Γ'` with `k' − k` new selections. -/
theorem reduce_spec (hB : IsSkew B) (hgen : Generic B φ) (hyS : y ∉ S)
    (hA : UGFinite.GCM (gram Γ0 S))
    (affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n))
    (hAff : AffSpecH S y Γ0 (ev φ (Γ0.1 y)) affM) (hcapR : ∀ R : PRun S y Γ0, cap (R.G R.L).1 = true) :
    ∀ (b : ℕ) (R : PRun S y Γ0) (P : Finset (Fin n)) (k : ℕ), P ⊆ S →
      R.PP R.L = P.subtype (· ∈ S) → R.mm R.L = decide P.Nonempty →
      SameS (S := S) (Γ0 := Γ0) (R.G R.L) →
      (TPos B φ S y (R.G R.L) ∨ ∀ σ ∈ P, posR (cartan B) (R.G R.L).1 y σ ≤ 0) →
      ((reduceC O (cartan B) affM cap S y b P (R.G R.L).1 k).val = none → ∃ R' : PRun S y Γ0, R.sel + b ≤ R'.sel) ∧
      (∀ Γ' k', (reduceC O (cartan B) affM cap S y b P (R.G R.L).1 k).val = some (Γ', k') →
        ∃ R' : PRun S y Γ0, (R'.G R'.L).1 = Γ' ∧ TPos B φ S y (R'.G R'.L) ∧ R'.sel + k = R.sel + k') := by
  have hSc := isCartanLike_cartan hB
  intro b
  induction b with
  | zero =>
    intro R P k _ _ _ _ _
    exact ⟨fun _ => ⟨R, by simp⟩, fun Γ' k' h => by simp [reduceC] at h⟩
  | succ b ih =>
    intro R P k hPS hPP hmm hsame hend
    have hcR : (!cap (R.G R.L).1) = false := by simp [hcapR R]
    have htp := val_tposC O S y (R.G R.L)
    by_cases hT : TPos B φ S y (R.G R.L)
    · have ht : (tposC O (cartan B) S y (R.G R.L).1).val = true := htp.2 hT
      have hval : (reduceC O (cartan B) affM cap S y (b + 1) P (R.G R.L).1 k).val = some ((R.G R.L).1, k) := by
        simp [reduceC, Costed.val_bind, ht, hcR]
      rw [hval]
      refine ⟨fun h => by simp at h, fun Γ' k' h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨R, rfl, hT, rfl⟩
    have ht : (tposC O (cartan B) S y (R.G R.L).1).val = false := by
      rcases h : (tposC O.toRawO (cartan B) S y (R.G R.L).1).val with _ | _
      · rfl
      · exact absurd (htp.1 h) hT
    have hexh := hend.resolve_left hT
    -- the selection
    rcases hs : selC (cartan B) S y (R.G R.L).1 with _ | i
    · exact absurd (Or.inl (selC_none hs)) hT
    obtain ⟨hiS, hp⟩ := selC_some hs
    obtain ⟨Γ1, hΓ1, -⟩ := fire_st hB hgen (R.G R.L) hyS hiS hT hp
    have hsel : UGStrategy.isSel (cfgOf (R.G R.L) S y (R.PP R.L) (R.mm R.L)) := by
      unfold UGStrategy.isSel
      rintro ⟨hm, j, hj, hjp⟩
      have hj' : j ∈ R.PP R.L := hj
      rw [hPP, Finset.mem_subtype] at hj'
      exact absurd (hexh j hj') (not_le.2 hjp)
    have hsame1 : SameS (S := S) (Γ0 := Γ0) Γ1 := sameS_fireAt hyS hsame hΓ1
    by_cases hpsd : UGTest.psdTest (gramR (cartan B) (R.G R.L).1 S) ((insert i P).subtype (· ∈ S)) = true
    · -- selection into a PSD set, then the block
      have hpsd' := (psd_iff hA hsame hiS P).1 hpsd
      have hst := step_of_fire hSc hyS hsame hiS hT hp hΓ1 (P := R.PP R.L)
        (P' := insert ⟨i, hiS⟩ (R.PP R.L)) (m := R.mm R.L) (m' := true)
        (fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd (by rw [hPP]; exact hpsd') h⟩)
        (fun h => absurd hsel h)
      set R1 := R.snoc Γ1 ⟨i, hiS⟩ _ true hst hΓ1 with hR1
      have hR1G : R1.G R1.L = Γ1 := by simp [hR1]
      have hR1P : R1.PP R1.L = (insert i P).subtype (· ∈ S) := by
        simp [hR1, hPP, subtype_insert' hiS]
      have hR1sel : R1.sel = R.sel + 1 := by rw [hR1, PRun.sel_snoc, if_pos hsel]
      have hP'S : insert i P ⊆ S := Finset.insert_subset hiS hPS
      obtain ⟨R2, h21, h22, h23, h24, h25, h26⟩ := simBlock_spec O hB hgen hyS (insert i P) hP'S hcapR
        ((S.card + 1) ^ 3 + 1) R1 hR1P (by simp [hR1]) (by rw [hR1G]; exact hsame1)
      set r := (simBlock O (cartan B) cap S (insert i P) y ((S.card + 1) ^ 3 + 1) (R1.G R1.L).1).val with hr
      -- the end of the block (simulated, or finished by the affine macro)
      obtain ⟨R3, hG3, hP3, hm3, hsel3, hsame3, hend3⟩ : ∃ R3 : PRun S y Γ0,
          (R3.G R3.L).1 = (if r.2 then (pure r.1 : Costed (Fin n → Vec n)) else affM r.1 (insert i P)).val ∧
          R3.PP R3.L = (insert i P).subtype (· ∈ S) ∧ R3.mm R3.L = true ∧ R3.sel = R2.sel ∧
          SameS (S := S) (Γ0 := Γ0) (R3.G R3.L) ∧
          (TPos B φ S y (R3.G R3.L) ∨ ∀ σ ∈ insert i P, posR (cartan B) (R3.G R3.L).1 y σ ≤ 0) := by
        by_cases hfin : r.2 = true
        · refine ⟨R2, ?_, h22, h23, rfl, h25, h26 hfin⟩
          rw [if_pos hfin]; exact h21
        · have hpsdP : UGStrategy.PSDon (gram Γ0 S) ((insert i P).subtype (· ∈ S)) := by
            rw [subtype_insert' hiS]; exact hpsd'
          obtain ⟨L', G', σs, hG0', hGL', hplay, hendA⟩ := hAff (R2.G R2.L) (insert i P) hP'S h25 hpsdP
            (R2.height_le R2.L le_rfl y)
          obtain ⟨R3, h31, h32, h33, h34, h35⟩ := append_block hSc hyS (insert i P) hP'S L' R2 G' σs
            h22 h23 h25 hG0' hplay
          refine ⟨R3, ?_, h32, h33, h34, h35, ?_⟩
          · rw [if_neg hfin, h31, hGL', h21]
          · rw [h31]; exact hendA
      have hr' : r = (simBlock O (cartan B) cap S (insert i P) y ((S.card + 1) ^ 3 + 1)
          (fireAt (cartan B) (R.G R.L).1 y i)).val := by rw [hr, hR1G, hΓ1]
      have hval : (reduceC O (cartan B) affM cap S y (b + 1) P (R.G R.L).1 k).val =
          (reduceC O (cartan B) affM cap S y b (insert i P) (R3.G R3.L).1 (k + 1)).val := by
        rw [hG3, hr']
        simp only [reduceC, hcR, Costed.val_bind, ht, hs, Bool.false_eq_true, if_false, if_pos hpsd]
        by_cases hc : (simBlock O (cartan B) cap S (insert i P) y ((S.card + 1) ^ 3 + 1)
            (fireAt (cartan B) (R.G R.L).1 y i)).val.2 = true
        · simp [hc, Costed.val_bind]
        · simp [hc, Costed.val_bind]
      obtain ⟨hnone, hsome⟩ := ih R3 (insert i P) (k + 1) hP'S hP3
        (by rw [hm3]; simp) hsame3 hend3
      rw [hval]
      refine ⟨fun h => ?_, fun Γ' k' h => ?_⟩
      · obtain ⟨R', hR'⟩ := hnone h
        exact ⟨R', by rw [hsel3, h24, hR1sel] at hR'; omega⟩
      · obtain ⟨R', h1, h2, h3⟩ := hsome Γ' k' h
        exact ⟨R', h1, h2, by rw [hsel3, h24, hR1sel] at h3; omega⟩
    · -- a reset
      have hnpsd : ¬ UGStrategy.PSDon (gram Γ0 S) (insert ⟨i, hiS⟩ (P.subtype (· ∈ S))) :=
        fun h => hpsd ((psd_iff hA hsame hiS P).2 h)
      have hst := step_of_fire hSc hyS hsame hiS hT hp hΓ1 (P := R.PP R.L) (P' := ∅)
        (m := R.mm R.L) (m' := false)
        (fun _ => ⟨fun h => absurd (by rw [hPP] at h; exact h) hnpsd, fun _ => ⟨rfl, rfl⟩⟩)
        (fun h => absurd hsel h)
      set R1 := R.snoc Γ1 ⟨i, hiS⟩ ∅ false hst hΓ1 with hR1
      have hR1G : R1.G R1.L = Γ1 := by simp [hR1]
      have hR1sel : R1.sel = R.sel + 1 := by rw [hR1, PRun.sel_snoc, if_pos hsel]
      have hval : (reduceC O (cartan B) affM cap S y (b + 1) P (R.G R.L).1 k).val =
          (reduceC O (cartan B) affM cap S y b ∅ (R1.G R1.L).1 (k + 1)).val := by
        simp only [reduceC, hcR, Costed.val_bind, ht, hs, Bool.false_eq_true, if_false]
        rw [if_neg hpsd, hR1G, hΓ1]
      obtain ⟨hnone, hsome⟩ := ih R1 ∅ (k + 1) (Finset.empty_subset _)
        (by simp only [hR1, PRun.snoc_L, PRun.snoc_PP_end]; ext x; simp [Finset.mem_subtype])
        (by simp [hR1]) (by rw [hR1G]; exact hsame1) (Or.inr fun σ hσ => absurd hσ (Finset.notMem_empty σ))
      rw [hval]
      refine ⟨fun h => ?_, fun Γ' k' h => ?_⟩
      · obtain ⟨R', hR'⟩ := hnone h
        exact ⟨R', by rw [hR1sel] at hR'; omega⟩
      · obtain ⟨R', h1, h2, h3⟩ := hsome Γ' k' h
        exact ⟨R', h1, h2, by rw [hR1sel] at h3; omega⟩

/-! ### The packaged theorem -/

/-- Every partial run makes at most `ubd |S| B` selections (Conjecture UG, relational form). -/
lemma PRun.sel_le (hB : IsSkew B) {hmin : ℝ} (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β)
    (hA : UGFinite.GCM (gram Γ0 S)) {Bn : ℕ} (hBn : ev φ (Γ0.1 y) ≤ hmin * Bn) (R : PRun S y Γ0) :
    R.sel ≤ ubd S.card Bn := by
  have hr : UGRel.Run (gram Γ0 S) (hgt Γ0 S) (fun t => cfgOf (R.G t) S y (R.PP t) (R.mm t)) R.jj R.L :=
    R.step
  have h0 : (cfgOf (R.G 0) S y (R.PP 0) (R.mm 0)).P = ∅ := R.p0
  have hc0 : 0 < (cfgOf (R.G 0) S y (R.PP 0) (R.mm 0)).h := by
    show 0 < ev φ ((R.G 0).1 y); rw [R.g0]; exact (Γ0.2.pos y).2
  have hB0 : (cfgOf (R.G 0) S y (R.PP 0) (R.mm 0)).h ≤ hmin * Bn := by
    show ev φ ((R.G 0).1 y) ≤ _; rw [R.g0]; exact hBn
  have := UGRel.ug_rel hr hA hm (fun σ => hmle _ (Γ0.2.pos σ)) h0 hc0 hB0
  unfold PRun.sel
  simpa [ubd, Fintype.card_coe] using this

/-- **The computable REDUCE is correct.** With a budget above `ubd |S| B`, it returns `(Γ', k)` such that `y`
is reduced modulo `S` from `Γ₀` to `Γ'` by a chain of `k ≤ ubd |S| B` PSD macros ending at a T-position: a
reduction of `sysUG`. -/
theorem reduce_correct (hB : IsSkew B) (hgen : Generic B φ) {hmin : ℝ} (hm : 0 < hmin)
    (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (hyS : y ∉ S)
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0)
    (affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n))
    (hAff : AffSpecH S y Γ0 (ev φ (Γ0.1 y)) affM)
    (hcapH : ∀ Γ : St B φ, (∀ i, ev φ (Γ.1 i) ≤ ev φ (Γ0.1 i)) → cap Γ.1 = true)
    {Bn : ℕ} (hBn : ev φ (Γ0.1 y) ≤ hmin * Bn) {b : ℕ} (hb : ubd S.card Bn < b) :
    ∃ (Γ' : St B φ) (k : ℕ), (reduceC O (cartan B) affM cap S y b ∅ Γ0.1 0).val = some (Γ'.1, k) ∧
      Steps (MacroUG S y) k Γ0 Γ' ∧ TPos B φ S y Γ' ∧ k ≤ ubd S.card Bn := by
  have hSc := isCartanLike_cartan hB
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rcases S.eq_empty_or_nonempty with hSe | ⟨s0, hs0⟩
  · subst hSe
    have hT : TPos B φ ∅ y Γ0 := Or.inl fun σ hσ => absurd hσ (Finset.notMem_empty σ)
    have ht : (tposC O (cartan B) ∅ y Γ0.1).val = true := (val_tposC O ∅ y Γ0).2 hT
    refine ⟨Γ0, 0, ?_, .zero _, hT, Nat.zero_le _⟩
    simp [reduceC, Costed.val_bind, ht, hcapH Γ0 fun _ => le_rfl]
  have hA : UGFinite.GCM (gram Γ0 S) :=
    ⟨fun σ => (Γ0.2.pos σ).1.bil_self hSc,
     fun σ τ hστ => hS σ σ.2 τ τ.2 (fun h => hστ (Subtype.ext h)),
     fun σ τ => bil_comm hSc _ _⟩
  set R0 : PRun S y Γ0 := PRun.nil ⟨s0, hs0⟩ with hR0
  have hR0L : R0.G R0.L = Γ0 := rfl
  have hcapR : ∀ R : PRun S y Γ0, cap (R.G R.L).1 = true := fun R => hcapH _ (R.height_le R.L le_rfl)
  obtain ⟨hnone, hsome⟩ := reduce_spec O hB hgen hyS hA affM hAff hcapR (b + 1) R0 ∅ 0
    (Finset.empty_subset _) (by ext x; simp [hR0, PRun.nil, Finset.mem_subtype]) (by simp [hR0, PRun.nil])
    (fun σ _ => rfl) (Or.inr fun σ hσ => absurd hσ (Finset.notMem_empty σ))
  rw [hR0L] at hnone hsome
  rcases hres : (reduceC O.toRawO (cartan B) affM cap S y (b + 1) ∅ Γ0.1 0).val with _ | ⟨Γ', k⟩
  · obtain ⟨R', hR'⟩ := hnone hres
    have := PRun.sel_le hB hm hmle hA hBn R'
    rw [hR0, PRun.sel_nil] at hR'
    omega
  · obtain ⟨R', hG', hT', hk⟩ := hsome Γ' k hres
    rw [hR0, PRun.sel_nil] at hk
    -- `red_rel` on the run `R'`
    have hS' : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) ((R'.G 0).1 σ) ((R'.G 0).1 τ) ≤ 0 := by
      rw [R'.g0]; exact hS
    have hstep' : ∀ t < R'.L, UGRel.Step (gram (R'.G 0) S) (hgt (R'.G 0) S)
        (cfgOf (R'.G t) S y (R'.PP t) (R'.mm t)) (R'.jj t)
        (cfgOf (R'.G (t + 1)) S y (R'.PP (t + 1)) (R'.mm (t + 1))) := by
      rw [R'.g0]; exact R'.step
    obtain ⟨hsteps, hcount⟩ := red_rel hB hm hmle S y hyS R'.G R'.jj R'.PP R'.mm hS' R'.p0 hstep'
      R'.fire hT' (Bn := Bn) (by rw [R'.g0]; exact hBn)
    have hk' : R'.sel = k := by omega
    rw [R'.g0] at hsteps
    refine ⟨R'.G R'.L, k, by rw [hG'], ?_, hT', ?_⟩
    · rw [← hk']; exact hsteps
    · rw [← hk']; exact hcount

end Accel

end QuiverMutation
