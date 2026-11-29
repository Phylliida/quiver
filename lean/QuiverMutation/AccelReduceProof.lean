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

variable {B : Mat n} {φ : Fin n → ℝ} (O : Oracle φ)

lemma val_tposC (S : Finset (Fin n)) (y : Fin n) (Γ : St B φ) :
    (tposC O B S y Γ.1).val = true ↔ TPos B φ S y Γ := by
  unfold tposC
  simp only [Costed.val_bind]
  by_cases hall : ∀ σ ∈ S, posR B Γ.1 y σ ≤ 0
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
    (h : selC B T y Γ = some σ) : σ ∈ T ∧ 0 < posR B Γ y σ := by
  have := List.find?_some h
  simpa using this

lemma selC_none {T : Finset (Fin n)} {y : Fin n} {Γ : Fin n → Vec n}
    (h : selC B T y Γ = none) : ∀ σ ∈ T, posR B Γ y σ ≤ 0 := by
  intro σ hσ
  have := List.find?_eq_none.1 h σ (List.mem_finRange σ)
  simp only [decide_eq_true_eq, not_and, not_lt] at this
  exact this hσ

/-- A firing at a non-T-position with positive pairing is a valid firing. -/
lemma fire_st (hB : IsSkew B) (hgen : Generic B φ) (Γ : St B φ) {S : Finset (Fin n)} {y σ : Fin n}
    (hyS : y ∉ S) (hσ : σ ∈ S) (hT : ¬ TPos B φ S y Γ) (hp : 0 < posR B Γ.1 y σ) :
    ∃ Γ' : St B φ, Γ'.1 = fireAt B Γ.1 y σ ∧ ∀ J : Finset (Fin n), σ ∈ J → Fire B φ J y Γ Γ' := by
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

end Accel

end QuiverMutation
