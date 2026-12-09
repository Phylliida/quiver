import QuiverMutation.SkewP.UnitAlgoGameS
import QuiverMutation.UnitAlgoSound

/-!
# (SKEWP port, skew-symmetrizable) Soundness of the one-vertex extension algorithm

Mechanical port of `UnitAlgoSound.lean` to skew-symmetrizable `B` (symmetrizer `ds`), see `SkewP/UnitAdmS.lean`.
Guard `|b_ij| ≤ 4`, fuel `n^8 + 1`.
-/

namespace QuiverMutation.SkewP

open Matrix Costed QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {ds : Fin n → ℤ}


namespace UnitAlgoS

open QuiverMutation.UnitAlgo

/-- The matrix of a result is its mutation list applied to `B`. -/
def OutRel (B : Mat n) : GOut n → Prop
  | .done M ms => M = mutateSeq ms B
  | .blocked M ms => M = mutateSeq ms B
  | .failed => True

section Rel

variable {B : Mat n}

lemma mutG_rel {k : Fin n} {M : Mat n} {ms : List (Fin n)} (h : M = mutateSeq ms B) {M' : Mat n}
    {ms' : List (Fin n)} (hv : (mutG k M ms).val = some (M', ms')) : M' = mutateSeq ms' B := by
  rw [mutG_val] at hv
  split_ifs at hv
  simp only [Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  rw [mutateSeq_snoc, h]

lemma ancLoop_rel (H : Finset (Fin n)) (i : Fin n) :
    ∀ f (M : Mat n) ms, M = mutateSeq ms B → ∀ M' ms', (ancLoop H i f M ms).val = some (M', ms') →
      M' = mutateSeq ms' B := by
  intro f
  induction f with
  | zero =>
    intro M ms h M' ms' hv
    rw [ancLoop_val_zero] at hv
    split_ifs at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv; exact h
  | succ f ih =>
    intro M ms h M' ms' hv
    by_cases he : ancSet M H i = ∅
    · rw [ancLoop_val_empty _ _ _ _ _ he] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv; exact h
    cases hf : (List.finRange n).find? (fun a => decide (a ∈ ancSet M H i) && isSrcB M H a) with
    | none => simp [ancLoop, val_bind, if_neg he, hf] at hv
    | some a =>
      cases hm : (mutG a M ms).val with
      | none => simp [ancLoop, val_bind, if_neg he, hf, hm] at hv
      | some p =>
        obtain ⟨M1, ms1⟩ := p
        rw [ancLoop_val_step _ _ _ _ _ he hf hm] at hv
        exact ih M1 ms1 (mutG_rel h hm) M' ms' hv

lemma fireC_rel (H : Finset (Fin n)) (i : Fin n) {M : Mat n} {ms : List (Fin n)} (h : M = mutateSeq ms B)
    {M' : Mat n} {ms' : List (Fin n)} (hv : (fireC H i M ms).val = some (M', ms')) : M' = mutateSeq ms' B := by
  cases ha : (ancLoop H i n M ms).val with
  | none => simp [fireC, val_bind, ha] at hv
  | some p =>
    obtain ⟨M1, ms1⟩ := p
    rw [fireC_val_some _ _ _ _ ha] at hv
    exact mutG_rel (ancLoop_rel H i n M ms h M1 ms1 ha) hv

lemma gameC_rel (H : Finset (Fin n)) (d : Fin n) :
    ∀ f (M : Mat n) ms, M = mutateSeq ms B → OutRel B (gameC H d f M ms).val := by
  intro f
  induction f with
  | zero => intro M ms _; rw [gameC_val_zero]; trivial
  | succ f ih =>
    intro M ms h
    by_cases hdone : ∀ i ∈ H, M d i ≤ 0
    · rw [gameC_val_done _ _ _ _ _ hdone]; exact h
    cases hf : (List.finRange n).find? (pickB M H d) with
    | none => rw [gameC_val_blocked _ _ _ _ _ hdone hf]; exact h
    | some i =>
      cases hm : (fireC H i M ms).val with
      | none => simp [gameC, val_bind, if_neg hdone, hf, hm, OutRel]
      | some p =>
        obtain ⟨M1, ms1⟩ := p
        rw [gameC_val_fire _ _ _ _ _ hdone hf hm]
        exact ih M1 ms1 (fireC_rel H i h hm)

lemma insLoop_val_nil (v : Fin n) (I : Finset (Fin n)) (M : Mat n) (ms : List (Fin n)) :
    (insLoop v [] I M ms).val = some (M, ms) := rfl

lemma insLoop_val_skip (v u : Fin n) (us : List (Fin n)) (I : Finset (Fin n)) (M : Mat n) (ms : List (Fin n))
    (hu : u = v) : (insLoop v (u :: us) I M ms).val = (insLoop v us I M ms).val := by
  simp only [insLoop, val_bind, if_pos hu]

lemma insLoop_val_done (v u : Fin n) (us : List (Fin n)) (I : Finset (Fin n)) (M : Mat n) (ms : List (Fin n))
    (hu : u ≠ v) {M' : Mat n} {ms' : List (Fin n)} (hg : (gameC I u (fuel n) M ms).val = .done M' ms') :
    (insLoop v (u :: us) I M ms).val = (insLoop v us (insert u I) M' ms').val := by
  simp only [insLoop, if_neg hu, val_bind, hg]

lemma insLoop_rel (v : Fin n) :
    ∀ us I (M : Mat n) ms, M = mutateSeq ms B → ∀ M' ms', (insLoop v us I M ms).val = some (M', ms') →
      M' = mutateSeq ms' B := by
  intro us
  induction us with
  | nil =>
    intro I M ms h M' ms' hv
    rw [insLoop_val_nil] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv; exact h
  | cons u us ih =>
    intro I M ms h M' ms' hv
    by_cases hu : u = v
    · rw [insLoop_val_skip _ _ _ _ _ _ hu] at hv; exact ih I M ms h M' ms' hv
    have hrel := gameC_rel (B := B) I u (fuel n) M ms h
    cases hg : (gameC I u (fuel n) M ms).val with
    | done M1 ms1 =>
      rw [insLoop_val_done _ _ _ _ _ _ hu hg] at hv
      rw [hg] at hrel
      exact ih _ M1 ms1 hrel M' ms' hv
    | blocked M1 ms1 => simp [insLoop, if_neg hu, val_bind, hg] at hv
    | failed => simp [insLoop, if_neg hu, val_bind, hg] at hv

end Rel

/-! ### The check -/

lemma checkC_val (M : Mat n) : (checkC M).val = decide (∀ i j, 0 < M i j → rk M i < rk M j) := rfl

lemma rk_injective (M : Mat n) : Function.Injective (rk M) := fun i j h => by
  unfold rk at h
  have h1 := congrArg (· % n) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h1
  exact Fin.ext h1

/-- A height function increasing along arrows makes a skew-symmetrizable matrix acyclic. -/
lemma isAcyclic_of_heightS {M : Mat n} (hM : IsSymz ds M) (f : Fin n → ℕ)
    (hf : Function.Injective f) (h : ∀ i j, 0 < M i j → f i < f j) : IsAcyclic M := by
  obtain ⟨σ, hσ⟩ := isAcyclic_of_height hM.skew f hf (fun i j hij => h i j ((Om_pos_iff hM i j).1 hij))
  refine ⟨σ, fun a b hab => ?_⟩
  have := hσ a b hab
  simp only [relabel_apply] at this ⊢
  rw [← not_lt] at this ⊢
  exact fun hlt => this ((Om_neg_iff hM _ _).2 hlt)

/-- **A passed check means acyclic.** -/
lemma isAcyclic_of_checkC {M : Mat n} (hM : IsSymz ds M) (h : (checkC M).val = true) : IsAcyclic M := by
  rw [checkC_val, decide_eq_true_eq] at h
  exact isAcyclic_of_heightS hM (rk M) (rk_injective M) h

/-! ### The answer -/

lemma pivotC_sound {B M : Mat n} {ms : List (Fin n)} (h : M = mutateSeq ms B) {v : Fin n}
    (hv : (pivotC M ms v).val = true) : ∃ (M' : Mat n) (ms' : List (Fin n)), M' = mutateSeq ms' B ∧ (checkC M').val = true := by
  cases hf : (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) with
  | none => simp only [pivotC, val_bind, hf, val_pure, Bool.false_eq_true] at hv
  | some p =>
    have hrel := gameC_rel (B := B) (Finset.univ.erase p) p (fuel n) M ms h
    cases hg : (gameC (Finset.univ.erase p) p (fuel n) M ms).val with
    | done M1 ms1 =>
      simp only [pivotC, val_bind, hf, hg] at hv
      rw [hg] at hrel
      exact ⟨M1, ms1, hrel, hv⟩
    | blocked M1 ms1 => simp only [pivotC, val_bind, hf, hg, val_pure, Bool.false_eq_true] at hv
    | failed => simp only [pivotC, val_bind, hf, hg, val_pure, Bool.false_eq_true] at hv

lemma extC_sound {B : Mat n} {v : Fin n} (hv : (extC B v).val = true) :
    ∃ (M : Mat n) (ms : List (Fin n)), M = mutateSeq ms B ∧ (checkC M).val = true := by
  cases hi : (insLoop v (List.finRange n) ∅ B []).val with
  | none => simp only [extC, val_bind, hi, val_pure, Bool.false_eq_true] at hv
  | some p =>
    obtain ⟨M, ms⟩ := p
    have h := insLoop_rel v _ _ B [] rfl M ms hi
    have hrel := gameC_rel (B := B) (Finset.univ.erase v) v (fuel n) M ms h
    cases hg : (gameC (Finset.univ.erase v) v (fuel n) M ms).val with
    | done M1 ms1 =>
      simp only [extC, val_bind, hi, hg] at hv
      rw [hg] at hrel
      exact ⟨M1, ms1, hrel, hv⟩
    | blocked M1 ms1 =>
      simp only [extC, val_bind, hi, hg] at hv
      rw [hg] at hrel
      exact pivotC_sound hrel hv
    | failed => simp only [extC, val_bind, hi, hg, val_pure, Bool.false_eq_true] at hv

lemma val_anyL {α : Type} (l : List α) (p : α → Costed Bool) : (anyL l p).val = l.any fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [anyL, ih]

end UnitAlgoS

open UnitAlgoS

lemma decideUnitCS_val (B : Mat n) :
    (decideUnitCS B).val = if guardOK B then (List.finRange n).any fun v => (extC B v).val else false := by
  simp only [decideUnitCS, val_bind]
  split_ifs
  · exact val_anyL _ _
  · rfl

/-- **Soundness**: a `true` answer means mutation-acyclic. -/
theorem decideUnitCS_sound (B : Mat n) (hB : IsSymz ds B) (h : (decideUnitCS B).val = true) :
    MutationAcyclic B := by
  rw [decideUnitCS_val] at h
  split_ifs at h
  obtain ⟨v, -, hv⟩ := List.any_eq_true.1 h
  obtain ⟨M, ms, rfl, hc⟩ := extC_sound hv
  exact ⟨ms, isAcyclic_of_checkC (((hB)).mutateSeq ms) hc⟩

end QuiverMutation.SkewP
