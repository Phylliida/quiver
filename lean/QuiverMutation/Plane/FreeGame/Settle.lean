import QuiverMutation.Plane.FreeGame.Play

/-! The one-game extension with structural tests. Adapted from the project's
`UnitAlgo` proofs; all uses of its fuelled game are in proofs only. -/
namespace QuiverMutation.Plane.FreeGame
open UnitAlgo Costed
variable {n : ℕ}
def settle (v : Fin n) :
    List (Fin n) → Finset (Fin n) → Mat n → List (Fin n) → Costed (Option (Mat n × List (Fin n)))
  | [], _, M, ms => pure (some (M, ms))
  | u :: us, I, M, ms => tick 1 >>= fun _ =>
    if u = v then settle v us I M ms else
    checked I u M ms >>= fun g =>
    match g with
    | .done M' ms' => settle v us (insert u I) M' ms'
    | _ => pure none

def retry (M : Mat n) (ms : List (Fin n)) (v : Fin n) : Costed Bool :=
  tick (2 * n) >>= fun _ =>
  match (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) with
  | none => pure false
  | some p => checked (Finset.univ.erase p) p M ms >>= fun g =>
    match g with
    | .done M' _ => UnitAlgo.checkC M'
    | _ => pure false

/-- **The extension for a choice of `v`.** -/
def extendC (B : Mat n) (v : Fin n) : Costed Bool :=
  settle v (List.finRange n) ∅ B [] >>= fun r =>
  match r with
  | none => pure false
  | some (M, ms) => checked (Finset.univ.erase v) v M ms >>= fun g =>
    match g with
    | .done M' _ => UnitAlgo.checkC M'
    | .blocked M' ms' => retry M' ms' v
    | .failed => pure false

section
variable {B : Mat n}
lemma settle_val_nil (v : Fin n) (I : Finset (Fin n)) (M : Mat n) (ms : List (Fin n)) :
    (settle v [] I M ms).val = some (M, ms) := rfl

lemma settle_val_skip (v u : Fin n) (us : List (Fin n)) (I : Finset (Fin n)) (M : Mat n) (ms : List (Fin n))
    (hu : u = v) : (settle v (u :: us) I M ms).val = (settle v us I M ms).val := by
  simp only [settle, val_bind, if_pos hu]

lemma settle_val_done (v u : Fin n) (us : List (Fin n)) (I : Finset (Fin n)) (M : Mat n) (ms : List (Fin n))
    (hu : u ≠ v) {M' : Mat n} {ms' : List (Fin n)} (hg : (checked I u M ms).val = .done M' ms') :
    (settle v (u :: us) I M ms).val = (settle v us (insert u I) M' ms').val := by
  simp only [settle, if_neg hu, val_bind, hg]

lemma settle_rel (v : Fin n) :
    ∀ us I (M : Mat n) ms, M = mutateSeq ms B → ∀ M' ms', (settle v us I M ms).val = some (M', ms') →
      M' = mutateSeq ms' B := by
  intro us
  induction us with
  | nil =>
    intro I M ms h M' ms' hv
    rw [settle_val_nil] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv; exact h
  | cons u us ih =>
    intro I M ms h M' ms' hv
    by_cases hu : u = v
    · rw [settle_val_skip _ _ _ _ _ _ hu] at hv; exact ih I M ms h M' ms' hv
    have hrel := checked_rel I u h
    cases hg : (checked I u M ms).val with
    | done M1 ms1 =>
      rw [settle_val_done _ _ _ _ _ _ hu hg] at hv
      rw [hg] at hrel
      exact ih _ M1 ms1 hrel M' ms' hv
    | blocked M1 ms1 => simp [settle, if_neg hu, val_bind, hg] at hv
    | failed => simp [settle, if_neg hu, val_bind, hg] at hv

end
lemma retry_sound {B M : Mat n} {ms : List (Fin n)} (h : M = mutateSeq ms B) {v : Fin n}
    (hv : (retry M ms v).val = true) : ∃ (M' : Mat n) (ms' : List (Fin n)), M' = mutateSeq ms' B ∧ (UnitAlgo.checkC M').val = true := by
  cases hf : (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) with
  | none => simp only [retry, val_bind, hf, val_pure, Bool.false_eq_true] at hv
  | some p =>
    have hrel := checked_rel (Finset.univ.erase p) p h
    cases hg : (checked (Finset.univ.erase p) p M ms).val with
    | done M1 ms1 =>
      simp only [retry, val_bind, hf, hg] at hv
      rw [hg] at hrel
      exact ⟨M1, ms1, hrel, hv⟩
    | blocked M1 ms1 => simp only [retry, val_bind, hf, hg, val_pure, Bool.false_eq_true] at hv
    | failed => simp only [retry, val_bind, hf, hg, val_pure, Bool.false_eq_true] at hv

lemma extendC_sound {B : Mat n} {v : Fin n} (hv : (extendC B v).val = true) :
    ∃ (M : Mat n) (ms : List (Fin n)), M = mutateSeq ms B ∧ (UnitAlgo.checkC M).val = true := by
  cases hi : (settle v (List.finRange n) ∅ B []).val with
  | none => simp only [extendC, val_bind, hi, val_pure, Bool.false_eq_true] at hv
  | some p =>
    obtain ⟨M, ms⟩ := p
    have h := settle_rel v _ _ B [] rfl M ms hi
    have hrel := checked_rel (Finset.univ.erase v) v h
    cases hg : (checked (Finset.univ.erase v) v M ms).val with
    | done M1 ms1 =>
      simp only [extendC, val_bind, hi, hg] at hv
      rw [hg] at hrel
      exact ⟨M1, ms1, hrel, hv⟩
    | blocked M1 ms1 =>
      simp only [extendC, val_bind, hi, hg] at hv
      rw [hg] at hrel
      exact retry_sound hrel hv
    | failed => simp only [extendC, val_bind, hi, hg, val_pure, Bool.false_eq_true] at hv


end QuiverMutation.Plane.FreeGame
