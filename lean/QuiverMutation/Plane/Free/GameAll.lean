import QuiverMutation.Plane.Free.GameRounds
/-! Lift the optimized arithmetic implementation through all insertions and the
optional retry. All invocations, including rejections, pay their own setup. -/
namespace QuiverMutation.Plane.Free.Game
open UnitAlgo Costed FreeGame
variable {n : ℕ}
lemma try_le (H : Finset (Fin n)) (d : Fin n) (M : Mat n) (ms : List (Fin n)) :
    (tryGame H d M ms).cost ≤ billFast n := (try_spec ..).2
lemma try_val (H : Finset (Fin n)) (d : Fin n) (M : Mat n) (ms : List (Fin n)) :
    (tryGame H d M ms).val = (checked H d M ms).val := (try_spec ..).1

def insertions (v : Fin n) :
    List (Fin n) → Finset (Fin n) → Mat n → List (Fin n) → Costed (Option (Mat n × List (Fin n)))
  | [], _, M, ms => pure (some (M, ms))
  | u :: us, I, M, ms => tick 1 >>= fun _ =>
    if u = v then insertions v us I M ms else
    tryGame I u M ms >>= fun g =>
    match g with
    | .done M' ms' => insertions v us (insert u I) M' ms'
    | _ => pure none

def retryFast (M : Mat n) (ms : List (Fin n)) (v : Fin n) : Costed Bool :=
  tick (2 * n) >>= fun _ =>
  match (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) with
  | none => pure false
  | some p => tryGame (Finset.univ.erase p) p M ms >>= fun g =>
    match g with
    | .done M' _ => UnitAlgo.checkC M'
    | _ => pure false

/-- **The extension for a choice of `v`.** -/
def extension (B : Mat n) (v : Fin n) : Costed Bool :=
  insertions v (List.finRange n) ∅ B [] >>= fun r =>
  match r with
  | none => pure false
  | some (M, ms) => tryGame (Finset.univ.erase v) v M ms >>= fun g =>
    match g with
    | .done M' _ => UnitAlgo.checkC M'
    | .blocked M' ms' => retryFast M' ms' v
    | .failed => pure false
def sumBill (n : ℕ) := (n+2)*billFast n + 3*n + cCheck n

lemma cost_settle_le (v : Fin n) :
    ∀ us (I : Finset (Fin n)) (M : Mat n) ms,
      (insertions v us I M ms).cost ≤ us.length * (billFast n + 1) := by
  intro us
  induction us with
  | nil => intro I M ms; simp [insertions]
  | cons u us ih =>
    intro I M ms
    have hX : billFast n + 1 + us.length * (billFast n + 1) =
        (us.length + 1) * (billFast n + 1) := by
      ring
    simp only [insertions, List.length_cons, cost_bind, cost_tick]
    split_ifs
    · have := ih I M ms; nlinarith
    · simp only [cost_bind]
      have h1 := try_le I u M ms
      split
      · rename_i M' ms' _
        have := ih (insert u I) M' ms'; omega
      · simp only [cost_pure]; omega

lemma cost_retry_le (M : Mat n) (ms : List (Fin n)) (v : Fin n) :
    (retryFast M ms v).cost ≤ 2 * n + billFast n + cCheck n := by
  simp only [retryFast, cost_bind, cost_tick]
  split
  · simp only [cost_pure]; omega
  · rename_i p _
    simp only [cost_bind]
    have h1 := try_le (Finset.univ.erase p) p M ms
    split
    · rw [UnitAlgo.cost_checkC]; omega
    · simp only [cost_pure]; omega

lemma cost_extendC_le (B : Mat n) (v : Fin n) : (extension B v).cost ≤ sumBill n := by
  have h0 := cost_settle_le v (List.finRange n) ∅ B []
  rw [List.length_finRange] at h0
  have hX : n * (billFast n + 1) + billFast n + billFast n =
      (n + 2) * (billFast n) + n := by ring
  unfold sumBill
  simp only [extension, cost_bind]
  split
  · simp only [cost_pure]; omega
  · rename_i M ms _
    simp only [cost_bind]
    have h1 := try_le (Finset.univ.erase v) v M ms
    split
    · rw [UnitAlgo.cost_checkC]; omega
    · rename_i M' ms' _
      have := cost_retry_le M' ms' v; omega
    · simp only [cost_pure]; omega



lemma insertions_val (v : Fin n) (L : List (Fin n)) (I : Finset (Fin n)) (M : Mat n) (ms) :
    (insertions v L I M ms).val = (settle v L I M ms).val := by
  induction L generalizing I M ms with
  | nil => rfl
  | cons i L ih =>
    simp only [insertions,settle,val_bind];split
    · exact ih ..
    rw [val_bind,val_bind,try_val];cases (checked I i M ms).val <;> first | exact ih .. | rfl
lemma retry_val (M : Mat n) (ms) (v) : (retryFast M ms v).val = (retry M ms v).val := by
  simp only [retryFast,retry,val_bind];cases (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) with
  | none => rfl
  | some p => rw [val_bind,val_bind,try_val];rfl
lemma extension_val (M : Mat n) (v) : (extension M v).val = (extendC M v).val := by
  rw [extension,extendC,val_bind,val_bind,insertions_val]
  cases (settle v (List.finRange n) ∅ M []).val with
  | none => rfl
  | some q =>
    obtain ⟨N,l⟩ := q
    rw [val_bind,val_bind,try_val]
    cases (checked (Finset.univ.erase v) v N l).val <;> first | exact retry_val .. | rfl

def run (B : Mat n) (v : Fin n) : Costed Bool := do
  tick (node n)
  if guardOK B then extension B v else pure false
lemma run_eq (B : Mat n) (v : Fin n) : (run B v).val = (oneGameC B v).val := by
  rw [run,val_bind,one_val];split <;> simp_all [extension_val]
lemma run_bound (B : Mat n) (v : Fin n) : (run B v).cost ≤ node n + sumBill n := by
  rw [run,cost_bind,cost_tick];apply Nat.add_le_add_left;split
  · exact cost_extendC_le B v
  exact Nat.zero_le _
end QuiverMutation.Plane.Free.Game
