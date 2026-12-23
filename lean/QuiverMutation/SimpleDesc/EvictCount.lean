import QuiverMutation.SimpleDesc.EvictTrace

/-!
# LEVICT: event and admission counts, and the counter-limited rule (`LEVICT-PROOF.md` §0.3 item 3, §8.3)

* `selCnt c F s = (evN, admN)`: the events (evictions) and the admission (`0` or `1`) of one selection step;
  `evCnt`, `stepEvCnt`, `loopEvCnt`, `descendEvCnt` sum them along `evLoop`, `stepEv`, `loopEv`, `descendEv`.
  Nothing in `EvictRule.lean` is changed.
* `descendEvLRun F U h₀ fuel Ne Na` is LEVICT with two **global counters**: before a selection step, if its events
  or its admission would exceed the remaining budgets `Ne`, `Na`, the call **rejects**. It returns the result and
  the counts of the committed selection steps; `descendEvL` is its result.

Main facts: `descendEvLRun_fit` (if the counts of LEVICT fit the budgets, the limited run is LEVICT, with the same
counts), `descendEvL_cnt_le` (every input: the counts never exceed the budgets).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-- **Counts of a selection step**: (events, admissions). -/
def selCnt (c : Ctx n) (F : EvFuel) (s : St n) : ℕ × ℕ := (evN c F s, admN c F s)

/-- Counts of the selection loop `evLoop c F k s`. -/
def evCnt (c : Ctx n) (F : EvFuel) : ℕ → St n → ℕ × ℕ
  | 0, _ => (0, 0)
  | k + 1, s =>
    selCnt c F s +
      match sel c F s with
      | .next s' => evCnt c F k s'
      | _ => (0, 0)

/-- **The selection loop with budgets** `Ne` (events) and `Na` (admissions): a selection step whose counts exceed
the remaining budgets is not made; the call rejects. Returns the outcome and the counts of the steps made. -/
def evLoopL (c : Ctx n) (F : EvFuel) : ℕ → ℕ → ℕ → St n → Ctx.CO n × (ℕ × ℕ)
  | 0, _, _, _ => (.oof, (0, 0))
  | k + 1, Ne, Na, s =>
    if Ne < evN c F s ∨ Na < admN c F s then (.rej, (0, 0))
    else
      match sel c F s with
      | .next s' => ((evLoopL c F k (Ne - evN c F s) (Na - admN c F s) s').1,
          selCnt c F s + (evLoopL c F k (Ne - evN c F s) (Na - admN c F s) s').2)
      | .stop W ε => (.ok W ε, selCnt c F s)
      | .rej => (.rej, selCnt c F s)
      | .oof => (.oof, selCnt c F s)

/-- The budgets suffice. -/
def Fits (m : ℕ × ℕ) (Ne Na : ℕ) : Prop := m.1 ≤ Ne ∧ m.2 ≤ Na

theorem evLoopL_fit (c : Ctx n) (F : EvFuel) : ∀ (k Ne Na : ℕ) (s : St n), Fits (evCnt c F k s) Ne Na →
    evLoopL c F k Ne Na s = (evLoop c F k s, evCnt c F k s)
  | 0, Ne, Na, s, _ => by simp [evLoopL, evLoop, evCnt]
  | k + 1, Ne, Na, s, h => by
    unfold Fits at h
    simp only [evCnt, selCnt] at h
    simp only [evLoopL, evLoop, evCnt]
    rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only [hs] at h ⊢
    · simp only [Prod.fst_add, Prod.snd_add] at h
      rw [if_neg (by omega), evLoopL_fit c F k _ _ s' ⟨by omega, by omega⟩]
    all_goals simp only [Prod.fst_add, Prod.snd_add, add_zero] at h; rw [if_neg (by omega)]; rfl

theorem evLoopL_le (c : Ctx n) (F : EvFuel) : ∀ (k Ne Na : ℕ) (s : St n),
    Fits (evLoopL c F k Ne Na s).2 Ne Na
  | 0, Ne, Na, s => by simp [evLoopL, Fits]
  | k + 1, Ne, Na, s => by
    unfold evLoopL
    split_ifs with h
    · simp [Fits]
    · rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only
      · have := evLoopL_le c F k (Ne - evN c F s) (Na - admN c F s) s'
        unfold Fits at this ⊢
        simp only [selCnt, Prod.fst_add, Prod.snd_add]
        omega
      all_goals unfold Fits selCnt; simp only; omega

theorem evLoopL_rej (c : Ctx n) (F : EvFuel) : ∀ (k Ne Na : ℕ) (s : St n), ¬ Fits (evCnt c F k s) Ne Na →
    (evLoopL c F k Ne Na s).1 = .rej
  | 0, Ne, Na, s, h => by simp [Fits, evCnt] at h
  | k + 1, Ne, Na, s, h => by
    unfold Fits at h
    simp only [evCnt, selCnt] at h
    unfold evLoopL
    split_ifs with hb
    · rfl
    · rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only [hs] at h ⊢
      · simp only [Prod.fst_add, Prod.snd_add] at h
        exact evLoopL_rej c F k _ _ s' (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩)
      all_goals simp only [Prod.fst_add, Prod.snd_add, add_zero] at h; omega

/-- The counts of a loop are the sum of the step counts along the selection states. -/
theorem evCnt_eq (c : Ctx n) (F : EvFuel) : ∀ (k : ℕ) (s : St n),
    evCnt c F k s = ∑ α ∈ range (min (admCnt c F k s + 1) k), selCnt c F (esqFrom c F s α)
  | 0, s => by simp [evCnt]
  | k + 1, s => by
    simp only [evCnt, admCnt]
    rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only
    · rw [evCnt_eq c F k s', show min (admCnt c F k s' + 1 + 1) (k + 1) = min (admCnt c F k s' + 1) k + 1 by omega,
        sum_range_succ', add_comm]
      congr 1
      exact sum_congr rfl fun α _ => by rw [esqFrom_succ' c F hs]
    all_goals simp [esqFrom]

/-! ### The outer loop -/

/-- Counts of an outer iteration: those of its call (`0` if it makes no call). -/
def stepEvCnt (F : EvFuel) (E : Mat n) (h : Vec n) : ℕ × ℕ :=
  match choosePair E h with
  | none => (0, 0)
  | some (x, y) =>
    if h x = h y then (0, 0)
    else
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then (0, 0)
      else evCnt c F F.adm St.init

/-- **One outer iteration with budgets.** -/
def stepEvL (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na : ℕ) : SO n × (ℕ × ℕ) :=
  match choosePair E h with
  | none => (.done, (0, 0))
  | some (x, y) =>
    if h x = h y then (.reject, (0, 0))
    else
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then
        if symA E x y = 1 then (.next (colOp y (ev y - ev x)), (0, 0))
        else if symA E x y = 2 then
          if h x - h x / (h y - h x) * (h y - h x) = 0 then (.reject, (0, 0))
          else (.next (pdivMat x y (h x / (h y - h x))), (0, 0))
        else (.reject, (0, 0))
      else
        ((callSO y (evLoopL c F F.adm Ne Na St.init).1), (evLoopL c F F.adm Ne Na St.init).2)

theorem stepEvL_fit (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na : ℕ) (hf : Fits (stepEvCnt F E h) Ne Na) :
    stepEvL F E h Ne Na = (stepEv F E h, stepEvCnt F E h) := by
  revert hf
  unfold stepEvL stepEvCnt stepEv
  rcases choosePair E h with _ | ⟨x, y⟩
  · intro _; rfl
  simp only
  split_ifs <;> intro hf <;> try rfl
  rw [evLoopL_fit _ F _ _ _ _ hf]; rfl

theorem stepEvL_le (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na : ℕ) : Fits (stepEvL F E h Ne Na).2 Ne Na := by
  unfold stepEvL
  rcases choosePair E h with _ | ⟨x, y⟩
  · simp [Fits]
  simp only
  split_ifs <;> try simp [Fits]
  exact evLoopL_le _ F _ _ _ _

theorem stepEvL_rej (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na : ℕ) (hf : ¬ Fits (stepEvCnt F E h) Ne Na) :
    (stepEvL F E h Ne Na).1 = .reject := by
  revert hf
  unfold stepEvL stepEvCnt
  rcases choosePair E h with _ | ⟨x, y⟩
  · intro hf; simp [Fits] at hf
  simp only
  split_ifs <;> intro hf <;>
    first
    | exact absurd ⟨Nat.zero_le _, Nat.zero_le _⟩ hf
    | (simp only; rw [evLoopL_rej _ F _ _ _ _ hf]; rfl)

/-- Counts of the outer loop. -/
def loopEvCnt (F : EvFuel) : ℕ → Mat n → Vec n → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | f + 1, E, h =>
    stepEvCnt F E h +
      match stepEv F E h with
      | .next M => loopEvCnt F f (Mᵀ * E * M) (h ᵥ* M)
      | _ => (0, 0)

/-- **The outer loop with global budgets.** -/
def loopEvL (F : EvFuel) : ℕ → Mat n → Vec n → ℕ → ℕ → Res n × (ℕ × ℕ)
  | 0, _, _, _, _ => (.outOfFuel, (0, 0))
  | f + 1, E, h, Ne, Na =>
    match stepEvL F E h Ne Na with
    | (.done, m) => (.ok E h, m)
    | (.reject, m) => (.rejected, m)
    | (.next M, m) => ((loopEvL F f (Mᵀ * E * M) (h ᵥ* M) (Ne - m.1) (Na - m.2)).1,
        m + (loopEvL F f (Mᵀ * E * M) (h ᵥ* M) (Ne - m.1) (Na - m.2)).2)
    | (.oof, m) => (.outOfFuel, m)

theorem loopEvL_fit (F : EvFuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Ne Na : ℕ),
    Fits (loopEvCnt F f E h) Ne Na → loopEvL F f E h Ne Na = (loopEv F f E h, loopEvCnt F f E h)
  | 0, E, h, Ne, Na, _ => by simp [loopEvL, loopEv, loopEvCnt]
  | f + 1, E, h, Ne, Na, hf => by
    have hf' : Fits (stepEvCnt F E h + match stepEv F E h with
      | .next M => loopEvCnt F f (Mᵀ * E * M) (h ᵥ* M)
      | _ => (0, 0)) Ne Na := hf
    have hs : Fits (stepEvCnt F E h) Ne Na := by
      unfold Fits at hf' ⊢; simp only [Prod.fst_add, Prod.snd_add] at hf'; omega
    simp only [loopEvL, loopEv, loopEvCnt]
    rw [stepEvL_fit F E h Ne Na hs]
    rcases hst : stepEv F E h with _ | _ | M | _ <;> simp only
    · simp
    · simp
    · rw [hst] at hf'
      rw [loopEvL_fit F f _ _ _ _ (by
        unfold Fits at hf' ⊢; simp only [Prod.fst_add, Prod.snd_add] at hf'; omega)]
    · simp

theorem loopEvL_le (F : EvFuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Ne Na : ℕ),
    Fits (loopEvL F f E h Ne Na).2 Ne Na
  | 0, E, h, Ne, Na => by simp [loopEvL, Fits]
  | f + 1, E, h, Ne, Na => by
    have hs := stepEvL_le F E h Ne Na
    simp only [loopEvL]
    rcases hst : stepEvL F E h Ne Na with ⟨_ | _ | M | _, m⟩ <;> rw [hst] at hs <;> simp only <;> try exact hs
    have := loopEvL_le F f (Mᵀ * E * M) (h ᵥ* M) (Ne - m.1) (Na - m.2)
    unfold Fits at hs this ⊢
    simp only [Prod.fst_add, Prod.snd_add] at hs ⊢
    omega

/-- **Counts of LEVICT**: (number of events, number of admissions) of the run `descendEv F U h₀ fuel`. -/
def descendEvCnt (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : ℕ × ℕ :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then (0, 0)
  else loopEvCnt F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)

/-- **LEVICT with global event/admission counters** `Ne`, `Na` (`LEVICT-PROOF.md` §8.3): the result and the
counts of the committed selection steps. -/
def descendEvLRun (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) : Res n × (ℕ × ℕ) :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then (.rejected, (0, 0))
  else loopEvL F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) Ne Na

/-- The result of LEVICT with global counters. -/
def descendEvL (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) : Res n := (descendEvLRun F U h₀ fuel Ne Na).1

/-- **The limited run**: if the counts of LEVICT fit the budgets, the limited run is LEVICT (same result, same
counts). -/
theorem descendEvLRun_fit {F : EvFuel} {U : Mat n} {h₀ : Vec n} {fuel Ne Na : ℕ}
    (h : Fits (descendEvCnt F U h₀ fuel) Ne Na) :
    descendEvLRun F U h₀ fuel Ne Na = (descendEv F U h₀ fuel, descendEvCnt F U h₀ fuel) := by
  unfold descendEvLRun descendEvCnt descendEv at *
  split_ifs at h ⊢
  · rfl
  · exact loopEvL_fit F fuel _ _ _ _ h

/-- **Every input**: the counters of the limited run never exceed the budgets. -/
theorem descendEvL_cnt_le (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) :
    (descendEvLRun F U h₀ fuel Ne Na).2.1 ≤ Ne ∧ (descendEvLRun F U h₀ fuel Ne Na).2.2 ≤ Na := by
  unfold descendEvLRun
  split_ifs
  · simp
  · exact loopEvL_le F fuel _ _ _ _

end QuiverMutation.SimpleDesc.Evict
