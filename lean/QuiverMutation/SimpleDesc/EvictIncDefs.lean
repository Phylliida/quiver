import QuiverMutation.SimpleDesc.EvictCount

/-!
# LEVICT: incidences of large continuing folds, and the incidence-limited rule (`LEVICT-PROOF.md` §7, §8.3)

**Large folds** (`LEVICT-PROOF.md` §7). At an admission whose sort (step 5) is an affine fold (`L > 0`, some
positive pairing on the component `C`), let `o = c.node1 C d` be PHASE's mark-1 node, `F = C ∖ {o}`, and
`w = G_FF⁻¹ p_F` (`Affine.gsolve`, exactly as in PHASE's `fvec`). The squared coordinate norm is
`cnorm = Σ_{l∈F} p_l w_l = p_Fᵀ G_FF⁻¹ p_F`; for the standard models of §6 with affine node `o` this is `‖λ‖₂²`
(`λ = Σ_F w_l α_l` satisfies `λ·α_l = p_l` on `F`). The fold is **large** if `cnorm > 256·|C|·L²` (`IsLarge`),
with `p` the pairings just after the entrant's firing, and **continuing** if the height check after the fold
continues. We count large continuing folds on components of **every** affine type (the note classifies only
`Ã`, `D̃`; counting more only strengthens the bound).

* `incN c F s`: `|C|` if the selection step from `s` makes a large continuing fold on `C`, else `0`;
* `selCnt3 = (events, admissions, incidences)` and its sums `evCnt3`, `stepEvCnt3`, `loopEvCnt3`, `descendEvCnt3`;
  `descendEvInc F U h₀ fuel` is the incidence sum `I` of the run `descendEv F U h₀ fuel`;
* `descendEvL3Run F U h₀ fuel Ne Na Ni`: LEVICT with three global counters (events, admissions, incidences); a
  selection step whose counts exceed a remaining budget is not made and the call rejects;
* `descendEvL3Run_fit`, `descendEvL3_cnt_le` (every input: all counters stay within their budgets).
Nothing in `EvictRule.lean` is changed.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-- **The squared coordinate norm** `p_Fᵀ G_FF⁻¹ p_F` of the pairings `p = c.p W` on the deleted block
`F = C ∖ {node1}`. -/
def cnorm (c : Ctx n) (C : Finset (Fin n)) (d W : Vec n) : ℚ :=
  let F := c.delList C d
  let k := F.length
  let w := Affine.gsolve k (fun a b => (c.G (F.get a) (F.get b) : ℚ)) (fun a => (c.p W (F.get a) : ℚ))
  ∑ a : Fin k, (c.p W (F.get a) : ℚ) * w a

/-- **Large**: `‖λ‖₂² > 256 m L²` (`m = |C|`, `L` the level). -/
def IsLarge (c : Ctx n) (C : Finset (Fin n)) (d W : Vec n) : Prop :=
  256 * (C.card : ℚ) * ((c.lev C d W : ℤ) : ℚ) ^ 2 < cnorm c C d W

instance (c : Ctx n) (C : Finset (Fin n)) (d W : Vec n) : Decidable (IsLarge c C d W) := by
  unfold IsLarge; infer_instance

/-- The height check continues. -/
def isContB : HC → Bool
  | .cont => true
  | _ => false

/-- **The incidence of a sort** of the component `C` (growth vector `b`) from `W`: `|C|` if it is a large fold
whose height check continues, else `0`. -/
def foldInc (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) : ℕ :=
  if (∀ l ∈ C, gb c.G b l = 0) ∧ ¬ (∀ l ∈ C, c.p W l ≤ 0) ∧ 0 < c.lev C (Ctx.marks C b) W ∧
      IsLarge c C (Ctx.marks C b) W then
    match c.corrLoop C F.corr (W + c.foldT C (Ctx.marks C b) W) with
    | some W' => if isContB (hcheck c.H (c.ht W')) = true then C.card else 0
    | none => 0
  else 0

/-- **The incidence of the selection step** from `s`: `|C|` if its sort is a large continuing fold on `C`. -/
def incN (c : Ctx n) (F : EvFuel) (s : St n) : ℕ :=
  if ∀ j, c.inS j → c.p s.W j ≤ 0 then 0
  else
    match prune c F (entOf c s) F.prune s.A with
    | .ok A b _ =>
      if isContB (hcheck c.H (c.ht (c.fire s.W (entOf c s)))) = true then
        foldInc c F (Phase.comp c.G (insert (entOf c s) A) (entOf c s)) b (c.fire s.W (entOf c s))
      else 0
    | .oof => 0

/-- **Counts of a selection step**: (events, admissions, incidences). -/
def selCnt3 (c : Ctx n) (F : EvFuel) (s : St n) : ℕ × ℕ × ℕ := (evN c F s, admN c F s, incN c F s)

/-- Counts of the selection loop `evLoop c F k s`. -/
def evCnt3 (c : Ctx n) (F : EvFuel) : ℕ → St n → ℕ × ℕ × ℕ
  | 0, _ => (0, 0, 0)
  | k + 1, s =>
    selCnt3 c F s +
      match sel c F s with
      | .next s' => evCnt3 c F k s'
      | _ => (0, 0, 0)

/-- The budgets suffice. -/
def Fits3 (m : ℕ × ℕ × ℕ) (Ne Na Ni : ℕ) : Prop := m.1 ≤ Ne ∧ m.2.1 ≤ Na ∧ m.2.2 ≤ Ni

instance (m : ℕ × ℕ × ℕ) (Ne Na Ni : ℕ) : Decidable (Fits3 m Ne Na Ni) := by unfold Fits3; infer_instance

/-- **The selection loop with budgets** `Ne` (events), `Na` (admissions), `Ni` (incidences). -/
def evLoopL3 (c : Ctx n) (F : EvFuel) : ℕ → ℕ → ℕ → ℕ → St n → Ctx.CO n × (ℕ × ℕ × ℕ)
  | 0, _, _, _, _ => (.oof, (0, 0, 0))
  | k + 1, Ne, Na, Ni, s =>
    if Fits3 (selCnt3 c F s) Ne Na Ni then
      match sel c F s with
      | .next s' => ((evLoopL3 c F k (Ne - evN c F s) (Na - admN c F s) (Ni - incN c F s) s').1,
          selCnt3 c F s + (evLoopL3 c F k (Ne - evN c F s) (Na - admN c F s) (Ni - incN c F s) s').2)
      | .stop W ε => (.ok W ε, selCnt3 c F s)
      | .rej => (.rej, selCnt3 c F s)
      | .oof => (.oof, selCnt3 c F s)
    else (.rej, (0, 0, 0))

lemma fits3_add {a b : ℕ × ℕ × ℕ} {Ne Na Ni : ℕ} :
    Fits3 (a + b) Ne Na Ni ↔ Fits3 a Ne Na Ni ∧ Fits3 b (Ne - a.1) (Na - a.2.1) (Ni - a.2.2) := by
  unfold Fits3; simp only [Prod.fst_add, Prod.snd_add]; omega

theorem evLoopL3_fit (c : Ctx n) (F : EvFuel) : ∀ (k Ne Na Ni : ℕ) (s : St n), Fits3 (evCnt3 c F k s) Ne Na Ni →
    evLoopL3 c F k Ne Na Ni s = (evLoop c F k s, evCnt3 c F k s)
  | 0, Ne, Na, Ni, s, _ => by simp [evLoopL3, evLoop, evCnt3]
  | k + 1, Ne, Na, Ni, s, h => by
    simp only [evCnt3] at h
    rw [fits3_add] at h
    simp only [evLoopL3, evLoop, evCnt3]
    rw [if_pos h.1]
    have h2 := h.2
    simp only [selCnt3] at h2
    rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only [hs] at h2 ⊢
    · rw [evLoopL3_fit c F k _ _ _ s' h2]
    all_goals simp

theorem evLoopL3_le (c : Ctx n) (F : EvFuel) : ∀ (k Ne Na Ni : ℕ) (s : St n),
    Fits3 (evLoopL3 c F k Ne Na Ni s).2 Ne Na Ni
  | 0, Ne, Na, Ni, s => by simp [evLoopL3, Fits3]
  | k + 1, Ne, Na, Ni, s => by
    unfold evLoopL3
    split_ifs with h
    · rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only
      · exact fits3_add.2 ⟨h, evLoopL3_le c F k _ _ _ s'⟩
      all_goals exact h
    · simp [Fits3]

theorem evLoopL3_rej (c : Ctx n) (F : EvFuel) : ∀ (k Ne Na Ni : ℕ) (s : St n), ¬ Fits3 (evCnt3 c F k s) Ne Na Ni →
    (evLoopL3 c F k Ne Na Ni s).1 = .rej
  | 0, Ne, Na, Ni, s, h => by simp [Fits3, evCnt3] at h
  | k + 1, Ne, Na, Ni, s, h => by
    simp only [evCnt3] at h
    rw [fits3_add] at h
    unfold evLoopL3
    split_ifs with hb
    · rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only [hs] at h ⊢
      · exact evLoopL3_rej c F k _ _ _ s' fun h2 => h ⟨hb, by simpa [selCnt3] using h2⟩
      all_goals exact absurd ⟨hb, by simp [Fits3]⟩ h
    · rfl

/-- The first two counts are those of LEVICT3. -/
theorem evCnt3_fst (c : Ctx n) (F : EvFuel) : ∀ (k : ℕ) (s : St n),
    ((evCnt3 c F k s).1, (evCnt3 c F k s).2.1) = evCnt c F k s
  | 0, s => by simp [evCnt3, evCnt]
  | k + 1, s => by
    have ih := fun s' => evCnt3_fst c F k s'
    simp only [evCnt3, evCnt]
    rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only
    · rw [← ih s']; simp [selCnt3, selCnt]
    all_goals simp [selCnt3, selCnt]

/-- The counts of a loop are the sum of the step counts along the selection states. -/
theorem evCnt3_eq (c : Ctx n) (F : EvFuel) : ∀ (k : ℕ) (s : St n),
    evCnt3 c F k s = ∑ α ∈ range (min (admCnt c F k s + 1) k), selCnt3 c F (esqFrom c F s α)
  | 0, s => by simp [evCnt3]
  | k + 1, s => by
    simp only [evCnt3, admCnt]
    rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only
    · rw [evCnt3_eq c F k s', show min (admCnt c F k s' + 1 + 1) (k + 1) = min (admCnt c F k s' + 1) k + 1 by omega,
        sum_range_succ', add_comm]
      congr 1
      exact sum_congr rfl fun α _ => by rw [esqFrom_succ' c F hs]
    all_goals simp [esqFrom]

/-! ### The outer loop -/

/-- Counts of an outer iteration: those of its call (`0` if it makes no call). -/
def stepEvCnt3 (F : EvFuel) (E : Mat n) (h : Vec n) : ℕ × ℕ × ℕ :=
  match choosePair E h with
  | none => (0, 0, 0)
  | some (x, y) =>
    if h x = h y then (0, 0, 0)
    else
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then (0, 0, 0)
      else evCnt3 c F F.adm St.init

/-- **One outer iteration with three budgets.** -/
def stepEvL3 (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ) : SO n × (ℕ × ℕ × ℕ) :=
  match choosePair E h with
  | none => (.done, (0, 0, 0))
  | some (x, y) =>
    if h x = h y then (.reject, (0, 0, 0))
    else
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then
        if symA E x y = 1 then (.next (colOp y (ev y - ev x)), (0, 0, 0))
        else if symA E x y = 2 then
          if h x - h x / (h y - h x) * (h y - h x) = 0 then (.reject, (0, 0, 0))
          else (.next (pdivMat x y (h x / (h y - h x))), (0, 0, 0))
        else (.reject, (0, 0, 0))
      else
        ((callSO y (evLoopL3 c F F.adm Ne Na Ni St.init).1), (evLoopL3 c F F.adm Ne Na Ni St.init).2)

theorem stepEvL3_fit (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ)
    (hf : Fits3 (stepEvCnt3 F E h) Ne Na Ni) :
    stepEvL3 F E h Ne Na Ni = (stepEv F E h, stepEvCnt3 F E h) := by
  revert hf
  unfold stepEvL3 stepEvCnt3 stepEv
  rcases choosePair E h with _ | ⟨x, y⟩
  · intro _; rfl
  simp only
  split_ifs <;> intro hf <;> try rfl
  rw [evLoopL3_fit _ F _ _ _ _ _ hf]; rfl

theorem stepEvL3_le (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ) :
    Fits3 (stepEvL3 F E h Ne Na Ni).2 Ne Na Ni := by
  unfold stepEvL3
  rcases choosePair E h with _ | ⟨x, y⟩
  · simp [Fits3]
  simp only
  split_ifs <;> try simp [Fits3]
  exact evLoopL3_le _ F _ _ _ _ _

/-- Counts of the outer loop. -/
def loopEvCnt3 (F : EvFuel) : ℕ → Mat n → Vec n → ℕ × ℕ × ℕ
  | 0, _, _ => (0, 0, 0)
  | f + 1, E, h =>
    stepEvCnt3 F E h +
      match stepEv F E h with
      | .next M => loopEvCnt3 F f (Mᵀ * E * M) (h ᵥ* M)
      | _ => (0, 0, 0)

/-- **The outer loop with three global budgets.** -/
def loopEvL3 (F : EvFuel) : ℕ → Mat n → Vec n → ℕ → ℕ → ℕ → Res n × (ℕ × ℕ × ℕ)
  | 0, _, _, _, _, _ => (.outOfFuel, (0, 0, 0))
  | f + 1, E, h, Ne, Na, Ni =>
    match stepEvL3 F E h Ne Na Ni with
    | (.done, m) => (.ok E h, m)
    | (.reject, m) => (.rejected, m)
    | (.next M, m) => ((loopEvL3 F f (Mᵀ * E * M) (h ᵥ* M) (Ne - m.1) (Na - m.2.1) (Ni - m.2.2)).1,
        m + (loopEvL3 F f (Mᵀ * E * M) (h ᵥ* M) (Ne - m.1) (Na - m.2.1) (Ni - m.2.2)).2)
    | (.oof, m) => (.outOfFuel, m)

theorem loopEvL3_fit (F : EvFuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ),
    Fits3 (loopEvCnt3 F f E h) Ne Na Ni → loopEvL3 F f E h Ne Na Ni = (loopEv F f E h, loopEvCnt3 F f E h)
  | 0, E, h, Ne, Na, Ni, _ => by simp [loopEvL3, loopEv, loopEvCnt3]
  | f + 1, E, h, Ne, Na, Ni, hf => by
    simp only [loopEvCnt3] at hf
    rw [fits3_add] at hf
    simp only [loopEvL3, loopEv, loopEvCnt3]
    rw [stepEvL3_fit F E h Ne Na Ni hf.1]
    rcases hst : stepEv F E h with _ | _ | M | _ <;> simp only
    · simp
    · simp
    · rw [hst] at hf
      rw [loopEvL3_fit F f _ _ _ _ _ hf.2]
    · simp

theorem loopEvL3_le (F : EvFuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ),
    Fits3 (loopEvL3 F f E h Ne Na Ni).2 Ne Na Ni
  | 0, E, h, Ne, Na, Ni => by simp [loopEvL3, Fits3]
  | f + 1, E, h, Ne, Na, Ni => by
    have hs := stepEvL3_le F E h Ne Na Ni
    simp only [loopEvL3]
    rcases hst : stepEvL3 F E h Ne Na Ni with ⟨_ | _ | M | _, m⟩ <;> rw [hst] at hs <;> simp only <;> try exact hs
    exact fits3_add.2 ⟨hs, loopEvL3_le F f _ _ _ _ _⟩

theorem loopEvCnt3_fst (F : EvFuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n),
    ((loopEvCnt3 F f E h).1, (loopEvCnt3 F f E h).2.1) = loopEvCnt F f E h
  | 0, E, h => by simp [loopEvCnt3, loopEvCnt]
  | f + 1, E, h => by
    have hstep : ((stepEvCnt3 F E h).1, (stepEvCnt3 F E h).2.1) = stepEvCnt F E h := by
      unfold stepEvCnt3 stepEvCnt
      rcases choosePair E h with _ | ⟨x, y⟩
      · rfl
      simp only
      split_ifs <;> try rfl
      exact evCnt3_fst _ F _ _
    simp only [loopEvCnt3, loopEvCnt, ← hstep]
    rcases stepEv F E h with _ | _ | M | _ <;> simp only
    all_goals first
      | (rw [← loopEvCnt3_fst F f]; ext <;> simp)
      | (ext <;> simp)

/-- **Counts of LEVICT** (events, admissions, incidences) of the run `descendEv F U h₀ fuel`. -/
def descendEvCnt3 (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : ℕ × ℕ × ℕ :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then (0, 0, 0)
  else loopEvCnt3 F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)

/-- **The incidence sum** `I = Σ |J_σ|` over the large continuing folds `σ` of the run `descendEv F U h₀ fuel`. -/
def descendEvInc (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : ℕ := (descendEvCnt3 F U h₀ fuel).2.2

theorem descendEvCnt3_fst (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) :
    ((descendEvCnt3 F U h₀ fuel).1, (descendEvCnt3 F U h₀ fuel).2.1) = descendEvCnt F U h₀ fuel := by
  unfold descendEvCnt3 descendEvCnt
  split_ifs
  · rfl
  · exact loopEvCnt3_fst F fuel _ _

/-- **LEVICT with global event/admission/incidence counters** `Ne`, `Na`, `Ni` (`LEVICT-PROOF.md` §8.3): the result
and the counts of the committed selection steps. -/
def descendEvL3Run (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) : Res n × (ℕ × ℕ × ℕ) :=
  if (List.finRange n).any fun j => decide (h₀ j = 0) then (.rejected, (0, 0, 0))
  else loopEvL3 F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) Ne Na Ni

/-- The result of LEVICT with three global counters. -/
def descendEvL3 (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) : Res n :=
  (descendEvL3Run F U h₀ fuel Ne Na Ni).1

/-- **The limited run**: if the counts of LEVICT fit the budgets, the limited run is LEVICT (same result, same
counts). -/
theorem descendEvL3Run_fit {F : EvFuel} {U : Mat n} {h₀ : Vec n} {fuel Ne Na Ni : ℕ}
    (h : Fits3 (descendEvCnt3 F U h₀ fuel) Ne Na Ni) :
    descendEvL3Run F U h₀ fuel Ne Na Ni = (descendEv F U h₀ fuel, descendEvCnt3 F U h₀ fuel) := by
  unfold descendEvL3Run descendEvCnt3 descendEv at *
  split_ifs at h ⊢
  · rfl
  · exact loopEvL3_fit F fuel _ _ _ _ _ h

/-- **Every input**: the three counters of the limited run never exceed their budgets. -/
theorem descendEvL3_cnt_le (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    (descendEvL3Run F U h₀ fuel Ne Na Ni).2.1 ≤ Ne ∧ (descendEvL3Run F U h₀ fuel Ne Na Ni).2.2.1 ≤ Na ∧
      (descendEvL3Run F U h₀ fuel Ne Na Ni).2.2.2 ≤ Ni := by
  unfold descendEvL3Run
  split_ifs
  · simp
  · exact loopEvL3_le F fuel _ _ _ _ _

end QuiverMutation.SimpleDesc.Evict
