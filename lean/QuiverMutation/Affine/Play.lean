import QuiverMutation.AccelReduce
import QuiverMutation.Affine.Family

/-!
# Legal plays of `y` against a set of nodes, for a general pairing matrix

States are raw `Γ : Fin n → Vec n`; pairings are `posR A Γ y σ = bil A (Γ y) (Γ σ)` and firing is
`fireAt A Γ y σ` (`AccelReduce.lean`). Everything here is stated for a general pairing matrix `A`; the
hypotheses on the vectors of `S` are collected in `Frame`.

* `TPosR`, `Flag` (a T-position or a nonpositive height), `val_tposC_raw`, `flagC`/`val_flagC`.
* `Reach P Γ Γ'`: `Γ'` is reached from `Γ` by a play firing positive nodes of `P`, each from a
  non-T-position (the play condition of `AffSpec`). `Reach.trans`, `Reach.mono`.
* **`flag_fire`**: at a positive firing of a node of `S`, a flagged state stays flagged (the pairings of the
  other nodes of `S` do not decrease, the height decreases).
* `simP_reach`: the simulated play (`simP`) is a legal play, ending at a T-position or exhausting
  `P` when it reports completion; `simP_complete`: with enough fuel it completes.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ}

lemma bil_sub_smul_l (x v z : Vec n) (c : ℤ) : bil A (x - c • v) z = bil A x z - c * bil A v z := by
  unfold bil; rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]

lemma ev_sub_smul (x v : Vec n) (c : ℤ) : ev φ (x - c • v) = ev φ x - c * ev φ v := by
  rw [sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring

variable (φ)

/-- T-positions of raw states. -/
def TPosR (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Prop :=
  (∀ σ ∈ S, posR A Γ y σ ≤ 0) ∨
    ∃ σ ∈ S, 0 < posR A Γ y σ ∧ ev φ (Γ y) ≤ (posR A Γ y σ : ℝ) * ev φ (Γ σ)

/-- Flagged: a T-position or a nonpositive height. -/
def Flag (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Prop :=
  TPosR A φ S y Γ ∨ ev φ (Γ y) ≤ 0

/-- The end of a play inside `P`: a T-position, or no node of `P` positive. -/
def EndP (S P : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Prop :=
  TPosR A φ S y Γ ∨ ∀ σ ∈ P, posR A Γ y σ ≤ 0

variable {φ}

lemma val_tposC_raw (O : Oracle φ) (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) :
    (tposC O A S y Γ).val = true ↔ TPosR A φ S y Γ := by
  unfold tposC
  simp only [Costed.val_bind]
  by_cases hall : ∀ σ ∈ S, posR A Γ y σ ≤ 0
  · rw [if_pos hall]; simp only [Costed.val_pure, true_iff]; exact Or.inl hall
  · rw [if_neg hall, val_anyC, List.any_eq_true]
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Costed.val_bind,
      Costed.val_pure, O.lin_spec, ne_eq, sign_eq_neg_iff', not_lt, ev_sub', ev_smul, sub_nonneg]
    unfold TPosR
    constructor
    · rintro ⟨σ, ⟨h1, h2⟩, h3⟩; exact Or.inr ⟨σ, h1, h2, h3⟩
    · rintro (h | ⟨σ, h1, h2, h3⟩)
      · exact absurd h hall
      · exact ⟨σ, ⟨h1, h2⟩, h3⟩

/-- The flag test: the T-test and one sign query for the height. -/
def flagC (O : RawO n) (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Costed Bool := do
  let t ← tposC O A S y Γ
  let s ← O.lin (Γ y)
  pure (t || decide (s ≠ SignType.pos))

lemma val_flagC (O : Oracle φ) (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) :
    (flagC A O S y Γ).val = true ↔ Flag A φ S y Γ := by
  unfold flagC Flag
  simp only [Costed.val_bind, Costed.val_pure, Bool.or_eq_true, decide_eq_true_eq,
    val_tposC_raw, O.lin_spec, ne_eq, sign_eq_pos_iff', not_lt]

/-! ### Legal plays -/

variable (φ) in
/-- A legal play inside `P`: positive firings of nodes of `P`, each from a non-T-position. -/
inductive Reach (S : Finset (Fin n)) (y : Fin n) (P : Finset (Fin n)) :
    (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | refl (Γ : Fin n → Vec n) : Reach S y P Γ Γ
  | step {Γ Γ' : Fin n → Vec n} (σ : Fin n) : ¬ TPosR A φ S y Γ → σ ∈ P → 0 < posR A Γ y σ →
      Reach S y P (fireAt A Γ y σ) Γ' → Reach S y P Γ Γ'

variable {S P : Finset (Fin n)} {y : Fin n}

lemma Reach.trans {Γ₁ Γ₂ Γ₃ : Fin n → Vec n} (h₁ : Reach A φ S y P Γ₁ Γ₂)
    (h₂ : Reach A φ S y P Γ₂ Γ₃) : Reach A φ S y P Γ₁ Γ₃ := by
  induction h₁ with
  | refl => exact h₂
  | step σ hT hσ hp _ ih => exact .step σ hT hσ hp (ih h₂)

lemma Reach.mono {P' : Finset (Fin n)} (hPP : P ⊆ P') {Γ Γ' : Fin n → Vec n}
    (h : Reach A φ S y P Γ Γ') : Reach A φ S y P' Γ Γ' := by
  induction h with
  | refl => exact .refl _
  | step σ hT hσ hp _ ih => exact .step σ hT (hPP hσ) hp ih

lemma Reach.single {Γ : Fin n → Vec n} {σ : Fin n} (hT : ¬ TPosR A φ S y Γ) (hσ : σ ∈ P)
    (hp : 0 < posR A Γ y σ) : Reach A φ S y P Γ (fireAt A Γ y σ) :=
  .step σ hT hσ hp (.refl _)

/-! ### The frame and the monotonicity of the flag -/

variable (φ) in
/-- Hypotheses on the vectors of `S` (all satisfied by valid states with `S` pairwise nonpositive). -/
structure Frame (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Prop where
  yS : y ∉ S
  symm : ∀ σ ∈ S, ∀ τ ∈ S, bil A (Γ σ) (Γ τ) = bil A (Γ τ) (Γ σ)
  diag : ∀ σ ∈ S, bil A (Γ σ) (Γ σ) = 2
  off : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil A (Γ σ) (Γ τ) ≤ 0
  hpos : ∀ σ ∈ S, 0 < ev φ (Γ σ)

lemma fireAt_ne {Γ : Fin n → Vec n} {σ τ : Fin n} (h : τ ≠ y) : fireAt A Γ y σ τ = Γ τ := by
  simp [fireAt, Function.update_of_ne h]

lemma fireAt_self (Γ : Fin n → Vec n) (σ : Fin n) :
    fireAt A Γ y σ y = Γ y - posR A Γ y σ • Γ σ := by simp [fireAt]

lemma Frame.fire {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (σ : Fin n) :
    Frame A φ S y (fireAt A Γ y σ) := by
  have hne : ∀ τ ∈ S, τ ≠ y := fun τ hτ h => hF.yS (h ▸ hτ)
  refine ⟨hF.yS, fun a ha b hb => ?_, fun a ha => ?_, fun a ha b hb hab => ?_, fun a ha => ?_⟩
  · rw [fireAt_ne A (hne a ha), fireAt_ne A (hne b hb)]; exact hF.symm a ha b hb
  · rw [fireAt_ne A (hne a ha)]; exact hF.diag a ha
  · rw [fireAt_ne A (hne a ha), fireAt_ne A (hne b hb)]; exact hF.off a ha b hb hab
  · rw [fireAt_ne A (hne a ha)]; exact hF.hpos a ha

lemma posR_fireAt {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) {σ τ : Fin n} (hσ : σ ∈ S)
    (hτ : τ ∈ S) :
    posR A (fireAt A Γ y σ) y τ = posR A Γ y τ - posR A Γ y σ * bil A (Γ σ) (Γ τ) := by
  have hτy : τ ≠ y := fun h => hF.yS (h ▸ hτ)
  unfold posR
  rw [fireAt_self, fireAt_ne A hτy, bil_sub_smul_l]; rfl

lemma ev_fireAt (Γ : Fin n → Vec n) (σ : Fin n) :
    ev φ (fireAt A Γ y σ y) = ev φ (Γ y) - posR A Γ y σ * ev φ (Γ σ) := by
  rw [fireAt_self, ev_sub_smul]

/-- **The flag persists along positive firings.** -/
theorem flag_fire {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) {σ : Fin n} (hσ : σ ∈ S)
    (hp : 0 < posR A Γ y σ) (hfl : Flag A φ S y Γ) : Flag A φ S y (fireAt A Γ y σ) := by
  have hhσ := hF.hpos σ hσ
  have hpR : (0 : ℝ) < posR A Γ y σ := by exact_mod_cast hp
  have hev := ev_fireAt (φ := φ) A Γ σ (y := y)
  have hdec : ev φ (fireAt A Γ y σ y) < ev φ (Γ y) := by rw [hev]; nlinarith
  rcases hfl with (hall | ⟨τ, hτ, hτp, hle⟩) | hh
  · exact absurd (hall σ hσ) (not_le.2 hp)
  · by_cases hτσ : τ = σ
    · subst hτσ
      right; rw [hev]; linarith
    · left; right
      have hoff := hF.off σ hσ τ hτ (Ne.symm hτσ)
      have hτ' : posR A Γ y τ ≤ posR A (fireAt A Γ y σ) y τ := by
        rw [posR_fireAt A hF hσ hτ]; nlinarith
      refine ⟨τ, hτ, lt_of_lt_of_le hτp hτ', ?_⟩
      have h1 : (posR A Γ y τ : ℝ) ≤ posR A (fireAt A Γ y σ) y τ := by exact_mod_cast hτ'
      have hτy : τ ≠ y := fun h => hF.yS (h ▸ hτ)
      rw [fireAt_ne A hτy]
      have := hF.hpos τ hτ
      nlinarith
  · right; linarith

/-! ### The simulated block -/

/-- Simulation of a play inside `P`: fire the least positive node of `P` until none is left or a
T-position is met. Returns the state and whether it finished within the fuel. -/
def simP (O : RawO n) (S P : Finset (Fin n)) (y : Fin n) :
    ℕ → (Fin n → Vec n) → Costed ((Fin n → Vec n) × Bool)
  | 0, Γ => pure (Γ, false)
  | f + 1, Γ => do
    let t ← tposC O A S y Γ
    if t then pure (Γ, true)
    else match selC A P y Γ with
      | none => pure (Γ, true)
      | some σ => do
        tick (2 * n * n * n)
        simP O S P y f (fireAt A Γ y σ)

lemma selC_some' {T : Finset (Fin n)} {Γ : Fin n → Vec n} {σ : Fin n}
    (h : selC A T y Γ = some σ) : σ ∈ T ∧ 0 < posR A Γ y σ := by
  have := List.find?_some h
  simpa using this

lemma selC_none' {T : Finset (Fin n)} {Γ : Fin n → Vec n}
    (h : selC A T y Γ = none) : ∀ σ ∈ T, posR A Γ y σ ≤ 0 := by
  intro σ hσ
  have := List.find?_eq_none.1 h σ (List.mem_finRange σ)
  simp only [decide_eq_true_eq, not_and, not_lt] at this
  exact this hσ

/-- **The simulated block is a legal play**; when it reports completion it ends at a T-position or
exhausts `P`. -/
theorem simP_reach (O : Oracle φ) :
    ∀ (f : ℕ) (Γ : Fin n → Vec n), Reach A φ S y P Γ (simP A O S P y f Γ).val.1 ∧
      ((simP A O S P y f Γ).val.2 = true → EndP A φ S P y (simP A O S P y f Γ).val.1) := by
  intro f
  induction f with
  | zero => intro Γ; exact ⟨.refl _, fun h => by simp [simP] at h⟩
  | succ f ih =>
    intro Γ
    by_cases hT : TPosR A φ S y Γ
    · have ht : (tposC O A S y Γ).val = true := (val_tposC_raw A O S y Γ).2 hT
      have hv : (simP A O S P y (f + 1) Γ).val = (Γ, true) := by
        simp [simP, Costed.val_bind, ht]
      rw [hv]; exact ⟨.refl _, fun _ => Or.inl hT⟩
    · have ht : (tposC O A S y Γ).val = false := by
        rcases h : (tposC O.toRawO A S y Γ).val with _ | _
        · rfl
        · exact absurd ((val_tposC_raw A O S y Γ).1 h) hT
      rcases hs : selC A P y Γ with _ | σ
      · have hv : (simP A O S P y (f + 1) Γ).val = (Γ, true) := by
          simp [simP, Costed.val_bind, ht, hs]
        rw [hv]; exact ⟨.refl _, fun _ => Or.inr (selC_none' A hs)⟩
      · obtain ⟨hσ, hp⟩ := selC_some' A hs
        have hv : (simP A O S P y (f + 1) Γ).val = (simP A O S P y f (fireAt A Γ y σ)).val := by
          simp [simP, Costed.val_bind, ht, hs]
        rw [hv]
        obtain ⟨h1, h2⟩ := ih (fireAt A Γ y σ)
        exact ⟨.step σ hT hσ hp h1, h2⟩

/-- **With enough fuel the simulated block completes**: if every fired height is at least `hmin > 0` and
the height is below `f · hmin`. -/
theorem simP_complete (O : Oracle φ) {hmin : ℝ} (hm : 0 < hmin) (hPS : P ⊆ S) :
    ∀ (f : ℕ) (Γ : Fin n → Vec n), Frame A φ S y Γ → (∀ σ ∈ P, hmin ≤ ev φ (Γ σ)) →
      0 < ev φ (Γ y) → ev φ (Γ y) < f * hmin → (simP A O S P y f Γ).val.2 = true := by
  intro f
  induction f with
  | zero => intro Γ _ _ h0 h1; simp at h1; linarith
  | succ f ih =>
    intro Γ hF hmle h0 h1
    by_cases hT : TPosR A φ S y Γ
    · have ht : (tposC O A S y Γ).val = true := (val_tposC_raw A O S y Γ).2 hT
      simp [simP, Costed.val_bind, ht]
    · have ht : (tposC O A S y Γ).val = false := by
        rcases h : (tposC O.toRawO A S y Γ).val with _ | _
        · rfl
        · exact absurd ((val_tposC_raw A O S y Γ).1 h) hT
      rcases hs : selC A P y Γ with _ | σ
      · simp [simP, Costed.val_bind, ht, hs]
      · obtain ⟨hσ, hp⟩ := selC_some' A hs
        have hv : (simP A O S P y (f + 1) Γ).val = (simP A O S P y f (fireAt A Γ y σ)).val := by
          simp [simP, Costed.val_bind, ht, hs]
        rw [hv]
        have hσS := hPS hσ
        have hlt : (posR A Γ y σ : ℝ) * ev φ (Γ σ) < ev φ (Γ y) := by
          by_contra hc; push Not at hc
          exact hT (Or.inr ⟨σ, hσS, hp, hc⟩)
        have hge : hmin ≤ (posR A Γ y σ : ℝ) * ev φ (Γ σ) := by
          have h1' : (1 : ℝ) ≤ posR A Γ y σ := by exact_mod_cast hp
          have := hmle σ hσ
          nlinarith
        have hev := ev_fireAt (φ := φ) A Γ σ (y := y)
        refine ih _ (hF.fire A σ) (fun τ hτ => ?_) (by rw [hev]; linarith) (by rw [hev]; push_cast at h1; linarith)
        have hτy : τ ≠ y := fun h => hF.yS (h ▸ hPS hτ)
        rw [fireAt_ne A hτy]; exact hmle τ hτ

end Affine

end QuiverMutation
