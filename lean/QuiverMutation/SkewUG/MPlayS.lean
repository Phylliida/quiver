import QuiverMutation.SkewUG.RootTestB
import QuiverMutation.AccelImpl

/-!
# Plays of `y` against a set of roots, symmetrizable (SKEWAFF2)

The state layer of the symmetrizable affine macro (template: `Affine/Play.lean`). States are tuples
`Γ : Fin n → Vec n`; the pairing form is a symmetric integer matrix `G` (the Gram matrix `D·A` of a
symmetrizable GCM in applications). Positions are **coroot pairings**
`posS Γ y σ = ⟨(Γ σ)^∨, Γ y⟩ = 2 (Γ σ, Γ y) / (Γ σ, Γ σ)` (`copG`), exact on the frames considered
(`FrameS.dvd`: `(u, u) ∣ 2 (u, z)` for every `z`, true for real roots, `IsRR.len`). Firing `σ` replaces
`Γ y` by `s_{Γ σ}(Γ y) = Γ y − ⟨(Γ σ)^∨, Γ y⟩ Γ σ` (`fireAtS`).

* `TPosS`, `FlagS` (a T-position or a nonpositive height), `EndPS`, legal plays `ReachS`;
* `FrameS`: the hypotheses on the vectors of `S` (a symmetrizable GCM of coroot pairings with positive
  heights); `posS_fireAtS` (positions move by the GCM), **`flag_fireS`** (the flag persists along positive
  firings, so bisection along a positive play is sound);
* the costed tests `tposCS`, `flagCS` with an exact oracle (`val_tposCS`, `val_flagCS`).
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} (G : Mat n)

/-- The coroot pairing `⟨u^∨, x⟩ = 2 (u, x) / (u, u)`. -/
def copG (u x : Vec n) : ℤ := 2 * bil G u x / bil G u u

/-- The position of `σ` in the reduction of `y`: `⟨(Γ σ)^∨, Γ y⟩`. -/
def posS (Γ : Fin n → Vec n) (y σ : Fin n) : ℤ := copG G (Γ σ) (Γ y)

/-- Firing `y` at `σ`: `Γ y ↦ s_{Γ σ} (Γ y)`. -/
def fireAtS (Γ : Fin n → Vec n) (y σ : Fin n) : Fin n → Vec n :=
  Function.update Γ y (Γ y - posS G Γ y σ • Γ σ)

variable (φ : Fin n → ℝ)

/-- T-positions. -/
def TPosS (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Prop :=
  (∀ σ ∈ S, posS G Γ y σ ≤ 0) ∨
    ∃ σ ∈ S, 0 < posS G Γ y σ ∧ ev φ (Γ y) ≤ (posS G Γ y σ : ℝ) * ev φ (Γ σ)

/-- Flagged: a T-position or a nonpositive height. -/
def FlagS (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Prop :=
  TPosS G φ S y Γ ∨ ev φ (Γ y) ≤ 0

/-- The end of a play inside `P`: a T-position, or no node of `P` positive. -/
def EndPS (S P : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Prop :=
  TPosS G φ S y Γ ∨ ∀ σ ∈ P, posS G Γ y σ ≤ 0

/-- A legal play inside `P`: positive firings of nodes of `P`, each from a non-T-position. -/
inductive ReachS (S : Finset (Fin n)) (y : Fin n) (P : Finset (Fin n)) :
    (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | refl (Γ : Fin n → Vec n) : ReachS S y P Γ Γ
  | step {Γ Γ' : Fin n → Vec n} (σ : Fin n) : ¬ TPosS G φ S y Γ → σ ∈ P → 0 < posS G Γ y σ →
      ReachS S y P (fireAtS G Γ y σ) Γ' → ReachS S y P Γ Γ'

/-- Hypotheses on the vectors of `S`. -/
structure FrameS (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Prop where
  yS : y ∉ S
  symm : ∀ x z : Vec n, bil G x z = bil G z x
  npos : ∀ σ ∈ S, 0 < bil G (Γ σ) (Γ σ)
  dvd : ∀ σ ∈ S, ∀ z : Vec n, bil G (Γ σ) (Γ σ) ∣ 2 * bil G (Γ σ) z
  off : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil G (Γ σ) (Γ τ) ≤ 0
  hpos : ∀ σ ∈ S, 0 < ev φ (Γ σ)

variable {G φ} {S P : Finset (Fin n)} {y : Fin n}

lemma ReachS.trans {Γ₁ Γ₂ Γ₃ : Fin n → Vec n} (h₁ : ReachS G φ S y P Γ₁ Γ₂)
    (h₂ : ReachS G φ S y P Γ₂ Γ₃) : ReachS G φ S y P Γ₁ Γ₃ := by
  induction h₁ with
  | refl => exact h₂
  | step σ hT hσ hp _ ih => exact .step σ hT hσ hp (ih h₂)

lemma ReachS.mono {P' : Finset (Fin n)} (hPP : P ⊆ P') {Γ Γ' : Fin n → Vec n}
    (h : ReachS G φ S y P Γ Γ') : ReachS G φ S y P' Γ Γ' := by
  induction h with
  | refl => exact .refl _
  | step σ hT hσ hp _ ih => exact .step σ hT (hPP hσ) hp ih

lemma ReachS.single {Γ : Fin n → Vec n} {σ : Fin n} (hT : ¬ TPosS G φ S y Γ) (hσ : σ ∈ P)
    (hp : 0 < posS G Γ y σ) : ReachS G φ S y P Γ (fireAtS G Γ y σ) :=
  .step σ hT hσ hp (.refl _)

/-! ### Coroot pairings -/

lemma bil_sub_smul_r (u x v : Vec n) (c : ℤ) : bil G u (x - c • v) = bil G u x - c * bil G u v := by
  unfold bil; rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

lemma copG_sub {u : Vec n} (hd : ∀ z, bil G u u ∣ 2 * bil G u z) (x v : Vec n) (c : ℤ) :
    copG G u (x - c • v) = copG G u x - c * copG G u v := by
  unfold copG
  rw [bil_sub_smul_r, mul_sub, show 2 * (c * bil G u v) = c * (2 * bil G u v) by ring]
  rw [Int.sub_ediv_of_dvd _ (Dvd.dvd.mul_left (hd v) c), Int.mul_ediv_assoc _ (hd v)]

lemma copG_self {u : Vec n} (hu : 0 < bil G u u) : copG G u u = 2 := by
  unfold copG; rw [Int.mul_ediv_cancel _ hu.ne']

lemma copG_nonpos {u x : Vec n} (hu : 0 < bil G u u) (h : bil G u x ≤ 0) : copG G u x ≤ 0 := by
  unfold copG
  exact Int.ediv_nonpos_of_nonpos_of_neg (by omega) hu |>.trans le_rfl

lemma copG_pos_iff {u x : Vec n} (hu : 0 < bil G u u) : 0 < copG G u x → 0 < bil G u x := by
  intro h
  by_contra hc
  exact absurd h (not_lt.2 (copG_nonpos hu (not_lt.1 hc)))

lemma fireAtS_ne {Γ : Fin n → Vec n} {σ τ : Fin n} (h : τ ≠ y) : fireAtS G Γ y σ τ = Γ τ := by
  simp [fireAtS, Function.update_of_ne h]

lemma fireAtS_self (Γ : Fin n → Vec n) (σ : Fin n) :
    fireAtS G Γ y σ y = Γ y - posS G Γ y σ • Γ σ := by simp [fireAtS]

lemma FrameS.fire {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (σ : Fin n) :
    FrameS G φ S y (fireAtS G Γ y σ) := by
  have hne : ∀ τ ∈ S, τ ≠ y := fun τ hτ h => hF.yS (h ▸ hτ)
  refine ⟨hF.yS, hF.symm, fun a ha => ?_, fun a ha => ?_, fun a ha b hb hab => ?_, fun a ha => ?_⟩
  · rw [fireAtS_ne (hne a ha)]; exact hF.npos a ha
  · rw [fireAtS_ne (hne a ha)]; exact hF.dvd a ha
  · rw [fireAtS_ne (hne a ha), fireAtS_ne (hne b hb)]; exact hF.off a ha b hb hab
  · rw [fireAtS_ne (hne a ha)]; exact hF.hpos a ha

lemma posS_fireAtS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) {σ τ : Fin n} (hτ : τ ∈ S) :
    posS G (fireAtS G Γ y σ) y τ = posS G Γ y τ - posS G Γ y σ * copG G (Γ τ) (Γ σ) := by
  have hτy : τ ≠ y := fun h => hF.yS (h ▸ hτ)
  unfold posS
  rw [fireAtS_self, fireAtS_ne hτy, copG_sub (hF.dvd τ hτ)]
  rfl

lemma ev_fireAtS (Γ : Fin n → Vec n) (σ : Fin n) :
    ev φ (fireAtS G Γ y σ y) = ev φ (Γ y) - posS G Γ y σ * ev φ (Γ σ) := by
  rw [fireAtS_self, sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring

lemma copG_off {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) {σ τ : Fin n} (hσ : σ ∈ S) (hτ : τ ∈ S)
    (hne : σ ≠ τ) : copG G (Γ σ) (Γ τ) ≤ 0 := copG_nonpos (hF.npos σ hσ) (hF.off σ hσ τ hτ hne)

/-- **The flag persists along positive firings.** -/
theorem flag_fireS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) {σ : Fin n} (hσ : σ ∈ S)
    (hp : 0 < posS G Γ y σ) (hfl : FlagS G φ S y Γ) : FlagS G φ S y (fireAtS G Γ y σ) := by
  have hhσ := hF.hpos σ hσ
  have hpR : (0 : ℝ) < posS G Γ y σ := by exact_mod_cast hp
  have hev := ev_fireAtS (G := G) (φ := φ) (y := y) Γ σ
  have hdrop : ev φ (fireAtS G Γ y σ y) < ev φ (Γ y) := by rw [hev]; nlinarith
  rcases hfl with (hall | ⟨τ, hτ, hτp, hτev⟩) | hle
  · exact absurd (hall σ hσ) (not_le.2 hp)
  · by_cases hστ : σ = τ
    · subst hστ
      right; rw [hev]; linarith
    · left; right
      refine ⟨τ, hτ, ?_, ?_⟩
      · rw [posS_fireAtS hF hτ]
        have := copG_off hF hτ hσ (Ne.symm hστ)
        nlinarith
      · have hτy : τ ≠ y := fun h => hF.yS (h ▸ hτ)
        rw [fireAtS_ne hτy, posS_fireAtS hF hτ]
        have hc := copG_off hF hτ hσ (Ne.symm hστ)
        have hcR : (copG G (Γ τ) (Γ σ) : ℝ) ≤ 0 := by exact_mod_cast hc
        have hτpos := hF.hpos τ hτ
        have hprod : (posS G Γ y σ : ℝ) * copG G (Γ τ) (Γ σ) * ev φ (Γ τ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpR.le hcR) hτpos.le
        push_cast
        nlinarith
  · right; linarith

/-! ### Costed tests -/

variable (G) in
/-- The T-position test. -/
def tposCS (O : RawO n) (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Costed Bool := do
  tick (4 * n * n * n)
  if ∀ σ ∈ S, posS G Γ y σ ≤ 0 then pure true
  else anyC ((List.finRange n).filter fun σ => decide (σ ∈ S ∧ 0 < posS G Γ y σ)) fun σ => do
    let s ← O.lin (posS G Γ y σ • Γ σ - Γ y)
    tick (2 * n)
    pure (decide (s ≠ SignType.neg))

lemma ev_sub'' (v w : Vec n) : ev φ (v - w) = ev φ v - ev φ w := by
  rw [sub_eq_add_neg, ev_add, ev_neg]; ring

lemma val_tposCS (O : Oracle φ) (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) :
    (tposCS G O S y Γ).val = true ↔ TPosS G φ S y Γ := by
  unfold tposCS
  simp only [Costed.val_bind]
  by_cases hall : ∀ σ ∈ S, posS G Γ y σ ≤ 0
  · rw [if_pos hall]; simp only [Costed.val_pure, true_iff]; exact Or.inl hall
  · rw [if_neg hall, val_anyC, List.any_eq_true]
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Costed.val_bind,
      Costed.val_pure, O.lin_spec, ne_eq, sign_eq_neg_iff', not_lt, ev_sub'', ev_smul, sub_nonneg]
    unfold TPosS
    constructor
    · rintro ⟨σ, ⟨h1, h2⟩, h3⟩; exact Or.inr ⟨σ, h1, h2, h3⟩
    · rintro (h | ⟨σ, h1, h2, h3⟩)
      · exact absurd h hall
      · exact ⟨σ, ⟨h1, h2⟩, h3⟩

variable (G) in
/-- The flag test: the T-test and one sign query for the height. -/
def flagCS (O : RawO n) (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Costed Bool := do
  let t ← tposCS G O S y Γ
  let s ← O.lin (Γ y)
  pure (t || decide (s ≠ SignType.pos))

lemma val_flagCS (O : Oracle φ) (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) :
    (flagCS G O S y Γ).val = true ↔ FlagS G φ S y Γ := by
  unfold flagCS FlagS
  simp only [Costed.val_bind, Costed.val_pure, Bool.or_eq_true, decide_eq_true_eq,
    val_tposCS, O.lin_spec, ne_eq, sign_eq_pos_iff', not_lt]

end SkewUG

end QuiverMutation
