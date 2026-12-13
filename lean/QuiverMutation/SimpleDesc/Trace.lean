import QuiverMutation.SimpleDesc.Mono

/-!
# SDESC: runs, large steps, stretches (§4)

`SDESC-PROOF.md` Lemmas 4.1, 4.2. A `Run` is a finite sequence of successful steps. We count:

* large steps (some bin changes) by the potential `Φ = Σ bins` (`Run.card_large_le`);
* target changes inside runs of small steps by the injection `τ ↦ (#large steps before τ, target τ)` (Lemma 4.2(b),
  `Run.no_return`);
* small steps by stretch starts times a stretch-length bound `B` (`Run.length_le`).

`run_of_loop`: if the loop runs out of fuel `N`, there is a run of length `N`.
-/

namespace QuiverMutation.SimpleDesc

open Matrix Finset

variable {n : ℕ} {κ : Cfg}

/-- A run of `L` successful steps from a state with unit diagonal and positive heights. -/
structure Run (κ : Cfg) (E : ℕ → Mat n) (h : ℕ → Vec n) (M : ℕ → Mat n) (L : ℕ) : Prop where
  stp : ∀ τ < L, step κ (E τ) (h τ) = .next (M τ)
  hE : ∀ τ < L, E (τ + 1) = (M τ)ᵀ * E τ * M τ
  hh : ∀ τ < L, h (τ + 1) = h τ ᵥ* M τ
  diag0 : UnitDiag (E 0)
  pos0 : ∀ j, 0 < h 0 j

/-- The step `τ` changes no bin. -/
def Small (h : ℕ → Vec n) (τ : ℕ) : Prop := ∀ s, bin (h (τ + 1) s) = bin (h τ s)

/-- The target of the pair chosen at time `τ`. -/
def tgt (E : ℕ → Mat n) (h : ℕ → Vec n) (τ : ℕ) : Option (Fin n) :=
  (choosePair (E τ) (h τ)).map Prod.snd

/-- The bin potential `Φ = Σ_s bin h_s`. -/
def Phi (v : Vec n) : ℕ := ∑ s, bin (v s)

namespace Run

variable {E : ℕ → Mat n} {h : ℕ → Vec n} {M : ℕ → Mat n} {L : ℕ} (R : Run κ E h M L)
include R

lemma inv (τ : ℕ) (hτ : τ ≤ L) : UnitDiag (E τ) ∧ ∀ j, 0 < h τ j := by
  induction τ with
  | zero => exact ⟨R.diag0, R.pos0⟩
  | succ τ ih =>
    obtain ⟨hd, hp⟩ := ih (by omega)
    refine ⟨?_, ?_⟩
    · rw [R.hE τ (by omega)]; exact diag_step hd (R.stp τ (by omega))
    · rw [R.hh τ (by omega)]; exact heights_step hp (R.stp τ (by omega))

lemma pair (τ : ℕ) (hτ : τ < L) : ∃ x y, choosePair (E τ) (h τ) = some (x, y) := by
  have := R.stp τ hτ
  rcases hc : choosePair (E τ) (h τ) with _ | ⟨x, y⟩
  · simp [step, hc] at this
  · exact ⟨x, y, rfl⟩

lemma heights {τ : ℕ} (hτ : τ < L) {x y : Fin n} (hc : choosePair (E τ) (h τ) = some (x, y)) :
    (∀ s, h (τ + 1) s ≤ h τ s) ∧ h (τ + 1) y < h τ y := by
  obtain ⟨hd, hp⟩ := R.inv τ hτ.le
  rw [R.hh τ hτ]; exact heights_le hd hp hc (R.stp τ hτ)

/-- Facts of a small step: only the target column changes, its height drops, and `4 h_x < H`. -/
lemma small_facts {τ : ℕ} (hτ : τ < L) (hs : Small h τ) {x y : Fin n}
    (hc : choosePair (E τ) (h τ) = some (x, y)) :
    (∀ c, c ≠ y → h (τ + 1) c = h τ c) ∧
      (∀ c c', c ≠ y → c' ≠ y → symA (E (τ + 1)) c c' = symA (E τ) c c') ∧
      h (τ + 1) y < h τ y ∧ 4 * h τ x < h τ y := by
  obtain ⟨hd, hp⟩ := R.inv τ hτ.le
  have st := R.stp τ hτ
  have hb := hs y
  rw [R.hh τ hτ] at hb
  obtain ⟨hM, -, h4⟩ := small_step hd hp hc st hb
  have hab := hx_le_hbeta (κ := κ) hd hp hc
  have ha1 := one_le_a (κ := κ) hd hp hc
  have hpx := hp x
  refine ⟨fun c hcy => ?_, fun c c' hcy hcy' => ?_, (R.heights hτ hc).2, by nlinarith⟩
  · rw [R.hh τ hτ, vecMul_col, hM, col_colOp, if_neg hcy, dot_ev]
  · rw [R.hE τ hτ, symA_congr, hM, col_colOp, col_colOp, if_neg hcy, if_neg hcy', pr_ev_ev]

/-! ### Large steps -/

lemma phi_step {τ : ℕ} (hτ : τ < L) :
    Phi (h (τ + 1)) ≤ Phi (h τ) ∧ (¬ Small h τ → Phi (h (τ + 1)) < Phi (h τ)) := by
  obtain ⟨x, y, hc⟩ := R.pair τ hτ
  have hle := (R.heights hτ hc).1
  have hmono : ∀ s, bin (h (τ + 1) s) ≤ bin (h τ s) := fun s => bin_mono (hle s)
  refine ⟨Finset.sum_le_sum fun s _ => hmono s, fun hs => ?_⟩
  simp only [Small, not_forall] at hs
  obtain ⟨s, hs⟩ := hs
  exact Finset.sum_lt_sum (fun s _ => hmono s) ⟨s, Finset.mem_univ _, lt_of_le_of_ne (hmono s) hs⟩

open Classical in
/-- **Lemma 4.1(a).** The number of large steps is at most `Φ(h₀)`. -/
lemma card_large_le : ((range L).filter fun τ => ¬ Small h τ).card ≤ Phi (h 0) := by
  have key : ∀ τ ≤ L, ((range τ).filter fun τ => ¬ Small h τ).card + Phi (h τ) ≤ Phi (h 0) := by
    intro τ hτ
    induction τ with
    | zero => simp
    | succ τ ih =>
      have ih := ih (by omega)
      obtain ⟨hp1, hp2⟩ := R.phi_step (τ := τ) (by omega)
      rw [range_add_one, filter_insert]
      by_cases hs : Small h τ
      · rw [if_neg (by simpa using hs)]; omega
      · rw [if_pos hs, card_insert_of_notMem (by simp)]; have := hp2 hs; omega
  have := key L le_rfl; omega

/-! ### Lemma 4.2 -/

/-- After a small step with target `y`, every chosen pair has taller height `≥ h' y`, and `≥ h y` unless it
involves `y`. -/
lemma factA {τ : ℕ} (hτ : τ + 1 < L) (hs : Small h τ) {x y x' y' : Fin n}
    (hc : choosePair (E τ) (h τ) = some (x, y)) (hc' : choosePair (E (τ + 1)) (h (τ + 1)) = some (x', y')) :
    h (τ + 1) y ≤ h (τ + 1) y' ∧ (y ≠ x' → y ≠ y' → h τ y ≤ h (τ + 1) y') := by
  obtain ⟨hcol, hsym, hdrop, -⟩ := R.small_facts (by omega) hs hc
  obtain ⟨hpos', hord', -⟩ := choosePair_spec hc'
  have part2 : y ≠ x' → y ≠ y' → h τ y ≤ h (τ + 1) y' := by
    intro h1 h2
    have hmem : (x', y') ∈ cands (E τ) (h τ) := by
      rw [mem_cands, ← hsym x' y' (Ne.symm h1) (Ne.symm h2), ← hcol x' (Ne.symm h1), ← hcol y' (Ne.symm h2)]
      exact ⟨hpos', hord'⟩
    rw [hcol y' (Ne.symm h2)]
    exact ((choosePair_spec hc).2.2 x' y' hmem).1
  refine ⟨?_, part2⟩
  by_cases h2 : y = y'
  · rw [h2]
  · by_cases h1 : y = x'
    · subst h1; rcases hord' with h3 | h3 <;> omega
    · have := part2 h1 h2; omega

/-- Bins are constant along small steps. -/
lemma bin_const {τ τ' : ℕ} (hsm : ∀ ρ, τ ≤ ρ → ρ < τ' → Small h ρ) :
    ∀ σ, τ ≤ σ → σ ≤ τ' → ∀ c, bin (h σ c) = bin (h τ c) := by
  intro σ h1 h2 c
  induction σ, h1 using Nat.le_induction with
  | base => rfl
  | succ σ hσ ih => rw [hsm σ hσ (by omega) c, ih (by omega)]

/-- **Lemma 4.2(b).** Inside a block of small steps, a column that stops being the target is never the target
again. -/
lemma no_return {τ τ' : ℕ} (hτ' : τ' < L) (hlt : τ < τ') (hsm : ∀ ρ, τ ≤ ρ → ρ ≤ τ' → Small h ρ)
    {x y : Fin n} (hc : choosePair (E τ) (h τ) = some (x, y)) (hne : tgt E h (τ + 1) ≠ some y) :
    tgt E h τ' ≠ some y := by
  set bn : Fin n → ℕ := fun c => bin (h τ c) with hbn
  have hbc := R.bin_const (τ := τ) (τ' := τ' + 1) (fun ρ h1 h2 => hsm ρ h1 (by omega))
  -- Claim 1: target bins do not decrease
  have claim1 : ∀ σ, τ ≤ σ → σ ≤ τ' → ∀ x₁ y₁, choosePair (E σ) (h σ) = some (x₁, y₁) → bn y ≤ bn y₁ := by
    intro σ h1 h2
    induction σ, h1 using Nat.le_induction with
    | base => intro x₁ y₁ h; rw [hc] at h; cases h; exact le_rfl
    | succ σ hσ ih =>
      intro x₁ y₁ h
      obtain ⟨x₀, y₀, h0⟩ := R.pair σ (by omega)
      have i1 := ih (by omega) x₀ y₀ h0
      have i2 := (R.factA (by omega) (hsm σ hσ (by omega)) h0 h).1
      have i3 := bin_mono i2
      rw [hbc (σ + 1) (by omega) (by omega), hbc (σ + 1) (by omega) (by omega)] at i3
      exact le_trans i1 i3
  -- Claim 3: at `τ + 1`, `y` pairs nonpositively with all lower columns
  obtain ⟨x', y', hc'⟩ := R.pair (τ + 1) (by omega)
  have hy'y : y' ≠ y := by
    intro e; apply hne; simp [tgt, hc', e]
  have claim3 : ∀ c, h (τ + 1) c < h (τ + 1) y → symA (E (τ + 1)) c y ≤ 0 := by
    intro c hcy
    by_contra hp; push_neg at hp
    have hmem : (c, y) ∈ cands (E (τ + 1)) (h (τ + 1)) := mem_cands.2 ⟨hp, Or.inl hcy⟩
    have hmin := ((choosePair_spec hc').2.2 c y hmem).1
    obtain ⟨-, hdrop, -⟩ := (R.small_facts (by omega) (hsm τ le_rfl hlt.le) hc).2
    by_cases hx' : y = x'
    · subst hx'
      have hord := (choosePair_spec hc').2.1
      have heq : h (τ + 1) y = h (τ + 1) y' := by rcases hord with h3 | h3 <;> omega
      have hrej := eq_height_reject (κ := κ) (R.inv (τ + 1) (by omega)).2 hc' heq
      rw [R.stp (τ + 1) (by omega)] at hrej
      exact absurd hrej (by simp)
    · have := (R.factA (by omega) (hsm τ le_rfl hlt.le) hc hc').2 hx' (Ne.symm hy'y)
      omega
  intro htg
  have hex : ∃ ρ, τ < ρ ∧ ρ ≤ τ' ∧ tgt E h ρ = some y := ⟨τ', hlt, le_rfl, htg⟩
  classical
  set ρ₀ := Nat.find hex with hρ₀
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ σ, τ < σ → σ < ρ₀ → tgt E h σ ≠ some y := fun σ a b c => Nat.find_min hex b ⟨a, by omega, c⟩
  have hρne : ρ₀ ≠ τ + 1 := fun e => hne (e ▸ h3)
  -- Claim 2: columns `y` and those of lower bin are unchanged from `τ + 1` to `ρ₀`
  let low : Fin n → Prop := fun c => c = y ∨ bn c < bn y
  have claim2 : ∀ σ, τ + 1 ≤ σ → σ ≤ ρ₀ → (∀ c, low c → h σ c = h (τ + 1) c) ∧
      ∀ c c', low c → low c' → symA (E σ) c c' = symA (E (τ + 1)) c c' := by
    intro σ hs1 hs2
    induction σ, hs1 using Nat.le_induction with
    | base => exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    | succ σ hσ ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      obtain ⟨x₁, y₁, hc₁⟩ := R.pair σ (by omega)
      have hy₁ : y₁ ≠ y := by
        intro e; apply hmin σ (by omega) (by omega); simp [tgt, hc₁, e]
      have hb₁ := claim1 σ (by omega) (by omega) x₁ y₁ hc₁
      have hnot : ∀ c, low c → c ≠ y₁ := by
        rintro c (rfl | hc) rfl
        · exact hy₁ rfl
        · omega
      obtain ⟨f1, f2, -, -⟩ := R.small_facts (by omega) (hsm σ (by omega) (by omega)) hc₁
      exact ⟨fun c hc => by rw [f1 c (hnot c hc), ih1 c hc],
        fun c c' hc hc' => by rw [f2 c c' (hnot c hc) (hnot c' hc'), ih2 c c' hc hc']⟩
  obtain ⟨x₀, y₀, hc₀⟩ := R.pair ρ₀ (by omega)
  have hy₀ : y₀ = y := by
    have : (some (x₀, y₀)).map Prod.snd = some y := by rw [← hc₀]; exact h3
    simpa using this
  subst hy₀
  obtain ⟨-, -, -, h4⟩ := R.small_facts (by omega) (hsm ρ₀ (by omega) h2) hc₀
  have hpρ := (R.inv ρ₀ (by omega)).2
  have hpx₀ := hpρ x₀
  have hbl : bin (h ρ₀ x₀) < bin (h ρ₀ y₀) := bin_lt_of_two_le (hpρ x₀) (by omega)
  rw [hbc ρ₀ (by omega) (by omega), hbc ρ₀ (by omega) (by omega)] at hbl
  obtain ⟨c1, c2⟩ := claim2 ρ₀ (by omega) le_rfl
  have hlx : low x₀ := Or.inr hbl
  have hly : low y₀ := Or.inl rfl
  have hR := (choosePair_spec hc₀).1
  rw [c2 x₀ y₀ hlx hly] at hR
  have hlt' : h (τ + 1) x₀ < h (τ + 1) y₀ := by
    by_contra hge; push_neg at hge
    have := bin_mono hge
    rw [hbc (τ + 1) (by omega) (by omega), hbc (τ + 1) (by omega) (by omega)] at this
    omega
  have := claim3 x₀ hlt'
  omega

end Run

end QuiverMutation.SimpleDesc
