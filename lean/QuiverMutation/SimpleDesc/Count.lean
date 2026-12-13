import QuiverMutation.SimpleDesc.Trace

/-!
# SDESC: counting runs and stretches (§4, §9)

`Run.length_le`: a run of `L` steps with every stretch (maximal block of small steps with a common target) of
length `≤ B` has `L ≤ Φ + (1 + Φ + (Φ + 1)(n + 1)) B`, `Φ = Φ(h₀)` the bin potential. `run_of_loop`: running out of
fuel `N` yields a run of length `N`.
-/

namespace QuiverMutation.SimpleDesc

open Matrix Finset

variable {n : ℕ} {κ : Cfg}

namespace Run

variable {E : ℕ → Mat n} {h : ℕ → Vec n} {M : ℕ → Mat n} {L : ℕ} (R : Run κ E h M L)

open Classical

/-- The number of large steps before `τ`. -/
noncomputable def cntL (h : ℕ → Vec n) (τ : ℕ) : ℕ := ((range τ).filter fun ρ => ¬ Small h ρ).card

lemma cntL_mono {τ τ' : ℕ} (hle : τ ≤ τ') : cntL h τ ≤ cntL h τ' :=
  card_le_card (filter_subset_filter _ (range_subset_range.2 hle))

lemma cntL_succ_large {ρ : ℕ} (hρ : ¬ Small h ρ) : cntL h (ρ + 1) = cntL h ρ + 1 := by
  unfold cntL
  rw [range_add_one, filter_insert, if_pos hρ, card_insert_of_notMem (by simp)]

lemma small_of_cntL {τ τ' : ℕ} (hle : τ ≤ τ') (he : cntL h τ = cntL h τ') :
    ∀ ρ, τ ≤ ρ → ρ < τ' → Small h ρ := by
  intro ρ h1 h2
  by_contra hρ
  have a1 := cntL_mono (h := h) h1
  have a2 := cntL_mono (h := h) (show ρ + 1 ≤ τ' by omega)
  rw [cntL_succ_large hρ] at a2
  omega

/-- Target changes inside blocks of small steps. -/
noncomputable def chg (E : ℕ → Mat n) (h : ℕ → Vec n) (L : ℕ) : Finset ℕ :=
  (range L).filter fun τ => τ + 1 < L ∧ Small h τ ∧ Small h (τ + 1) ∧ tgt E h τ ≠ tgt E h (τ + 1)

include R

lemma chg_inj_aux {τ₁ τ₂ : ℕ} (hlt : τ₁ < τ₂) (h₁ : τ₁ ∈ chg E h L) (h₂ : τ₂ ∈ chg E h L)
    (hc : cntL h τ₁ = cntL h τ₂) (ht : tgt E h τ₁ = tgt E h τ₂) : False := by
  simp only [chg, mem_filter, mem_range] at h₁ h₂
  have hsm0 := small_of_cntL hlt.le hc
  have hsm : ∀ ρ, τ₁ ≤ ρ → ρ ≤ τ₂ → Small h ρ := fun ρ a b => by
    rcases lt_or_eq_of_le b with b | b
    · exact hsm0 ρ a b
    · rw [b]; exact h₂.2.2.1
  obtain ⟨x, y, hxy⟩ := R.pair τ₁ (by omega)
  have hty : tgt E h τ₁ = some y := by simp [tgt, hxy]
  have := R.no_return (by omega) hlt hsm hxy (by rw [← hty]; exact Ne.symm h₁.2.2.2.2)
  exact this (by rw [← ht, hty])

/-- **Lemma 4.2 (count).** At most `(#large + 1)(n + 1)` target changes inside blocks of small steps. -/
lemma card_chg_le :
    (chg E h L).card ≤ (((range L).filter fun τ => ¬ Small h τ).card + 1) * (n + 1) := by
  set Lg := (range L).filter fun τ => ¬ Small h τ
  have hcard : (range (Lg.card + 1) ×ˢ (univ : Finset (Option (Fin n)))).card = (Lg.card + 1) * (n + 1) := by
    simp [card_product]
  rw [← hcard]
  refine card_le_card_of_injOn (fun τ => (cntL h τ, tgt E h τ)) (fun τ hτ => ?_) ?_
  · simp only [Finset.mem_coe, chg, Finset.mem_filter, Finset.mem_range] at hτ
    simp only [coe_product, coe_range, coe_univ, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]
    have := cntL_mono (h := h) (show τ ≤ L by omega)
    have h3 : cntL h L = Lg.card := rfl
    omega
  · intro τ₁ h₁ τ₂ h₂ he
    simp only [Prod.mk.injEq] at he
    rcases lt_trichotomy τ₁ τ₂ with hl | hl | hl
    · exact (R.chg_inj_aux hl h₁ h₂ he.1 he.2).elim
    · exact hl
    · exact (R.chg_inj_aux hl h₂ h₁ he.1.symm he.2.symm).elim

/-- Stretch starts. -/
noncomputable def starts (E : ℕ → Mat n) (h : ℕ → Vec n) (L : ℕ) : Finset ℕ :=
  (range L).filter fun σ => Small h σ ∧ (σ = 0 ∨ ¬ Small h (σ - 1) ∨ tgt E h (σ - 1) ≠ tgt E h σ)

omit R in
lemma card_starts_le :
    (starts E h L).card ≤ 1 + ((range L).filter fun τ => ¬ Small h τ).card + (chg E h L).card := by
  have hsub : starts E h L ⊆ insert 0 ((((range L).filter fun τ => ¬ Small h τ).image (· + 1)) ∪
      ((chg E h L).image (· + 1))) := by
    intro σ hσ
    simp only [starts, mem_filter, mem_range] at hσ
    rcases Nat.eq_zero_or_pos σ with h0 | h0
    · rw [h0]; exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_union.2 ?_)
      have e : σ - 1 + 1 = σ := by omega
      by_cases hs : Small h (σ - 1)
      · right
        refine mem_image.2 ⟨σ - 1, ?_, e⟩
        simp only [chg, mem_filter, mem_range]
        rw [e]
        refine ⟨by omega, hσ.1, hs, hσ.2.1, ?_⟩
        rcases hσ.2.2 with h1 | h1 | h1
        · omega
        · exact absurd hs h1
        · exact h1
      · left; exact mem_image.2 ⟨σ - 1, by simp only [mem_filter, mem_range]; exact ⟨by omega, hs⟩, e⟩
  refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
  have := card_union_le (((range L).filter fun τ => ¬ Small h τ).image (· + 1)) ((chg E h L).image (· + 1))
  have h1 := card_image_le (s := (range L).filter fun τ => ¬ Small h τ) (f := (· + 1))
  have h2 := card_image_le (s := chg E h L) (f := (· + 1))
  omega

/-- A stretch: a block `[α, β)` of small steps with the target of `α`. -/
def IsStretch (E : ℕ → Mat n) (h : ℕ → Vec n) (α β : ℕ) : Prop :=
  ∀ ρ, α ≤ ρ → ρ < β → Small h ρ ∧ tgt E h ρ = tgt E h α

omit R in
/-- Small steps number at most `#starts · B` if every stretch has length `≤ B`. -/
lemma card_small_le {B : ℕ} (hB : ∀ α β, β ≤ L → α < β → IsStretch E h α β → β - α ≤ B) :
    ((range L).filter fun τ => Small h τ).card ≤ (starts E h L).card * B := by
  have hex : ∀ τ, ∃ σ, σ ≤ τ ∧ ∀ ρ, σ ≤ ρ → ρ < τ → Small h ρ ∧ tgt E h ρ = tgt E h τ :=
    fun τ => ⟨τ, le_rfl, fun ρ a b => by omega⟩
  let s : ℕ → ℕ := fun τ => Nat.find (hex τ)
  have hs1 : ∀ τ, s τ ≤ τ := fun τ => (Nat.find_spec (hex τ)).1
  have hs2 : ∀ τ ρ, s τ ≤ ρ → ρ < τ → Small h ρ ∧ tgt E h ρ = tgt E h τ := fun τ => (Nat.find_spec (hex τ)).2
  have hsmin : ∀ τ σ, σ < s τ → ¬ (σ ≤ τ ∧ ∀ ρ, σ ≤ ρ → ρ < τ → Small h ρ ∧ tgt E h ρ = tgt E h τ) :=
    fun τ σ hσ => Nat.find_min (hex τ) hσ
  have hcard : ((starts E h L) ×ˢ range B).card = (starts E h L).card * B := by simp [card_product]
  rw [← hcard]
  refine card_le_card_of_injOn (fun τ => (s τ, τ - s τ)) (fun τ hτ => ?_) ?_
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hτ
    -- every step in `[s τ, τ]` is small with the target of `τ`
    have hall : ∀ ρ, s τ ≤ ρ → ρ ≤ τ → Small h ρ ∧ tgt E h ρ = tgt E h τ := fun ρ a b => by
      rcases lt_or_eq_of_le b with b | b
      · exact hs2 τ ρ a b
      · rw [b]; exact ⟨hτ.2, rfl⟩
    have hst : IsStretch E h (s τ) (τ + 1) := fun ρ a b => by
      rw [(hall (s τ) le_rfl (hs1 τ)).2]; exact hall ρ a (by omega)
    have hlen := hB (s τ) (τ + 1) (by omega) (by have := hs1 τ; omega) hst
    have hlen' : τ - s τ < B := by have := hs1 τ; omega
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, mem_coe]
    refine ⟨?_, hlen'⟩
    simp only [starts, mem_filter, mem_range]
    refine ⟨by have := hs1 τ; omega, (hall (s τ) le_rfl (hs1 τ)).1, ?_⟩
    rcases Nat.eq_zero_or_pos (s τ) with h0 | h0
    · exact Or.inl h0
    · right
      by_contra hcon
      push_neg at hcon
      apply hsmin τ (s τ - 1) (by omega)
      refine ⟨by have := hs1 τ; omega, fun ρ a b => ?_⟩
      rcases lt_or_eq_of_le a with a | a
      · exact hs2 τ ρ (by omega) b
      · subst a
        refine ⟨hcon.1, ?_⟩
        rw [hcon.2]; exact (hall (s τ) le_rfl (hs1 τ)).2
  · intro τ₁ _ τ₂ _ he
    simp only [Prod.mk.injEq] at he
    have := hs1 τ₁; have := hs1 τ₂
    omega

include R

/-- **The update count (§9, generic in the stretch bound).** -/
lemma length_le {B : ℕ} (hB : ∀ α β, β ≤ L → α < β → IsStretch E h α β → β - α ≤ B) :
    L ≤ Phi (h 0) + (1 + Phi (h 0) + (Phi (h 0) + 1) * (n + 1)) * B := by
  have hsplit := card_filter_add_card_filter_not (s := range L) (fun τ => Small h τ)
  rw [card_range] at hsplit
  have hL := R.card_large_le
  have hC := R.card_chg_le
  have hS := card_starts_le (E := E) (h := h) (L := L)
  have hSm := card_small_le (E := E) (h := h) (L := L) hB
  set a := ((range L).filter fun τ => ¬ Small h τ).card
  set Φ := Phi (h 0)
  have h1 : (starts E h L).card ≤ 1 + Φ + (Φ + 1) * (n + 1) := by
    have : (a + 1) * (n + 1) ≤ (Φ + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 := Nat.mul_le_mul_right B h1
  omega

end Run

/-- Running out of fuel `N` yields a run of length `N`. -/
lemma run_of_loop : ∀ (N : ℕ) (E₀ : Mat n) (h₀ : Vec n), UnitDiag E₀ → (∀ j, 0 < h₀ j) →
    loop κ N E₀ h₀ = .outOfFuel → ∃ E h M, Run κ E h M N ∧ E 0 = E₀ ∧ h 0 = h₀
  | 0, E₀, h₀, hd, hp, _ =>
    ⟨fun _ => E₀, fun _ => h₀, fun _ => 1, ⟨fun τ hτ => absurd hτ (by omega), fun τ hτ => absurd hτ (by omega),
      fun τ hτ => absurd hτ (by omega), hd, hp⟩, rfl, rfl⟩
  | N + 1, E₀, h₀, hd, hp, hl => by
    simp only [loop] at hl
    rcases hs : step κ E₀ h₀ with _ | _ | M₀ <;> rw [hs] at hl
    · simp at hl
    · simp at hl
    · obtain ⟨E', h', M', R', hE0, hh0⟩ := run_of_loop N _ _ (diag_step hd hs) (heights_step hp hs) hl
      refine ⟨fun | 0 => E₀ | τ + 1 => E' τ, fun | 0 => h₀ | τ + 1 => h' τ,
        fun | 0 => M₀ | τ + 1 => M' τ, ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, hd, hp⟩, rfl, rfl⟩
      · rcases τ with _ | τ
        · exact hs
        · exact R'.stp τ (by omega)
      · rcases τ with _ | τ
        · exact hE0
        · exact R'.hE τ (by omega)
      · rcases τ with _ | τ
        · exact hh0
        · exact R'.hh τ (by omega)

end QuiverMutation.SimpleDesc
