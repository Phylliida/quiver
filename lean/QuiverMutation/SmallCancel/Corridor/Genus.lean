import QuiverMutation.SmallCancel.Diagram.Reduce

/-!
# Genus ≥ 0 for rotation systems (corridor layer, part 1)

`docs/collatz/BAND-BLUEPRINT.md`, §8. For `φ : Perm (E × Bool)` (with the fixed involution `rev`) put
`Qv φ = 2 V + 2 F − |darts| − 4 C` (`= −4 · Σ genus`). The diagram invariant `Euler φ` is `0 ≤ Qv φ`.

* Swaps of type (A) (splitting a face) and (B) (merging two faces at a common vertex) never decrease `Qv`
  (`Qv_swap_split`, `Qv_swap_mergeSplit`).
* Any live dart can be made a ghost by such swaps (`isolate`), and `Qv rev = 0`; hence **`Qv_nonpos`**: `Qv φ ≤ 0`
  for every `φ` (genus ≥ 0), and `Qv_eq_zero_of_euler`.
-/

namespace SmallCancel.Diagram

open Equiv

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- `2 V + 2 F − |darts| − 4 C`. -/
noncomputable def Qv (φ : Perm (E × Bool)) : ℤ :=
  2 * numV φ + 2 * numF φ - Fintype.card (E × Bool) - 4 * numC φ

theorem euler_iff_Qv (φ : Perm (E × Bool)) : Euler φ ↔ 0 ≤ Qv φ := by
  unfold Euler Qv; omega

variable {φ : Perm (E × Bool)} {x y : E × Bool}

/-- (A) a swap splitting a face does not decrease `Qv`. -/
theorem Qv_swap_split (hxy : x ≠ y) (hs : φ.SameCycle x y) : Qv φ ≤ Qv (swap x y * φ) := by
  unfold Qv
  have hF : numF (swap x y * φ) = numF φ + 1 := cyc_swap_split hxy hs
  have hC1 : numC (swap x y * φ) ≤ numC φ + 1 := comp_swap_le
  by_cases hv : (φ * rev).SameCycle x y
  · have hV : numV (swap x y * φ) = numV φ + 1 := by rw [numV_swap]; exact cyc_swap_split hxy hv
    omega
  · have hV : numV (swap x y * φ) + 1 = numV φ := by rw [numV_swap]; exact cyc_merge' hv
    have hC : numC (swap x y * φ) ≤ numC φ := by
      rw [numC_swap_vtx]; unfold numC; rw [← comp_eq_vtx φ]; exact comp_merge' hv
    omega

/-- (B) a swap merging two faces at a common vertex does not decrease `Qv`. -/
theorem Qv_swap_mergeSplit (hxy : x ≠ y) (hs : ¬ φ.SameCycle x y) (hv : (φ * rev).SameCycle x y) :
    Qv φ ≤ Qv (swap x y * φ) := by
  unfold Qv
  have hF : numF (swap x y * φ) + 1 = numF φ := cyc_merge' hs
  have hV : numV (swap x y * φ) = numV φ + 1 := by rw [numV_swap]; exact cyc_swap_split hxy hv
  have hC : numC (swap x y * φ) ≤ numC φ := comp_merge' hs
  omega

theorem Qv_rev : Qv (rev : Perm (E × Bool)) = 0 := by
  have hV : (numV (rev : Perm (E × Bool)) : ℚ) = ∑ d, (1 : ℚ) / deg rev d := card_quot_eq_sum _
  have hF : (numF (rev : Perm (E × Bool)) : ℚ) = ∑ d, (1 : ℚ) / len rev d := card_quot_eq_sum _
  have hC : (numC (rev : Perm (E × Bool)) : ℚ) = ∑ d, (1 : ℚ) / (cls (compSetoid rev rev) d).card :=
    card_quot_eq_sum _
  simp only [deg_ghost (ghost_rev _), len_ghost (ghost_rev _), cls_comp_card_ghost (ghost_rev _)] at hV hF hC
  have h : ((2 * numV (rev : Perm (E × Bool)) + 2 * numF (rev : Perm (E × Bool)) : ℕ) : ℚ) =
      ((Fintype.card (E × Bool) + 4 * numC (rev : Perm (E × Bool)) : ℕ) : ℚ) := by
    push_cast; rw [hV, hF, hC]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h' := Nat.cast_injective h
  unfold Qv; omega

/-- One fixing swap: `swap x (φ x) * φ` fixes `x`, keeps the ghosts, and does not decrease `Qv`. -/
theorem fix_step {x : E × Bool} (hx : ¬ ghost φ x) :
    (swap x (φ x) * φ) x = x ∧ (∀ w, ghost φ w → ghost (swap x (φ x) * φ) w) ∧
      Qv φ ≤ Qv (swap x (φ x) * φ) ∧
      ∀ w, φ w ≠ x → φ w ≠ φ x → (swap x (φ x) * φ) w = φ w := by
  refine ⟨by simp, fun g hg => ?_, ?_, fun w h1 h2 => by simp [swap_apply_of_ne_of_ne h1 h2]⟩
  · have hxg : x ≠ g := fun e => hx (e ▸ hg)
    have hxg' : x ≠ rev g := fun e => hx (e ▸ hg.rev_ghost)
    have h1 : φ x ≠ rev g := fun e => hxg (φ.injective (by rw [e, hg.1]))
    have h2 : φ x ≠ g := fun e => hxg' (φ.injective (by rw [e, hg.2]))
    refine ⟨?_, ?_⟩
    · simp only [Perm.coe_mul, Function.comp_apply, hg.1]
      exact swap_apply_of_ne_of_ne (Ne.symm hxg') (Ne.symm h1)
    · simp only [Perm.coe_mul, Function.comp_apply, hg.2]
      exact swap_apply_of_ne_of_ne (Ne.symm hxg) (Ne.symm h2)
  · by_cases hfx : φ x = x
    · rw [hfx, swap_self, Perm.refl_mul]
    · exact Qv_swap_split (Ne.symm hfx) ⟨1, by simp⟩

/-- A live dart can be turned into a ghost by swaps of types (A) and (B), keeping all ghosts. -/
theorem isolate {a : E × Bool} (ha : ¬ ghost φ a) :
    ∃ φ', ghost φ' a ∧ (∀ w, ghost φ w → ghost φ' w) ∧ Qv φ ≤ Qv φ' := by
  obtain ⟨h1a, h1g, hQ1, -⟩ := fix_step ha
  set φ₁ := swap a (φ a) * φ
  have h1r : ¬ ghost φ₁ (rev a) := fun hg => rev_ne a (by
    have := hg.2; rw [rev_rev, h1a] at this; exact this.symm)
  obtain ⟨h2r, h2g, hQ2, h2k⟩ := fix_step h1r
  set φ₂ := swap (rev a) (φ₁ (rev a)) * φ₁
  have h2a : φ₂ a = a := by
    rw [h2k a (by rw [h1a]; exact (rev_ne a).symm) (by
      rw [h1a]; intro e; exact rev_ne a (φ₁.injective (by rw [← e, h1a]))), h1a]
  have hne : a ≠ rev a := (rev_ne a).symm
  have hns : ¬ φ₂.SameCycle a (rev a) := fun h => hne (h.eq_of_left h2a)
  have hvs : (φ₂ * rev).SameCycle a (rev a) := ⟨1, by simp [h2r]⟩
  refine ⟨swap a (rev a) * φ₂, ⟨by simp [h2a], by simp [h2r]⟩, fun w hw => ?_,
    hQ1.trans (hQ2.trans (Qv_swap_mergeSplit hne hns hvs))⟩
  have hg2 := h2g w (h1g w hw)
  have hwa : w ≠ a := fun e => ha (e ▸ hw)
  have hwa' : w ≠ rev a := fun e => ha ((ghost_iff_rev a).2 (e ▸ hw))
  have hra : rev w ≠ a := fun e => hwa' (by rw [← e, rev_rev])
  have hra' : rev w ≠ rev a := fun e => hwa (by rw [← rev_rev w, e, rev_rev])
  refine ⟨?_, ?_⟩
  · simp only [Perm.coe_mul, Function.comp_apply, hg2.1]
    exact swap_apply_of_ne_of_ne hra hra'
  · simp only [Perm.coe_mul, Function.comp_apply, hg2.2]
    exact swap_apply_of_ne_of_ne hwa hwa'

theorem Qv_nonpos : ∀ (n : ℕ) (φ : Perm (E × Bool)), live φ = n → Qv φ ≤ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro φ hn
    by_cases h : ∃ a, ¬ ghost φ a
    · obtain ⟨a, ha⟩ := h
      obtain ⟨φ', hg', hkeep, hQ⟩ := isolate ha
      have := live_add_two hkeep hg' ha
      exact hQ.trans (ih _ (by omega) φ' rfl)
    · push_neg at h
      have : φ = rev := Equiv.ext fun d => (h d).1
      rw [this, Qv_rev]

theorem Qv_eq_zero_of_euler (he : Euler φ) : Qv φ = 0 :=
  le_antisymm (Qv_nonpos _ φ rfl) ((euler_iff_Qv φ).1 he)

end SmallCancel.Diagram
