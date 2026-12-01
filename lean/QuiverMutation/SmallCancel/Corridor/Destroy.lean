import QuiverMutation.SmallCancel.Corridor.Genus

/-!
# Destroying a union of components (corridor layer, part 8)

`docs/collatz/BAND-BLUEPRINT.md`, §8. If a set `S` of darts is closed under `φ` and `rev`, all darts of `S` can be
turned into ghosts by swaps of types (A) and (B), changing `φ` only on `S`; the Euler invariant is kept
(`destroy_set`). Used to discard the other piece after a cut.
-/

namespace SmallCancel.Diagram

open Equiv

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A swap of two darts of a `φ`-invariant set changes `φ` only on that set and keeps it invariant. -/
theorem swap_closed {φ : Perm (E × Bool)} {S : E × Bool → Prop} (hS : ∀ w, S w ↔ S (φ w))
    {x y : E × Bool} (hx : S x) (hy : S y) :
    (∀ w, S w ↔ S ((swap x y * φ) w)) ∧ ∀ w, ¬ S w → (swap x y * φ) w = φ w := by
  have hout : ∀ w, ¬ S w → (swap x y * φ) w = φ w := by
    intro w hw
    simp only [Perm.coe_mul, Function.comp_apply]
    have h1 : φ w ≠ x := fun e => hw ((hS w).2 (e ▸ hx))
    have h2 : φ w ≠ y := fun e => hw ((hS w).2 (e ▸ hy))
    exact swap_apply_of_ne_of_ne h1 h2
  refine ⟨fun w => ⟨fun hw => ?_, fun hw => ?_⟩, hout⟩
  · simp only [Perm.coe_mul, Function.comp_apply]
    by_cases h1 : φ w = x
    · rw [h1, swap_apply_left]; exact hy
    · by_cases h2 : φ w = y
      · rw [h2, swap_apply_right]; exact hx
      · rw [swap_apply_of_ne_of_ne h1 h2]; exact (hS w).1 hw
  · by_contra hn
    rw [hout w hn] at hw
    exact hn ((hS w).2 hw)

/-- Isolating a live dart of an invariant set, changing `φ` only on the set. -/
theorem isolate_in {φ : Perm (E × Bool)} {S : E × Bool → Prop} (hS : ∀ w, S w ↔ S (φ w))
    (hSr : ∀ w, S w ↔ S (rev w)) {a : E × Bool} (haS : S a) (ha : ¬ ghost φ a) :
    ∃ φ', ghost φ' a ∧ (∀ w, ghost φ w → ghost φ' w) ∧ Qv φ ≤ Qv φ' ∧ (∀ w, S w ↔ S (φ' w)) ∧
      ∀ w, ¬ S w → φ' w = φ w := by
  obtain ⟨h1a, h1g, hQ1, -⟩ := fix_step ha
  obtain ⟨hS1, hout1⟩ := swap_closed hS haS ((hS a).1 haS)
  set φ₁ := swap a (φ a) * φ
  have h1r : ¬ ghost φ₁ (rev a) := fun hg => rev_ne a (by
    have := hg.2; rw [rev_rev, h1a] at this; exact this.symm)
  have hraS : S (rev a) := (hSr a).1 haS
  obtain ⟨h2r, h2g, hQ2, h2k⟩ := fix_step h1r
  obtain ⟨hS2, hout2⟩ := swap_closed hS1 hraS ((hS1 _).1 hraS)
  set φ₂ := swap (rev a) (φ₁ (rev a)) * φ₁
  have h2a : φ₂ a = a := by
    rw [h2k a (by rw [h1a]; exact (rev_ne a).symm) (by
      rw [h1a]; intro e; exact rev_ne a (φ₁.injective (by rw [← e, h1a]))), h1a]
  have hne : a ≠ rev a := (rev_ne a).symm
  have hns : ¬ φ₂.SameCycle a (rev a) := fun h => hne (h.eq_of_left h2a)
  have hvs : (φ₂ * rev).SameCycle a (rev a) := ⟨1, by simp [h2r]⟩
  obtain ⟨hS3, hout3⟩ := swap_closed hS2 haS hraS
  refine ⟨swap a (rev a) * φ₂, ⟨by simp [h2a], by simp [h2r]⟩, fun w hw => ?_,
    hQ1.trans (hQ2.trans (Qv_swap_mergeSplit hne hns hvs)), hS3, fun w hw => ?_⟩
  · have hg2 := h2g w (h1g w hw)
    have hwa : w ≠ a := fun e => ha (e ▸ hw)
    have hwa' : w ≠ rev a := fun e => ha ((ghost_iff_rev a).2 (e ▸ hw))
    have hra : rev w ≠ a := fun e => hwa' (by rw [← e, rev_rev])
    have hra' : rev w ≠ rev a := fun e => hwa (by rw [← rev_rev w, e, rev_rev])
    refine ⟨?_, ?_⟩
    · simp only [Perm.coe_mul, Function.comp_apply, hg2.1]
      exact swap_apply_of_ne_of_ne hra hra'
    · simp only [Perm.coe_mul, Function.comp_apply, hg2.2]
      exact swap_apply_of_ne_of_ne hwa hwa'
  · rw [hout3 w hw, hout2 w hw, hout1 w hw]

open Classical in
/-- **Destroying an invariant set of darts.** -/
theorem destroy_set : ∀ (n : ℕ) (φ : Perm (E × Bool)) (S : E × Bool → Prop),
    (Finset.univ.filter fun w => S w ∧ ¬ ghost φ w).card = n → (∀ w, S w ↔ S (φ w)) →
    (∀ w, S w ↔ S (rev w)) → Euler φ →
    ∃ φ', Euler φ' ∧ (∀ w, S w → ghost φ' w) ∧ ∀ w, ¬ S w → φ' w = φ w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro φ S hn hS hSr he
    by_cases h : ∃ a, S a ∧ ¬ ghost φ a
    · obtain ⟨a, haS, ha⟩ := h
      obtain ⟨φ', hga, hkeep, hQ, hS', hout⟩ := isolate_in hS hSr haS ha
      have hlt : (Finset.univ.filter fun w => S w ∧ ¬ ghost φ' w).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨hw.1, fun hg => hw.2 (hkeep w hg)⟩
        · have := hsub (show a ∈ Finset.univ.filter fun w => S w ∧ ¬ ghost φ w by simp [haS, ha])
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this.2 hga
      have he' : Euler φ' := (euler_iff_Qv φ').2 (((euler_iff_Qv φ).1 he).trans hQ)
      obtain ⟨φ'', he'', hgh, hout'⟩ := ih _ hlt φ' S rfl hS' hSr he'
      exact ⟨φ'', he'', hgh, fun w hw => by rw [hout' w hw, hout w hw]⟩
    · push_neg at h
      exact ⟨φ, he, h, fun w _ => rfl⟩

end SmallCancel.Diagram
