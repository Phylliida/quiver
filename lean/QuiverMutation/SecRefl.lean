import QuiverMutation.GenSection
import QuiverMutation.DecideEquiv

/-!
# Reflection paths are section moves (blueprint `CANON-COMPANION-BLUEPRINT.md`, L2b)

For an acyclic quiver `R` and a section `k` of `ℤRᵒᵖ` (`IsSection R k`), the section quiver `secQ R k` has
the arrows of `R` reversed across level changes. A source `i` of `secQ R k` can be moved up (`k + e_i` is a
section) and a sink moved down (`k − e_i`); by `IsMove.secQ_mutate` the move is the reflection at `i`. Hence
every sink/source reflection path from `R` ends at a section quiver `secQ R k`.

* `exists_move_of_sinkSource`: the one-step statement.
* `secQ_of_reflPath`: any reflection path from `secQ R k` ends at `secQ R k'` for a section `k'`.
* `reflPath_eq_secQ`: the case `k = 0`, starting from `R` itself.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- **One reflection is one section move.** If `i` is a sink or a source of `secQ R k`, some section `k'`
differs from `k` at `i` by `±1`. -/
lemma exists_move_of_sinkSource {R : Mat n} (hskew : IsSkew R) {k : Fin n → ℤ} (hk : IsSection R k)
    {i : Fin n} (hi : IsSinkOrSource (secQ R k) i) : ∃ k', IsMove R k k' i := by
  have hRii : R i i = 0 := by have := hskew i i; omega
  rcases hi with hsrc | hsnk
  · refine ⟨Function.update k i (k i + 1), hk, ?_, Or.inl rfl⟩
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; omega
    · subst ha
      have h := hsrc b
      have hkb : k a = k b := by
        by_contra hne; simp only [secQ, if_neg hne] at h; omega
      simp only [Function.update_self, Function.update_of_ne hb]; omega
    · subst hb
      have h := hsrc a
      have hia : R b a < 0 := by have := hskew a b; omega
      have hne : k b ≠ k a := by
        intro he; simp only [secQ, if_pos he] at h; omega
      have := hk a b hab
      simp only [Function.update_self, Function.update_of_ne ha]; omega
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb]; exact hk a b hab
  · refine ⟨Function.update k i (k i - 1), hk, ?_, Or.inr rfl⟩
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; omega
    · subst ha
      have h := hsnk b
      have hne : k a ≠ k b := by
        intro he; simp only [secQ, if_pos he] at h; omega
      have := hk a b hab
      simp only [Function.update_self, Function.update_of_ne hb]; omega
    · subst hb
      have h := hsnk a
      have hia : R b a < 0 := by have := hskew a b; omega
      have hka : k b = k a := by
        by_contra hne; simp only [secQ, if_neg hne] at h; omega
      simp only [Function.update_self, Function.update_of_ne ha]; omega
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb]; exact hk a b hab

/-- **Reflection paths stay among section quivers.** -/
theorem secQ_of_reflPath {R : Mat n} (hskew : IsSkew R) :
    ∀ (p : List (Fin n)) {k : Fin n → ℤ}, IsSection R k → reflPathOK (secQ R k) p = true →
      ∃ k', IsSection R k' ∧ mutateSeq p (secQ R k) = secQ R k'
  | [], k, hk, _ => ⟨k, hk, rfl⟩
  | i :: p, k, hk, hp => by
    simp only [reflPathOK, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨k', hmove⟩ := exists_move_of_sinkSource hskew hk hp.1
    have hq := hmove.secQ_mutate hskew
    rw [← hq] at hp
    obtain ⟨k'', hk'', heq⟩ := secQ_of_reflPath hskew p hmove.2.1 hp.2
    refine ⟨k'', hk'', ?_⟩
    rw [mutateSeq_cons, ← hq, heq]

/-- **From `R` itself**: every sink/source reflection path ends at a section quiver. -/
theorem reflPath_eq_secQ {R : Mat n} (hskew : IsSkew R) (p : List (Fin n))
    (hp : reflPathOK R p = true) : ∃ k, IsSection R k ∧ mutateSeq p R = secQ R k := by
  have h := secQ_of_reflPath hskew p (isSection_zero R) (by rw [secQ_zero]; exact hp)
  rwa [secQ_zero] at h

end QuiverMutation
