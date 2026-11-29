import QuiverMutation.UnitSource
import QuiverMutation.UGFinitePlay

/-!
# The source game is short

* `UGFinite.mixed_play_count`: a numbers-game play on a positive definite symmetric GCM that may also idle has at
  most `(s+1)³` firings (the potential `N` of `UGFinite.play_length`).
* `source_game_count`: in a sequence of mutations at sources `k_t` of `H = V ∖ {v}` with `b_{v k_t} ≥ 0`, where
  the Cartan matrix of `H` is positive definite, at most `n³` steps have `b_{v k_t} > 0`. (Mutations with
  `b_{v k_t} = 0` leave the row of `v` unchanged, and no mutation changes the Cartan matrix of `H`.)
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

/-- **A play that may idle has at most `(s+1)³` firings.** -/
theorem mixed_play_count (hA : GCM A) (hpd : PosDefZ A) {p : ℕ → ι → ℤ} {j : ℕ → ι} (fired : ℕ → Prop)
    [DecidablePred fired] {T : ℕ}
    (hstep : ∀ t < T, (fired t ∧ 0 < p t (j t) ∧ p (t + 1) = UGCharge.fire A (p t) (j t)) ∨
      (¬ fired t ∧ p (t + 1) = p t)) :
    ((Finset.range T).filter fired).card ≤ (Fintype.card ι + 1) ^ 3 := by
  have key : ∀ t ≤ T, N hA hpd (p t) + ((Finset.range t).filter fired).card = N hA hpd (p 0) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      rw [Finset.range_add_one, Finset.filter_insert]
      rcases hstep t (by omega) with ⟨hf, hp, he⟩ | ⟨hf, he⟩
      · rw [if_pos hf, Finset.card_insert_of_notMem (by simp)]
        have := N_fire hA hpd (p t) hp
        rw [← he] at this
        omega
      · rw [if_neg hf, he]; exact ih
  have h1 := key T le_rfl
  have h2 := N_le hA hpd (p 0)
  omega

end UGFinite

/-- The Cartan matrix of the quiver on the vertices other than `v`. -/
def cartanOff (B : Mat n) (v : Fin n) : Matrix {j // j ≠ v} {j // j ≠ v} ℤ := fun a b => cartan B a.1 b.1

lemma gcm_cartanOff {B : Mat n} (hB : IsSkew B) (v : Fin n) : UGFinite.GCM (cartanOff B v) where
  diag a := by simp [cartanOff, cartan]
  off a b hab := by
    have : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    simp only [cartanOff, cartan, if_neg this]; exact neg_nonpos.2 (abs_nonneg _)
  symm a b := by
    simp only [cartanOff, cartan]
    by_cases h : a.1 = b.1
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), hB a.1 b.1, abs_neg]

/-- **The source game is short.** -/
theorem source_game_count {Bs : ℕ → Mat n} {k : ℕ → Fin n} {v : Fin n} {T : ℕ} (hskew : IsSkew (Bs 0))
    (hstep : ∀ t < T, Bs (t + 1) = mutate (k t) (Bs t)) (hkv : ∀ t < T, k t ≠ v)
    (hsrc : ∀ t < T, ∀ j, j ≠ v → 0 ≤ Bs t (k t) j) (hz : ∀ t < T, 0 ≤ Bs t v (k t))
    (hpd : UGFinite.PosDefZ (cartanOff (Bs 0) v)) :
    ((Finset.range T).filter fun t => 0 < Bs t v (k t)).card ≤ n ^ 3 := by
  classical
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  -- skewness and the constant Cartan matrix of `H`
  have hsk : ∀ t ≤ T, IsSkew (Bs t) := by
    intro t ht
    induction t with
    | zero => exact hskew
    | succ t ih => rw [hstep t (by omega)]; exact mutate_isSkew (ih (by omega))
  have hcart : ∀ t ≤ T, cartanOff (Bs t) v = cartanOff (Bs 0) v := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← ih (by omega)]
      funext a b
      simp only [cartanOff, cartan]
      split_ifs
      · rfl
      · rw [hstep t (by omega), mutate_source_abs (hsk t (by omega)) (hsrc t (by omega)) a.1 b.1 a.2 b.2]
  set ι := {j : Fin n // j ≠ v}
  have j0 : ι := ⟨k 0, hkv 0 hT⟩
  set p : ℕ → ι → ℤ := fun t a => Bs t v a.1
  set j : ℕ → ι := fun t => if h : k t ≠ v then ⟨k t, h⟩ else j0
  have hj : ∀ t < T, (j t).1 = k t := fun t ht => by simp only [j, dif_pos (hkv t ht)]
  have hcount := UGFinite.mixed_play_count (gcm_cartanOff hskew v) hpd (p := p) (j := j)
    (fun t => 0 < Bs t v (k t)) (T := T) (fun t ht => by
      have hrow := mutate_source_row (hsk t ht.le) (Ne.symm (hkv t ht)) (hsrc t ht) (hz t ht)
      by_cases hpos : 0 < Bs t v (k t)
      · left
        refine ⟨hpos, by simp only [p, hj t ht]; exact hpos, ?_⟩
        funext a
        simp only [p, UGCharge.fire]
        rw [hstep t ht, hrow a.1 a.2, ← hcart t ht.le]
        simp only [UGCharge.fire, cartanOff, hj t ht]
      · right
        refine ⟨hpos, ?_⟩
        have hz0 : Bs t v (k t) = 0 := le_antisymm (not_lt.1 hpos) (hz t ht)
        funext a
        simp only [p]
        rw [hstep t ht, hrow a.1 a.2]
        simp [UGCharge.fire, hz0])
  have hcard : Fintype.card ι + 1 = n := by
    simp only [ι, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have := (v : Fin n).isLt; omega
  rw [hcard] at hcount
  exact hcount

end QuiverMutation
