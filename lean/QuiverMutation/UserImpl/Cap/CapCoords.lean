import QuiverMutation.UserImpl.Cap.GstarSec
import QuiverMutation.GenSection

/-!
# Weights (CAP-LEAN-BLUEPRINT M3.1)

* `weights_le_sqrt`: from `Σ_{i<j} b_ij² ≤ T`, every weight is at most `⌊√T⌋` (the square-root form of
  `weights_le`, SmallWild.lean);
* `secE_abs_le`: the Euler matrix of a section quiver has entries bounded by `max 1 β₀`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- **Weights from the sum of squares**, square-root form. -/
theorem weights_le_sqrt {Q : Mat n} (hskew : IsSkew Q) {T : ℕ}
    (hsum : ∑ i, ∑ j, (if i < j then Q i j ^ 2 else 0) ≤ (T : ℤ)) (i j : Fin n) :
    |Q i j| ≤ Nat.sqrt T := by
  have hnn : ∀ i j : Fin n, 0 ≤ (if i < j then Q i j ^ 2 else 0) := by
    intro i j; split_ifs <;> positivity
  have hone : ∀ i j : Fin n, i < j → Q i j ^ 2 ≤ T := by
    intro i j hij
    have h1 : (if i < j then Q i j ^ 2 else 0) ≤ ∑ j', (if i < j' then Q i j' ^ 2 else 0) :=
      Finset.single_le_sum (fun j' _ => hnn i j') (Finset.mem_univ j)
    have h2 : (∑ j', (if i < j' then Q i j' ^ 2 else 0)) ≤
        ∑ i', ∑ j', (if i' < j' then Q i' j' ^ 2 else 0) :=
      Finset.single_le_sum (f := fun i' => ∑ j', (if i' < j' then Q i' j' ^ 2 else 0))
        (fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j') (Finset.mem_univ i)
    rw [if_pos hij] at h1
    linarith
  have hsqrt : ∀ x : ℤ, x ^ 2 ≤ T → |x| ≤ Nat.sqrt T := by
    intro x hx
    have h1 : x.natAbs * x.natAbs ≤ T := by
      have : ((x.natAbs * x.natAbs : ℕ) : ℤ) ≤ T := by
        push_cast; rw [abs_mul_abs_self]; nlinarith
      exact_mod_cast this
    have h2 : x.natAbs ≤ Nat.sqrt T := Nat.le_sqrt.2 h1
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  rcases lt_trichotomy i j with h | rfl | h
  · exact hsqrt _ (hone i j h)
  · have := hskew i i; have : Q i i = 0 := by omega
    rw [this]; simp
  · have hs := hskew i j
    rw [show Q i j = -Q j i by omega, abs_neg]
    exact hsqrt _ (hone j i h)

/-- The Euler matrix of the section quiver `Q_k` has entries bounded by `max 1 β₀`. -/
theorem secE_abs_le {B : Mat n} {β0 : ℕ} (h : ∀ i j, |B i j| ≤ β0) (k : Fin n → ℤ) (a b : Fin n) :
    |secE B k a b| ≤ max 1 β0 := by
  unfold secE
  split_ifs
  · simp
  · have hq : |secQ B k a b| ≤ β0 := by
      unfold secQ; split_ifs
      · exact h a b
      · rw [abs_neg]; exact h a b
    have hp : |pos (secQ B k a b)| ≤ β0 := by
      unfold pos
      rcases le_total (secQ B k a b) 0 with h0 | h0
      · rw [max_eq_right h0]; simp
      · rw [max_eq_left h0]; exact hq
    rw [abs_neg]
    push_cast
    exact hp.trans (le_max_right _ _)

end QuiverMutation
