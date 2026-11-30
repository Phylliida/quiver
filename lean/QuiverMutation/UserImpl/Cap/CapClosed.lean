import QuiverMutation.UserImpl.Cap.CapClosed2
import QuiverMutation.UserImpl.Cap.CapMain
import QuiverMutation.Transjective

/-!
# The closed form `capEL ≤ (n(1+β))^⌈c(n)⌉` (CAP-LEAN-BLUEPRINT M10)

* `capEL_le`: for `n ≥ 2`, `β ≥ 1`, `capEL n β ≤ capE n β = (n(1+β))^⌈c(n)⌉` (`capEL_le_big` for `n ≥ 3`,
  `capEL_le_two` for `n = 2`).
* `inScope_bounds`: every input in scope has `n ≥ 2` (wild) and `β ≥ 1` (connected, so some entry is nonzero).
-/

namespace QuiverMutation.UserImpl

open Matrix

/-- **The closed form** (M10, Lemma 9′). -/
theorem capEL_le {n β : ℕ} (hn : 2 ≤ n) (hβ : 1 ≤ β) : capEL n β ≤ (capE n β : ℝ) := by
  have hE : (capE n β : ℝ) = capN n β ^ capExp n := by unfold capE capN; push_cast; ring
  rw [hE]
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    exact capEL_le_two hβ
  · exact capEL_le_big h hβ

/-- **Inputs in scope have `n ≥ 2` and `β ≥ 1`.** -/
theorem inScope_bounds {n β : ℕ} {B : Mat n} {σ : Equiv.Perm (Fin n)} (h : InScope β B σ) :
    2 ≤ n ∧ 1 ≤ β := by
  obtain ⟨⟨B0, ks, π, hskew0, hup0, hconn0, hwild0, hks⟩, hβ, -, -⟩ := h
  have hn := two_le_of_wild hskew0 hup0 hwild0
  refine ⟨hn, ?_⟩
  have hconn := isConnected_of_mutateSeq_eq hconn0 hks
  obtain ⟨j, hj⟩ := exists_neighbour hconn (⟨0, by omega⟩ : Fin n)
    ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have h1 : (1 : ℤ) ≤ |B ⟨0, by omega⟩ j| := Int.one_le_abs hj
  have h2 := abs_le_maxAbs B ⟨0, by omega⟩ j
  have h3 : (1 : ℤ) ≤ β := (h1.trans h2).trans (by exact_mod_cast hβ)
  exact_mod_cast h3

end QuiverMutation.UserImpl
