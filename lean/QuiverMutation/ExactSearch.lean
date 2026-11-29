import Mathlib

/-!
# Exact searches: bisection for `t` and the Euclidean floor (prover round 13, R13.1)

* `bisect`: bisection driven by an exact test `test m ↔ t < m` (for `t = ρ^{1/q}`, the test is the dominance
  test `D(m^q)`, `ExactRoot.dominance_test`). Invariant `lo ≤ t < hi`; after `k` steps the width is
  `(hi − lo)/2^k` (`bisect_spec`).
* `floorSearch`: the largest integer `b ∈ [lo, hi]` with `P b`, for a predicate `P` that holds on an initial
  segment (`P b ↔ b ≤ b*`). For the Euclidean division, `P b` is `ψ(x − bδ) ≥ 0` decided by the sign oracle,
  so an integral quotient comes out exactly (`floorSearch_spec`).
-/

namespace QuiverMutation

namespace Exact

/-- Bisection: `k` halvings of `[lo, hi]` driven by `test`. -/
def bisect (test : ℚ → Bool) : ℚ → ℚ → ℕ → ℚ × ℚ
  | lo, hi, 0 => (lo, hi)
  | lo, hi, k + 1 =>
    if test ((lo + hi) / 2) then bisect test lo ((lo + hi) / 2) k else bisect test ((lo + hi) / 2) hi k

/-- **Bisection is correct.** If `test m ↔ t < m` and `lo ≤ t < hi`, then after `k` steps
`lo' ≤ t < hi'` and `hi' − lo' = (hi − lo)/2^k`. -/
theorem bisect_spec {test : ℚ → Bool} {t : ℝ} (htest : ∀ m : ℚ, test m = true ↔ t < m) :
    ∀ (k : ℕ) (lo hi : ℚ), (lo : ℝ) ≤ t → t < hi →
      ((bisect test lo hi k).1 : ℝ) ≤ t ∧ t < (bisect test lo hi k).2 ∧
        (bisect test lo hi k).2 - (bisect test lo hi k).1 = (hi - lo) / 2 ^ k := by
  intro k
  induction k with
  | zero => intro lo hi h1 h2; simp [bisect, h1, h2]
  | succ k ih =>
    intro lo hi h1 h2
    simp only [bisect]
    split_ifs with hm
    · have hmt := (htest _).1 hm
      obtain ⟨a, b, c⟩ := ih lo ((lo + hi) / 2) h1 hmt
      refine ⟨a, b, ?_⟩
      rw [c, pow_succ]; ring
    · have hmt : (((lo + hi) / 2 : ℚ) : ℝ) ≤ t := by
        by_contra h; push Not at h; exact hm ((htest _).2 h)
      obtain ⟨a, b, c⟩ := ih ((lo + hi) / 2) hi hmt h2
      refine ⟨a, b, ?_⟩
      rw [c, pow_succ]; ring

/-- Binary search for the largest `b ∈ [lo, hi]` with `P b` (`P lo` assumed). `fuel` bounds the steps. -/
def floorSearch (P : ℤ → Bool) : ℤ → ℤ → ℕ → ℤ
  | lo, _, 0 => lo
  | lo, hi, fuel + 1 =>
    if hi ≤ lo then lo
    else
      let m := (lo + hi + 1) / 2
      if P m then floorSearch P m hi fuel else floorSearch P lo (m - 1) fuel

/-- **The floor search is correct.** If `P b ↔ b ≤ bstar`, `lo ≤ bstar ≤ hi`, and the fuel is at least
`hi − lo`, then `floorSearch` returns `bstar`. (`floorSearch_log`: fuel `k` with `hi − lo < 2^k` also suffices.) -/
theorem floorSearch_spec {P : ℤ → Bool} {bstar : ℤ} (hP : ∀ b, P b = true ↔ b ≤ bstar) :
    ∀ (fuel : ℕ) (lo hi : ℤ), lo ≤ bstar → bstar ≤ hi → hi - lo ≤ fuel →
      floorSearch P lo hi fuel = bstar := by
  intro fuel
  induction fuel with
  | zero => intro lo hi h1 h2 h3; simp [floorSearch]; omega
  | succ f ih =>
    intro lo hi h1 h2 h3
    simp only [floorSearch]
    split_ifs with hle hm
    · omega
    · exact ih _ _ ((hP _).1 hm) h2 (by omega)
    · have : ¬ (lo + hi + 1) / 2 ≤ bstar := fun h => hm ((hP _).2 h)
      exact ih _ _ h1 (by omega) (by omega)

/-- **Logarithmic fuel suffices** for the floor search: `hi − lo < 2^fuel`. -/
theorem floorSearch_log {P : ℤ → Bool} {bstar : ℤ} (hP : ∀ b, P b = true ↔ b ≤ bstar) :
    ∀ (fuel : ℕ) (lo hi : ℤ), lo ≤ bstar → bstar ≤ hi → hi - lo < 2 ^ fuel →
      floorSearch P lo hi fuel = bstar := by
  intro fuel
  induction fuel with
  | zero => intro lo hi h1 h2 h3; simp [floorSearch] at h3 ⊢; omega
  | succ f ih =>
    intro lo hi h1 h2 h3
    have hX : (2 : ℤ) ^ (f + 1) = 2 * 2 ^ f := by ring
    rw [hX] at h3
    simp only [floorSearch]
    split_ifs with hle hm
    · omega
    · refine ih _ _ ((hP _).1 hm) h2 ?_
      generalize (2 : ℤ) ^ f = X at h3 ⊢; omega
    · have : ¬ (lo + hi + 1) / 2 ≤ bstar := fun h => hm ((hP _).2 h)
      refine ih _ _ h1 (by omega) ?_
      generalize (2 : ℤ) ^ f = X at h3 ⊢; omega

end Exact

end QuiverMutation
