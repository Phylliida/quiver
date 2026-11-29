import QuiverMutation.ListPoly
import QuiverMutation.ExactRoot
import QuiverMutation.ExactSearch

/-!
# The concrete exact oracle, part 1: bracketing `t = ρ^{1/q}`

`rootTest f d q m`: `m > 0` and all coefficients of `f(m^q + X)` up to degree `d` are positive. Here `f` is the
integer coefficient list of a monic real-rooted-dominant polynomial of degree `d` (the characteristic
polynomial of the Coxeter matrix, from `LinAlg`).
* `rootTest_iff`: `rootTest f d q m = true ↔ t < m`, where `t^q = ρ` and `ρ` is a root dominating the real
  parts of all roots (`ExactRoot.dominance_test`).
* `bracket_spec`: `k` bisection steps from `[lo, hi] ∋ t` give a bracket of width `(hi − lo)/2^k`.
-/

namespace QuiverMutation

namespace Exact

open Polynomial

/-- The dominance test at `m^q`. -/
def rootTest (f : List ℤ) (d q : ℕ) (m : ℚ) : Bool :=
  decide (0 < m) && (List.range (d + 1)).all fun k =>
    decide (0 < (LP.shift (m ^ q) (f.map (Int.cast : ℤ → ℚ))).getD k 0)

/-- The real polynomial of an integer coefficient list. -/
noncomputable def realPoly (f : List ℤ) : ℝ[X] := (LP.toPoly f).map (Int.castRingHom ℝ)

lemma coeff_shift_real (f : List ℤ) (b : ℚ) (k : ℕ) :
    ((realPoly f).comp (C (b : ℝ) + X)).coeff k =
      ((LP.shift b (f.map (Int.cast : ℤ → ℚ))).getD k 0 : ℝ) := by
  have h1 : (LP.toPoly (LP.shift b (f.map (Int.cast : ℤ → ℚ)))).map (algebraMap ℚ ℝ) =
      (realPoly f).comp (C (b : ℝ) + X) := by
    rw [LP.toPoly_shift, Polynomial.map_comp, Polynomial.map_add, map_C, map_X, ← LP.toPoly_map]
    unfold realPoly
    rw [← LP.toPoly_map, List.map_map]
    rfl
  rw [← h1, coeff_map, LP.coeff_toPoly]
  rfl

/-- **The root test is exact.** -/
theorem rootTest_iff {f : List ℤ} {d q : ℕ} (hq : 0 < q) (hmon : (realPoly f).Monic)
    (hdeg : (realPoly f).natDegree = d) {ρ : ℝ} (hρ : (realPoly f).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly f) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (m : ℚ) : rootTest f d q m = true ↔ t < m := by
  unfold rootTest
  by_cases hm : (0 : ℚ) < m
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [decide_eq_true hm, Bool.true_and, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    have hcomp : ((realPoly f).comp (C ((m ^ q : ℚ) : ℝ) + X)).natDegree = d := by
      rw [natDegree_comp, hdeg]
      have : (C ((m ^ q : ℚ) : ℝ) + X).natDegree = 1 := by rw [add_comm]; exact natDegree_X_add_C _
      rw [this, mul_one]
    have hdt := dominance_test hmon hρ hdom (((m ^ q : ℚ) : ℝ))
    have hiff : (∀ k, k < d + 1 → 0 < (LP.shift (m ^ q) (f.map (Int.cast : ℤ → ℚ))).getD k 0) ↔
        CoeffPos ((realPoly f).comp (C ((m ^ q : ℚ) : ℝ) + X)) := by
      unfold CoeffPos
      rw [hcomp]
      constructor
      · intro h k hk
        rw [coeff_shift_real]; exact_mod_cast h k (by omega)
      · intro h k hk
        have := h k (by omega)
        rw [coeff_shift_real] at this; exact_mod_cast this
    rw [hiff, hdt, ← htq]
    push_cast
    exact pow_lt_pow_iff_left₀ ht.le hmR.le hq.ne'
  · simp only [decide_eq_false hm, Bool.false_and, Bool.false_eq_true, false_iff, not_lt]
    push Not at hm
    have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    linarith

/-- **The bracket.** -/
theorem bracket_spec {f : List ℤ} {d q : ℕ} (hq : 0 < q) (hmon : (realPoly f).Monic)
    (hdeg : (realPoly f).natDegree = d) {ρ : ℝ} (hρ : (realPoly f).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly f) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (k : ℕ) {lo hi : ℚ} (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) :
    ((bisect (rootTest f d q) lo hi k).1 : ℝ) ≤ t ∧ t < (bisect (rootTest f d q) lo hi k).2 ∧
      (bisect (rootTest f d q) lo hi k).2 - (bisect (rootTest f d q) lo hi k).1 = (hi - lo) / 2 ^ k :=
  bisect_spec (fun m => rootTest_iff hq hmon hdeg hρ hdom ht htq m) k lo hi hlo hhi

end Exact

end QuiverMutation
