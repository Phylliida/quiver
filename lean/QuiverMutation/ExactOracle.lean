import QuiverMutation.ListPoly
import QuiverMutation.ExactRoot
import QuiverMutation.ExactSearch
import QuiverMutation.ExactSign
import QuiverMutation.Functional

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

open Polynomial Matrix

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

/-! ### Bounds for coefficient lists -/

lemma natDegree_toPoly_le : ∀ l : List ℤ, (LP.toPoly l).natDegree ≤ l.length
  | [] => by simp
  | a :: l => by
    have ih := natDegree_toPoly_le l
    simp only [LP.toPoly_cons, List.length_cons]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_mul_le).trans ?_
    have : (X : ℤ[X]).natDegree ≤ 1 := natDegree_X_le
    omega

/-- The `ℓ¹` norm of a coefficient list. -/
def lnorm (l : List ℤ) : ℤ := (l.map fun x => |x|).sum

lemma sum_getD_abs : ∀ l : List ℤ, ∑ i ∈ Finset.range l.length, |((l.getD i 0 : ℤ) : ℝ)| = (lnorm l : ℝ)
  | [] => by simp [lnorm]
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_getD_abs l]
    simp [lnorm, add_comm]

lemma norm1_toPoly_le (l : List ℤ) : norm1 (LP.toPoly l) ≤ (lnorm l : ℝ) := by
  rw [← sum_getD_abs]
  unfold norm1
  simp only [LP.coeff_toPoly]
  rcases Nat.lt_or_ge (LP.toPoly l).natDegree l.length with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      (fun _ _ _ => abs_nonneg _)
  · rw [← Finset.sum_range_add_sum_Ico _ (show l.length ≤ (LP.toPoly l).natDegree + 1 by omega)]
    have : ∑ i ∈ Finset.Ico l.length ((LP.toPoly l).natDegree + 1), |((l.getD i 0 : ℤ) : ℝ)| = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [List.getD_eq_default _ _ (by simp at hi; omega)]; simp
    rw [this, add_zero]

/-! ### The sign oracle with bounds -/

variable {n : ℕ}

/-- `sign_oracle` with upper bounds `X ≥ ‖G‖₁ S^{deg G}` and `D ≥ deg G`. -/
theorem sign_oracle_bd (q : ℕ) (hq : 0 < q) (c : Matrix (Fin n) (Fin n) ℤ) {ρ t : ℝ} (htq : t ^ q = ρ)
    {v : Fin n → ℝ} (hv0 : v ≠ 0) (hv : (c.map (algebraMap ℤ ℝ)) *ᵥ v = ρ • v)
    {S : ℝ} (hS : 1 ≤ S) (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (G : ℤ[X]) (hG : G ≠ 0) {X D : ℝ}
    (hX : norm1 G * S ^ G.natDegree ≤ X) (hD : (G.natDegree : ℝ) ≤ D) {a : ℝ}
    (ha : |a| ≤ S) (ht : |t| ≤ S) (hprec : D * X * |a - t| < (1 / X ^ (q * n - 1)) / 4) :
    (aeval t G = 0 ↔ |aeval a G| < (1 / X ^ (q * n - 1)) / 2) ∧
      (aeval t G ≠ 0 → (0 < aeval a G ↔ 0 < aeval t G)) := by
  have hX1 : 1 ≤ norm1 G * S ^ G.natDegree :=
    one_le_mul_of_one_le_of_one_le (norm1_ge_one hG) (one_le_pow₀ hS)
  have hXX : 1 ≤ X := hX1.trans hX
  have hXm : 0 < X ^ (q * n - 1) := by positivity
  refine sign_decide (by positivity) (fun h0 => ?_) ?_
  · have h1 := liouville_t q hq c htq hv0 hv hS hc G h0
    have h2 : (norm1 G * S ^ G.natDegree) ^ (q * n - 1) ≤ X ^ (q * n - 1) :=
      pow_le_pow_left₀ (by linarith) hX _
    rw [one_div, inv_le_iff_one_le_mul₀ hXm]
    nlinarith [abs_nonneg (aeval t G)]
  · refine (eval_sub_le G hS ha ht).trans_lt (lt_of_le_of_lt ?_ hprec)
    have hn1 : 0 ≤ norm1 G := by unfold norm1; positivity
    have hD0 : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
    have hat : 0 ≤ |a - t| := abs_nonneg _
    have : (G.natDegree : ℝ) * (norm1 G * S ^ G.natDegree) ≤ D * X :=
      mul_le_mul hD hX (by positivity) (hD0.trans hD)
    nlinarith

/-! ### The descent functional and its query polynomials -/

/-- The descent functional from the adjugate data `B_k`, row `r`, at `t`:
`ψ(e_a) = Σ_k (B_k)_{ra} (t^{qk+j} + t^{-(qk+j)})`. -/
noncomputable def psiF (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (r : Fin n) (q j : ℕ) (t : ℝ) : Fin n → ℝ :=
  fun a => ∑ k ∈ Finset.range Bs.length,
    ((Bs.getD k 0) r a : ℝ) * (t ^ (q * k + j) + (t ^ (q * k + j))⁻¹)

/-- The integer weight `w_k = Σ_a v_a (B_k)_{ra}`. -/
def wt (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (r : Fin n) (v : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ a, v a * (Bs.getD k 0) r a

/-- The monomial `c X^e`. -/
def mono (e : ℕ) (c : ℤ) : List ℤ := List.replicate e 0 ++ [c]

lemma eval_mono {S : Type*} [CommRing S] [Algebra ℤ S] (x : S) (c : ℤ) :
    ∀ e : ℕ, LP.eval x (mono e c) = algebraMap ℤ S c * x ^ e
  | 0 => by simp [mono, LP.eval]
  | e + 1 => by
    have := eval_mono x c e
    simp only [mono, List.replicate_succ, List.cons_append] at this ⊢
    simp only [LP.eval, map_zero, zero_add] at this ⊢
    rw [this]; ring

lemma eval_add {S : Type*} [CommRing S] [Algebra ℤ S] (x : S) (l m : List ℤ) :
    LP.eval x (LP.add l m) = LP.eval x l + LP.eval x m := by
  rw [LP.eval_eq, LP.eval_eq, LP.eval_eq, LP.toPoly_add, map_add]

/-- Sums of lists. -/
def sumL (F : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | m + 1 => LP.add (F m) (sumL F m)

lemma eval_sumL {S : Type*} [CommRing S] [Algebra ℤ S] (x : S) (F : ℕ → List ℤ) :
    ∀ m, LP.eval x (sumL F m) = ∑ k ∈ Finset.range m, LP.eval x (F k)
  | 0 => by simp [sumL, LP.eval]
  | m + 1 => by rw [sumL, eval_add, eval_sumL x F m, Finset.sum_range_succ, add_comm]

/-- The exponent shift `N = q (len − 1) + j`. -/
def Nsh (len q j : ℕ) : ℕ := q * (len - 1) + j

/-- **The query polynomial** `G_v = Σ_k w_k (X^{N + qk + j} + X^{N − (qk + j)})`, with `G_v(t) = t^N ψ(v)`. -/
def Gv (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (r : Fin n) (q j : ℕ) (v : Fin n → ℤ) : List ℤ :=
  sumL (fun k => LP.add (mono (Nsh Bs.length q j + (q * k + j)) (wt Bs r v k))
    (mono (Nsh Bs.length q j - (q * k + j)) (wt Bs r v k))) Bs.length

lemma eval_Gv (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (r : Fin n) (q j : ℕ) (v : Fin n → ℤ) {t : ℝ}
    (ht : 0 < t) : LP.eval t (Gv Bs r q j v) = t ^ Nsh Bs.length q j * ev (psiF Bs r q j t) v := by
  unfold Gv
  rw [eval_sumL]
  have hterm : ∀ k ∈ Finset.range Bs.length,
      LP.eval t (LP.add (mono (Nsh Bs.length q j + (q * k + j)) (wt Bs r v k))
        (mono (Nsh Bs.length q j - (q * k + j)) (wt Bs r v k))) =
      t ^ Nsh Bs.length q j * ((wt Bs r v k : ℝ) * (t ^ (q * k + j) + (t ^ (q * k + j))⁻¹)) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have hle : q * k + j ≤ Nsh Bs.length q j := by
      unfold Nsh; have : k ≤ Bs.length - 1 := by omega
      nlinarith
    rw [eval_add, eval_mono, eval_mono]
    have htp : t ^ (q * k + j) ≠ 0 := pow_ne_zero _ ht.ne'
    have e1 : t ^ (Nsh Bs.length q j - (q * k + j)) = t ^ Nsh Bs.length q j * (t ^ (q * k + j))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ htp, ← pow_add, Nat.sub_add_cancel hle]
    rw [pow_add, e1]
    simp only [algebraMap_int_eq, eq_intCast]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  unfold ev psiF wt
  simp only [Finset.sum_mul, Finset.mul_sum]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

end Exact

end QuiverMutation
