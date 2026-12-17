import QuiverMutation.Plane.Fuel

/-! # A computable sufficient outer fuel from the actual height polynomials

`levels U a J` uses polynomial lengths and **bit lengths** of coefficients,
box and Coxeter row sum. Its sufficiency at every transported order does not
require the wall theorem, termination of an uncapped reduction, or prior
knowledge of which comparisons will be equalities. -/
namespace QuiverMutation.Plane
open Matrix Dyadic Exact
variable {n : ℕ}

def totalLength (F : Fin n → List ℤ) := ∑ i, (F i).length
def totalNorm (F : Fin n → List ℤ) := ∑ i, (lnorm (F i)).toNat

lemma length_sumF (F : Fin n → List ℤ) : (sumF F).length ≤ totalLength F := by
  unfold sumF totalLength
  rw [Fin.sum_univ_def]
  induction List.finRange n with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, length_add]
    omega

lemma norm_sumF (F : Fin n → List ℤ) : lnorm (sumF F) ≤ (totalNorm F : ℤ) := by
  unfold sumF totalNorm
  rw [Fin.sum_univ_def]
  induction List.finRange n with
  | nil => simp [lnorm]
  | cons i l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, Nat.cast_add]
    refine (lnorm_add _ _).trans (add_le_add ?_ ih)
    exact Int.self_le_toNat _

lemma query_bounds (U : Mat n) (a : Fin n) (x : Vec n) {J : ℕ} (hx : ∀ i, |x i| ≤ (J:ℤ)) :
    (queryPoly U a x).length ≤ totalLength (heightPoly U a) ∧
    lnorm (queryPoly U a x) ≤ (J:ℤ) * totalNorm (heightPoly U a) := by
  unfold queryPoly
  refine ⟨(length_sumF _).trans ?_, (norm_sumF _).trans ?_⟩
  · simp [totalLength, length_scale]
  · simp only [totalNorm, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Int.toNat_of_nonneg (lnorm_nonneg _), lnorm_scale, Int.toNat_of_nonneg (lnorm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hx i) (lnorm_nonneg _)

/-- A binary exponent for bounding every height polynomial in the box at all conjugates. -/
def width (U : Mat n) (a : Fin n) (J : ℕ) : ℕ :=
  let F := heightPoly U a
  J.size + (totalNorm F).size + (rowS (Dyadic.phiU U)).size * totalLength F

def levels (U : Mat n) (a : Fin n) (J : ℕ) := n * width U a J

lemma le_pow_size (m : ℕ) : (m:ℝ) ≤ 2 ^ m.size := by
  exact_mod_cast (Nat.lt_size_self m).le

lemma query_size (U : Mat n) (a : Fin n) (x : Vec n) {J : ℕ} (hx : ∀ i, |x i| ≤ (J:ℤ))
    (hs : (1:ℝ) ≤ rowS (Dyadic.phiU U)) :
    let G := LP.toPoly (queryPoly U a x)
    norm1 G * (rowS (Dyadic.phiU U) : ℝ) ^ G.natDegree ≤ 2 ^ width U a J := by
  obtain ⟨hl,hn⟩ := query_bounds U a x hx
  let S := rowS (Dyadic.phiU U)
  let G := LP.toPoly (queryPoly U a x)
  let F := heightPoly U a
  have hn' : norm1 G ≤ (J:ℝ) * totalNorm F :=
    (norm1_toPoly_le _).trans (by exact_mod_cast hn)
  have hl' : G.natDegree ≤ totalLength F := (natDegree_toPoly_le _).trans hl
  unfold width
  dsimp only
  rw [pow_add, pow_add, pow_mul]
  apply mul_le_mul (hn'.trans (mul_le_mul (le_pow_size J) (le_pow_size _) (by positivity) (by positivity)))
    _ (by positivity) (by positivity)
  exact (pow_le_pow_right₀ hs hl').trans (pow_le_pow_left₀ (by positivity) (le_pow_size S) _)

lemma safe_orient {sg : Query n} {φ : Fin n → ℝ} (h : ExactHeight sg φ) {J : ℕ} (hJ : 1 ≤ J) :
    Safe φ J (orient fun i => decide (sg (simple i) = -1)) := by
  constructor
  · simp only [inBox, decide_eq_true_eq]
    intro i j
    simp only [orient, Pi.smul_apply, smul_eq_mul, simple, Pi.single_apply]
    split_ifs <;> simp <;> omega
  · intro i
    simp only [heights, orient, decide_eq_true_eq, ev_smul, h (simple i), sign_eq_neg_one_iff]
    split <;> push_cast <;> linarith

section Transport
variable {Q L U : Mat n} (hs : IsSkew Q) (hu : UpperLabelled Q) (sd : SpectralData Q)
  (hg : Lᵀ * companion Q * L = U) (ht : IsUnitri U)
include hs hu hg ht sd

lemma boxed_window (a : Fin n) (J : ℕ) {b : Basis n} (sb : Safe (heightRow U a sd.ρ) J b)
    (i : Fin n) : Window (((2:ℝ)^width U a J)^(n-1))⁻¹ (levels U a J)
      (heights (heightRow U a sd.ρ) b i) := by
  obtain ⟨-, -, -, -, ⟨w, hw, he⟩, hS, hc, hr⟩ :=
    seed_oracle_inputs sd hg ht (coxP hs hu hg ht) (q := 1) one_pos (t := sd.ρ) (pow_one _)
  push_cast at hc hr
  have hS : (1:ℝ) ≤ rowS (Dyadic.phiU U) := by exact_mod_cast hS
  have hb := sb.box
  simp only [inBox, decide_eq_true_eq] at hb
  have h := algebraic_window (Dyadic.phiU U) hw he hS hc (query_size U a (b.X i) (hb i) hS)
    (by rw [abs_of_pos (by linarith [sd.one_lt] : 0 < sd.ρ)]; exact hr.le)
  rw [← LP.eval_eq, eval_queryPoly hs hu sd hg ht, abs_of_nonneg (show 0 ≤ ev (heightRow U a sd.ρ) (b.X i) from sb.pos i)] at h
  exact h

/-- At a transported order, increasing the actual epoch fuel cannot alter the
returned answer. This includes rejection by a box test or a failed sweep. -/
theorem oracle_fuel (a : Fin n) (J : ℕ) {b : Basis n} (sb : Safe (heightRow U a sd.ρ) J b)
    (extra : ℕ) :
    let f := 1+n*(levels U a J+1)
    run U (oracle U a) J (f + extra) b = run U (oracle U a) J f b :=
  run_fuel (oracle_spec hs hu sd hg ht a) (fun _ h => boxed_window hs hu sd hg ht a J h) sb extra

/-- Epoch budget suffices from the actual initialized state, for every positive box size. -/
theorem initialized_fuel (a : Fin n) {J : ℕ} (hJ : 1 ≤ J) (extra : ℕ) :
    let b := orient fun i => decide (oracle U a (simple i) = -1)
    let f := 1+n*(levels U a J+1)
    run U (oracle U a) J (f + extra) b = run U (oracle U a) J f b :=
  oracle_fuel hs hu sd hg ht a J (safe_orient (oracle_spec hs hu sd hg ht a) hJ) extra

end Transport
end QuiverMutation.Plane
