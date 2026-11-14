import QuiverMutation.WildDeg

/-!
# The arrow inequality (`docs/combinatorial-M/PROOF.md`, Theorem 1)

Let `Q` be a connected wild quiver with positive eigenvectors `a = y⁺` (`Φa = ρa`) and `c = y⁻`
(`Φc = ρ⁻¹c`), and `r = c/a`. Then for every arrow `k → l`,
`r_k < r_l < ρ² r_k` (`arrow_ineq`).

The proof is the flow argument: `f(k,l) = c_k A_{kl} a_l` with `A = ρN + Nᵀ` is a circulation
(in- and outflow at `k` are both `(1+ρ) a_k c_k`, by the eigen-equations), the ratio
`f(l,k)/f(k,l)` is `ρ^{±δ}` along an edge, and at an edge where it is maximal (`T`) conservation at
both ends gives `(1+T)² ρ b² ≤ T(1+ρ)²`, so `T ≤ ρ`. If `T = ρ`, all inequalities are equalities,
which propagates along the connected quiver and forces every vertex to have weighted degree `2`,
contradicting wildness (`wild_deg3`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace ArrowIneq

/-- Arrow weights `W k l = b_{kl}⁺`. -/
noncomputable def W (B : Mat n) (k l : Fin n) : ℝ := ppR (B k l)

/-- The flow `f(k, l) = c_k A_{kl} a_l`, `A = ρN + Nᵀ`. -/
noncomputable def flow (B : Mat n) (ρ : ℝ) (a c : Fin n → ℝ) (k l : Fin n) : ℝ :=
  c k * (ρ * W B k l + W B l k) * a l

/-! ### A conservation lemma -/

/-- At a vertex `i` of a nonnegative circulation `g` where the ratio `g(j,i)/g(i,j) = T > 1` is
maximal among the edges at `i`, the flow along `{i,j}` is at most the throughput at `i`; in the
equality case every other edge at `i` has ratio exactly `1/T`. -/
lemma side {g : Fin n → Fin n → ℝ} (hg : ∀ k l, 0 ≤ g k l) {i j : Fin n} {T : ℝ} (hT : 1 < T)
    (hcons : ∑ l, g l i = ∑ l, g i l) (hji : g j i = T * g i j)
    (hmax : ∀ l, g i l ≤ T * g l i) :
    g i j + g j i ≤ ∑ l, g l i ∧
      (∑ l, g l i = g i j + g j i → ∀ l, l ≠ j → g i l = T * g l i) := by
  have hIn := Finset.add_sum_erase Finset.univ (fun l => g l i) (Finset.mem_univ j)
  have hOut := Finset.add_sum_erase Finset.univ (fun l => g i l) (Finset.mem_univ j)
  set X := ∑ l ∈ Finset.univ.erase j, g l i
  set Y := ∑ l ∈ Finset.univ.erase j, g i l
  have hYX : Y ≤ T * X := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ => hmax l
  have hgij := hg i j
  have key : g i j ≤ X := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 hT) (sub_pos.2 h)]
  refine ⟨by linarith, fun heq => ?_⟩
  have hX : X = g i j := by linarith
  have hsum : ∑ l ∈ Finset.univ.erase j, (T * g l i - g i l) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; nlinarith
  have hnn : ∀ l ∈ Finset.univ.erase j, 0 ≤ T * g l i - g i l := fun l _ => by
    linarith [hmax l]
  intro l hl
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum l
    (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
  linarith

section Flow

variable {B : Mat n} {ρ : ℝ} {a c : Fin n → ℝ}

lemma W_nonneg (k l : Fin n) : 0 ≤ W B k l := ppR_nonneg _

lemma skew_swap (hskew : IsSkew B) (k l : Fin n) : B l k = -B k l := by
  linarith [hskew k l, hskew l k]

lemma W_add (hskew : IsSkew B) (k l : Fin n) : W B k l + W B l k = |(B k l : ℝ)| := by
  unfold W; rw [skew_swap hskew k l]; exact ppR_add_neg _

lemma W_mul (hskew : IsSkew B) (k l : Fin n) : W B k l * W B l k = 0 := by
  unfold W; rw [skew_swap hskew k l]
  rcases le_total 0 (B k l) with h | h
  · rw [ppR_of_nonpos (show -B k l ≤ 0 by linarith), mul_zero]
  · rw [ppR_of_nonpos h, zero_mul]

lemma flow_nonneg (hρ : 1 < ρ) (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (k l : Fin n) :
    0 ≤ flow B ρ a c k l := by
  unfold flow
  have := W_nonneg (B := B) k l
  have := W_nonneg (B := B) l k
  have := ha l; have := hc k
  positivity

lemma flow_pos (hskew : IsSkew B) (hρ : 1 < ρ) (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
    {k l : Fin n} (h : B k l ≠ 0) : 0 < flow B ρ a c k l := by
  unfold flow
  have h1 := W_add hskew k l
  have h2 : 0 < |(B k l : ℝ)| := abs_pos.2 (by exact_mod_cast h)
  have h3 := W_nonneg (B := B) k l
  have h4 : 0 < ρ * W B k l + W B l k := by nlinarith
  exact mul_pos (mul_pos (hc k) h4) (ha l)

lemma flow_zero (hskew : IsSkew B) {k l : Fin n} (h : B k l = 0) : flow B ρ a c k l = 0 := by
  have h1 : W B k l = 0 := by unfold W; rw [h]; simp [ppR]
  have h2 : W B l k = 0 := by unfold W; rw [skew_swap hskew k l, h]; simp [ppR]
  simp [flow, h1, h2]

lemma flow_mul (hskew : IsSkew B) (k l : Fin n) :
    flow B ρ a c k l * flow B ρ a c l k = ρ * (B k l : ℝ) ^ 2 * (a k * c k) * (a l * c l) := by
  have h1 := W_add hskew k l
  have h2 := W_mul hskew k l
  have hsq : (B k l : ℝ) ^ 2 = (W B k l + W B l k) ^ 2 := by rw [h1, sq_abs]
  unfold flow
  rw [hsq]
  have e : (ρ * W B k l + W B l k) * (ρ * W B l k + W B k l) =
      ρ * (W B k l + W B l k) ^ 2 + (ρ - 1) ^ 2 * (W B k l * W B l k) := by ring
  calc c k * (ρ * W B k l + W B l k) * a l * (c l * (ρ * W B l k + W B k l) * a k)
      = (ρ * W B k l + W B l k) * (ρ * W B l k + W B k l) * (a k * c k) * (a l * c l) := by ring
    _ = _ := by rw [e, h2]; ring

lemma out_eq (hEa : EigEq B ρ a) (k : Fin n) :
    ∑ l, flow B ρ a c k l = (1 + ρ) * a k * c k := by
  have e : ∑ l, flow B ρ a c k l =
      c k * (∑ j, ppR (B j k) * a j + ρ * ∑ j, ppR (B k j) * a j) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [flow, W]; ring
  rw [e, ← hEa k]; ring

lemma in_eq (hρ : 1 < ρ) (hEc : EigEq B ρ⁻¹ c) (k : Fin n) :
    ∑ l, flow B ρ a c l k = (1 + ρ) * a k * c k := by
  have hρ0 : ρ ≠ 0 := by linarith
  have h' : (1 + ρ) * c k = ρ * ∑ j, ppR (B j k) * c j + ∑ j, ppR (B k j) * c j := by
    have e1 : (1 + ρ) * c k = ρ * ((1 + ρ⁻¹) * c k) := by
      rw [← mul_assoc, mul_add, mul_one, mul_inv_cancel₀ hρ0]; ring
    rw [e1, hEc k, mul_add, ← mul_assoc ρ ρ⁻¹, mul_inv_cancel₀ hρ0, one_mul]
  have e : ∑ l, flow B ρ a c l k =
      a k * (ρ * ∑ j, ppR (B j k) * c j + ∑ j, ppR (B k j) * c j) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [flow, W]; ring
  rw [e, ← h']; ring

/-! ### The main argument -/

variable (hskew : IsSkew B) (hρ : 1 < ρ) (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
  (hEa : EigEq B ρ a) (hEc : EigEq B ρ⁻¹ c)
include hskew hρ ha hc hEa hEc

/-- At an edge `{i, j}` where `f(j,i)/f(i,j) = T > 1` is the maximal ratio, the flow along the
edge is at most the throughput at both ends (with the equality clauses). -/
lemma pair {T : ℝ} (hT : 1 < T) (hmax : ∀ k l, flow B ρ a c l k ≤ T * flow B ρ a c k l)
    {i j : Fin n} (hji : flow B ρ a c j i = T * flow B ρ a c i j) :
    flow B ρ a c i j + flow B ρ a c j i ≤ (1 + ρ) * a i * c i ∧
    flow B ρ a c i j + flow B ρ a c j i ≤ (1 + ρ) * a j * c j ∧
    ((1 + ρ) * a i * c i = flow B ρ a c i j + flow B ρ a c j i →
      ∀ l, l ≠ j → flow B ρ a c i l = T * flow B ρ a c l i) ∧
    ((1 + ρ) * a j * c j = flow B ρ a c i j + flow B ρ a c j i →
      ∀ l, l ≠ i → flow B ρ a c l j = T * flow B ρ a c j l) := by
  have hg := flow_nonneg (B := B) hρ ha hc
  -- at `i`
  obtain ⟨hi1, hi2⟩ := side hg hT (by rw [in_eq hρ hEc, out_eq hEa]) hji (fun l => hmax l i)
  rw [in_eq hρ hEc] at hi1 hi2
  -- at `j`, for the reversed circulation
  obtain ⟨hj1, hj2⟩ := side (g := fun k l => flow B ρ a c l k) (i := j) (j := i)
    (fun k l => hg l k) hT (by simp only; rw [in_eq hρ hEc, out_eq hEa]) hji
    (fun l => hmax j l)
  rw [out_eq hEa] at hj1 hj2
  exact ⟨hi1, by linarith, hi2, fun h l hl => hj2 (by linarith) l hl⟩


/-- **An extremal edge** (ratio exactly `ρ`, the maximum): it is a single arrow, `a c` agrees at its
ends, and every other edge at its ends is extremal. -/
lemma extremal (hmax : ∀ k l, flow B ρ a c l k ≤ ρ * flow B ρ a c k l) {i j : Fin n}
    (hij : B i j ≠ 0) (hji : flow B ρ a c j i = ρ * flow B ρ a c i j) :
    (B i j : ℝ) ^ 2 = 1 ∧ a i * c i = a j * c j ∧
    (∀ l, l ≠ j → flow B ρ a c i l = ρ * flow B ρ a c l i) ∧
    (∀ l, l ≠ i → flow B ρ a c l j = ρ * flow B ρ a c j l) := by
  obtain ⟨hAi, hAj, heqi, heqj⟩ := pair hskew hρ ha hc hEa hEc hρ hmax hji
  have hprod := flow_mul (a := a) (c := c) (ρ := ρ) hskew i j
  have hwi : 0 < a i * c i := mul_pos (ha i) (hc i)
  have hwj : 0 < a j * c j := mul_pos (ha j) (hc j)
  have hb : (1 : ℝ) ≤ (B i j : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ B i j ^ 2 := by
      have := sq_nonneg (B i j); have : B i j ^ 2 ≠ 0 := pow_ne_zero 2 hij
      omega
    exact_mod_cast this
  set F := flow B ρ a c i j
  have hF : 0 < F := flow_pos hskew hρ ha hc hij
  set S := F + flow B ρ a c j i
  have hS : S = (1 + ρ) * F := by simp only [S]; rw [hji]; ring
  set A := (1 + ρ) * a i * c i
  set A' := (1 + ρ) * a j * c j
  have hA0 : 0 < A := by simp only [A]; have : 0 < 1 + ρ := by linarith
                         rw [mul_assoc]; exact mul_pos this hwi
  have hA'0 : 0 < A' := by simp only [A']; have : 0 < 1 + ρ := by linarith
                           rw [mul_assoc]; exact mul_pos this hwj
  have hS0 : 0 < S := by rw [hS]; exact mul_pos (by linarith) hF
  -- `ρ S² = (1+ρ)² ρ b² w_i w_j` and `S² ≤ A A' = (1+ρ)² w_i w_j`
  have hTS : ρ * (S * S) = (1 + ρ) ^ 2 * (ρ * (B i j : ℝ) ^ 2 * (a i * c i) * (a j * c j)) := by
    rw [← hprod, hji, hS]; ring
  have hAA : A * A' = (1 + ρ) ^ 2 * ((a i * c i) * (a j * c j)) := by simp only [A, A']; ring
  have hSS : S * S ≤ A * A' := mul_le_mul hAi hAj hS0.le hA0.le
  have hρ0 : 0 < ρ := by linarith
  have hw2 : 0 < (a i * c i) * (a j * c j) := mul_pos hwi hwj
  have hb1 : (B i j : ℝ) ^ 2 = 1 := by
    have h1 : (1 + ρ) ^ 2 * ((B i j : ℝ) ^ 2 * ((a i * c i) * (a j * c j))) ≤
        (1 + ρ) ^ 2 * ((a i * c i) * (a j * c j)) := by
      have := mul_le_mul_of_nonneg_left hSS hρ0.le
      rw [hTS, hAA] at this
      have e : (1 + ρ) ^ 2 * (ρ * (B i j : ℝ) ^ 2 * (a i * c i) * (a j * c j)) =
          ρ * ((1 + ρ) ^ 2 * ((B i j : ℝ) ^ 2 * ((a i * c i) * (a j * c j)))) := by ring
      rw [e] at this
      have e2 : ρ * ((1 + ρ) ^ 2 * ((a i * c i) * (a j * c j))) =
          ρ * ((1 + ρ) ^ 2 * ((a i * c i) * (a j * c j))) := rfl
      exact le_of_mul_le_mul_left this hρ0
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    have h3 : (B i j : ℝ) ^ 2 ≤ 1 := by
      by_contra h; push Not at h; nlinarith
    linarith
  have hSA : S * S = A * A' := by
    have := hTS; rw [hb1] at this
    have : ρ * (S * S) = ρ * (A * A') := by rw [this, hAA]; ring
    exact mul_left_cancel₀ hρ0.ne' this
  have hAS : A = S := by
    by_contra h
    have hlt : S < A := lt_of_le_of_ne hAi (Ne.symm h)
    have : S * S < A * A' := by nlinarith
    linarith
  have hA'S : A' = S := by
    by_contra h
    have hlt : S < A' := lt_of_le_of_ne hAj (Ne.symm h)
    have : S * S < A * A' := by nlinarith
    linarith
  refine ⟨hb1, ?_, heqi hAS, heqj hA'S⟩
  have : A = A' := hAS.trans hA'S.symm
  simp only [A, A'] at this
  have h1 : (1 + ρ) * (a i * c i) = (1 + ρ) * (a j * c j) := by linarith
  exact mul_left_cancel₀ (by linarith) h1

/-- At an extremal edge with `b = ±1` and `a c = w` at both ends, the flow along the edge is
`(1+ρ) w`. -/
lemma edge_sum {w : ℝ} (hw : 0 < w) {k m : Fin n} (h : B k m ≠ 0) (hb1 : (B k m : ℝ) ^ 2 = 1)
    (hwk : a k * c k = w) (hwm : a m * c m = w)
    (hext : flow B ρ a c m k = ρ * flow B ρ a c k m ∨ flow B ρ a c k m = ρ * flow B ρ a c m k) :
    flow B ρ a c k m + flow B ρ a c m k = (1 + ρ) * w := by
  have hρ0 : 0 < ρ := by linarith
  have hp := flow_mul (a := a) (c := c) (ρ := ρ) hskew k m
  rw [hb1, hwk, hwm] at hp
  have hkm := flow_pos hskew hρ ha hc h
  have hmk := flow_pos hskew hρ ha hc (by rw [skew_swap hskew k m]; exact neg_ne_zero.2 h)
  have key : ∀ x y : ℝ, 0 < x → x * (ρ * x) = ρ * 1 * w * w → x = w ∧ x + ρ * x = (1 + ρ) * w :=
    by
    intro x y hx hxy
    have h1 : ρ * ((x - w) * (x + w)) = 0 := by linear_combination hxy
    have h2 := (mul_eq_zero.1 h1).resolve_left hρ0.ne'
    have h3 : x = w := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · linarith
      · linarith
    exact ⟨h3, by rw [h3]; ring⟩
  rcases hext with h2 | h2
  · rw [h2] at hp ⊢; exact (key _ 0 hkm hp).2
  · rw [h2] at hp ⊢
    have := (key _ 0 hmk (by linear_combination hp)).2
    linarith

/-- **No extremal edge**: the ratio `ρ` is never attained. If it were, every edge would be an
extremal single arrow with `a c` constant, so every vertex would have weighted degree `2`. -/
lemma no_extremal (hconn : IsConnected B) (hwild : ∃ z, 3 ≤ ∑ x, |B z x|)
    (hmax : ∀ k l, flow B ρ a c l k ≤ ρ * flow B ρ a c k l) {i j : Fin n} (hij : B i j ≠ 0)
    (hji : flow B ρ a c j i = ρ * flow B ρ a c i j) : False := by
  have hswap : ∀ {k m : Fin n}, B k m ≠ 0 → B m k ≠ 0 := fun {k m} h => by
    rw [skew_swap hskew k m]; exact neg_ne_zero.2 h
  -- extremal pairs
  have hstep : ∀ k m, (∃ l, (B k l ≠ 0 ∧ flow B ρ a c l k = ρ * flow B ρ a c k l) ∨
      (B l k ≠ 0 ∧ flow B ρ a c k l = ρ * flow B ρ a c l k)) → B k m ≠ 0 →
      flow B ρ a c m k = ρ * flow B ρ a c k m ∨ flow B ρ a c k m = ρ * flow B ρ a c m k := by
    intro k m ⟨l, hl⟩ hkm
    rcases hl with ⟨hkl, hlk⟩ | ⟨hlk, hkl⟩
    · by_cases hml : m = l
      · subst hml; exact Or.inl hlk
      · exact Or.inr ((extremal hskew hρ ha hc hEa hEc hmax hkl hlk).2.2.1 m hml)
    · by_cases hml : m = l
      · subst hml; exact Or.inr hkl
      · exact Or.inl ((extremal hskew hρ ha hc hEa hEc hmax hlk hkl).2.2.2 m hml)
  have hV : ∀ k, ∃ l, (B k l ≠ 0 ∧ flow B ρ a c l k = ρ * flow B ρ a c k l) ∨
      (B l k ≠ 0 ∧ flow B ρ a c k l = ρ * flow B ρ a c l k) := by
    intro k
    induction hconn i k with
    | refl => exact ⟨j, Or.inl ⟨hij, hji⟩⟩
    | @tail b d _ hadj ih =>
      rcases hstep b d ih hadj with h | h
      · exact ⟨b, Or.inr ⟨hadj, h⟩⟩
      · exact ⟨b, Or.inl ⟨hswap hadj, h⟩⟩
  have hedge : ∀ k m, B k m ≠ 0 →
      flow B ρ a c m k = ρ * flow B ρ a c k m ∨ flow B ρ a c k m = ρ * flow B ρ a c m k :=
    fun k m h => hstep k m (hV k) h
  have hfacts : ∀ k m, B k m ≠ 0 → (B k m : ℝ) ^ 2 = 1 ∧ a k * c k = a m * c m := by
    intro k m h
    rcases hedge k m h with h2 | h2
    · exact ⟨(extremal hskew hρ ha hc hEa hEc hmax h h2).1,
        (extremal hskew hρ ha hc hEa hEc hmax h h2).2.1⟩
    · obtain ⟨e1, e2, -⟩ := extremal hskew hρ ha hc hEa hEc hmax (hswap h) h2
      refine ⟨?_, e2.symm⟩
      rw [skew_swap hskew k m] at e1; push_cast at e1; rwa [neg_sq] at e1
  set w := a i * c i
  have hwc : ∀ k, a k * c k = w := by
    intro k
    induction hconn i k with
    | refl => rfl
    | tail _ hadj ih => rw [← (hfacts _ _ hadj).2, ih]
  have hw0 : 0 < w := mul_pos (ha i) (hc i)
  have hdeg : ∀ k, ∑ m, |(B k m : ℝ)| = 2 := by
    intro k
    have hterm : ∀ m, flow B ρ a c k m + flow B ρ a c m k = (1 + ρ) * w * |(B k m : ℝ)| := by
      intro m
      by_cases h : B k m = 0
      · rw [flow_zero hskew h, flow_zero hskew (by rw [skew_swap hskew k m, h]; simp), h]; simp
      · obtain ⟨hb1, -⟩ := hfacts k m h
        have habs : |(B k m : ℝ)| = 1 := by
          have := sq_abs (B k m : ℝ); rw [hb1] at this
          nlinarith [abs_nonneg (B k m : ℝ)]
        rw [habs, mul_one]
        exact edge_sum hskew hρ ha hc hEa hEc hw0 h hb1 (hwc k) (hwc m) (hedge k m h)
    have hsum : ∑ m, (flow B ρ a c k m + flow B ρ a c m k) = 2 * ((1 + ρ) * w) := by
      rw [Finset.sum_add_distrib, out_eq hEa, in_eq hρ hEc, mul_assoc, hwc k]; ring
    simp only [hterm, ← Finset.mul_sum] at hsum
    have h1 : 0 < (1 + ρ) * w := mul_pos (by linarith) hw0
    have := mul_left_cancel₀ h1.ne' (hsum.trans (mul_comm _ _))
    linarith
  obtain ⟨z, hz⟩ := hwild
  have h1 : ((∑ x, |B z x| : ℤ) : ℝ) = 2 := by push_cast; exact hdeg z
  have h2 : ((3 : ℤ) : ℝ) ≤ ((∑ x, |B z x| : ℤ) : ℝ) := by exact_mod_cast hz
  rw [h1] at h2; norm_num at h2

/-- **The arrow inequality, flow form**: along every edge the flow ratio is `< ρ`. -/
theorem ratio_lt (hconn : IsConnected B) (hwild : ∃ z, 3 ≤ ∑ x, |B z x|) {k l : Fin n}
    (hkl : B k l ≠ 0) : flow B ρ a c l k < ρ * flow B ρ a c k l := by
  have hg := flow_nonneg (B := B) hρ ha hc
  have hpos : ∀ {k l}, B k l ≠ 0 → 0 < flow B ρ a c k l := fun h => flow_pos hskew hρ ha hc h
  -- the maximal ratio
  set E := Finset.univ.filter fun p : Fin n × Fin n => B p.1 p.2 ≠ 0
  have hE : E.Nonempty := ⟨(k, l), Finset.mem_filter.2 ⟨Finset.mem_univ _, hkl⟩⟩
  set R : Fin n × Fin n → ℝ := fun p => flow B ρ a c p.2 p.1 / flow B ρ a c p.1 p.2
  obtain ⟨⟨i, j⟩, hp0, hRmax⟩ := E.exists_max_image R hE
  have hij : B i j ≠ 0 := (Finset.mem_filter.1 hp0).2
  set T := R (i, j)
  have hji0 : B j i ≠ 0 := by rw [skew_swap hskew i j]; exact neg_ne_zero.2 hij
  have hT0 : 0 < T := div_pos (hpos hji0) (hpos hij)
  have hmax : ∀ k l, flow B ρ a c l k ≤ T * flow B ρ a c k l := by
    intro k l
    by_cases h : B k l = 0
    · rw [flow_zero hskew (by rw [skew_swap hskew k l, h]; simp), flow_zero hskew h, mul_zero]
    · have := hRmax (k, l) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp only [R, T] at this ⊢
      rwa [div_le_iff₀ (hpos h)] at this
  have hji : flow B ρ a c j i = T * flow B ρ a c i j := by
    simp only [T, R]; field_simp [(hpos hij).ne']
  by_contra hcon
  push Not at hcon
  have hTρ : ρ ≤ T := by
    have h1 := hmax k l
    have h2 := hpos hkl
    nlinarith
  have hT1 : 1 < T := by linarith
  -- the product identity at `(i, j)`
  have hprod := flow_mul (a := a) (c := c) (ρ := ρ) hskew i j
  have hwi : 0 < a i * c i := mul_pos (ha i) (hc i)
  have hwj : 0 < a j * c j := mul_pos (ha j) (hc j)
  have hb : (1 : ℝ) ≤ (B i j : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ B i j ^ 2 := by
      have := sq_nonneg (B i j); have : B i j ^ 2 ≠ 0 := pow_ne_zero 2 hij
      omega
    exact_mod_cast this
  obtain ⟨hAi, hAj, heqi, heqj⟩ := pair hskew hρ ha hc hEa hEc hT1 hmax hji
  set F := flow B ρ a c i j
  have hF : 0 < F := hpos hij
  set S := F + flow B ρ a c j i
  have hS : S = (1 + T) * F := by simp only [S]; rw [hji]; ring
  -- `S² ≤ (1+ρ)² w_i w_j` and `T S² = (1+T)² ρ b² w_i w_j`
  have hSS : S * S ≤ ((1 + ρ) * a i * c i) * ((1 + ρ) * a j * c j) :=
    mul_le_mul hAi hAj (by rw [hS]; exact mul_nonneg (by linarith) hF.le)
      (mul_nonneg (mul_nonneg (by linarith) (ha i).le) (hc i).le)
  have hTS : T * (S * S) = (1 + T) ^ 2 * (ρ * (B i j : ℝ) ^ 2 * (a i * c i) * (a j * c j)) := by
    rw [← hprod, hji, hS]; ring
  have hmain : (1 + T) ^ 2 * ρ * (B i j : ℝ) ^ 2 ≤ T * (1 + ρ) ^ 2 := by
    have h1 : T * (S * S) ≤ T * (((1 + ρ) * a i * c i) * ((1 + ρ) * a j * c j)) :=
      mul_le_mul_of_nonneg_left hSS hT0.le
    rw [hTS] at h1
    have h2 : 0 < (a i * c i) * (a j * c j) := mul_pos hwi hwj
    have e : T * (((1 + ρ) * a i * c i) * ((1 + ρ) * a j * c j)) =
        (T * (1 + ρ) ^ 2) * ((a i * c i) * (a j * c j)) := by ring
    rw [e] at h1
    have e2 : (1 + T) ^ 2 * (ρ * (B i j : ℝ) ^ 2 * (a i * c i) * (a j * c j)) =
        ((1 + T) ^ 2 * ρ * (B i j : ℝ) ^ 2) * ((a i * c i) * (a j * c j)) := by ring
    rw [e2] at h1
    exact le_of_mul_le_mul_right h1 h2
  -- hence `T = ρ` and `b_ij = ±1`
  have hTeq : T = ρ := by
    have h1 : (1 + T) ^ 2 * ρ ≤ T * (1 + ρ) ^ 2 := by
      have : (1 + T) ^ 2 * ρ * 1 ≤ (1 + T) ^ 2 * ρ * (B i j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      linarith
    have h2 : (T - ρ) * (1 - ρ * T) ≥ 0 := by nlinarith
    have h3 : 1 - ρ * T < 0 := by nlinarith
    have h4 : T - ρ ≤ 0 := by
      by_contra h; push Not at h; nlinarith [mul_pos h (neg_pos.2 h3)]
    linarith
  rw [hTeq] at hmax hji
  exact no_extremal hskew hρ ha hc hEa hEc hconn hwild hmax hij hji

end Flow

end ArrowIneq

open ArrowIneq in
/-- **Theorem 1 (the arrow inequality).** For a connected wild acyclic quiver and `r = y⁻/y⁺`,
every arrow `k → l` has `r_k < r_l < ρ² r_k`. -/
theorem arrow_ineq {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {k l : Fin n} (hkl : 0 < B k l) :
    sd.ym k / sd.yp k < sd.ym l / sd.yp l ∧ sd.ym l / sd.yp l < sd.ρ ^ 2 * (sd.ym k / sd.yp k) := by
  have hEa : EigEq B sd.ρ sd.yp := (eigEq_iff_coxeter hskew hup _ _).2 sd.yp_eig
  have hEc : EigEq B sd.ρ⁻¹ sd.ym := (eigEq_iff_coxeter hskew hup _ _).2 sd.ym_eig
  have hw3 := wild_deg3 hskew hup hwild
  have hlk : B l k ≠ 0 := by rw [skew_swap hskew k l]; exact neg_ne_zero.2 hkl.ne'
  have h1 := ratio_lt hskew sd.one_lt sd.yp_pos sd.ym_pos hEa hEc hconn hw3 hkl.ne'
  have h2 := ratio_lt hskew sd.one_lt sd.yp_pos sd.ym_pos hEa hEc hconn hw3 hlk
  have hWkl : W B k l = B k l := ppR_of_nonneg hkl.le
  have hWlk : W B l k = 0 := by
    unfold W; rw [skew_swap hskew k l]; exact ppR_of_nonpos (by linarith)
  simp only [flow, hWkl, hWlk] at h1 h2
  have hb : (0 : ℝ) < B k l := by exact_mod_cast hkl
  have hak := sd.yp_pos k; have hal := sd.yp_pos l
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  have hρb : 0 < sd.ρ * B k l := mul_pos hρ hb
  constructor
  · rw [div_lt_div_iff₀ hak hal]
    have e1 : sd.ym k * (sd.ρ * B k l + 0) * sd.yp l = (sd.ρ * B k l) * (sd.ym k * sd.yp l) := by
      ring
    have e2 : sd.ρ * (sd.ym l * (sd.ρ * 0 + B k l) * sd.yp k) =
        (sd.ρ * B k l) * (sd.ym l * sd.yp k) := by ring
    rw [e1, e2] at h2
    exact lt_of_mul_lt_mul_left h2 hρb.le
  · rw [← mul_div_assoc, div_lt_div_iff₀ hal hak]
    have e1 : sd.ym l * (sd.ρ * 0 + B k l) * sd.yp k = (B k l : ℝ) * (sd.ym l * sd.yp k) := by
      ring
    have e2 : sd.ρ * (sd.ym k * (sd.ρ * B k l + 0) * sd.yp l) =
        (B k l : ℝ) * (sd.ρ ^ 2 * sd.ym k * sd.yp l) := by ring
    rw [e1, e2] at h1
    exact lt_of_mul_lt_mul_left h1 hb.le

/-- **Corollary 1.1** (`ℓ⁺(y⁺) > 0`, without representation theory): summing the flows,
`(1+ρ) χ(y⁻, y⁺) = Σ_{k→l} b (y⁻_l y⁺_k - y⁻_k y⁺_l)`, and each term is positive by Theorem 1. -/
theorem ellP_yp_pos_comb {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) :
    0 < ellP sd ⬝ᵥ sd.yp := by
  have hEa : EigEq B sd.ρ sd.yp := (eigEq_iff_coxeter hskew hup _ _).2 sd.yp_eig
  have hU : ∀ k j, toReal (companion B) k j = (if k = j then 1 else 0) - ppR (B k j) := by
    intro k j
    simp only [toReal, map_apply, Int.coe_castRingHom]; exact companion_real hskew hup k j
  set P := ∑ k, ∑ j, sd.ym k * ppR (B k j) * sd.yp j
  set Q := ∑ k, ∑ j, ppR (B k j) * sd.ym j * sd.yp k
  have hrow : ∀ j, (ellP sd) j = sd.ym j - ∑ k, sd.ym k * ppR (B k j) := by
    intro j
    simp only [ellP, vecMul, dotProduct, hU, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hchi : ellP sd ⬝ᵥ sd.yp = ∑ k, sd.ym k * sd.yp k - P := by
    simp only [dotProduct, hrow, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, P]
    congr 1
    exact Finset.sum_comm
  have heig : (1 + sd.ρ) * ∑ k, sd.ym k * sd.yp k = Q + sd.ρ * P := by
    calc (1 + sd.ρ) * ∑ k, sd.ym k * sd.yp k = ∑ k, sd.ym k * ((1 + sd.ρ) * sd.yp k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, sd.ym k * (∑ j, ppR (B j k) * sd.yp j + sd.ρ * ∑ j, ppR (B k j) * sd.yp j) :=
          Finset.sum_congr rfl fun k _ => by rw [hEa k]
      _ = (∑ k, ∑ j, ppR (B j k) * sd.ym k * sd.yp j) + sd.ρ * P := by
          simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, P]
          congr 1
          · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
          · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      _ = Q + sd.ρ * P := by
          congr 1; simp only [Q]; exact Finset.sum_comm
  -- `(1+ρ) χ = Q - P`, a sum of positive terms over the arrows
  have hkey : (1 + sd.ρ) * (ellP sd ⬝ᵥ sd.yp) =
      ∑ k, ∑ j, ppR (B k j) * (sd.ym j * sd.yp k - sd.ym k * sd.yp j) := by
    rw [hchi, mul_sub, heig]
    simp only [Q, P, mul_sub, Finset.sum_sub_distrib]
    have : ∑ k, ∑ j, sd.ym k * ppR (B k j) * sd.yp j =
        ∑ k, ∑ j, ppR (B k j) * (sd.ym k * sd.yp j) :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    have : ∑ k, ∑ j, ppR (B k j) * sd.ym j * sd.yp k =
        ∑ k, ∑ j, ppR (B k j) * (sd.ym j * sd.yp k) :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have hterm : ∀ k j, 0 ≤ ppR (B k j) * (sd.ym j * sd.yp k - sd.ym k * sd.yp j) := by
    intro k j
    by_cases h : 0 < B k j
    · have := (arrow_ineq hskew hup hconn hwild sd h).1
      rw [div_lt_div_iff₀ (sd.yp_pos k) (sd.yp_pos j)] at this
      exact mul_nonneg (ppR_nonneg _) (by linarith)
    · rw [ppR_of_nonpos (not_lt.1 h), zero_mul]
  -- some arrow exists
  obtain ⟨z, hz⟩ := wild_deg3 hskew hup hwild
  obtain ⟨x, hx⟩ : ∃ x, B z x ≠ 0 := by
    by_contra h; push Not at h; simp [h] at hz
  obtain ⟨k, j, hkj⟩ : ∃ k j, 0 < B k j := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨x, z, by linarith [ArrowIneq.skew_swap hskew z x]⟩
    · exact ⟨z, x, h⟩
  have hpos : 0 < ppR (B k j) * (sd.ym j * sd.yp k - sd.ym k * sd.yp j) := by
    have := (arrow_ineq hskew hup hconn hwild sd hkj).1
    rw [div_lt_div_iff₀ (sd.yp_pos k) (sd.yp_pos j)] at this
    rw [ppR_of_nonneg hkj.le]
    exact mul_pos (by exact_mod_cast hkj) (by linarith)
  have hsum : 0 < ∑ k, ∑ j, ppR (B k j) * (sd.ym j * sd.yp k - sd.ym k * sd.yp j) :=
    Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun j _ => hterm k j)
      ⟨k, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hterm k j) ⟨j, Finset.mem_univ _, hpos⟩⟩
  rw [← hkey] at hsum
  exact pos_of_mul_pos_right hsum (by linarith [sd.one_lt])

end QuiverMutation
