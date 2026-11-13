import QuiverMutation.PerronLimit
import QuiverMutation.Trace
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Indefinite Cartan form implies wild

For an upper labelled acyclic quiver `Q` with companion `U` (so `U + Uᵀ` is the Cartan matrix and
`U Φ = -Uᵀ`), `λ` is an eigenvalue of `Φ` if and only if `det(λU + Uᵀ) = 0`. If the Cartan form is
not positive semidefinite, there is such a `λ > 1`. The argument (in the spirit of Howlett's, but
without Perron–Frobenius) uses only that `A(λ) = λU + Uᵀ` has nonpositive off-diagonal entries:

* call `A(λ)` *positive* if `A(λ) u > 0` for some `u > 0`; this is an open condition;
* for large `λ`, `A(λ)` is positive (`A(λ) = λ(U + λ⁻¹Uᵀ)` and `U U⁻¹ 𝟙 = 𝟙` with `U⁻¹ ≥ 0`);
* just above `λ = 1` it is not: a minimizer `y` of `vᵀ(U + Uᵀ)v < 0` on the standard simplex gives
  `A(λ)ᵀ y ≤ 0` (first-order conditions), which rules out `u > 0` with `A(λ)u > 0`;
* at `λ* = sup{λ : A(λ) not positive}`, `A(λ*)` is singular: otherwise `x = A(λ*)⁻¹ 𝟙` is positive by
  the monotonicity of positive `Z`-matrices just above `λ*`, so `A(λ*)` would be positive.

No connectivity is needed.
-/

namespace QuiverMutation

open Matrix Filter Topology

variable {n : ℕ}

namespace WildPSD

/-- `A(t) = tU + Uᵀ`. -/
def Amat (U : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := t • U + Uᵀ

/-- Nonpositive off-diagonal entries. -/
def IsZ (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j, i ≠ j → A i j ≤ 0

/-- `A u > 0` for some `u > 0`. -/
def Pos (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ u : Fin n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (A *ᵥ u) i

lemma isZ_Amat {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsZ U) {t : ℝ} (ht : 0 ≤ t) :
    IsZ (Amat U t) := by
  intro i j hij
  simp only [Amat, add_apply, smul_apply, transpose_apply, smul_eq_mul]
  have := hU i j hij; have := hU j i hij.symm
  nlinarith

lemma Amat_mulVec_apply (U : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (Amat U t *ᵥ x) i = t * (U *ᵥ x) i + (Uᵀ *ᵥ x) i := by
  simp only [Amat, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Monotonicity**: a `Z`-matrix with `Au > 0` for some `u > 0` satisfies `Ax ≥ 0 ⇒ x ≥ 0`. -/
lemma nonneg_of_mulVec_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hZ : IsZ A) {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) (hAu : ∀ i, 0 < (A *ᵥ u) i) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ (A *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  by_contra h
  push Not at h
  obtain ⟨i0, hi0⟩ := h
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => x i / u i)
    ⟨i0, Finset.mem_univ _⟩
  set s := x k / u k
  have hs : s < 0 := lt_of_le_of_lt (hk i0 (Finset.mem_univ _)) (div_neg_of_neg_of_pos hi0 (hu i0))
  have hy : ∀ j, 0 ≤ x j - s * u j := by
    intro j
    have := (le_div_iff₀ (hu j)).1 (hk j (Finset.mem_univ _))
    linarith
  have hyk : x k - s * u k = 0 := by simp [s, div_mul_cancel₀ _ (hu k).ne']
  have h1 : (A *ᵥ fun j => x j - s * u j) k ≤ 0 := by
    simp only [mulVec, dotProduct]
    apply Finset.sum_nonpos
    intro j _
    by_cases hjk : j = k
    · subst hjk; rw [hyk, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hZ k j (Ne.symm hjk)) (hy j)
  have h2 : (A *ᵥ fun j => x j - s * u j) k = (A *ᵥ x) k - s * (A *ᵥ u) k := by
    simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have := hx k; have := hAu k
  nlinarith

/-- Positivity of `A(t)` is an open condition in `t`. -/
lemma pos_open (U : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (h : Pos (Amat U t)) :
    ∀ᶠ t' in 𝓝 t, Pos (Amat U t') := by
  obtain ⟨u, hu, hAu⟩ := h
  have : ∀ i, ∀ᶠ t' in 𝓝 t, 0 < (Amat U t' *ᵥ u) i := by
    intro i
    have hc : Continuous fun t' : ℝ => (Amat U t' *ᵥ u) i := by
      simp only [Amat_mulVec_apply]; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (hAu i))
  filter_upwards [eventually_all.2 this] with t' ht' using ⟨u, hu, ht'⟩

/-- For large `t`, `A(t)` is positive. -/
lemma pos_large (U : Matrix (Fin n) (Fin n) ℝ) {u : Fin n → ℝ} (hu : ∀ i, 0 < u i)
    (hUu : ∀ i, 0 < (U *ᵥ u) i) : ∀ᶠ t in atTop, Pos (Amat U t) := by
  have : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (U *ᵥ u) i + ε * (Uᵀ *ᵥ u) i := by
    intro i
    have hc : Continuous fun ε : ℝ => (U *ᵥ u) i + ε * (Uᵀ *ᵥ u) i := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hUu i))
  have h0 := eventually_all.2 this
  filter_upwards [tendsto_inv_atTop_zero.eventually h0, eventually_gt_atTop 0] with t h1 h2
  refine ⟨u, hu, fun i => ?_⟩
  have e : (Amat U t *ᵥ u) i = t * ((U *ᵥ u) i + t⁻¹ * (Uᵀ *ᵥ u) i) := by
    rw [Amat_mulVec_apply, mul_add, ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
  rw [e]; exact mul_pos h2 (h1 i)

/-- A nonnegative nonzero `y` with `Aᵀ y ≤ 0` rules out positivity. -/
lemma not_pos_of_cert {A : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) {k : Fin n}
    (hk : 0 < y k) (hAy : ∀ i, (Aᵀ *ᵥ y) i ≤ 0) : ¬ Pos A := by
  rintro ⟨u, hu, hAu⟩
  have h1 : 0 < y ⬝ᵥ (A *ᵥ u) := by
    have : y k * (A *ᵥ u) k ≤ y ⬝ᵥ (A *ᵥ u) := by
      simp only [dotProduct]
      exact Finset.single_le_sum (f := fun i => y i * (A *ᵥ u) i)
        (fun i _ => mul_nonneg (hy i) (hAu i).le) (Finset.mem_univ k)
    linarith [mul_pos hk (hAu k)]
  have h2 : y ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ y) ⬝ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have h3 : (Aᵀ *ᵥ y) ⬝ᵥ u ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hAy i) (hu i).le
  linarith

/-- Just above `t = 1`, `A(t)` is not positive, if `U + Uᵀ` is not positive semidefinite: a
minimizer of `vᵀ(U + Uᵀ)v` on the standard simplex is a certificate. -/
lemma exists_not_pos {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsZ U) {v : Fin n → ℝ}
    (hv : v ⬝ᵥ ((U + Uᵀ) *ᵥ v) < 0) : ∃ t0, 1 < t0 ∧ ¬ Pos (Amat U t0) := by
  set C := U + Uᵀ with hCdef
  have hCZ : IsZ C := fun i j h => by
    simp only [C, add_apply, transpose_apply]; linarith [hU i j h, hU j i h.symm]
  have hCs : Cᵀ = C := by simp [C, transpose_add, add_comm]
  set q : (Fin n → ℝ) → ℝ := fun x => x ⬝ᵥ (C *ᵥ x) with hqdef
  have hqc : Continuous q := by
    simp only [hqdef, dotProduct, mulVec]; fun_prop
  -- `q(|v|) ≤ q(v) < 0`
  set w : Fin n → ℝ := fun i => |v i|
  have hqw : q w ≤ q v := by
    simp only [q, w, dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
    by_cases hij : i = j
    · subst hij
      rw [show |v i| * (C i i * |v i|) = C i i * (|v i| * |v i|) by ring, abs_mul_abs_self]
      ring_nf; exact le_rfl
    · have h1 : v i * v j ≤ |v i| * |v j| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [mul_le_mul_of_nonpos_left h1 (hCZ i j hij)]
  have hw0 : 0 < ∑ i, w i := by
    by_contra h0; push Not at h0
    have hwz : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (v j))).1
        (le_antisymm h0 (Finset.sum_nonneg fun j _ => abs_nonneg (v j))) i (Finset.mem_univ i)
    have : q w = 0 := by simp [q, hwz, dotProduct]
    linarith
  set w' : Fin n → ℝ := (∑ i, w i)⁻¹ • w
  have hw'Δ : w' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.2 hw0.le) (abs_nonneg _), ?_⟩
    simp only [w', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hw0.ne'
  have hqw' : q w' < 0 := by
    have : q w' = (∑ i, w i)⁻¹ ^ 2 * q w := by
      simp only [q, w', mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [this]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  -- a minimizer on the simplex
  obtain ⟨y, hyΔ, hmin⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn ⟨w', hw'Δ⟩
    hqc.continuousOn
  have hy0 : ∀ i, 0 ≤ y i := hyΔ.1
  have hy1 : ∑ i, y i = 1 := hyΔ.2
  have hm : q y < 0 := lt_of_le_of_lt (hmin hw'Δ) hqw'
  -- first-order conditions
  have hfo : ∀ i j, 0 < y i → (C *ᵥ y) i ≤ (C *ᵥ y) j := by
    intro i j hyi
    by_contra hlt; push Not at hlt
    set d := (C *ᵥ y) i - (C *ᵥ y) j with hd
    have hd0 : 0 < d := by linarith
    have hij : i ≠ j := fun h => by subst h; linarith
    set h : Fin n → ℝ := Pi.single j 1 - Pi.single i 1
    set κ := q h
    set τ := min (y i) (d / (|κ| + 1))
    have hτ : 0 < τ := lt_min hyi (div_pos hd0 (by positivity))
    have hτΔ : y + τ • h ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun k => ?_, ?_⟩
      · simp only [h, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
        by_cases hkj : k = j
        · subst hkj; rw [if_pos rfl, if_neg (Ne.symm hij)]; nlinarith [hy0 k]
        · by_cases hki : k = i
          · subst hki; rw [if_neg hkj, if_pos rfl]
            have : τ ≤ y k := min_le_left _ _
            linarith
          · rw [if_neg hkj, if_neg hki]; simpa using hy0 k
      · simp only [h, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single',
          Finset.mem_univ, if_true, hy1]
        ring
    have hhC : h ⬝ᵥ (C *ᵥ y) = -d := by
      simp only [h, sub_dotProduct, single_dotProduct, one_mul, hd]; ring
    have hyCh : y ⬝ᵥ (C *ᵥ h) = h ⬝ᵥ (C *ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hCs, dotProduct_comm]
    have hexp : q (y + τ • h) = q y + 2 * τ * (h ⬝ᵥ (C *ᵥ y)) + τ ^ 2 * κ := by
      simp only [q, κ, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hyCh]
      ring
    have hle := hmin hτΔ
    simp only [Set.mem_setOf_eq] at hle
    have h1 : τ * (2 * d) ≤ τ * (τ * κ) := by
      have : q y ≤ q (y + τ • h) := hle
      rw [hexp, hhC] at this; nlinarith
    have h2 : 2 * d ≤ τ * κ := le_of_mul_le_mul_left h1 hτ
    have h3 : τ * κ ≤ τ * |κ| := mul_le_mul_of_nonneg_left (le_abs_self κ) hτ.le
    have h4 : τ * |κ| ≤ d / (|κ| + 1) * |κ| := mul_le_mul_of_nonneg_right (min_le_right _ _)
      (abs_nonneg κ)
    have h5 : d / (|κ| + 1) * |κ| < d := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg κ]
    linarith
  -- on the support, `(Cy)_i ≤ q(y) < 0`
  have hsupp : ∀ i, 0 < y i → (C *ᵥ y) i ≤ q y := by
    intro i hyi
    have : ∑ j, y j * (C *ᵥ y) i ≤ ∑ j, y j * (C *ᵥ y) j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfo i j hyi) (hy0 j)
    rw [← Finset.sum_mul, hy1, one_mul] at this
    exact this
  -- the certificate at `t0 = 1 + δ`
  set S := ∑ k, |(Uᵀ *ᵥ y) k|
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  set δ := -q y / (1 + S)
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  have hδS : δ * S < -q y := by
    have : δ * (1 + S) = -q y := div_mul_cancel₀ _ (by linarith)
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k, 0 < y k := by
    by_contra h0; push Not at h0
    have : ∑ i, y i ≤ 0 := Finset.sum_nonpos fun i _ => h0 i
    linarith
  refine ⟨1 + δ, by linarith, not_pos_of_cert hy0 hk fun i => ?_⟩
  have e : ((Amat U (1 + δ))ᵀ *ᵥ y) i = (C *ᵥ y) i + δ * (Uᵀ *ᵥ y) i := by
    simp only [Amat, transpose_add, transpose_smul, transpose_transpose, add_mulVec, smul_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, C]
    ring
  rw [e]
  rcases (hy0 i).lt_or_eq with hyi | hyi
  · have h1 := hsupp i hyi
    have h2 : δ * (Uᵀ *ᵥ y) i ≤ δ * S :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun k => |(Uᵀ *ᵥ y) k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ i))) hδ.le
    linarith
  · have hz : ∀ (M : Matrix (Fin n) (Fin n) ℝ), IsZ M → (M *ᵥ y) i ≤ 0 := by
      intro M hM
      simp only [mulVec, dotProduct]
      apply Finset.sum_nonpos; intro j _
      by_cases hji : j = i
      · subst hji; rw [← hyi, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hM i j (Ne.symm hji)) (hy0 j)
    have h1 := hz C hCZ
    have h2 := hz Uᵀ (fun a b hab => by simpa using hU b a hab.symm)
    nlinarith

/-- **The sweep**: if `A(t0)` is not positive and `A(T)` is, then `A(t)` is singular for some
`t ∈ [t0, T]`. -/
lemma exists_singular {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsZ U) {t0 T : ℝ} (ht0 : 0 ≤ t0)
    (hlt : t0 < T) (hn0 : ¬ Pos (Amat U t0)) (hT : Pos (Amat U T)) :
    ∃ t, t0 ≤ t ∧ (Amat U t).det = 0 := by
  set S := {t | t0 ≤ t ∧ t ≤ T ∧ ¬ Pos (Amat U t)}
  have hne : S.Nonempty := ⟨t0, le_rfl, hlt.le, hn0⟩
  have hbdd : BddAbove S := ⟨T, fun t ht => ht.2.1⟩
  set ts := sSup S
  have h0 : t0 ≤ ts := le_csSup hbdd ⟨le_rfl, hlt.le, hn0⟩
  have hle : ts ≤ T := csSup_le hne fun t ht => ht.2.1
  have hnts : ¬ Pos (Amat U ts) := by
    intro hp
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (pos_open U hp)
    obtain ⟨t, htS, htlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self ts hε)
    have : dist t ts < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_csSup hbdd htS]
    exact htS.2.2 (hball this)
  have htsT : ts < T := lt_of_le_of_ne hle (fun h => hnts (h ▸ hT))
  have habove : ∀ t, ts < t → t ≤ T → Pos (Amat U t) := by
    intro t h1 h2; by_contra hc
    exact absurd (le_csSup hbdd ⟨by linarith, h2, hc⟩) (not_le.2 h1)
  refine ⟨ts, h0, ?_⟩
  by_contra hdet
  have hdetu : IsUnit (Amat U ts).det := isUnit_iff_ne_zero.2 hdet
  set x := (Amat U ts)⁻¹ *ᵥ (fun _ => (1 : ℝ))
  have hAx : Amat U ts *ᵥ x = fun _ => 1 := by
    simp only [x, mulVec_mulVec, mul_nonsing_inv _ hdetu, one_mulVec]
  have hev : ∀ᶠ t in 𝓝 ts, ∀ i, 0 < (Amat U t *ᵥ x) i := by
    rw [eventually_all]; intro i
    have hc : Continuous fun t : ℝ => (Amat U t *ᵥ x) i := by
      simp only [Amat_mulVec_apply]; fun_prop
    have h1 : (Amat U ts *ᵥ x) i = 1 := by rw [hAx]
    exact hc.continuousAt.eventually (lt_mem_nhds (by show 0 < (Amat U ts *ᵥ x) i; rw [h1]; norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t := min (ts + ε / 2) T
  have ht1 : ts < t := lt_min (by linarith) htsT
  have ht2 : t ≤ T := min_le_right _ _
  have hdist : dist t ts < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith
    · linarith [min_le_left (ts + ε / 2) T]
  obtain ⟨u, hu, hAu⟩ := habove t ht1 ht2
  have hx0 : ∀ i, 0 ≤ x i :=
    nonneg_of_mulVec_nonneg (isZ_Amat hU (by linarith)) hu hAu (fun i => (hball hdist i).le)
  apply hnts
  refine ⟨x, fun i => ?_, fun i => by rw [hAx]; norm_num⟩
  rcases (hx0 i).lt_or_eq with h | h
  · exact h
  · exfalso
    have : (Amat U ts *ᵥ x) i ≤ 0 := by
      simp only [mulVec, dotProduct]
      apply Finset.sum_nonpos; intro j _
      by_cases hji : j = i
      · subst hji; rw [← h, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (isZ_Amat hU (by linarith) i j (Ne.symm hji)) (hx0 j)
    rw [hAx] at this; norm_num at this

/-- If `U` has nonpositive off-diagonal entries, `U u > 0` for some `u > 0`, and `U + Uᵀ` is not
positive semidefinite, then `det(tU + Uᵀ) = 0` for some `t > 1`. -/
theorem exists_root_gt_one {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsZ U) {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) (hUu : ∀ i, 0 < (U *ᵥ u) i) {v : Fin n → ℝ}
    (hv : v ⬝ᵥ ((U + Uᵀ) *ᵥ v) < 0) : ∃ t, 1 < t ∧ (Amat U t).det = 0 := by
  obtain ⟨t0, ht0, hn0⟩ := exists_not_pos hU hv
  obtain ⟨T, hT, hTt⟩ := ((pos_large U hu hUu).and (eventually_gt_atTop t0)).exists
  obtain ⟨t, ht, hdet⟩ := exists_singular hU (by linarith) hTt hn0 hT
  exact ⟨t, by linarith, hdet⟩

end WildPSD

/-- `det(tU + Uᵀ)` is the Coxeter polynomial at `t` (`U(t - Φ) = tU + Uᵀ`, `det U = 1`). -/
lemma eval_coxPoly_eq_det {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (t : ℝ) :
    (coxPoly ℝ Q).eval t = (WildPSD.Amat (toReal (companion Q)) t).det := by
  rw [← charpoly_toReal_coxeter, Matrix.eval_charpoly]
  set U := toReal (companion Q)
  have hUΦ : U * toReal (coxeter Q) = -Uᵀ := by
    rw [← toReal_mul, companion_mul_coxeter hskew hup, toReal_neg, toReal_transpose]
  have hdetU : U.det = 1 := by
    have hbt : U.BlockTriangular id := by
      intro i j hji
      have hji' : j < i := hji
      simp only [U, toReal, map_apply, companion, Int.coe_castRingHom]
      rw [if_neg (ne_of_gt hji'), if_neg (not_lt.2 hji'.le)]; simp
    rw [det_of_upperTriangular hbt]
    simp [U, toReal, companion]
  have : WildPSD.Amat U t = U * (scalar (Fin n) t - toReal (coxeter Q)) := by
    rw [Matrix.mul_sub, hUΦ, sub_neg_eq_add, WildPSD.Amat]
    congr 1
    ext i j; simp [mul_comm]
  rw [this, det_mul, hdetU, one_mul]

/-- **Indefinite Cartan form implies wild**: if `vᵀ C v < 0` for some integer vector `v`, the
Coxeter polynomial has a real root `t > 1`. Connectivity is not needed. -/
theorem isWild_of_bil_neg {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hnot : ∃ v : Vec n, bil (cartan Q) v v < 0) : IsWild Q := by
  obtain ⟨v, hv⟩ := hnot
  set U := toReal (companion Q)
  have hZ : WildPSD.IsZ U := by
    intro i j hij
    simp only [U, toReal, map_apply, companion, if_neg hij, Int.coe_castRingHom]
    split_ifs with h
    · have : (0 : ℝ) ≤ Q i j := by exact_mod_cast hup i j h
      push_cast; linarith
    · simp
  set u : Fin n → ℝ := toReal (companionInv Q) *ᵥ fun _ => 1
  have hu : ∀ i, 0 < u i := by
    intro i
    have : (1 : ℝ) ≤ u i := by
      simp only [u, mulVec, dotProduct, mul_one, toReal, map_apply, Int.coe_castRingHom]
      calc (1 : ℝ) = ((companionInv Q i i : ℤ) : ℝ) := by rw [companionInv_diag]; simp
        _ ≤ ∑ j, ((companionInv Q i j : ℤ) : ℝ) :=
          Finset.single_le_sum (f := fun j => ((companionInv Q i j : ℤ) : ℝ))
            (fun j _ => show (0 : ℝ) ≤ ((companionInv Q i j : ℤ) : ℝ) by
              exact_mod_cast companionInv_nonneg hup i j) (Finset.mem_univ i)
    linarith
  have hUu : ∀ i, 0 < (U *ᵥ u) i := by
    intro i
    have hUI : companion Q * companionInv Q = 1 := mul_eq_one_comm.1 (companionInv_mul Q)
    simp only [u, U, mulVec_mulVec, ← toReal_mul, hUI, toReal_one, one_mulVec]; norm_num
  have hvR : vR v ⬝ᵥ ((U + Uᵀ) *ᵥ vR v) < 0 := by
    have hC : U + Uᵀ = toReal (cartan Q) := by
      rw [cartan_eq_companion_add hskew hup]; ext i j; simp [U, toReal]
    rw [hC, toReal_mulVec]
    have : vR v ⬝ᵥ vR (cartan Q *ᵥ v) = ((bil (cartan Q) v v : ℤ) : ℝ) := by
      simp [bil, vR, dotProduct]
    rw [this]; exact_mod_cast hv
  obtain ⟨t, ht, hdet⟩ := WildPSD.exists_root_gt_one hZ hu hUu hvR
  refine ⟨(t : ℂ), ?_, ?_⟩
  · rw [← coxPoly_map_complex, Polynomial.IsRoot, Polynomial.eval_map,
      ← Complex.ofRealHom_eq_coe, Polynomial.eval₂_hom, eval_coxPoly_eq_det hskew hup, hdet,
      map_zero]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact ht

end QuiverMutation
