import QuiverMutation.RingelSpec
import QuiverMutation.WildDeg

/-!
# The bipartite case (A'Campo)

For an orientation in which every vertex is a source or a sink, `Φ + Φ⁻¹ + 2 = T²` with `T = |B|`
the symmetric adjacency matrix (`coxeter_add_psi`). Perron–Frobenius for the primitive matrix
`T + 1` gives the eigenvalue `τ` of `T` with a positive eigenvector `u`; every eigenvalue `θ` of
`T` is real with `|θ| ≤ τ` (the spectrum is symmetric). So every eigenvalue `μ` of `Φ` has
`μ + μ⁻¹ + 2 = θ² ≤ τ²`; the spectral radius `ρ` solves `ρ + ρ⁻¹ + 2 = τ²`, and the eigenvectors
for `ρ^{±1}` are explicit: `u` on the sources and `τ/(1 + λ) · u` on the sinks.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

/-! ### Generic facts -/

/-- Eigenvectors of a primitive matrix for an eigenvalue with a positive eigenvector. -/
lemma line_of_pos {M : Matrix (Fin n) (Fin n) ℝ} {N : ℕ} (hN : ∀ i j, 0 < (M ^ N) i j)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) {r : ℝ} (hMv : M *ᵥ v = r • v) (hn : 0 < n) :
    ∀ x : Fin n → ℝ, M *ᵥ x = r • x → ∃ t : ℝ, x = t • v := by
  intro x hx
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun i => x i / v i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set t := x i0 / v i0
  refine ⟨t, ?_⟩
  set x' := x - t • v with hx'
  have hx'0 : ∀ i, 0 ≤ x' i := fun i => by
    have h := hi0 i (Finset.mem_univ i)
    simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : t ≤ x i / v i := h
    rw [le_div_iff₀ (hv i)] at this; linarith
  have hx'i0 : x' i0 = 0 := by
    simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
    field_simp [(hv i0).ne']; ring
  have hMx' : M *ᵥ x' = r • x' := by
    rw [hx', mulVec_sub, mulVec_smul, hx, hMv, smul_sub, smul_comm]
  by_contra hne
  have hne' : x' ≠ 0 := fun h => hne (by rw [← sub_eq_zero]; exact h)
  have hpos := pos_mulVec_of_pos hN hx'0 hne' i0
  rw [pow_mulVec_eigen hMx' N, Pi.smul_apply, smul_eq_mul, hx'i0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Algebraic simplicity** from geometric simplicity and a left eigenvector not orthogonal to the
right one. -/
lemma rootMult_one_of_line {Φ : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} {y ℓ : Fin n → ℝ}
    (hy0 : y ≠ 0) (hy : Φ *ᵥ y = r • y) (hℓ : ∀ x, ℓ ⬝ᵥ (Φ *ᵥ x) = r * (ℓ ⬝ᵥ x))
    (hℓy : ℓ ⬝ᵥ y ≠ 0) (hline : ∀ x, Φ *ᵥ x = r • x → ∃ t : ℝ, x = t • y) :
    Φ.charpoly.rootMultiplicity r = 1 := by
  set f := Matrix.toLin' Φ with hf
  have hgen : ∀ k : ℕ, ∀ x : Fin n → ℝ, ((f - r • (1 : Module.End ℝ (Fin n → ℝ))) ^ k) x = 0 →
      ∃ t : ℝ, x = t • y := by
    intro k
    induction k with
    | zero => intro x hx; exact ⟨0, by simpa using hx⟩
    | succ k ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply] at hx
      obtain ⟨t, ht⟩ := ih _ hx
      have hfx : (f - r • (1 : Module.End ℝ (Fin n → ℝ))) x = Φ *ᵥ x - r • x := by
        simp [hf, Matrix.toLin'_apply]
      rw [hfx] at ht
      have h0 : ℓ ⬝ᵥ (Φ *ᵥ x - r • x) = 0 := by
        rw [dotProduct_sub, hℓ, dotProduct_smul, smul_eq_mul, sub_self]
      rw [ht, dotProduct_smul, smul_eq_mul] at h0
      have ht0 : t = 0 := (mul_eq_zero.1 h0).resolve_right hℓy
      rw [ht0, zero_smul, sub_eq_zero] at ht
      exact hline x ht
  have hspan : Module.End.maxGenEigenspace f r = Submodule.span ℝ {y} := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx
      obtain ⟨k, hk⟩ := hx
      obtain ⟨t, rfl⟩ := hgen k x hk
      exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self y)
    · rw [Submodule.span_singleton_le_iff_mem]
      apply Module.End.eigenspace_le_maxGenEigenspace
      rw [Module.End.mem_eigenspace_iff, hf, Matrix.toLin'_apply, hy]
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, ← hf, hspan,
    finrank_span_singleton hy0]

/-- `T + 1` is primitive for a connected nonnegative `T`. -/
lemma primitive_add_one {T : Matrix (Fin n) (Fin n) ℝ} (hT : ∀ i j, 0 ≤ T i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < T a b) i j) :
    ∃ N, 1 ≤ N ∧ ∀ i j, 0 < ((T + 1) ^ N) i j := by
  set Q := T + 1 with hQ
  have hQ0 : ∀ i j, 0 ≤ Q i j := fun i j => by
    simp only [hQ, add_apply, one_apply]; have := hT i j; split_ifs <;> linarith
  have hQd : ∀ i, 0 < Q i i := fun i => by
    simp only [hQ, add_apply, one_apply, if_true]; linarith [hT i i]
  have hpow0 : ∀ k i j, 0 ≤ (Q ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; simp only [pow_zero, one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro i j; rw [pow_succ, mul_apply]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (ih i m) (hQ0 m j)
  have hstep : ∀ k i j l, 0 < (Q ^ k) i j → 0 < Q j l → 0 < (Q ^ (k + 1)) i l := by
    intro k i j l h1 h2
    rw [pow_succ, mul_apply]
    exact lt_of_lt_of_le (mul_pos h1 h2) (Finset.single_le_sum
      (f := fun m => (Q ^ k) i m * Q m l) (fun m _ => mul_nonneg (hpow0 k i m) (hQ0 m l))
      (Finset.mem_univ j))
  have hmono : ∀ k k' i j, k ≤ k' → 0 < (Q ^ k) i j → 0 < (Q ^ k') i j := by
    intro k k' i j hk h
    induction k', hk using Nat.le_induction with
    | base => exact h
    | succ k' _ ih => exact hstep k' i j j ih (hQd j)
  have hreach : ∀ i j, ∃ k, 0 < (Q ^ k) i j := by
    intro i j
    induction hconn i j with
    | refl => exact ⟨0, by simp⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, hstep k _ _ _ hk ?_⟩
      simp only [hQ, add_apply, one_apply]; split_ifs <;> linarith
  choose K hK using hreach
  refine ⟨∑ i, ∑ j, K i j + 1, by omega, fun i j => hmono (K i j) _ i j ?_ (hK i j)⟩
  have h1 : K i j ≤ ∑ j', K i j' :=
    Finset.single_le_sum (f := fun j' => K i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : ∑ j', K i j' ≤ ∑ i', ∑ j', K i' j' :=
    Finset.single_le_sum (f := fun i' => ∑ j', K i' j') (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- A real eigenvector gives a root of the characteristic polynomial. -/
lemma isRoot_of_realEig {M : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} {y : Fin n → ℝ} (hy0 : y ≠ 0)
    (hy : M *ᵥ y = r • y) : M.charpoly.IsRoot r := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨y, hy0, ?_⟩
  rw [sub_mulVec, hy]; simp [smul_eq_mul, Matrix.scalar_apply]

/-- `μ + μ⁻¹` real and `≥ -2` with `|μ| > 1` forces `μ` real and `> 1`. -/
lemma real_of_add_inv {μ : ℂ} (h1 : 1 < ‖μ‖) (him : (μ + μ⁻¹).im = 0)
    (hge : -2 ≤ (μ + μ⁻¹).re) : μ.im = 0 ∧ 1 < μ.re := by
  have hns : 1 < Complex.normSq μ := by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg μ]
  have hns0 : 0 < Complex.normSq μ := by linarith
  have him0 : μ.im = 0 := by
    simp only [Complex.add_im, Complex.inv_im] at him
    have : μ.im * (1 - 1 / Complex.normSq μ) = 0 := by
      field_simp at him ⊢; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exfalso; have : 1 / Complex.normSq μ < 1 := by rw [div_lt_one hns0]; exact hns
      linarith
  refine ⟨him0, ?_⟩
  have hns' : Complex.normSq μ = μ.re ^ 2 := by rw [Complex.normSq_apply, him0]; ring
  simp only [Complex.add_re, Complex.inv_re, hns'] at hge
  have hre2 : 1 < μ.re ^ 2 := by rw [← hns']; exact hns
  rcases lt_or_gt_of_ne (show μ.re ≠ 0 by intro h; rw [h] at hre2; norm_num at hre2) with h | h
  · exfalso
    have hlt : μ.re < -1 := by nlinarith
    have : μ.re / μ.re ^ 2 = 1 / μ.re := by field_simp
    rw [this] at hge
    have key : μ.re * (μ.re + 1 / μ.re) = μ.re ^ 2 + 1 := by
      rw [mul_add, mul_one_div_cancel h.ne]; ring
    have := mul_le_mul_of_nonpos_left hge h.le
    nlinarith
  · nlinarith

/-! ### The bipartite spectral theorem -/

lemma toC_mul_eq (X Y : Matrix (Fin n) (Fin n) ℝ) : toC (X * Y) = toC X * toC Y :=
  map_mul (RingHom.mapMatrix Complex.ofRealHom) X Y

lemma toC_add_one (X : Matrix (Fin n) (Fin n) ℝ) : toC (X + 1) = toC X + 1 := by
  rw [toC, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]; rfl

lemma pos_of_ppR_ne {x : ℤ} (h : ppR x ≠ 0) : 0 < x := by
  by_contra hc; push Not at hc; exact h (ppR_of_nonpos hc)

/-- The symmetric adjacency matrix `T = |B|`. -/
def absM (B : Mat n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => |(B i j : ℝ)|

/-- The explicit eigenvector: `u` on the sources, `τ/(1 + λ) u` on the sinks. -/
noncomputable def bipVec (P : Fin n → Bool) (u : Fin n → ℝ) (τ l : ℝ) : Fin n → ℝ :=
  fun k => if P k then u k else τ / (1 + l) * u k

section Bip

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) {P : Fin n → Bool}
  (hP : ∀ a b, 0 < B a b → P a = true ∧ P b = false)

omit hskew hup in
include hP in
lemma bip_inP {k : Fin n} (hk : P k = true) (j : Fin n) : ppR (B j k) = 0 := by
  by_contra h; have := (hP j k (pos_of_ppR_ne h)).2; rw [hk] at this; exact absurd this (by decide)

omit hskew hup in
include hP in
lemma bip_outQ {k : Fin n} (hk : P k = false) (j : Fin n) : ppR (B k j) = 0 := by
  by_contra h; have := (hP k j (pos_of_ppR_ne h)).1; rw [hk] at this; exact absurd this (by decide)

omit hup in
include hskew in
lemma absM_eq (i j : Fin n) : absM B i j = ppR (B i j) + ppR (B j i) := by
  simp only [absM, of_apply]; rw [hskew i j, ppR_add_neg]

omit hup in
include hskew in
lemma absM_symm (i j : Fin n) : absM B j i = absM B i j := by
  simp only [absM, of_apply]; rw [hskew i j]; push_cast; rw [abs_neg]

omit hup in
include hskew hP in
lemma absM_P {k : Fin n} (hk : P k = true) (j : Fin n) : absM B k j = ppR (B k j) := by
  rw [absM_eq hskew, bip_inP hP hk, add_zero]

omit hup in
include hskew hP in
lemma absM_Q {k : Fin n} (hk : P k = false) (j : Fin n) : absM B k j = ppR (B j k) := by
  rw [absM_eq hskew, bip_outQ hP hk, zero_add]

omit hup in
include hskew hP in
lemma absM_side {k j : Fin n} (h : absM B k j ≠ 0) : P k ≠ P j := by
  intro hkj
  rw [absM_eq hskew] at h
  by_cases h1 : ppR (B k j) = 0
  · rw [h1, zero_add] at h
    have := hP j k (pos_of_ppR_ne h); rw [hkj, this.1] at this; exact absurd this.2 (by decide)
  · have := hP k j (pos_of_ppR_ne h1); rw [hkj, this.1] at this; exact absurd this.2 (by decide)

include hskew hup hP

/-- `Φ + Φ⁻¹ + 2 = T²` for a bipartite orientation. -/
lemma coxeter_add_psi :
    toReal (coxeter B) + toReal (psiM B) + 1 + 1 = absM B * absM B := by
  set Bp : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ppR (B i j) with hBpdef
  set U := toReal (companion B)
  have hU : U = 1 - Bp := by
    ext i j
    simp only [U, toReal, map_apply, Int.coe_castRingHom, sub_apply, one_apply, hBpdef, of_apply]
    rw [companion_real hskew hup]
  have hBB : Bp * Bp = 0 := by
    ext i j
    rw [mul_apply, zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [hBpdef, of_apply]
    by_cases h1 : ppR (B i k) = 0
    · rw [h1, zero_mul]
    · by_cases h2 : ppR (B k j) = 0
      · rw [h2, mul_zero]
      · have := (hP i k (pos_of_ppR_ne h1)).2
        rw [(hP k j (pos_of_ppR_ne h2)).1] at this; exact absurd this (by decide)
  have hBBt : Bpᵀ * Bpᵀ = 0 := by rw [← transpose_mul, hBB, transpose_zero]
  have hT : absM B = Bp + Bpᵀ := by
    ext i j
    simp only [add_apply, transpose_apply, hBpdef, of_apply]
    exact absM_eq hskew i j
  have hUΦ : U * toReal (coxeter B) = -Uᵀ := by
    rw [← toReal_mul, companion_mul_coxeter hskew hup, toReal_neg, toReal_transpose]
  have hUΨ : Uᵀ * toReal (psiM B) = -U := by
    rw [← toReal_transpose, ← toReal_mul, companion_transpose_mul_psiM, toReal_neg]
  have hinv : (1 + Bp) * U = 1 := by
    rw [hU]
    calc (1 + Bp) * (1 - Bp) = 1 - Bp * Bp := by noncomm_ring
      _ = 1 := by rw [hBB, sub_zero]
  have hinvT : (1 + Bpᵀ) * Uᵀ = 1 := by
    rw [hU, transpose_sub, transpose_one]
    calc (1 + Bpᵀ) * (1 - Bpᵀ) = 1 - Bpᵀ * Bpᵀ := by noncomm_ring
      _ = 1 := by rw [hBBt, sub_zero]
  have hΦ : toReal (coxeter B) = -((1 + Bp) * (1 - Bpᵀ)) := by
    calc toReal (coxeter B) = ((1 + Bp) * U) * toReal (coxeter B) := by rw [hinv, Matrix.one_mul]
      _ = (1 + Bp) * (U * toReal (coxeter B)) := by rw [Matrix.mul_assoc]
      _ = -((1 + Bp) * (1 - Bpᵀ)) := by
          rw [hUΦ, hU, transpose_sub, transpose_one, Matrix.mul_neg]
  have hΨ : toReal (psiM B) = -((1 + Bpᵀ) * (1 - Bp)) := by
    calc toReal (psiM B) = ((1 + Bpᵀ) * Uᵀ) * toReal (psiM B) := by rw [hinvT, Matrix.one_mul]
      _ = (1 + Bpᵀ) * (Uᵀ * toReal (psiM B)) := by rw [Matrix.mul_assoc]
      _ = -((1 + Bpᵀ) * (1 - Bp)) := by rw [hUΨ, hU, Matrix.mul_neg]
  rw [hΦ, hΨ, hT]
  calc -((1 + Bp) * (1 - Bpᵀ)) + -((1 + Bpᵀ) * (1 - Bp)) + 1 + 1 = Bp * Bpᵀ + Bpᵀ * Bp := by
        noncomm_ring
    _ = (Bp + Bpᵀ) * (Bp + Bpᵀ) := by
        rw [add_mul, mul_add, mul_add, hBB, hBBt]; abel

omit hup in
/-- Eigenvalues of `T` are real and bounded by `τ = ρ(T + 1) - 1`. -/
lemma eig_absM {r1 : ℝ} (hb : ∀ μ : ℂ, (toC (absM B + 1)).charpoly.IsRoot μ → ‖μ‖ ≤ r1)
    (θ : ℂ) (x : Fin n → ℂ) (hx0 : x ≠ 0) (hx : toC (absM B) *ᵥ x = θ • x) :
    θ.im = 0 ∧ |θ.re| ≤ r1 - 1 := by
  set T := absM B
  set a : Fin n → ℝ := fun k => (x k).re
  set b : Fin n → ℝ := fun k => (x k).im
  have hre : ∀ k, ∑ j, T k j * a j = θ.re * a k - θ.im * b k := fun k => by
    have := congrArg Complex.re (congrFun hx k)
    simpa [toC, mulVec, dotProduct, Complex.re_sum, Complex.mul_re, a, b] using this
  have him : ∀ k, ∑ j, T k j * b j = θ.re * b k + θ.im * a k := fun k => by
    have := congrArg Complex.im (congrFun hx k)
    simpa [toC, mulVec, dotProduct, Complex.im_sum, Complex.mul_im, a, b, add_comm] using this
  have hTs : ∀ i j, T j i = T i j := absM_symm hskew
  have hsym : ∑ k, b k * ∑ j, T k j * a j = ∑ k, a k * ∑ j, T k j * b j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hTs]; ring
  simp only [hre, him] at hsym
  have hnorm : 0 < ∑ k, (a k ^ 2 + b k ^ 2) := by
    obtain ⟨k0, hk0⟩ : ∃ k, x k ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (_root_.funext h)
    have hk0' : 0 < a k0 ^ 2 + b k0 ^ 2 := by
      by_contra hc; push Not at hc
      apply hk0; apply Complex.ext
      · simp only [Complex.zero_re]; nlinarith [sq_nonneg (a k0), sq_nonneg (b k0)]
      · simp only [Complex.zero_im]; nlinarith [sq_nonneg (a k0), sq_nonneg (b k0)]
    exact lt_of_lt_of_le hk0' (Finset.single_le_sum (f := fun k => a k ^ 2 + b k ^ 2)
      (fun k _ => by positivity) (Finset.mem_univ k0))
  have hθim : θ.im = 0 := by
    have e : ∑ k, b k * (θ.re * a k - θ.im * b k) - ∑ k, a k * (θ.re * b k + θ.im * a k) =
        -(θ.im * ∑ k, (a k ^ 2 + b k ^ 2)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have : θ.im * ∑ k, (a k ^ 2 + b k ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  refine ⟨hθim, ?_⟩
  have hb1 : ‖θ + 1‖ ≤ r1 := by
    apply hb
    refine isRoot_of_eigvec hx0 ?_
    rw [toC_add_one, add_mulVec, one_mulVec, hx, add_smul, one_smul]
  set x' : Fin n → ℂ := fun k => if P k then x k else -x k
  have hx'0 : x' ≠ 0 := fun h => hx0 (_root_.funext fun k => by
    have := congrFun h k; simp only [x', Pi.zero_apply] at this
    split_ifs at this
    · exact this
    · exact neg_eq_zero.1 this)
  have hx' : toC T *ᵥ x' = (-θ) • x' := by
    ext k
    have hk := congrFun hx k
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk ⊢
    have hterm : ∀ j, toC T k j * x' j = (if P k then -1 else 1) * (toC T k j * x j) := by
      intro j
      by_cases hTz : T k j = 0
      · simp [toC, hTz]
      · have hs := absM_side hskew hP hTz
        simp only [x']
        cases hPk : P k <;> cases hPj : P j <;> simp_all
    simp only [hterm, ← Finset.mul_sum, hk, x']
    split_ifs <;> ring
  have hb2 : ‖-θ + 1‖ ≤ r1 := by
    apply hb
    refine isRoot_of_eigvec hx'0 ?_
    rw [toC_add_one, add_mulVec, one_mulVec, hx', add_smul, one_smul]
  have e1 : θ + 1 = ((θ.re + 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [hθim]
  have e2 : -θ + 1 = ((-θ.re + 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [hθim]
  rw [e1, Complex.norm_real, Real.norm_eq_abs] at hb1
  rw [e2, Complex.norm_real, Real.norm_eq_abs] at hb2
  rw [abs_le]; constructor
  · have := le_abs_self (-θ.re + 1); linarith
  · have := le_abs_self (θ.re + 1); linarith

/-- Eigenvalues `μ` of `Φ` satisfy `μ + μ⁻¹ + 2 = θ²` for a real eigenvalue `θ` of `T`. -/
lemma rel_coxeter {τ : ℝ}
    (heig : ∀ (θ : ℂ) (x : Fin n → ℂ), x ≠ 0 → toC (absM B) *ᵥ x = θ • x →
      θ.im = 0 ∧ |θ.re| ≤ τ)
    (μ : ℂ) (v : Fin n → ℂ) (hv0 : v ≠ 0) (hv : toC (toReal (coxeter B)) *ᵥ v = μ • v) :
    (μ + μ⁻¹).im = 0 ∧ -2 ≤ (μ + μ⁻¹).re ∧ (μ + μ⁻¹).re ≤ τ ^ 2 - 2 := by
  set Φr := toReal (coxeter B)
  set Ψr := toReal (psiM B)
  set T := absM B
  have hΨΦ : Ψr * Φr = 1 := mul_eq_one_comm.1 (by
    rw [← toReal_mul, coxeter_mul_psiM hskew hup, toReal_one])
  have hCC : toC Ψr * toC Φr = 1 := by
    rw [← toC_mul_eq, hΨΦ]; exact map_one (RingHom.mapMatrix Complex.ofRealHom)
  have hμ0 : μ ≠ 0 := by
    intro h; apply hv0
    have := congrArg (toC Ψr *ᵥ ·) hv
    simp only [mulVec_mulVec, hCC, one_mulVec, h, zero_smul, mulVec_zero] at this
    exact this
  have hΨv : toC Ψr *ᵥ v = μ⁻¹ • v := by
    have := congrArg (toC Ψr *ᵥ ·) hv
    simp only [mulVec_mulVec, hCC, one_mulVec, mulVec_smul] at this
    calc toC Ψr *ᵥ v = μ⁻¹ • (μ • toC Ψr *ᵥ v) := by
          rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      _ = μ⁻¹ • v := by rw [← this]
  have hTT : toC T *ᵥ (toC T *ᵥ v) = (μ + μ⁻¹ + 2) • v := by
    have h := coxeter_add_psi hskew hup hP
    rw [mulVec_mulVec, ← toC_mul_eq, ← h, toC_add_one, toC_add_one]
    have : toC (Φr + Ψr) = toC Φr + toC Ψr := map_add (RingHom.mapMatrix Complex.ofRealHom) _ _
    rw [this, add_mulVec, add_mulVec, add_mulVec, one_mulVec, hv, hΨv]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]; abel
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (μ + μ⁻¹ + 2) (by norm_num : 0 < 2)
  obtain ⟨θ, x, hx0, hx, hθ2⟩ : ∃ θ : ℂ, ∃ x : Fin n → ℂ, x ≠ 0 ∧ toC T *ᵥ x = θ • x ∧
      θ ^ 2 = μ + μ⁻¹ + 2 := by
    set w := toC T *ᵥ v + s • v
    by_cases hw : w = 0
    · refine ⟨-s, v, hv0, ?_, by rw [neg_sq, hs]⟩
      rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add]; exact hw
    · refine ⟨s, w, hw, ?_, hs⟩
      simp only [w, mulVec_add, hTT, mulVec_smul, smul_add, ← hs]
      rw [pow_two, ← smul_smul, add_comm]
  obtain ⟨hθim, hθb⟩ := heig θ x hx0 hx
  have hθr : θ = (θ.re : ℂ) := by apply Complex.ext <;> simp [hθim]
  have hσ : μ + μ⁻¹ = ((θ.re ^ 2 - 2 : ℝ) : ℂ) := by
    have : μ + μ⁻¹ = θ ^ 2 - 2 := by rw [hθ2]; ring
    rw [this, hθr]; push_cast; simp
  rw [hσ]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  refine ⟨by nlinarith [sq_nonneg θ.re], ?_⟩
  have : θ.re ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθb 2
  linarith

omit hup in
/-- The explicit eigenvectors. -/
lemma bipVec_eig {u : Fin n → ℝ} {τ : ℝ} (hTu : absM B *ᵥ u = τ • u) {l : ℝ} (hl : 0 < l)
    (hl2 : (1 + l) ^ 2 = l * τ ^ 2) : EigEq B l (bipVec P u τ l) := by
  intro k
  have hl1 : 0 < 1 + l := by linarith
  have hTuk := congrFun hTu k
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hTuk
  cases hPk : P k
  · have hin : ∑ j, ppR (B j k) * bipVec P u τ l j = τ * u k := by
      rw [← hTuk]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : ppR (B j k) = 0
      · rw [hz, absM_Q hskew hP hPk, hz]; ring
      · have hPj := (hP j k (pos_of_ppR_ne hz)).1
        simp only [bipVec, hPj, if_true, absM_Q hskew hP hPk]
    have hout : ∑ j, ppR (B k j) * bipVec P u τ l j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [bip_outQ hP hPk, zero_mul]
    rw [hin, hout]
    simp only [bipVec, hPk, Bool.false_eq_true, if_false]
    field_simp; ring
  · have hin : ∑ j, ppR (B j k) * bipVec P u τ l j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [bip_inP hP hPk, zero_mul]
    have hout : ∑ j, ppR (B k j) * bipVec P u τ l j = τ / (1 + l) * (τ * u k) := by
      rw [← hTuk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : ppR (B k j) = 0
      · rw [hz, absM_P hskew hP hPk, hz]; ring
      · have hPj := (hP k j (pos_of_ppR_ne hz)).2
        simp only [bipVec, hPj, Bool.false_eq_true, if_false, absM_P hskew hP hPk]; ring
    rw [hin, hout]
    simp only [bipVec, hPk, if_true]
    have key : l * (τ / (1 + l) * (τ * u k)) = (1 + l) * u k := by
      have e : l * (τ / (1 + l) * (τ * u k)) = (l * τ ^ 2) / (1 + l) * u k := by ring
      rw [e, ← hl2]; field_simp
    linarith

/-- **Geometric simplicity.** -/
lemma bip_line {u : Fin n → ℝ} {τ ρ : ℝ}
    (hline1 : ∀ x : Fin n → ℝ, (absM B + 1) *ᵥ x = (τ + 1) • x → ∃ t : ℝ, x = t • u)
    (hτ0 : 0 < τ) (hρ0 : 0 < ρ) (hρτ : (1 + ρ) ^ 2 = ρ * τ ^ 2) (w : Fin n → ℝ)
    (hw : toReal (coxeter B) *ᵥ w = ρ • w) : ∃ t : ℝ, w = t • bipVec P u τ ρ := by
  have hE := (eigEq_iff_coxeter hskew hup ρ w).2 hw
  set w' : Fin n → ℝ := fun k => if P k then w k else (1 + ρ) / τ * w k with hw'
  have hTw : absM B *ᵥ w' = τ • w' := by
    ext k
    have hk := hE k
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    cases hPk : P k
    · have hin : ∑ j, absM B k j * w' j = ∑ j, ppR (B j k) * w j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [absM_Q hskew hP hPk]
        by_cases hz : ppR (B j k) = 0
        · rw [hz]; ring
        · have hPj := (hP j k (pos_of_ppR_ne hz)).1
          simp only [hw', hPj, if_true]
      have hout : ∑ j, ppR (B k j) * w j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [bip_outQ hP hPk, zero_mul]
      rw [hin]
      simp only [hw', hPk, Bool.false_eq_true, if_false]
      rw [hout, mul_zero, add_zero] at hk
      rw [← hk]; field_simp
    · have hin : ∑ j, absM B k j * w' j = (1 + ρ) / τ * ∑ j, ppR (B k j) * w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [absM_P hskew hP hPk]
        by_cases hz : ppR (B k j) = 0
        · rw [hz]; ring
        · have hPj := (hP k j (pos_of_ppR_ne hz)).2
          simp only [hw', hPj, Bool.false_eq_true, if_false]; ring
      have hin0 : ∑ j, ppR (B j k) * w j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [bip_inP hP hPk, zero_mul]
      rw [hin]
      simp only [hw', hPk, if_true]
      rw [hin0, zero_add] at hk
      have hsum : ∑ j, ppR (B k j) * w j = (1 + ρ) * w k / ρ := by
        field_simp; linarith
      rw [hsum]
      have key : (1 + ρ) ^ 2 / (τ * ρ) = τ := by rw [hρτ]; field_simp
      calc (1 + ρ) / τ * ((1 + ρ) * w k / ρ) = (1 + ρ) ^ 2 / (τ * ρ) * w k := by
            field_simp
        _ = τ * w k := by rw [key]
  have hTw1 : (absM B + 1) *ᵥ w' = (τ + 1) • w' := by
    rw [add_mulVec, one_mulVec, hTw, add_smul, one_smul]
  obtain ⟨t, ht⟩ := hline1 w' hTw1
  refine ⟨t, _root_.funext fun k => ?_⟩
  have := congrFun ht k
  simp only [hw', Pi.smul_apply, smul_eq_mul] at this
  simp only [bipVec, Pi.smul_apply, smul_eq_mul]
  split_ifs at this ⊢ with hPk
  · exact this
  · field_simp at this ⊢; linarith

omit hup in
/-- `Σ_{sources} u² = Σ_{sinks} u²` for an eigenvector of `T`. -/
lemma bip_sq_eq {u : Fin n → ℝ} {τ : ℝ} (hTu : absM B *ᵥ u = τ • u) (hτ0 : 0 < τ) :
    ∑ k, (if P k then u k ^ 2 else 0) = ∑ k, (if P k then 0 else u k ^ 2) := by
  have hSP : τ * ∑ k, (if P k then u k ^ 2 else 0) =
      ∑ k, ∑ j, (if P k then absM B k j * u k * u j else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hTuk := congrFun hTu k
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hTuk
    split_ifs
    · rw [show τ * u k ^ 2 = u k * (τ * u k) by ring, ← hTuk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp
  have hSQ : τ * ∑ k, (if P k then 0 else u k ^ 2) =
      ∑ k, ∑ j, (if P k then absM B k j * u k * u j else 0) := by
    have : τ * ∑ k, (if P k then 0 else u k ^ 2) =
        ∑ k, ∑ j, (if P k then 0 else absM B k j * u k * u j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hTuk := congrFun hTu k
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hTuk
      split_ifs
      · simp
      · rw [show τ * u k ^ 2 = u k * (τ * u k) by ring, ← hTuk, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [absM_symm hskew j k]
    by_cases hz : absM B j k = 0
    · simp [hz]
    · have hs := absM_side hskew hP hz
      cases hPk : P k <;> cases hPj : P j <;> simp_all <;> ring
  exact mul_left_cancel₀ hτ0.ne' (hSP.trans hSQ.symm)

/-- The left eigenvector `χ(z⁻, -)` does not vanish on `z⁺`. -/
lemma bip_left {u : Fin n → ℝ} {τ ρ : ℝ} (hTu : absM B *ᵥ u = τ • u) (hu : ∀ k, 0 < u k)
    (hn : 0 < n) (hτ0 : 0 < τ) (hρ1 : 1 < ρ) (hρτ : (1 + ρ) ^ 2 = ρ * τ ^ 2) :
    (bipVec P u τ ρ⁻¹ ᵥ* toReal (companion B)) ⬝ᵥ bipVec P u τ ρ ≠ 0 := by
  have hρ0 : 0 < ρ := by linarith
  set zp := bipVec P u τ ρ
  set zm := bipVec P u τ ρ⁻¹
  set U := toReal (companion B) with hUdef
  have hent : ∀ k j, U k j = (if k = j then 1 else 0) - ppR (B k j) := fun k j => by
    simp only [hUdef, toReal, map_apply, Int.coe_castRingHom]; exact companion_real hskew hup k j
  have hUz : ∀ k, (U *ᵥ zp) k = zp k - ∑ j, ppR (B k j) * zp j := fun k => by
    simp only [mulVec, dotProduct, hent, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hterm : ∀ k, zm k * (U *ᵥ zp) k = if P k then -(u k ^ 2) / ρ else u k ^ 2 := by
    intro k
    have hTuk := congrFun hTu k
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hTuk
    rw [hUz]
    cases hPk : P k
    · have : ∑ j, ppR (B k j) * zp j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [bip_outQ hP hPk, zero_mul]
      rw [this]
      simp only [zm, zp, bipVec, hPk, Bool.false_eq_true, if_false]
      field_simp
      nlinarith [hρτ]
    · have : ∑ j, ppR (B k j) * zp j = τ / (1 + ρ) * (τ * u k) := by
        rw [← hTuk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hz : ppR (B k j) = 0
        · rw [hz, absM_P hskew hP hPk, hz]; ring
        · have hPj := (hP k j (pos_of_ppR_ne hz)).2
          simp only [zp, bipVec, hPj, Bool.false_eq_true, if_false, absM_P hskew hP hPk]; ring
      rw [this]
      simp only [zm, zp, bipVec, hPk, if_true]
      field_simp
      nlinarith [hρτ]
  have hdot : (zm ᵥ* U) ⬝ᵥ zp = ∑ k, (if P k then -(u k ^ 2) / ρ else u k ^ 2) := by
    rw [← dotProduct_mulVec]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun k _ => hterm k
  have hSeq := bip_sq_eq hskew hP hTu hτ0
  have hsplit : ∀ k, (if P k then -(u k ^ 2) / ρ else u k ^ 2) =
      -(if P k then u k ^ 2 else 0) / ρ + (if P k then 0 else u k ^ 2) := fun k => by
    split_ifs <;> ring
  have htot : 0 < ∑ k, ((if P k then u k ^ 2 else 0) + (if P k then 0 else u k ^ 2)) := by
    have : ∀ k, (if P k then u k ^ 2 else 0) + (if P k then 0 else u k ^ 2) = u k ^ 2 :=
      fun k => by split_ifs <;> ring
    simp only [this]
    exact lt_of_lt_of_le (by have := hu ⟨0, hn⟩; positivity)
      (Finset.single_le_sum (f := fun k => u k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ ⟨0, hn⟩))
  rw [Finset.sum_add_distrib, hSeq] at htot
  rw [hdot, Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib,
    ← Finset.sum_div, Finset.sum_neg_distrib, hSeq]
  set S := ∑ k, (if P k then (0 : ℝ) else u k ^ 2)
  have hS : 0 < S := by linarith
  have : -S / ρ + S = S * (1 - 1 / ρ) := by ring
  rw [this]
  have : 0 < 1 - 1 / ρ := by
    have : 1 / ρ < 1 := by rw [div_lt_one hρ0]; exact hρ1
    linarith
  positivity

end Bip

lemma add_inv_re_of_real {μ : ℂ} (him : μ.im = 0) : (μ + μ⁻¹).re = μ.re + 1 / μ.re := by
  simp only [Complex.add_re, Complex.inv_re, Complex.normSq_apply, him, mul_zero, add_zero]
  rcases eq_or_ne μ.re 0 with h | h
  · simp [h]
  · field_simp

lemma two_lt_add_inv {μ : ℂ} (h1 : 1 < ‖μ‖) (g1 : (μ + μ⁻¹).im = 0) (g2 : -2 ≤ (μ + μ⁻¹).re) :
    2 < (μ + μ⁻¹).re := by
  obtain ⟨him, hre⟩ := real_of_add_inv h1 g1 g2
  rw [add_inv_re_of_real him]
  have hpos : 0 < μ.re := by linarith
  rw [show μ.re + 1 / μ.re = 2 + (μ.re - 1) ^ 2 / μ.re by field_simp; ring]
  have : 0 < (μ.re - 1) ^ 2 / μ.re := div_pos (by nlinarith) hpos
  linarith

lemma exists_rho {c : ℝ} (hc : 2 < c) : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ 2 + 1 = c * ρ := by
  have hsq : Real.sqrt (c ^ 2 - 4) ^ 2 = c ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hsq0 := Real.sqrt_nonneg (c ^ 2 - 4)
  exact ⟨(c + Real.sqrt (c ^ 2 - 4)) / 2, by linarith, by nlinarith⟩

lemma bip_dom {ρ c : ℝ} (hρ1 : 1 < ρ) (hρc : ρ ^ 2 + 1 = c * ρ) {μ : ℂ} (hμ1 : 1 < ‖μ‖)
    (g1 : (μ + μ⁻¹).im = 0) (g2 : -2 ≤ (μ + μ⁻¹).re) (g3 : (μ + μ⁻¹).re ≤ c) (hne : μ ≠ ρ) :
    ‖μ‖ < ρ := by
  obtain ⟨him, hre⟩ := real_of_add_inv hμ1 g1 g2
  set a := μ.re
  have hρ0 : 0 < ρ := by linarith
  have ha0 : 0 < a := by linarith
  have hμa : μ = (a : ℂ) := by apply Complex.ext <;> simp [a, him]
  rw [add_inv_re_of_real him] at g3
  have hρc' : ρ + 1 / ρ = c := by field_simp; linarith
  have hle : (a - ρ) * (a * ρ - 1) ≤ 0 := by
    have : (a - ρ) * (a * ρ - 1) = a * ρ * ((a + 1 / a) - (ρ + 1 / ρ)) := by
      field_simp; ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have haρ : 1 < a * ρ := one_lt_mul_of_le_of_lt hre.le hρ1
  have hale : a ≤ ρ := by
    by_contra h; push Not at h
    have : 0 < (a - ρ) * (a * ρ - 1) := mul_pos (by linarith) (by linarith)
    linarith
  have hane : a ≠ ρ := fun h => hne (by rw [hμa, h])
  rw [hμa, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  exact lt_of_le_of_ne hale hane

/-- **The bipartite case.** -/
theorem specOut_bipartite {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    {P : Fin n → Bool} (hP : ∀ a b, 0 < B a b → P a = true ∧ P b = false)
    (hconn : IsConnected B) (hwild : IsWild B) : ∃ r, SpecOut B r := by
  set T := absM B with hTdef
  have hT0 : ∀ i j, 0 ≤ T i j := fun i j => abs_nonneg _
  set Φr := toReal (coxeter B) with hΦr
  have hcp : Φr.charpoly = coxPoly ℝ B := Matrix.charpoly_map _ _
  have hcpC : (toC Φr).charpoly = coxPoly ℂ B := by rw [toC_charpoly, hcp, coxPoly_real_map]
  obtain ⟨μ0, hμ0, hμ01⟩ := hwild
  obtain ⟨v0, hv00, hv0⟩ :=
    exists_eigvec_of_isRoot (show (toC Φr).charpoly.IsRoot μ0 by rw [hcpC]; exact hμ0)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (_root_.funext fun i : Fin 0 => Fin.elim0 i) hv00
    · exact h
  have hconnT : ∀ i j, Relation.ReflTransGen (fun a b => 0 < T a b) i j := fun i j =>
    Relation.ReflTransGen.mono (fun a b (h : B a b ≠ 0) => by
      show 0 < absM B a b
      simp only [absM, of_apply]; exact abs_pos.2 (by exact_mod_cast h)) (hconn i j)
  obtain ⟨N, hN1, hNpos⟩ := primitive_add_one hT0 hconnT
  have hQ0 : ∀ i j, 0 ≤ (T + 1) i j := fun i j => by
    simp only [add_apply, one_apply]; have := hT0 i j; split_ifs <;> linarith
  obtain ⟨hr0, ⟨u, hu, hTu1⟩, -, -, -⟩ := perron_frobenius hn hQ0 hN1 hNpos
  set r1 := radM (T + 1) with hr1def
  set τ := r1 - 1 with hτ
  have hr1 : r1 = τ + 1 := by rw [hτ]; ring
  have hTu : T *ᵥ u = τ • u := by
    rw [add_mulVec, one_mulVec, hr1, add_smul, one_smul] at hTu1
    exact add_right_cancel hTu1
  have hline1 : ∀ x : Fin n → ℝ, (T + 1) *ᵥ x = (τ + 1) • x → ∃ t : ℝ, x = t • u := by
    rw [← hr1]; exact line_of_pos hNpos hu hTu1 hn
  have heig : ∀ (θ : ℂ) (x : Fin n → ℂ), x ≠ 0 → toC T *ᵥ x = θ • x →
      θ.im = 0 ∧ |θ.re| ≤ τ := fun θ x hx0 hx =>
    eig_absM hskew hP (r1 := r1) (fun μ hμ => norm_le_radM hμ) θ x hx0 hx
  have hrel := rel_coxeter hskew hup hP heig
  -- `τ > 2`
  obtain ⟨h1, h2, h3⟩ := hrel μ0 v0 hv00 hv0
  have hc : 2 < τ ^ 2 - 2 := lt_of_lt_of_le (two_lt_add_inv hμ01 h1 h2) h3
  have hτ0 : 0 ≤ τ := by
    obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h := congrFun hTu i0
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    have : 0 ≤ ∑ j, T i0 j * u j := Finset.sum_nonneg fun j _ => mul_nonneg (hT0 _ _) (hu j).le
    by_contra hcon; push Not at hcon
    have := mul_neg_of_neg_of_pos hcon (hu i0); linarith
  have hτ2 : 2 < τ := by nlinarith
  have hτpos : 0 < τ := by linarith
  -- the spectral radius
  obtain ⟨ρ, hρ1, hρeq⟩ := exists_rho hc
  have hρ0 : 0 < ρ := by linarith
  have hρτ : (1 + ρ) ^ 2 = ρ * τ ^ 2 := by linear_combination hρeq
  have hρτ' : (1 + ρ⁻¹) ^ 2 = ρ⁻¹ * τ ^ 2 := by
    field_simp; linear_combination hρeq
  -- the explicit eigenvectors
  have hzpos : ∀ l : ℝ, 0 < l → ∀ k, 0 < bipVec P u τ l k := fun l hl k => by
    simp only [bipVec]; split_ifs
    · exact hu k
    · exact mul_pos (div_pos hτpos (by linarith)) (hu k)
  set zp := bipVec P u τ ρ
  set zm := bipVec P u τ ρ⁻¹
  have hEp := bipVec_eig hskew hP hTu hρ0 hρτ
  have hEm := bipVec_eig hskew hP hTu (inv_pos.2 hρ0) hρτ'
  have hΦp : Φr *ᵥ zp = ρ • zp := (eigEq_iff_coxeter hskew hup _ _).1 hEp
  have hΦm : Φr *ᵥ zm = ρ⁻¹ • zm := (eigEq_iff_coxeter hskew hup _ _).1 hEm
  have hzp0 : zp ≠ 0 := fun h => by
    have := hzpos ρ hρ0 ⟨0, hn⟩
    rw [show bipVec P u τ ρ = zp from rfl, h] at this; simp at this
  have hline := bip_line hskew hup hP hline1 hτpos hρ0 hρτ
  set ℓ := zm ᵥ* toReal (companion B)
  have hℓ : ∀ x, ℓ ⬝ᵥ (Φr *ᵥ x) = ρ * (ℓ ⬝ᵥ x) := by
    intro x
    have hpres := chiR_coxeter_coxeter hskew hup (ρ • zm) x
    rw [mulVec_smul, hΦm, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul] at hpres
    simp only [chiR] at hpres
    simp only [ℓ, ← dotProduct_mulVec]
    rw [hpres, smul_dotProduct, smul_eq_mul]
  have hℓp := bip_left hskew hup hP hTu hu hn hτpos hρ1 hρτ
  have hsimp : Φr.charpoly.rootMultiplicity ρ = 1 :=
    rootMult_one_of_line hzp0 hΦp hℓ hℓp hline
  refine ⟨ρ, ⟨hρ0, ?_, ?_, ?_, ⟨zm, hzpos _ (inv_pos.2 hρ0), hEm⟩⟩⟩
  · rw [← hcp]; exact isRoot_of_realEig hzp0 hΦp
  · rw [← hcp]; exact hsimp
  · intro μ hμ hne
    obtain ⟨v, hv0, hv⟩ :=
      exists_eigvec_of_isRoot (show (toC Φr).charpoly.IsRoot μ by rw [hcpC]; exact hμ)
    by_cases hμ1 : ‖μ‖ ≤ 1
    · linarith
    push Not at hμ1
    obtain ⟨g1, g2, g3⟩ := hrel μ v hv0 hv
    exact bip_dom hρ1 hρeq hμ1 g1 g2 g3 hne

end QuiverMutation
