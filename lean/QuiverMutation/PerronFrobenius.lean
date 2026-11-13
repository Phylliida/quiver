import QuiverMutation.DominantLimit

/-!
# Perron–Frobenius for primitive matrices

Let `M` be a real `n × n` matrix with nonnegative entries such that `M^N` has positive entries for
some `N ≥ 1`. Let `r = radM M` be the largest modulus of a complex eigenvalue. Then (`perron_frobenius`)
* `r > 0`, with eigenvectors `M v = r v`, `ℓ M = r ℓ` that have positive entries;
* every other complex eigenvalue has modulus `< r`;
* `r` is a simple root of the characteristic polynomial.

The proof is the classical one. If `|μ| = r` and `M z = μ z`, then `M|z| ≥ r|z|`; equality holds,
since otherwise `y = M^N|z| > 0` would satisfy `M y ≥ (r + ε) y`, and `((r+ε)⁻¹M)^k → 0` by Gelfand's
formula (`not_super`). Equality in the triangle inequality for the positive matrix `M^N` makes the
entries of `z` share one argument, so `μ = r`. A real eigenvector for `r` is a multiple of `v`
(minimal ratio), and the positive left eigenvector `ℓ` rules out Jordan chains, so the maximal
generalized eigenspace is a line.

Used for Ringel's theorem on the spectral radius of Coxeter transformations.
-/

namespace QuiverMutation

open Matrix Filter Topology Polynomial Module

variable {n : ℕ}

/-- The largest modulus of a complex eigenvalue. -/
noncomputable def radM (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (((toC M).charpoly.roots.toFinset).sup fun z => ‖z‖₊ : NNReal)

section PF

variable {M : Matrix (Fin n) (Fin n) ℝ}

lemma radM_nonneg : 0 ≤ radM M := NNReal.coe_nonneg _

lemma norm_le_radM {μ : ℂ} (h : (toC M).charpoly.IsRoot μ) : ‖μ‖ ≤ radM M := by
  have hmem : μ ∈ (toC M).charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (charpoly_monic _).ne_zero]; exact h
  have := Finset.le_sup (f := fun z => ‖z‖₊) hmem
  unfold radM
  exact_mod_cast this

lemma exists_root_radM (hn : 0 < n) :
    ∃ μ : ℂ, (toC M).charpoly.IsRoot μ ∧ ‖μ‖ = radM M := by
  have hdeg : (toC M).charpoly.degree ≠ 0 := by
    rw [degree_eq_natDegree (charpoly_monic _).ne_zero, charpoly_natDegree_eq_dim]
    simp; omega
  have hne : ((toC M).charpoly.roots.toFinset).Nonempty := by
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (toC M).charpoly hdeg
    exact ⟨μ, by rw [Multiset.mem_toFinset, mem_roots (charpoly_monic _).ne_zero]; exact hμ⟩
  obtain ⟨μ, hμ, heq⟩ := Finset.exists_mem_eq_sup _ hne (fun z => ‖z‖₊)
  refine ⟨μ, ?_, ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots (charpoly_monic _).ne_zero] at hμ; exact hμ
  · unfold radM; rw [heq]; rfl

lemma toC_entry (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : toC M i j = (M i j : ℂ) := by
  simp [toC]

/-- `|μ| |z| ≤ M |z|` for an eigenvector `z` of a nonnegative matrix. -/
lemma norm_mul_le_mulVec_abs (hM : ∀ i j, 0 ≤ M i j) {z : Fin n → ℂ} {μ : ℂ}
    (hz : toC M *ᵥ z = μ • z) (i : Fin n) : ‖μ‖ * ‖z i‖ ≤ (M *ᵥ fun j => ‖z j‖) i := by
  have h := congrFun hz i
  simp only [mulVec, dotProduct, toC_entry, Pi.smul_apply, smul_eq_mul] at h
  rw [← norm_mul, ← h]
  calc ‖∑ j, (M i j : ℂ) * z j‖ ≤ ∑ j, ‖(M i j : ℂ) * z j‖ := norm_sum_le _ _
    _ = (M *ᵥ fun j => ‖z j‖) i := by
      simp only [mulVec, dotProduct, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hM i _)]

/-- No positive vector grows faster than the spectral radius. -/
lemma not_super (hn : 0 < n) (hM : ∀ i j, 0 ≤ M i j) {y : Fin n → ℝ} (hy : ∀ i, 0 < y i)
    {s : ℝ} (hs : ∀ i, s * y i ≤ (M *ᵥ y) i) (hrad : radM M < s) : False := by
  have hs0 : 0 < s := lt_of_le_of_lt radM_nonneg hrad
  set M' := s⁻¹ • M with hM'def
  have hM' : ∀ i j, 0 ≤ M' i j := fun i j => by
    simp only [M', smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hs0.le) (hM i j)
  have hstep : ∀ i, y i ≤ (M' *ᵥ y) i := fun i => by
    simp only [M', smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [le_inv_mul_iff₀ hs0]; exact hs i
  have hmono : ∀ x x' : Fin n → ℝ, (∀ i, x i ≤ x' i) → ∀ i, (M' *ᵥ x) i ≤ (M' *ᵥ x') i := by
    intro x x' h i
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hM' i j)
  have hpow : ∀ k : ℕ, ∀ i, y i ≤ (M' ^ k *ᵥ y) i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', ← mulVec_mulVec]
      exact (hstep i).trans (hmono _ _ ih i)
  have hroots : ∀ z : ℂ, (toC M').charpoly.IsRoot z → ‖z‖ < 1 := by
    intro z hz
    obtain ⟨v, hv0, hv⟩ := exists_eigvec_of_isRoot hz
    have hC : toC M' = (s⁻¹ : ℂ) • toC M := by
      ext i j; simp [M', toC]
    have hMv : toC M *ᵥ v = ((s : ℂ) * z) • v := by
      rw [hC, smul_mulVec] at hv
      have h2 := congrArg ((s : ℂ) • ·) hv
      simp only [smul_smul] at h2
      rw [mul_inv_cancel₀ (by exact_mod_cast hs0.ne'), one_smul] at h2
      rw [h2]
    have hr := norm_le_radM (isRoot_of_eigvec hv0 hMv)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at hr
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hent : ∀ j, Tendsto (fun k : ℕ => (M' ^ k) i j) atTop (𝓝 0) := by
    intro j
    have h := tendsto_pow_entry_zero hn (toC M') hroots i j
    have e : ∀ k : ℕ, ((toC M') ^ k) i j = (((M' ^ k) i j : ℝ) : ℂ) := fun k => by
      rw [← toC_pow, toC_entry]
    simp only [e] at h
    have := (Complex.continuous_re.tendsto 0).comp h
    simpa using this
  have hlim : Tendsto (fun k : ℕ => (M' ^ k *ᵥ y) i) atTop (𝓝 0) := by
    simp only [mulVec, dotProduct]
    have := tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun j _ => (hent j).mul_const (y j)
    simpa using this
  have := ge_of_tendsto hlim (Eventually.of_forall fun k => hpow k i)
  linarith [hy i]

/-- A positive matrix maps nonzero nonnegative vectors to positive vectors. -/
lemma pos_mulVec_of_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) (i : Fin n) : 0 < (A *ᵥ x) i := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (funext h)
  simp only [mulVec, dotProduct]
  have hterm : 0 < A i j * x j := mul_pos (hA i j) (lt_of_le_of_ne (hx j) (Ne.symm hj))
  calc 0 < A i j * x j := hterm
    _ ≤ ∑ k, A i k * x k :=
      Finset.single_le_sum (f := fun k => A i k * x k)
        (fun k _ => mul_nonneg (hA i k).le (hx k)) (Finset.mem_univ j)

lemma pow_mulVec_eigen {R : Type*} [CommRing R] {P : Matrix (Fin n) (Fin n) R} {x : Fin n → R}
    {r : R} (h : P *ᵥ x = r • x) (k : ℕ) : P ^ k *ᵥ x = r ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ', mul_comm]

/-- For an eigenvalue of maximal modulus, `|z|` is an eigenvector for `r`. -/
lemma abs_eigvec (hn : 0 < n) (hM : ∀ i j, 0 ≤ M i j) {N : ℕ} (hN : ∀ i j, 0 < (M ^ N) i j)
    {z : Fin n → ℂ} (hz0 : z ≠ 0) {μ : ℂ} (hz : toC M *ᵥ z = μ • z) (hμ : ‖μ‖ = radM M) :
    (M *ᵥ fun j => ‖z j‖) = radM M • fun j => ‖z j‖ := by
  set r := radM M
  set w : Fin n → ℝ := fun j => ‖z j‖ with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => norm_nonneg _
  have hwne : w ≠ 0 := by
    intro h; apply hz0; funext j
    have := congrFun h j; simp only [w, Pi.zero_apply, norm_eq_zero] at this; exact this
  have hge : ∀ i, r * w i ≤ (M *ᵥ w) i := fun i => by
    rw [← hμ]; exact norm_mul_le_mulVec_abs hM hz i
  by_contra hne
  set u := M *ᵥ w - r • w with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i => by
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hge i]
  have hune : u ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  set y := M ^ N *ᵥ w with hy
  have hypos : ∀ i, 0 < y i := pos_mulVec_of_pos hN hw0 hwne
  have hcomm : M ^ N *ᵥ u = M *ᵥ y - r • y := by
    simp only [u, y, mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_succ, ← pow_succ']
  have hAu : ∀ i, 0 < (M *ᵥ y - r • y) i := fun i => by
    rw [← hcomm]; exact pos_mulVec_of_pos hN hu0 hune i
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun i => (M *ᵥ y - r • y) i / y i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set δ := (M *ᵥ y - r • y) i0 / y i0
  have hδ : 0 < δ := div_pos (hAu i0) (hypos i0)
  have hs : ∀ i, (r + δ) * y i ≤ (M *ᵥ y) i := by
    intro i
    have h1 := hi0 i (Finset.mem_univ i)
    rw [div_le_div_iff₀ (hypos i0) (hypos i)] at h1
    have h2 : δ * y i ≤ (M *ᵥ y - r • y) i := by
      show (M *ᵥ y - r • y) i0 / y i0 * y i ≤ _
      rw [div_mul_eq_mul_div, div_le_iff₀ (hypos i0)]; linarith
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
    linarith
  exact not_super hn hM hypos hs (by linarith)

/-- **Perron–Frobenius, existence.** -/
theorem pf_exists (hn : 0 < n) (hM : ∀ i j, 0 ≤ M i j) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ i j, 0 < (M ^ N) i j) :
    0 < radM M ∧ ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = radM M • v := by
  obtain ⟨μ, hμ, hμr⟩ := exists_root_radM (M := M) hn
  obtain ⟨z, hz0, hz⟩ := exists_eigvec_of_isRoot hμ
  set w : Fin n → ℝ := fun j => ‖z j‖ with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => norm_nonneg _
  have hwne : w ≠ 0 := by
    intro h; apply hz0; funext j
    have := congrFun h j; simp only [w, Pi.zero_apply, norm_eq_zero] at this; exact this
  have hMw := abs_eigvec hn hM hN hz0 hz hμr
  have hAw := pow_mulVec_eigen hMw N
  have hpos := pos_mulVec_of_pos hN hw0 hwne
  have hrN : 0 < radM M ^ N := by
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; push Not at h; exact hwne (funext h)
    have := hpos j
    rw [hAw, Pi.smul_apply, smul_eq_mul] at this
    exact pos_of_mul_pos_left this (hw0 j)
  have hr0 : 0 < radM M := by
    rcases (radM_nonneg (M := M)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow (by omega)] at hrN; exact absurd hrN (lt_irrefl 0)
  refine ⟨hr0, w, fun i => ?_, hMw⟩
  have := hpos i
  rw [hAw, Pi.smul_apply, smul_eq_mul] at this
  exact pos_of_mul_pos_right this hrN.le

/-- Equality in the triangle inequality with positive weights. -/
lemma eq_mul_unit_of_norm_sum_eq {m : ℕ} {c : Fin m → ℝ} {a : Fin m → ℂ} (hc : ∀ j, 0 < c j)
    (heq : ‖∑ j, (c j : ℂ) * a j‖ = ∑ j, c j * ‖a j‖) (hS : ∑ j, (c j : ℂ) * a j ≠ 0) (j : Fin m) :
    a j = (‖a j‖ : ℂ) * ((∑ j, (c j : ℂ) * a j) / (‖∑ j, (c j : ℂ) * a j‖ : ℂ)) := by
  set S := ∑ j, (c j : ℂ) * a j with hSdef
  have hSn : (0 : ℝ) < ‖S‖ := norm_pos_iff.2 hS
  have hle : ∀ j, (starRingEnd ℂ S * a j).re ≤ ‖S‖ * ‖a j‖ := fun j => by
    have := Complex.re_le_norm (starRingEnd ℂ S * a j)
    rwa [norm_mul, Complex.norm_conj] at this
  have hsum : ∑ j, c j * (starRingEnd ℂ S * a j).re = ‖S‖ * ∑ j, c j * ‖a j‖ := by
    have h1 : ∑ j, c j * (starRingEnd ℂ S * a j).re = (starRingEnd ℂ S * S).re := by
      rw [hSdef, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show starRingEnd ℂ S * ((c j : ℂ) * a j) = (c j : ℂ) * (starRingEnd ℂ S * a j) by ring,
        Complex.re_ofReal_mul]
    rw [h1, Complex.conj_mul', ← heq]
    norm_cast
    ring
  have hzero : ∀ j, c j * (‖S‖ * ‖a j‖ - (starRingEnd ℂ S * a j).re) = 0 := by
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ c j * (‖S‖ * ‖a j‖ - (starRingEnd ℂ S * a j).re) :=
      fun j _ => mul_nonneg (hc j).le (by linarith [hle j])
    have htot : ∑ j, c j * (‖S‖ * ‖a j‖ - (starRingEnd ℂ S * a j).re) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsum, Finset.mul_sum]
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact fun j => (Finset.sum_eq_zero_iff_of_nonneg hnn).1 htot j (Finset.mem_univ j)
  have hj := hzero j
  have hre : (starRingEnd ℂ S * a j).re = ‖starRingEnd ℂ S * a j‖ := by
    rw [norm_mul, Complex.norm_conj]
    have := (mul_eq_zero.1 hj).resolve_left (hc j).ne'
    linarith
  have hnonneg := Complex.re_eq_norm.1 hre
  have hreal : starRingEnd ℂ S * a j = ((‖S‖ * ‖a j‖ : ℝ) : ℂ) := by
    rw [← Complex.re_add_im (starRingEnd ℂ S * a j)]
    have him : (starRingEnd ℂ S * a j).im = 0 := (Complex.nonneg_iff.1 hnonneg).2.symm
    rw [him, hre, norm_mul, Complex.norm_conj]; simp
  have hSc : S * starRingEnd ℂ S = ((‖S‖ : ℝ) : ℂ) ^ 2 := by
    rw [mul_comm, Complex.conj_mul']
  have hSne : ((‖S‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hSn.ne'
  calc a j = (S * (starRingEnd ℂ S * a j)) / ((‖S‖ : ℝ) : ℂ) ^ 2 := by
        rw [← mul_assoc, hSc]; field_simp
    _ = _ := by rw [hreal]; push_cast; field_simp

/-- **Perron–Frobenius for primitive matrices.** -/
theorem perron_frobenius (hn : 0 < n) (hM : ∀ i j, 0 ≤ M i j) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ i j, 0 < (M ^ N) i j) :
    0 < radM M ∧ (∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = radM M • v) ∧
      (∃ ℓ : Fin n → ℝ, (∀ i, 0 < ℓ i) ∧ ℓ ᵥ* M = radM M • ℓ) ∧
      (∀ μ : ℂ, (toC M).charpoly.IsRoot μ → μ ≠ radM M → ‖μ‖ < radM M) ∧
      M.charpoly.rootMultiplicity (radM M) = 1 := by
  obtain ⟨hr0, v, hv, hMv⟩ := pf_exists hn hM hN1 hN
  set r := radM M with hrdef
  -- the left eigenvector
  have hradT : radM Mᵀ = r := by
    unfold radM
    rw [show toC Mᵀ = (toC M)ᵀ by ext i j; simp [toC], charpoly_transpose]
    rfl
  have hMT : ∀ i j, 0 ≤ Mᵀ i j := fun i j => hM j i
  have hNT : ∀ i j, 0 < (Mᵀ ^ N) i j := fun i j => by rw [← transpose_pow]; exact hN j i
  obtain ⟨-, ℓ, hℓ, hMℓ⟩ := pf_exists hn hMT hN1 hNT
  rw [hradT, mulVec_transpose] at hMℓ
  have hvne : v ≠ 0 := fun h => by have := hv ⟨0, hn⟩; rw [h] at this; simp at this
  -- strict dominance
  have hdom : ∀ μ : ℂ, (toC M).charpoly.IsRoot μ → μ ≠ r → ‖μ‖ < r := by
    intro μ hμ hne
    refine lt_of_le_of_ne (norm_le_radM hμ) fun heq => hne ?_
    obtain ⟨z, hz0, hz⟩ := exists_eigvec_of_isRoot hμ
    have hMz := abs_eigvec hn hM hN hz0 hz heq
    set w : Fin n → ℝ := fun j => ‖z j‖ with hw
    have hw0 : ∀ i, 0 ≤ w i := fun i => norm_nonneg _
    have hwne : w ≠ 0 := by
      intro h; apply hz0; funext j
      have := congrFun h j; simp only [w, Pi.zero_apply, norm_eq_zero] at this; exact this
    have hAw := pow_mulVec_eigen hMz N
    have hAz : toC (M ^ N) *ᵥ z = μ ^ N • z := by rw [toC_pow]; exact pow_mulVec_eigen hz N
    obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hrow : ∑ j, (((M ^ N) i0 j : ℝ) : ℂ) * z j = μ ^ N * z i0 := by
      have := congrFun hAz i0
      simpa [mulVec, dotProduct, toC_entry] using this
    have hnorm : ‖∑ j, (((M ^ N) i0 j : ℝ) : ℂ) * z j‖ = ∑ j, (M ^ N) i0 j * ‖z j‖ := by
      have h1 : ∑ j, (M ^ N) i0 j * ‖z j‖ = r ^ N * ‖z i0‖ := by
        have := congrFun hAw i0
        simpa [mulVec, dotProduct, w] using this
      rw [h1, hrow, norm_mul, norm_pow, heq]
    have hSpos : 0 < ∑ j, (M ^ N) i0 j * ‖z j‖ := by
      have := pos_mulVec_of_pos hN hw0 hwne i0
      simpa [mulVec, dotProduct, w] using this
    have hS : ∑ j, (((M ^ N) i0 j : ℝ) : ℂ) * z j ≠ 0 := by
      intro h; rw [h, norm_zero] at hnorm; linarith
    set u := (∑ j, (((M ^ N) i0 j : ℝ) : ℂ) * z j) / (‖∑ j, (((M ^ N) i0 j : ℝ) : ℂ) * z j‖ : ℂ)
    have hzu : ∀ j, z j = (w j : ℂ) * u := fun j =>
      eq_mul_unit_of_norm_sum_eq (fun j => hN i0 j) hnorm hS j
    have hzv : z = u • vC w := by funext j; simp [vC, hzu j, mul_comm]
    have hMzr : toC M *ᵥ z = (r : ℂ) • z := by
      rw [hzv, mulVec_smul, toC_mulVec, hMz]
      funext j; simp [vC]; ring
    have hdiff : (μ - r) • z = 0 := by rw [sub_smul, ← hz, hMzr, sub_self]
    rcases smul_eq_zero.1 hdiff with h | h
    · exact (sub_eq_zero.1 h)
    · exact absurd h hz0
  -- the eigenvectors for `r` form the line through `v`
  have hline : ∀ x : Fin n → ℝ, M *ᵥ x = r • x → ∃ t : ℝ, x = t • v := by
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
  -- no Jordan chains
  have hℓv : 0 < ℓ ⬝ᵥ v := by
    simp only [dotProduct]
    obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact lt_of_lt_of_le (mul_pos (hℓ i0) (hv i0))
      (Finset.single_le_sum (f := fun i => ℓ i * v i) (fun i _ => (mul_pos (hℓ i) (hv i)).le)
        (Finset.mem_univ i0))
  set f := Matrix.toLin' M with hf
  have hgen : ∀ k : ℕ, ∀ x : Fin n → ℝ, ((f - r • (1 : Module.End ℝ (Fin n → ℝ))) ^ k) x = 0 →
      ∃ t : ℝ, x = t • v := by
    intro k
    induction k with
    | zero => intro x hx; exact ⟨0, by simpa using hx⟩
    | succ k ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply] at hx
      obtain ⟨t, ht⟩ := ih _ hx
      have hfx : (f - r • (1 : Module.End ℝ (Fin n → ℝ))) x = M *ᵥ x - r • x := by
        simp [hf, Matrix.toLin'_apply]
      rw [hfx] at ht
      have h0 : ℓ ⬝ᵥ (M *ᵥ x - r • x) = 0 := by
        rw [dotProduct_sub, dotProduct_mulVec, hMℓ, dotProduct_smul, smul_dotProduct, sub_self]
      rw [ht, dotProduct_smul, smul_eq_mul] at h0
      have ht0 : t = 0 := (mul_eq_zero.1 h0).resolve_right hℓv.ne'
      rw [ht0, zero_smul, sub_eq_zero] at ht
      exact hline x ht
  have hspan : Module.End.maxGenEigenspace f r = Submodule.span ℝ {v} := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx
      obtain ⟨k, hk⟩ := hx
      obtain ⟨t, rfl⟩ := hgen k x hk
      exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self v)
    · rw [Submodule.span_singleton_le_iff_mem]
      apply Module.End.eigenspace_le_maxGenEigenspace
      rw [Module.End.mem_eigenspace_iff, hf, Matrix.toLin'_apply, hMv]
  have hsimple : M.charpoly.rootMultiplicity r = 1 := by
    rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, ← hf, hspan,
      finrank_span_singleton hvne]
  exact ⟨hr0, ⟨v, hv, hMv⟩, ⟨ℓ, hℓ, hMℓ⟩, hdom, hsimple⟩

end PF

end QuiverMutation
