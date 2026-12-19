import Mathlib

/-!
# Size of the Sturm sequence: the subresultant bound (Paper §8.3)

"The Sturm sequence has `n + 1` polynomials of degree at most `n` whose coefficients have `O(n²λ)` bits."

For integer polynomials `F`, `G` (`d₀ = deg F`, `d₁ = deg G`) and a polynomial `s = u₀F + v₀G` of degree `e` whose
cofactors are coprime, `v₀ ≠ 0` and `deg u₀ + e < d₁` (every element of a remainder sequence from the third on,
`Paper/Time/SubresChain.lean`):

* `cofactor_unique`: every `(u, v)` with `deg u + e < d₁` and `deg(uF + vG) ≤ e` is a constant multiple of
  `(u₀, v₀)`;
* the matrix `sylM` of the coefficients `e + 1, …, e + K` of `X^j F` (`j < d₁ - e`) and `X^j G` (`j < d₀ - e`)
  has the kernel spanned by the coefficient vector of `(u₀, v₀)`; its vector of signed maximal minors is an
  integer kernel vector with a nonzero entry (`minors_mem_ker`, `minor_ne_zero`), of size at most `K!·Cᴷ`;
* `subres_bound`: there is an integer polynomial `R = c·s` (`c ≠ 0`) with all coefficients at most `(K+1)!·C^{K+1}`
  in absolute value, where `C` bounds the coefficients of `F` and `G` and `K + 1 = d₀ + d₁ - 2e`.
-/

namespace QuiverMutation.Paper.Subres

open Polynomial Matrix

/-! ### Uniqueness of the cofactors -/

section Unique

variable {K : Type*} [Field K]

/-- **Uniqueness of the cofactors** (as in von zur Gathen–Gerhard, Lemma 3.15). -/
theorem cofactor_unique {F G u₀ v₀ u v : K[X]} {e : ℕ}
    (hs : (u₀ * F + v₀ * G).natDegree = e) (hs0 : u₀ * F + v₀ * G ≠ 0) (hv₀ : v₀ ≠ 0)
    (hcop : IsCoprime u₀ v₀) (hu₀ : u₀ = 0 ∨ u₀.natDegree + e < G.natDegree)
    (hu : u = 0 ∨ u.natDegree + e < G.natDegree) (hr : (u * F + v * G).natDegree ≤ e) :
    ∃ α : K, u = C α * u₀ ∧ v = C α * v₀ := by
  set s := u₀ * F + v₀ * G
  set r := u * F + v * G
  set Δ := u₀ * v - u * v₀
  have key : u₀ * r - u * s = Δ * G := by simp only [r, s, Δ]; ring
  -- `Δ = 0`
  have hΔ : Δ = 0 := by
    by_cases hG : G.natDegree = 0
    · have h1 : u₀ = 0 := hu₀.resolve_right (by omega)
      have h2 : u = 0 := hu.resolve_right (by omega)
      simp [Δ, h1, h2]
    · have hG0 : G ≠ 0 := fun h => hG (by rw [h, natDegree_zero])
      have h1 : u₀ * r = 0 ∨ (u₀ * r).natDegree < G.natDegree := by
        rcases hu₀ with h | h
        · left; rw [h, zero_mul]
        · right; exact lt_of_le_of_lt (natDegree_mul_le.trans (by omega)) h
      have h2 : u * s = 0 ∨ (u * s).natDegree < G.natDegree := by
        rcases hu with h | h
        · left; rw [h, zero_mul]
        · right; exact lt_of_le_of_lt (natDegree_mul_le.trans (by omega)) h
      have h3 : (Δ * G).natDegree < G.natDegree := by
        rw [← key]
        refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
        · rcases h1 with h | h
          · rw [h, natDegree_zero]; omega
          · exact h
        · rcases h2 with h | h
          · rw [h, natDegree_zero]; omega
          · exact h
      by_contra hΔ
      rw [natDegree_mul hΔ hG0] at h3
      omega
  -- `v₀ ∣ v`
  have heq : u₀ * v = u * v₀ := sub_eq_zero.1 hΔ
  have hdvd : v₀ ∣ v * u₀ := ⟨u, by rw [mul_comm v, heq, mul_comm]⟩
  obtain ⟨α', hα'⟩ := hcop.symm.dvd_of_dvd_mul_right hdvd
  have hu' : u = α' * u₀ := by
    apply mul_right_cancel₀ hv₀
    rw [← heq, hα']; ring
  have hr' : r = α' * s := by simp only [r, s, hu', hα']; ring
  -- `α'` is a constant
  have hα0 : α'.natDegree = 0 := by
    by_cases ha : α' = 0
    · rw [ha, natDegree_zero]
    · have := natDegree_mul ha hs0
      rw [← hr', hs] at this
      omega
  refine ⟨α'.coeff 0, ?_, ?_⟩
  · rw [hu', ← eq_C_of_natDegree_eq_zero hα0]
  · rw [hα', mul_comm, ← eq_C_of_natDegree_eq_zero hα0]

end Unique

/-! ### Signed maximal minors -/

section Minors

variable {k : ℕ}

/-- The signed maximal minors of a `k × (k + 1)` matrix. -/
def minors (M : Matrix (Fin k) (Fin (k + 1)) ℤ) (j : Fin (k + 1)) : ℤ :=
  (-1) ^ (j : ℕ) * (M.submatrix id j.succAbove).det

/-- **The signed maximal minors form a kernel vector** (Laplace expansion of a matrix with a repeated row). -/
theorem minors_mem_ker (M : Matrix (Fin k) (Fin (k + 1)) ℤ) : M *ᵥ minors M = 0 := by
  ext r
  set A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of (Fin.cons (M r) M)
  have h0 : A.det = 0 := Matrix.det_zero_of_row_eq (i := 0) (j := r.succ) (Fin.succ_ne_zero r).symm
    (by ext c; simp [A])
  rw [Matrix.det_succ_row_zero] at h0
  simp only [mulVec, dotProduct, minors, Pi.zero_apply]
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A.submatrix Fin.succ j.succAbove = M.submatrix id j.succAbove := by
    ext a b; simp [A]
  rw [this]
  simp [A]
  ring

/-- **A nonzero minor**: if the kernel of `M` over `ℝ` is spanned by a vector `w` with `w_{j₀} ≠ 0`, the minor
omitting column `j₀` is nonzero. -/
theorem minor_ne_zero (M : Matrix (Fin k) (Fin (k + 1)) ℤ) {w : Fin (k + 1) → ℝ} {j₀ : Fin (k + 1)}
    (hw : w j₀ ≠ 0) (hker : ∀ x : Fin (k + 1) → ℝ, (M.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 → ∃ α : ℝ, x = α • w) :
    minors M j₀ ≠ 0 := by
  unfold minors
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  intro h0
  have h0' : ((M.submatrix id j₀.succAbove).map (Int.cast : ℤ → ℝ)).det = 0 := by
    have := RingHom.map_det (Int.castRingHom ℝ) (M.submatrix id j₀.succAbove)
    rw [h0, map_zero] at this
    exact this.symm
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0'
  set x : Fin (k + 1) → ℝ := Fin.insertNth j₀ 0 y
  have hx : (M.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 := by
    ext r
    have := congrFun hy r
    simp only [mulVec, dotProduct, Pi.zero_apply] at this ⊢
    rw [Fin.sum_univ_succAbove _ j₀]
    simp only [x, Fin.insertNth_apply_same, mul_zero, zero_add, Fin.insertNth_apply_succAbove]
    simpa [map_apply, submatrix_apply] using this
  obtain ⟨α, hα⟩ := hker x hx
  have hα0 : α = 0 := by
    have := congrFun hα j₀
    simp only [x, Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact h
    · exact absurd h hw
  apply hy0
  ext i
  have := congrFun hα (j₀.succAbove i)
  simp only [x, Fin.insertNth_apply_succAbove, hα0, zero_smul, Pi.zero_apply] at this
  exact this

/-- **Size of the signed minors.** -/
theorem abs_minors_le (M : Matrix (Fin k) (Fin (k + 1)) ℤ) {C : ℤ} (hC : ∀ i j, |M i j| ≤ C) (j : Fin (k + 1)) :
    |minors M j| ≤ k.factorial * C ^ k := by
  unfold minors
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have := Matrix.det_le (A := M.submatrix id j.succAbove) (abv := AbsoluteValue.abs) (x := C)
    (fun a b => hC _ _)
  simpa [nsmul_eq_mul, Fintype.card_fin] using this

end Minors

/-! ### The coefficient matrix of `uF + vG` -/

section Sylv

variable (F G : ℤ[X]) (e p k : ℕ)

/-- The columns: `X^j F` for `j < p`, `X^{j-p} G` otherwise. -/
noncomputable def col (j : ℕ) : ℤ[X] := if j < p then X ^ j * F else X ^ (j - p) * G

/-- The coefficients `e + 1, …, e + k` of the columns. -/
noncomputable def sylM : Matrix (Fin k) (Fin (k + 1)) ℤ := fun r j => (col F G p j).coeff (e + 1 + r)

/-- `Σ_j x_j · col_j` over `ℝ`. -/
noncomputable def phi (x : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ j, Polynomial.C (x j) * (col F G p j).map (Int.castRingHom ℝ)

variable {F G e p k}

lemma coeff_phi (x : Fin (k + 1) → ℝ) (i : ℕ) :
    (phi F G p k x).coeff i = ∑ j, x j * ((col F G p j).coeff i : ℝ) := by
  simp [phi, finset_sum_coeff, coeff_C_mul, coeff_map]

lemma mulVec_sylM (x : Fin (k + 1) → ℝ) :
    ((sylM F G e p k).map (Int.cast : ℤ → ℝ)) *ᵥ x = fun r : Fin k => (phi F G p k x).coeff (e + 1 + (r : ℕ)) := by
  ext r
  simp only [mulVec, dotProduct, map_apply, sylM, coeff_phi]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma natDegree_col_le {q : ℕ} (hp : p + e = G.natDegree) (hq : q + e = F.natDegree) (hpq : p + q = k + 1)
    (j : Fin (k + 1)) : (col F G p j).natDegree ≤ e + k := by
  unfold col
  split_ifs with h
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]; omega
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]; omega

lemma natDegree_phi_le {q : ℕ} (hp : p + e = G.natDegree) (hq : q + e = F.natDegree) (hpq : p + q = k + 1)
    (x : Fin (k + 1) → ℝ) : (phi F G p k x).natDegree ≤ e + k := by
  unfold phi
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine natDegree_C_mul_le _ _ |>.trans ?_
  exact (natDegree_map_le).trans (natDegree_col_le hp hq hpq j)

/-- **The kernel** is the set of combinations of degree at most `e`. -/
lemma ker_iff {q : ℕ} (hp : p + e = G.natDegree) (hq : q + e = F.natDegree) (hpq : p + q = k + 1)
    (x : Fin (k + 1) → ℝ) :
    ((sylM F G e p k).map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 ↔ (phi F G p k x).natDegree ≤ e := by
  rw [mulVec_sylM]
  constructor
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_cases hik : i ≤ e + k
    · have := congrFun h ⟨i - e - 1, by omega⟩
      simp only [Pi.zero_apply] at this
      rwa [show e + 1 + (i - e - 1) = i by omega] at this
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_phi_le hp hq hpq x) (by omega))
  · intro h
    ext r
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The `u`-part of a coefficient vector. -/
noncomputable def uPart (x : Fin (k + 1) → ℝ) : ℝ[X] := ∑ j : Fin (k + 1), if (j : ℕ) < p then C (x j) * X ^ (j : ℕ) else 0
/-- The `v`-part of a coefficient vector. -/
noncomputable def vPart (x : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (k + 1), if (j : ℕ) < p then 0 else C (x j) * X ^ ((j : ℕ) - p)

lemma phi_eq (x : Fin (k + 1) → ℝ) :
    phi F G p k x = uPart (p := p) x * F.map (Int.castRingHom ℝ) + vPart (p := p) x * G.map (Int.castRingHom ℝ) := by
  simp only [phi, uPart, vPart, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold col
  split_ifs <;> simp [Polynomial.map_mul, Polynomial.map_pow] <;> ring

lemma coeff_uPart (x : Fin (k + 1) → ℝ) (i : ℕ) :
    (uPart (p := p) x).coeff i = if h : i < p ∧ i < k + 1 then x ⟨i, h.2⟩ else 0 := by
  unfold uPart
  rw [finset_sum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h.2⟩]
    · simp [h.1, coeff_C_mul, coeff_X_pow]
    · intro j _ hj
      split_ifs
      · rw [coeff_C_mul, coeff_X_pow, if_neg]; · simp
        intro e; exact hj (Fin.ext e.symm)
      · simp
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
      intro e; subst e; exact h ⟨hj, j.isLt⟩
    · simp

lemma coeff_vPart (x : Fin (k + 1) → ℝ) (i : ℕ) :
    (vPart (p := p) x).coeff i = if h : p + i < k + 1 then x ⟨p + i, h⟩ else 0 := by
  unfold vPart
  rw [finset_sum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨p + i, h⟩]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro j _ hj
      split_ifs with hj'
      · simp
      · rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
        intro e; apply hj; ext; simp only; omega
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · simp
    · rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
      intro e; apply h; have := j.isLt; omega

lemma uPart_deg (x : Fin (k + 1) → ℝ) : uPart (p := p) x = 0 ∨ (uPart (p := p) x).natDegree + 1 ≤ p := by
  by_cases hp : p = 0
  · left; ext i; rw [coeff_uPart]; simp [hp]
  · right
    have : (uPart (p := p) x).natDegree ≤ p - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_uPart, dif_neg (by omega)]
    omega

/-- The coefficient vector of a pair `(u, v)`. -/
noncomputable def wvec (u v : ℝ[X]) : Fin (k + 1) → ℝ := fun j => if (j : ℕ) < p then u.coeff j else v.coeff (j - p)

lemma wvec_parts (x : Fin (k + 1) → ℝ) : wvec (k := k) (p := p) (uPart (p := p) x) (vPart (p := p) x) = x := by
  ext j
  unfold wvec
  split_ifs with h
  · rw [coeff_uPart, dif_pos ⟨h, j.isLt⟩]
  · rw [coeff_vPart, dif_pos (by have := j.isLt; omega)]
    congr 1; ext; simp only; omega

lemma uPart_wvec {q : ℕ} (hpq : p + q = k + 1) {u v : ℝ[X]} (hu : u = 0 ∨ u.natDegree < p) :
    uPart (p := p) (wvec (k := k) (p := p) u v) = u := by
  ext i
  rw [coeff_uPart]
  split_ifs with h
  · simp [wvec, h.1]
  · rcases hu with rfl | hu
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt]; omega

lemma vPart_wvec {q : ℕ} (hpq : p + q = k + 1) {u v : ℝ[X]} (hv : v = 0 ∨ v.natDegree < q) :
    vPart (p := p) (wvec (k := k) (p := p) u v) = v := by
  ext i
  rw [coeff_vPart]
  split_ifs with h
  · simp [wvec]
  · rcases hv with rfl | hv
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt]; omega

lemma wvec_smul (α : ℝ) (u v : ℝ[X]) :
    wvec (k := k) (p := p) (C α * u) (C α * v) = α • wvec (k := k) (p := p) u v := by
  ext j; simp only [wvec, Pi.smul_apply, smul_eq_mul, coeff_C_mul]; split_ifs <;> rfl

lemma phi_smul (α : ℝ) (x : Fin (k + 1) → ℝ) : phi F G p k (α • x) = C α * phi F G p k x := by
  simp only [phi, Pi.smul_apply, smul_eq_mul, C_mul, Finset.mul_sum, mul_assoc]

lemma abs_coeff_col {Cb : ℤ} (hC : ∀ i, |F.coeff i| ≤ Cb ∧ |G.coeff i| ≤ Cb) (j i : ℕ) :
    |(col F G p j).coeff i| ≤ Cb := by
  have h0 : 0 ≤ Cb := (abs_nonneg _).trans (hC 0).1
  unfold col
  split_ifs
  · rw [coeff_X_pow_mul']; split_ifs
    · exact (hC _).1
    · simpa using h0
  · rw [coeff_X_pow_mul']; split_ifs
    · exact (hC _).2
    · simpa using h0

/-- **The subresultant bound.** -/
theorem subres_bound {q : ℕ} (hp : p + e = G.natDegree) (hq : q + e = F.natDegree) (hpq : p + q = k + 1)
    {u₀ v₀ : ℝ[X]}
    (hs : (u₀ * F.map (Int.castRingHom ℝ) + v₀ * G.map (Int.castRingHom ℝ)).natDegree = e)
    (hs0 : u₀ * F.map (Int.castRingHom ℝ) + v₀ * G.map (Int.castRingHom ℝ) ≠ 0) (hv₀ : v₀ ≠ 0)
    (hcop : IsCoprime u₀ v₀) (hu₀ : u₀ = 0 ∨ u₀.natDegree + e < G.natDegree)
    (hv₀d : v₀.natDegree + e < F.natDegree) {Cb : ℤ} (hC : ∀ i, |F.coeff i| ≤ Cb ∧ |G.coeff i| ≤ Cb) :
    ∃ (R : ℤ[X]) (c : ℝ), c ≠ 0 ∧
      R.map (Int.castRingHom ℝ) = C c * (u₀ * F.map (Int.castRingHom ℝ) + v₀ * G.map (Int.castRingHom ℝ)) ∧
      ∀ i, |R.coeff i| ≤ (k + 1).factorial * Cb ^ (k + 1) := by
  have hGd : (G.map (Int.castRingHom ℝ)).natDegree = G.natDegree :=
    natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int _
  set M := sylM F G e p k
  set w := wvec (k := k) (p := p) u₀ v₀
  have hu0' : u₀ = 0 ∨ u₀.natDegree < p := by
    rcases hu₀ with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hv0' : v₀ = 0 ∨ v₀.natDegree < q := Or.inr (by omega)
  have hphiw : phi F G p k w = u₀ * F.map (Int.castRingHom ℝ) + v₀ * G.map (Int.castRingHom ℝ) := by
    rw [phi_eq, uPart_wvec hpq hu0', vPart_wvec hpq hv0']
  -- the kernel is spanned by `w`
  have hker : ∀ x : Fin (k + 1) → ℝ, (M.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 → ∃ α : ℝ, x = α • w := by
    intro x hx
    have hdeg := (ker_iff hp hq hpq x).1 hx
    rw [phi_eq] at hdeg
    have hu : uPart (p := p) x = 0 ∨ (uPart (p := p) x).natDegree + e < (G.map (Int.castRingHom ℝ)).natDegree := by
      rcases uPart_deg (p := p) x with h | h
      · exact Or.inl h
      · right; rw [hGd]; omega
    obtain ⟨α, h1, h2⟩ := cofactor_unique hs hs0 hv₀ hcop (by rw [hGd]; exact hu₀) hu hdeg
    refine ⟨α, ?_⟩
    rw [← wvec_parts (p := p) x, h1, h2, wvec_smul]
  -- a nonzero entry of `w`
  have hv₀c : v₀.coeff v₀.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 hv₀
  set j₀ : Fin (k + 1) := ⟨p + v₀.natDegree, by omega⟩
  have hwj : w j₀ ≠ 0 := by
    simp only [w, wvec, j₀]; rw [if_neg (by omega)]; simpa using hv₀c
  set c := minors M
  have hc0 : c j₀ ≠ 0 := minor_ne_zero M hwj hker
  have hcK : (M.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j => (c j : ℝ)) = 0 := by
    have := minors_mem_ker M
    ext r
    have hr := congrFun this r
    simp only [mulVec, dotProduct, Pi.zero_apply, map_apply] at hr ⊢
    exact_mod_cast hr
  obtain ⟨α, hα⟩ := hker _ hcK
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := congrFun hα j₀
    simp only [zero_smul, Pi.zero_apply, Int.cast_eq_zero] at this
    exact hc0 this
  refine ⟨∑ j, Polynomial.C (c j) * col F G p j, α, hα0, ?_, fun i => ?_⟩
  · have e1 : (∑ j, Polynomial.C (c j) * col F G p j).map (Int.castRingHom ℝ) = phi F G p k (fun j => (c j : ℝ)) := by
      simp [phi, Polynomial.map_sum, Polynomial.map_mul]
    rw [e1, hα, phi_smul, hphiw]
  · have hC0 : 0 ≤ Cb := (abs_nonneg _).trans (hC 0).1
    rw [finset_sum_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hM : ∀ r j, |M r j| ≤ Cb := fun r j => abs_coeff_col hC _ _
    have hcb := abs_minors_le M hM
    calc ∑ j, |(Polynomial.C (c j) * col F G p j).coeff i|
        ≤ ∑ _j : Fin (k + 1), (k.factorial * Cb ^ k) * Cb := Finset.sum_le_sum fun j _ => by
          rw [coeff_C_mul, abs_mul]
          exact mul_le_mul (hcb j) (abs_coeff_col hC _ _) (abs_nonneg _) (by positivity)
      _ = (k + 1).factorial * Cb ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ]
          push_cast; ring

end Sylv

end QuiverMutation.Paper.Subres
