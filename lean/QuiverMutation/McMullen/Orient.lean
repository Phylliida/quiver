import QuiverMutation.WildGap

/-!
# McMullen's bicoloured bound for every Coxeter element (M-matrix form)

McMullen (Publ. IHÉS 95 (2002), Thm 5.1 / Thm 1.3): every Coxeter element `w` satisfies `λ(w) ≥ β`, where
`2 + β + β⁻¹ = α²` and `α` is the Perron root of the (nonnegative, symmetric) adjacency matrix. His proof only uses
nonnegativity and symmetry of the adjacency matrix, so it applies to quivers with multiple arrows.

We prove it in the form needed by the library's sweep (`WildPSD.exists_singular`). Let `U` be unit upper
triangular with nonpositive off-diagonal entries (the companion of an acyclic quiver), `C = U + Uᵀ` (Cartan
matrix), `D = 2I − C ≥ 0` (adjacency) and `A(t) = tU + Uᵀ`.

**Theorem (`not_pos_of_adj`).** If `t > 0`, `a ≥ 0`, `(t + 1)² ≤ a² t`, and some `y ≥ 0`, `y ≠ 0` has
`D y ≥ a y` (i.e. `C y ≤ (2 − a) y`), then `A(t)` is not positive (no `u > 0` with `A(t) u > 0`).

Proof. If `M = A(t)` were positive, it would be invertible with `M⁻¹ ≥ 0` (monotonicity of positive `Z`-matrices),
so `z = (M⁻¹)ᵀ𝟙 > 0` has `Mᵀ z = 𝟙`. Put `P = (t+1)I − M ≥ 0`; since `U` is upper triangular,
`P_ij P_ji = t D_ij²`. With `g_i = √(u_i z_i)`, Cauchy–Schwarz on each row gives
`√t (D g)_i = Σ_j √(P_ij u_j) √(P_ji z_j) ≤ √((P u)_i (Pᵀ z)_i) < (t + 1) g_i`, and pairing with `y` gives
`a √t ⟨y, g⟩ ≤ √t ⟨D y, g⟩ < (t + 1)⟨y, g⟩`, contradicting `t + 1 ≤ a √t`.

This replaces McMullen's last step (from `(w + w⁻¹)v ≥ (α² − 2)v` to a spectral bound) and needs no
Perron–Frobenius theory for the non-symmetric matrix `P` (it is Kingman's `ρ(P) ≥ ρ(√(P ∘ Pᵀ))` in disguise).
-/

namespace QuiverMutation

namespace McMullen

open Matrix

variable {n : ℕ}

/-- A positive `Z`-matrix has a nonnegative left vector `z` with `Mᵀ z = 𝟙`. -/
lemma exists_left_of_pos {M : Matrix (Fin n) (Fin n) ℝ} (hZ : WildPSD.IsZ M) (hP : WildPSD.Pos M) :
    ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i) ∧ Mᵀ *ᵥ z = fun _ => 1 := by
  obtain ⟨u, hu, hMu⟩ := hP
  have hmono : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ (M *ᵥ x) i) → ∀ i, 0 ≤ x i :=
    fun x hx => WildPSD.nonneg_of_mulVec_nonneg hZ hu hMu hx
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv0
    funext i
    have h1 := hmono v (fun j => by rw [hv]; simp)
    have h2 := hmono (-v) (fun j => by rw [mulVec_neg, hv]; simp)
    have a1 := h1 i
    have a2 := h2 i
    simp only [Pi.neg_apply, Left.nonneg_neg_iff] at a2
    simp only [Pi.zero_apply]
    linarith
  have hU : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  refine ⟨M⁻¹ᵀ *ᵥ (fun _ => 1), fun i => ?_, ?_⟩
  · have hcol : ∀ j, 0 ≤ M⁻¹ j i := by
      have hx := hmono (M⁻¹ *ᵥ Pi.single i 1) (by
        rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
        intro j
        simp only [Pi.single_apply]
        split_ifs <;> norm_num)
      intro j
      have := hx j
      rwa [mulVec_single_one, col_apply] at this
    simp only [mulVec, dotProduct, transpose_apply, mul_one]
    exact Finset.sum_nonneg fun j _ => hcol j
  · rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ hU, transpose_one, one_mulVec]

/-- **McMullen's Theorem 5.1, M-matrix form.** For `U` unit upper triangular with nonpositive off-diagonal
entries: if `C y ≤ (2 − a) y` for some `y ≥ 0`, `y ≠ 0` (`C = U + Uᵀ`) and `(t + 1)² ≤ a² t`, `t > 0`, then
`tU + Uᵀ` is not positive. -/
theorem not_pos_of_adj {U : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, U i i = 1) (hZ : WildPSD.IsZ U)
    (htri : ∀ i j, j < i → U i j = 0) {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hat : (t + 1) ^ 2 ≤ a ^ 2 * t) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) {k : Fin n} (hk : 0 < y k)
    (hCy : ∀ j, ((U + Uᵀ) *ᵥ y) j ≤ (2 - a) * y j) : ¬ WildPSD.Pos (WildPSD.Amat U t) := by
  intro hP
  set M := WildPSD.Amat U t with hM
  have hMZ : WildPSD.IsZ M := WildPSD.isZ_Amat hZ ht.le
  obtain ⟨z, hz0, hMz⟩ := exists_left_of_pos hMZ hP
  obtain ⟨u, hu, hMu⟩ := hP
  have hMij : ∀ i j, M i j = t * U i j + U j i := fun i j => by
    simp [hM, WildPSD.Amat, add_apply, smul_apply, transpose_apply]
  have hMii : ∀ i, M i i = t + 1 := fun i => by rw [hMij, hdiag]; ring
  -- off-diagonal parts
  set p : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else -(M i j) with hp
  have hp0 : ∀ i j, 0 ≤ p i j := fun i j => by
    simp only [hp]; split_ifs with h
    · exact le_rfl
    · linarith [hMZ i j h]
  have hrowM : ∀ (x : Fin n → ℝ) i, (M *ᵥ x) i = (t + 1) * x i - ∑ j, p i j * x j := fun x i => by
    simp only [mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [hp, if_pos rfl, zero_mul, zero_add, hMii]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hj))]; ring
  have hcolM : ∀ (x : Fin n → ℝ) i, (Mᵀ *ᵥ x) i = (t + 1) * x i - ∑ j, p j i * x j := fun x i => by
    simp only [mulVec, dotProduct, transpose_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [hp, if_pos rfl, zero_mul, zero_add, hMii]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]; ring
  have hsz : ∀ i, ∑ j, p j i * z j = (t + 1) * z i - 1 := fun i => by
    have := hcolM z i; rw [hMz] at this; linarith
  have hz : ∀ i, 0 < z i := fun i => by
    have h1 := hsz i
    have h2 : 0 ≤ ∑ j, p j i * z j := Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j i) (hz0 j)
    by_contra hc
    have : z i = 0 := le_antisymm (not_lt.1 hc) (hz0 i)
    rw [this] at h1; linarith
  have hsu : ∀ i, ∑ j, p i j * u j < (t + 1) * u i := fun i => by
    have := hrowM u i; have := hMu i; linarith
  have hsz' : ∀ i, ∑ j, p j i * z j < (t + 1) * z i := fun i => by rw [hsz]; linarith
  -- the adjacency matrix
  set D : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else -(U i j + U j i) with hD
  have hD0 : ∀ i j, 0 ≤ D i j := fun i j => by
    simp only [hD]; split_ifs with h
    · exact le_rfl
    · linarith [hZ i j h, hZ j i (Ne.symm h)]
  have hDs : ∀ i j, D i j = D j i := fun i j => by
    simp only [hD]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring
  have hpp : ∀ i j, p i j * p j i = t * D i j ^ 2 := fun i j => by
    simp only [hp, hD]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [hMij, hMij]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · rw [htri j i hlt]; ring
      · rw [htri i j hgt]; ring
  have hCD : ∀ j, ((U + Uᵀ) *ᵥ y) j = 2 * y j - ∑ i, D j i * y i := fun j => by
    simp only [mulVec, dotProduct, add_apply, transpose_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [hD, if_pos rfl, zero_mul, zero_add, hdiag]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · ring
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hi))]; ring
  have hDy : ∀ j, a * y j ≤ ∑ i, D j i * y i := fun j => by
    have := hCy j; rw [hCD] at this; linarith
  -- the vector `g`
  set g : Fin n → ℝ := fun i => Real.sqrt (u i * z i) with hg
  have hg0 : ∀ i, 0 < g i := fun i => Real.sqrt_pos.2 (mul_pos (hu i) (hz i))
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hrow : ∀ i, Real.sqrt t * ∑ j, D i j * g j < (t + 1) * g i := fun i => by
    have hterm : ∀ j, Real.sqrt t * (D i j * g j) =
        Real.sqrt (p i j * u j) * Real.sqrt (p j i * z j) := fun j => by
      rw [← Real.sqrt_mul (mul_nonneg (hp0 i j) (hu j).le),
        show p i j * u j * (p j i * z j) = (p i j * p j i) * (u j * z j) by ring, hpp,
        Real.sqrt_mul (by positivity), Real.sqrt_mul ht.le, Real.sqrt_sq (hD0 i j)]
      simp only [hg]; ring
    rw [Finset.mul_sum]
    simp only [hterm]
    refine lt_of_le_of_lt (Real.sum_sqrt_mul_sqrt_le _ (fun j => mul_nonneg (hp0 i j) (hu j).le)
      (fun j => mul_nonneg (hp0 j i) (hz0 j))) ?_
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ => mul_nonneg (hp0 i j) (hu j).le)]
    have hX0 : 0 ≤ ∑ j, p i j * u j := Finset.sum_nonneg fun j _ => mul_nonneg (hp0 i j) (hu j).le
    have hY0 : 0 ≤ ∑ j, p j i * z j := Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j i) (hz0 j)
    have hlt : (∑ j, p i j * u j) * (∑ j, p j i * z j) < ((t + 1) * u i) * ((t + 1) * z i) := by
      have h1 := hsu i
      have h2 := hsz' i
      have hzi := hz i
      calc (∑ j, p i j * u j) * (∑ j, p j i * z j) ≤ (∑ j, p i j * u j) * ((t + 1) * z i) :=
            mul_le_mul_of_nonneg_left h2.le hX0
        _ < ((t + 1) * u i) * ((t + 1) * z i) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
    calc Real.sqrt ((∑ j, p i j * u j) * (∑ j, p j i * z j))
        < Real.sqrt (((t + 1) * u i) * ((t + 1) * z i)) := Real.sqrt_lt_sqrt (mul_nonneg hX0 hY0) hlt
      _ = (t + 1) * g i := by
        rw [show (t + 1) * u i * ((t + 1) * z i) = (t + 1) ^ 2 * (u i * z i) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  -- pairing with `y`
  set S := ∑ i, y i * g i with hS
  have hS0 : 0 < S := by
    have : y k * g k ≤ S := Finset.single_le_sum (f := fun i => y i * g i)
      (fun i _ => mul_nonneg (hy i) (hg0 i).le) (Finset.mem_univ k)
    linarith [mul_pos hk (hg0 k)]
  have hL : Real.sqrt t * a * S ≤ ∑ i, y i * (Real.sqrt t * ∑ j, D i j * g j) := by
    have e : ∑ i, y i * (Real.sqrt t * ∑ j, D i j * g j) =
        Real.sqrt t * ∑ j, (∑ i, D j i * y i) * g j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hDs j i]; ring
    rw [e, hS, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_right (hDy j) (hg0 j).le
    have := mul_le_mul_of_nonneg_left this hst
    linarith
  have hR : ∑ i, y i * (Real.sqrt t * ∑ j, D i j * g j) < (t + 1) * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hrow i).le (hy i); linarith
    · have := mul_lt_mul_of_pos_left (hrow k) hk; linarith
  have h1 : Real.sqrt t * a < t + 1 := by
    have := lt_of_le_of_lt hL hR
    exact lt_of_mul_lt_mul_right this hS0.le
  have h2 : t + 1 ≤ a * Real.sqrt t := by
    have hsq : (a * Real.sqrt t) ^ 2 = a ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht.le]
    have hnn : 0 ≤ a * Real.sqrt t := mul_nonneg ha hst
    nlinarith
  linarith

end McMullen

end QuiverMutation
