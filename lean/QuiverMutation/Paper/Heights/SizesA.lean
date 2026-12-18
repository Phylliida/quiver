import QuiverMutation.Paper.Heights.Rows
import QuiverMutation.Sizes
import QuiverMutation.Trace
import QuiverMutation.LiouvillePoly

/-!
# Paper §6.2, Lemma 6.2 (a) and (b)

* `roots_le_D`: every complex root of `f = f_U` has modulus at most `D` (via the library's eigenvalue bound
  `cox_eigenvalue_le`, `|ρ'| ≤ n(1+β)ⁿ < D`).
* `arrows_le_D`: the arrow multiplicities of `E` are at most `D` (the trace argument, `Trace.sum_sq_le_trace`,
  with `|tr Φ| = |tr c_U| ≤ n(1+β)ⁿ`).
* `simpleBasis_arrows_le_D`: the same for every quiver obtained from `E` by reflections at sinks and sources
  (the quiver of a simple basis).
* `rowsum_inv_le_D`: the absolute row sums of `U⁻¹` are at most `(1+β)^{n-1} < D`.
* `lemma_6_2_a`, `lemma_6_2_b`.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-! ### Arithmetic of `D` -/

lemma lam_lt_Dn (n β : ℕ) : n * (1 + β) ^ n < Dn n β := by
  unfold Dn
  have h1 : n ≤ n.factorial := Nat.self_le_factorial n
  have h2 : (1 + β) ^ n ≤ (β + 2) ^ n := Nat.pow_le_pow_left (by omega) n
  have := Nat.mul_le_mul h1 h2
  omega

lemma rowsum_lt_Dn (n β : ℕ) : (1 + β) ^ (n - 1) < Dn n β := by
  unfold Dn
  have h1 : (1 + β) ^ (n - 1) ≤ (1 + β) ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (1 + β) ^ n ≤ (β + 2) ^ n := Nat.pow_le_pow_left (by omega) n
  have h3 : (β + 2) ^ n ≤ n.factorial * (β + 2) ^ n :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
  omega

lemma two_le_Dn (n β : ℕ) : 2 ≤ Dn n β := by
  unfold Dn
  have : 1 ≤ n.factorial * (β + 2) ^ n :=
    Nat.mul_pos (Nat.factorial_pos n) (Nat.pow_pos (by omega))
  omega

/-! ### Unitriangular matrices as companions -/

lemma companion_sub_of_unitri {U : Mat n} (hU : IsUnitri U) : companion (Uᵀ - U) = U := by
  ext a b
  simp only [companion, sub_apply, transpose_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg h.ne, if_pos h, hU.lower b a h]; ring
  · simp [hU.diag]
  · rw [if_neg h.ne', if_neg (not_lt_of_gt h), hU.lower a b h]

lemma abs_sub_le_of {U : Mat n} (hU : IsUnitri U) {β : ℕ} (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) (i j : Fin n) :
    |(Uᵀ - U) i j| ≤ β := by
  simp only [sub_apply, transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hU.lower j i h, zero_sub, abs_neg]; exact hβ i j h.ne
  · simp
  · rw [hU.lower i j h, sub_zero]; exact hβ j i h.ne

lemma fU_eq_charpoly_sub {U : Mat n} (hU : IsUnitri U) :
    fU U = (reflProd (companion (Uᵀ - U) + (companion (Uᵀ - U))ᵀ) simple).charpoly := by
  rw [companion_sub_of_unitri hU, eq_3_1_charpoly hU, cU_eq_reflProd hU]

/-! ### (a) -/

/-- Lemma 6.2(a), first claim: every complex root `ρ'` of `f = f_U` has `|ρ'| ≤ D`. -/
theorem roots_le_D {U : Mat n} (hU : IsUnitri U) {β : ℕ} (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) {z : ℂ}
    (hz : ((fU U).map (algebraMap ℤ ℂ)).IsRoot z) : ‖z‖ ≤ Dn n β := by
  have hB := abs_sub_le_of hU hβ
  have hmem : z ∈ ((reflProd (companion (Uᵀ - U) + (companion (Uᵀ - U))ᵀ) simple).charpoly.map
      (algebraMap ℤ ℂ)).roots := by
    rw [mem_roots', ← fU_eq_charpoly_sub hU]
    refine ⟨?_, hz⟩
    rw [fU_eq_charpoly_sub hU]
    exact ((charpoly_monic _).map _).ne_zero
  have h1 := cox_eigenvalue_le hB hmem
  have h2 : ((n * (1 + β) ^ n : ℕ) : ℝ) ≤ (Dn n β : ℝ) := by exact_mod_cast (lam_lt_Dn n β).le
  push_cast at h2
  linarith

/-- `tr Φ = tr c_U` for a frame. -/
lemma trace_coxeter_eq {U Q L : Mat n} (h6 : Setting6 U Q L) : trace (coxeter Q) = trace (cU U) := by
  have hcox : coxeter Q * L = L * cU U := by
    rw [cU_eq_reflProd h6.unitri]
    exact Dyadic.coxP h6.stand.skew h6.stand.up h6.frame.1 h6.unitri
  have hdet : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri Q) h6.unitri h6.frame.1
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hdet
  have hLL' : L⁻¹ * L = 1 := nonsing_inv_mul L hdet
  have : coxeter Q = L * (cU U * L⁻¹) := by
    rw [← Matrix.mul_assoc, ← hcox, Matrix.mul_assoc, hLL, Matrix.mul_one]
  rw [this, trace_mul_comm, Matrix.mul_assoc, hLL', Matrix.mul_one]

/-- Lemma 6.2(a), second claim: the arrow multiplicities of `E` are at most `D`. -/
theorem arrows_le_D {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ} (hβ : ∀ i j, i ≠ j → |U i j| ≤ β)
    (i j : Fin n) : |Q i j| ≤ Dn n β := by
  have hS := h6.stand
  have hsum := sum_sq_le_trace hS.skew hS.up
  rw [trace_coxeter_eq h6] at hsum
  have hB := abs_sub_le_of h6.unitri hβ
  have htr : trace (cU U) ≤ n * (1 + β) ^ n := by
    rw [cU_eq_reflProd h6.unitri, ← companion_sub_of_unitri h6.unitri]
    calc trace (reflProd (companion (Uᵀ - U) + (companion (Uᵀ - U))ᵀ) simple)
        ≤ ∑ _i : Fin n, ((1 + β) ^ n : ℤ) := by
          rw [trace]
          exact Finset.sum_le_sum fun a _ => (le_abs_self _).trans (cox_abs_le hB a a)
      _ = n * (1 + β) ^ n := by simp
  have hD : (n : ℤ) + n * (1 + β) ^ n ≤ (Dn n β : ℤ) ^ 2 := by
    have h1 : n * (1 + β) ^ n + 1 ≤ Dn n β := lam_lt_Dn n β
    have h2 : n + 1 ≤ Dn n β := by
      have : n ≤ n * (1 + β) ^ n := Nat.le_mul_of_pos_right n (Nat.pow_pos (by omega))
      omega
    have h3 : (n + n * (1 + β) ^ n : ℕ) ≤ Dn n β ^ 2 := by nlinarith
    exact_mod_cast h3
  have hle : ∀ a b : Fin n, a < b → Q a b ^ 2 ≤ (Dn n β : ℤ) ^ 2 := by
    intro a b hab
    have hnn : ∀ c d : Fin n, 0 ≤ (if c < d then Q c d ^ 2 else 0) := fun c d => by
      split_ifs <;> positivity
    have h1 : (if a < b then Q a b ^ 2 else 0) ≤ ∑ d, (if a < d then Q a d ^ 2 else 0) :=
      Finset.single_le_sum (f := fun d => if a < d then Q a d ^ 2 else 0) (fun d _ => hnn a d)
        (Finset.mem_univ b)
    have h2 : ∑ d, (if a < d then Q a d ^ 2 else 0) ≤ ∑ c, ∑ d, (if c < d then Q c d ^ 2 else 0) :=
      Finset.single_le_sum (f := fun c => ∑ d, (if c < d then Q c d ^ 2 else 0))
        (fun c _ => Finset.sum_nonneg fun d _ => hnn c d) (Finset.mem_univ a)
    rw [if_pos hab] at h1
    linarith
  have hD0 : (0 : ℤ) ≤ Dn n β := by positivity
  rcases lt_trichotomy i j with h | rfl | h
  · exact abs_le_of_sq_le_sq' (hle i j h) hD0 |> fun h' => abs_le.2 h'
  · rw [show Q i i = 0 by have := hS.skew i i; omega]; simp
  · rw [show Q i j = -Q j i by have := hS.skew i j; omega, abs_neg]
    exact abs_le.2 (abs_le_of_sq_le_sq' (hle j i h) hD0)

/-- Lemma 6.2(a), second claim for reflected quivers: for every simple basis `f` of `E` (a basis obtained from the
standard one by reflections at sinks and sources), the arrow multiplicities `|χ_E(f_i, f_j)|` (`i ≠ j`) of its
quiver are at most `D`. -/
theorem simpleBasis_arrows_le_D {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ}
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) {f : Fin n → Vec n} (hf : IsSimpleBasis Q f) (i j : Fin n) :
    |bil (companion Q) (f i) (f j)| ≤ Dn n β := by
  obtain ⟨k, w, -, hw, rfl⟩ := simpleBasis_section h6.stand.skew h6.stand.up hf
  rw [simpleBasis_gram hw]
  by_cases hij : i = j
  · subst hij; simp only [secE, if_true, abs_one]; exact_mod_cast (by have := two_le_Dn n β; omega)
  · simp only [secE, if_neg hij, abs_neg]
    have h1 : |pos (secQ Q k i j)| ≤ |secQ Q k i j| := by
      unfold pos
      rcases le_total (secQ Q k i j) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h]
    have h2 : |secQ Q k i j| = |Q i j| := by unfold secQ; split_ifs <;> simp
    rw [h2] at h1
    exact h1.trans (arrows_le_D h6 hβ i j)

lemma inv_eq_companionInv {U : Mat n} (hU : IsUnitri U) : U⁻¹ = companionInv (Uᵀ - U) := by
  have h := companionInv_mul (Uᵀ - U)
  rw [companion_sub_of_unitri hU] at h
  exact Matrix.inv_eq_left_inv h

/-- Lemma 6.2(a), third claim: the absolute row sums of `U⁻¹` are at most `D` (indeed `(1+β)^{n-1} < D`). -/
theorem rowsum_inv_le_D {U : Mat n} (hU : IsUnitri U) {β : ℕ} (hβ : ∀ i j, i ≠ j → |U i j| ≤ β)
    (i : Fin n) : ∑ j, |U⁻¹ i j| ≤ Dn n β := by
  rw [inv_eq_companionInv hU]
  have h1 := companionInv_rowsum_le (abs_sub_le_of hU hβ) i
  have h2 : ((1 + β) ^ (n - 1) : ℕ) ≤ (Dn n β : ℕ) := (rowsum_lt_Dn n β).le
  have h3 : ((1 + β : ℤ)) ^ (n - 1) ≤ (Dn n β : ℤ) := by exact_mod_cast h2
  linarith

/-- **Lemma 6.2(a) (lem:sizes).** Let `β` bound the absolute values of the entries of `B` (here: of the
off-diagonal entries of the companion `U`, which are `-b_ij` or `0`), `D = n!(β+2)ⁿ + 1`. Every complex root `ρ'`
of `f` has `|ρ'| ≤ D`. The arrow multiplicities of `E`, and of every quiver obtained from `E` by reflections at
sinks and sources (the quiver of a simple basis `f`, whose Euler matrix is `(χ_E(f_i, f_j))`), are at most `D`.
The absolute row sums of `U⁻¹` are at most `D`. -/
theorem lemma_6_2_a {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ} (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) :
    (∀ z : ℂ, ((fU U).map (algebraMap ℤ ℂ)).IsRoot z → ‖z‖ ≤ Dn n β) ∧
    (∀ i j, |Q i j| ≤ Dn n β) ∧
    (∀ f : Fin n → Vec n, IsSimpleBasis Q f → ∀ i j, |bil (companion Q) (f i) (f j)| ≤ Dn n β) ∧
    (∀ i, ∑ j, |U⁻¹ i j| ≤ Dn n β) :=
  ⟨fun _ hz => roots_le_D h6.unitri hβ hz, arrows_le_D h6 hβ,
    fun _ hf => simpleBasis_arrows_le_D h6 hβ hf, rowsum_inv_le_D h6.unitri hβ⟩

/-! ### (b) -/

lemma isRoot_map_iff_aeval {A : Type*} [CommRing A] [Algebra ℤ A] (f : ℤ[X]) (z : A) :
    (f.map (algebraMap ℤ A)).IsRoot z ↔ aeval z f = 0 := by
  rw [IsRoot, eval_map, aeval_def]

lemma realP_isRoot_iff (f : ℤ[X]) (ρ : ℝ) : (realP f).IsRoot ρ ↔ aeval ρ f = 0 := by
  rw [realP, ← algebraMap_int_eq, isRoot_map_iff_aeval]

lemma aeval_ofReal (f : ℤ[X]) (ρ : ℝ) : aeval (ρ : ℂ) f = ((aeval ρ f : ℝ) : ℂ) := by
  have := aeval_algebraMap_apply ℂ ρ f
  simpa using this

lemma one_le_Hn (n β : ℕ) : 1 ≤ Hn n β := by
  unfold Hn
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.one_le_pow _ _ (Nat.mul_pos hn (by have := two_le_Dn n β; omega))

/-- **Lemma 6.2(b) (lem:sizes).** Let `γ` be a nonzero element of `ℤ[ρ]` that is given by an integer polynomial
expression `P(ρ)` with `|P(ρ')| ≤ 𝓗` for every root `ρ'` of `f`. Then `|γ| ≥ 𝓗^{1-n}`. (Here `ρ` may be any real
root of `f = f_U`.) -/
theorem lemma_6_2_b {U : Mat n} (hU : IsUnitri U) {ρ : ℝ} (hρ : (realP (fU U)).IsRoot ρ) {β : ℕ} {γ : ℝ}
    (hγ : γ ≠ 0) (hs : IsSmallExpr (fU U) (Hn n β) ρ γ) : (Hn n β : ℝ) ^ (1 - (n : ℤ)) ≤ |γ| := by
  obtain ⟨P, hPρ, hPz⟩ := hs
  set M := cU U
  have hcp : M.charpoly = fU U := (eq_3_1_charpoly hU).symm
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso
      rw [realP_isRoot_iff, ← hcp] at hρ
      rw [Matrix.charpoly, Matrix.det_isEmpty, map_one] at hρ
      exact one_ne_zero hρ
    · exact h
  have hρC : (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot (ρ : ℂ) := by
    rw [isRoot_map_iff_aeval, hcp, aeval_ofReal, (realP_isRoot_iff _ _).1 hρ, Complex.ofReal_zero]
  have hev : ∀ z : ℂ, eval z (P.map (algebraMap ℤ ℂ)) = aeval z P := fun z => by rw [eval_map, aeval_def]
  have h0 : eval (ρ : ℂ) (P.map (algebraMap ℤ ℂ)) ≠ 0 := by
    rw [hev, aeval_ofReal, hPρ]; exact_mod_cast hγ
  have hX1 : (1 : ℝ) ≤ Hn n β := by exact_mod_cast one_le_Hn n β
  have hL := liouville_poly M P hρC h0 hX1 (fun l hl => by
    rw [hev]; exact hPz l (by rw [← hcp]; exact hl))
  rw [hev, aeval_ofReal, hPρ, Complex.norm_real, Real.norm_eq_abs] at hL
  have hHpos : (0 : ℝ) < Hn n β := by linarith
  have hz : (Hn n β : ℝ) ^ (1 - (n : ℤ)) = ((Hn n β : ℝ) ^ (n - 1))⁻¹ := by
    rw [show (1 : ℤ) - n = -((n - 1 : ℕ) : ℤ) by push_cast [Nat.cast_sub hn]; ring, _root_.zpow_neg, zpow_natCast]
  rw [hz, inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [mul_comm |γ| ((Hn n β : ℝ) ^ (n - 1))]

end QuiverMutation.Paper
