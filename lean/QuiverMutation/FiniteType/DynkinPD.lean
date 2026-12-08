import QuiverMutation.FiniteType.Basic

/-!
# The Cartan forms of `A_n`, `D_n`, `E_6`, `E_7`, `E_8` are positive definite (FZFT, milestone M3)

Leaf extension (`pd_prepend`): if `M` has a leaf `0` attached to `1` (Cartan pattern) and the form `q'` of
`M` without `0` satisfies `a · y₁² ≤ d · q'(y)` with `0 < d < 2a`, then
`a · d · q(x) = (2a − d) d x₀² + (a x₁ − d x₀)² + a (d q'(x') − a x₁²)`, so `q` is positive definite with the
bound `(2a − d) x₀² ≤ a q(x)`. Each family is closed under deleting vertex `0`
(`FPSTData.cartan_dynA_succ` etc.):
* `A_k`: bound `(k+1)/k`, from `A₁` (`q = 2x₀²`);
* `D_k` (`k ≥ 4`): bound `1`, from `D₄` (explicit sum of squares);
* `E_k` (`4 ≤ k ≤ 8`): bound `(9−k)/(10−k)`, from `E₄ = A₄` (explicit sum of squares); at `k = 9` the
  bound reaches `0` (`Ẽ₈` is affine).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- Positive definiteness of an integer form. -/
def PosDef (S : Mat n) : Prop := ∀ x : Vec n, x ≠ 0 → 0 < bil S x x

lemma bil_eq_sum' (S : Mat n) (x y : Vec n) : bil S x y = ∑ i, ∑ j, x i * S i j * y j := by
  simp only [bil, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The form of a matrix with a leaf `0` attached to `1`. -/
lemma bil_prepend {k : ℕ} (M : Mat (k + 2)) (hsym : ∀ i j, M i j = M j i) (h00 : M 0 0 = 2) (h01 : M 0 1 = -1)
    (h0j : ∀ j : Fin k, M 0 j.succ.succ = 0) (x : Vec (k + 2)) :
    bil M x x = 2 * x 0 ^ 2 - 2 * x 0 * x 1 +
      bil (M.submatrix Fin.succ Fin.succ) (x ∘ Fin.succ) (x ∘ Fin.succ) := by
  have h10 : M 1 0 = -1 := by rw [hsym]; exact h01
  have hj0 : ∀ j : Fin k, M j.succ.succ 0 = 0 := fun j => by rw [hsym]; exact h0j j
  have e1 : (Fin.succ 0 : Fin (k + 2)) = 1 := rfl
  have hA : ∑ j, x 0 * M 0 j * x j = 2 * x 0 ^ 2 - x 0 * x 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [h00, e1, h01, h0j, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  have hC : ∑ i : Fin (k + 1), x i.succ * M i.succ 0 * x 0 = -(x 0 * x 1) := by
    rw [Fin.sum_univ_succ]
    simp only [e1, h10, hj0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  rw [bil_eq_sum', bil_eq_sum', Fin.sum_univ_succ, hA]
  simp only [Fin.sum_univ_succ (fun j => x _ * M _ j * x j), Finset.sum_add_distrib, hC,
    submatrix_apply, Function.comp_apply]
  ring

/-- **Leaf extension** of a positive definite form with an end bound. -/
theorem pd_prepend {k : ℕ} (M : Mat (k + 2)) (hsym : ∀ i j, M i j = M j i) (h00 : M 0 0 = 2)
    (h01 : M 0 1 = -1) (h0j : ∀ j : Fin k, M 0 j.succ.succ = 0) {a d : ℤ} (ha : 0 < a) (hd : 0 < d)
    (had : d < 2 * a)
    (hb : ∀ y, a * y 0 ^ 2 ≤ d * bil (M.submatrix Fin.succ Fin.succ) y y)
    (hpd : PosDef (M.submatrix Fin.succ Fin.succ)) :
    (∀ x, (2 * a - d) * x 0 ^ 2 ≤ a * bil M x x) ∧ PosDef M := by
  have key : ∀ x : Vec (k + 2), a * d * bil M x x = (2 * a - d) * d * x 0 ^ 2 + (a * x 1 - d * x 0) ^ 2 +
      a * (d * bil (M.submatrix Fin.succ Fin.succ) (x ∘ Fin.succ) (x ∘ Fin.succ) - a * x 1 ^ 2) := by
    intro x; rw [bil_prepend M hsym h00 h01 h0j]; ring
  have hb' : ∀ x : Vec (k + 2), a * x 1 ^ 2 ≤
      d * bil (M.submatrix Fin.succ Fin.succ) (x ∘ Fin.succ) (x ∘ Fin.succ) := fun x => hb (x ∘ Fin.succ)
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · have h := key x
    have h1 := hb' x
    have t2 : 0 ≤ (a * x 1 - d * x 0) ^ 2 := sq_nonneg _
    have t3 := mul_nonneg ha.le (sub_nonneg.2 h1)
    have h3 : (2 * a - d) * d * x 0 ^ 2 ≤ a * d * bil M x x := by linarith
    have : d * ((2 * a - d) * x 0 ^ 2) ≤ d * (a * bil M x x) := by linarith
    exact le_of_mul_le_mul_left this hd
  · by_contra hle
    push Not at hle
    have h := key x
    have h1 := hb' x
    have t1 : 0 ≤ (2 * a - d) * d * x 0 ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hd.le) (sq_nonneg _)
    have t2 : 0 ≤ (a * x 1 - d * x 0) ^ 2 := sq_nonneg _
    have t3 := mul_nonneg ha.le (sub_nonneg.2 h1)
    have hprod : a * d * bil M x x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hd).le hle
    have z1 : (2 * a - d) * d * x 0 ^ 2 = 0 := by linarith
    have z2 : (a * x 1 - d * x 0) ^ 2 = 0 := by linarith
    have z3 : a * (d * bil (M.submatrix Fin.succ Fin.succ) (x ∘ Fin.succ) (x ∘ Fin.succ) - a * x 1 ^ 2) = 0 := by
      linarith
    have hx0 : x 0 = 0 := by
      have hc : (2 * a - d) * d ≠ 0 := mul_ne_zero (by linarith) hd.ne'
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 z1).resolve_left hc)
    have hx1 : x 1 = 0 := by
      rw [hx0, mul_zero, sub_zero] at z2
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 z2
      exact (mul_eq_zero.1 this).resolve_left ha.ne'
    have hq' : bil (M.submatrix Fin.succ Fin.succ) (x ∘ Fin.succ) (x ∘ Fin.succ) = 0 := by
      rw [hx1] at z3
      have := (mul_eq_zero.1 z3).resolve_left ha.ne'
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hd.ne'
    have hx' : x ∘ Fin.succ = 0 := by
      by_contra hne; exact (hpd _ hne).ne' hq'
    apply hx
    funext i
    refine Fin.cases hx0 (fun j => ?_) i
    exact congrFun hx' j

/-! ### Entries of the families -/

lemma cartan_symm' {Q : Mat n} (hQ : IsSkew Q) (i j : Fin n) : cartan Q i j = cartan Q j i := by
  unfold cartan; by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), hQ, abs_neg]

lemma cartan_zero_zero (Q : Mat n) (i : Fin n) : cartan Q i i = 2 := by simp [cartan]

section Families

open FPSTData

lemma cartan_dynA_01 (k : ℕ) : cartan (dynA (k + 2)) 0 1 = -1 := by
  simp [cartan, dynA]

lemma cartan_dynA_0j (k : ℕ) (j : Fin k) : cartan (dynA (k + 2)) 0 j.succ.succ = 0 := by
  simp [cartan, dynA, Fin.ext_iff]

lemma cartan_dynD_01 (k : ℕ) (hk : 3 ≤ k) : cartan (dynD (k + 2)) 0 1 = -1 := by
  have h1 : adjD (k + 2) 0 1 := by unfold adjD; omega
  simp [cartan, dynD, h1]

lemma cartan_dynD_0j (k : ℕ) (hk : 3 ≤ k) (j : Fin k) : cartan (dynD (k + 2)) 0 j.succ.succ = 0 := by
  have h1 : ¬ adjD (k + 2) 0 (j.val + 1 + 1) := by unfold adjD; omega
  have h2 : ¬ adjD (k + 2) (j.val + 1 + 1) 0 := by unfold adjD; omega
  simp [cartan, dynD, h1, h2, Fin.ext_iff]

lemma cartan_dynE_01 (k : ℕ) (hk : 3 ≤ k) : cartan (dynE (k + 2)) 0 1 = -1 := by
  have h1 : adjE (k + 2) 0 1 := by unfold adjE; omega
  simp [cartan, dynE, h1]

lemma cartan_dynE_0j (k : ℕ) (hk : 3 ≤ k) (j : Fin k) : cartan (dynE (k + 2)) 0 j.succ.succ = 0 := by
  have h1 : ¬ adjE (k + 2) 0 (j.val + 1 + 1) := by unfold adjE; omega
  have h2 : ¬ adjE (k + 2) (j.val + 1 + 1) 0 := by unfold adjE; omega
  simp [cartan, dynE, h1, h2, Fin.ext_iff]

/-- `A_{k+1}`: positive definite with the bound `(k+2) x₀² ≤ (k+1) q(x)`. -/
theorem pd_dynA : ∀ k : ℕ, (∀ x, ((k : ℤ) + 2) * x 0 ^ 2 ≤ ((k : ℤ) + 1) * bil (cartan (dynA (k + 1))) x x) ∧
    PosDef (cartan (dynA (k + 1)))
  | 0 => by
    have e : ∀ x : Vec 1, bil (cartan (dynA 1)) x x = 2 * x 0 ^ 2 := fun x => by
      simp [bil, cartan, mulVec, dotProduct]; ring
    refine ⟨fun x => by rw [e]; push_cast; nlinarith [sq_nonneg (x 0)], fun x hx => ?_⟩
    rw [e]
    have : x 0 ≠ 0 := fun h => hx (funext fun i => by
      rw [show i = 0 from Fin.ext (by have := i.isLt; simp)]; exact h)
    positivity
  | k + 1 => by
    obtain ⟨hb, hpd⟩ := pd_dynA k
    have hsub : (cartan (dynA (k + 2))).submatrix Fin.succ Fin.succ = cartan (dynA (k + 1)) :=
      cartan_dynA_succ (k + 1)
    have := pd_prepend (cartan (dynA (k + 2))) (cartan_symm' (dynA_isSkew _)) (cartan_zero_zero _ 0)
      (cartan_dynA_01 k) (cartan_dynA_0j k) (a := (k : ℤ) + 2) (d := (k : ℤ) + 1) (by positivity)
      (by positivity) (by linarith) (by rw [hsub]; exact hb) (by rw [hsub]; exact hpd)
    refine ⟨fun x => ?_, this.2⟩
    have h := this.1 x
    push_cast
    linarith

/-- `D₄`: explicit sums of squares. -/
theorem pd_dynD4 : (∀ x, (1 : ℤ) * x 0 ^ 2 ≤ 1 * bil (cartan (dynD 4)) x x) ∧ PosDef (cartan (dynD 4)) := by
  have e : ∀ x : Vec 4, bil (cartan (dynD 4)) x x = x 0 ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2 - x 3) ^ 2 +
      (x 2 - x 3) ^ 2 := fun x => by
    simp [bil, cartan, dynD, adjD, mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hb : ∀ x : Vec 4, (1 : ℤ) * x 0 ^ 2 ≤ 1 * bil (cartan (dynD 4)) x x := fun x => by
    rw [e]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2 - x 3), sq_nonneg (x 2 - x 3)]
  refine ⟨hb, fun x hx => ?_⟩
  rw [e]
  by_contra hle
  push Not at hle
  have s1 := sq_nonneg (x 0)
  have s2 := sq_nonneg (x 0 - x 1)
  have s3 := sq_nonneg (x 1 - x 2 - x 3)
  have s4 := sq_nonneg (x 2 - x 3)
  have h0 : x 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  have h1 : x 0 - x 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  have h2 : x 1 - x 2 - x 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  have h3 : x 2 - x 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  apply hx; funext i; fin_cases i <;> simp <;> omega

/-- `D_{k+4}`: positive definite with the bound `x₀² ≤ q(x)`. -/
theorem pd_dynD : ∀ k : ℕ, (∀ x, (1 : ℤ) * x 0 ^ 2 ≤ 1 * bil (cartan (dynD (k + 4))) x x) ∧
    PosDef (cartan (dynD (k + 4)))
  | 0 => pd_dynD4
  | k + 1 => by
    obtain ⟨hb, hpd⟩ := pd_dynD k
    have hsub : (cartan (dynD (k + 5))).submatrix Fin.succ Fin.succ = cartan (dynD (k + 4)) :=
      cartan_dynD_succ (k + 4)
    have := pd_prepend (cartan (dynD (k + 3 + 2))) (cartan_symm' (dynD_isSkew _)) (cartan_zero_zero _ 0)
      (cartan_dynD_01 (k + 3) (by omega)) (cartan_dynD_0j (k + 3) (by omega)) (a := 1) (d := 1)
      (by norm_num) (by norm_num) (by norm_num) (by rw [hsub]; exact hb) (by rw [hsub]; exact hpd)
    exact ⟨fun x => by have := this.1 x; linarith, this.2⟩

/-- `E₄ = A₄` (vertex `0` of degree two): explicit sums of squares. -/
theorem pd_dynE4 : (∀ x, (5 : ℤ) * x 0 ^ 2 ≤ 6 * bil (cartan (dynE 4)) x x) ∧ PosDef (cartan (dynE 4)) := by
  have e : ∀ x : Vec 4, 6 * bil (cartan (dynE 4)) x x = 5 * x 0 ^ 2 + 3 * (2 * x 3 - x 0) ^ 2 +
      3 * (2 * x 2 - x 1) ^ 2 + (2 * x 0 - 3 * x 1) ^ 2 := fun x => by
    simp [bil, cartan, dynE, adjE, mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hb : ∀ x : Vec 4, (5 : ℤ) * x 0 ^ 2 ≤ 6 * bil (cartan (dynE 4)) x x := fun x => by
    rw [e]
    nlinarith [sq_nonneg (2 * x 3 - x 0), sq_nonneg (2 * x 2 - x 1), sq_nonneg (2 * x 0 - 3 * x 1)]
  refine ⟨hb, fun x hx => ?_⟩
  by_contra hle
  push Not at hle
  have h := e x
  have s1 := sq_nonneg (x 0)
  have s2 := sq_nonneg (2 * x 3 - x 0)
  have s3 := sq_nonneg (2 * x 2 - x 1)
  have s4 := sq_nonneg (2 * x 0 - 3 * x 1)
  have h0 : x 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  have h1 : 2 * x 0 - 3 * x 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  have h2 : 2 * x 2 - x 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  have h3 : 2 * x 3 - x 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  apply hx; funext i; fin_cases i <;> simp <;> omega

/-- `E_{k+4}` for `k ≤ 4`: positive definite with the bound `(5−k) x₀² ≤ (6−k) q(x)`. -/
theorem pd_dynE : ∀ k : ℕ, k ≤ 4 → (∀ x, (5 - (k : ℤ)) * x 0 ^ 2 ≤ (6 - (k : ℤ)) * bil (cartan (dynE (k + 4))) x x) ∧
    PosDef (cartan (dynE (k + 4)))
  | 0, _ => by simpa using pd_dynE4
  | k + 1, hk => by
    obtain ⟨hb, hpd⟩ := pd_dynE k (by omega)
    have hsub : (cartan (dynE (k + 5))).submatrix Fin.succ Fin.succ = cartan (dynE (k + 4)) :=
      cartan_dynE_succ (k + 4)
    have := pd_prepend (cartan (dynE (k + 3 + 2))) (cartan_symm' (dynE_isSkew _)) (cartan_zero_zero _ 0)
      (cartan_dynE_01 (k + 3) (by omega)) (cartan_dynE_0j (k + 3) (by omega)) (a := 5 - (k : ℤ))
      (d := 6 - (k : ℤ)) (by omega) (by omega) (by omega) (by rw [hsub]; exact hb) (by rw [hsub]; exact hpd)
    refine ⟨fun x => ?_, this.2⟩
    have h := this.1 x
    push_cast
    linarith

end Families

/-- **The Cartan forms of the Dynkin diagrams are positive definite.** -/
theorem DynkinFamily.posDef_cartan {X : DynkinFamily} {n : ℕ} (hX : X.Valid n) : PosDef (cartan (X.quiver n)) := by
  cases X
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [DynkinFamily.Valid] at hX; omega⟩
    exact (pd_dynA k).2
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by simp only [DynkinFamily.Valid] at hX; omega⟩
    exact (pd_dynD k).2
  · obtain ⟨k, rfl, hk⟩ : ∃ k, n = k + 4 ∧ k ≤ 4 := ⟨n - 4, by
      simp only [DynkinFamily.Valid] at hX; omega, by simp only [DynkinFamily.Valid] at hX; omega⟩
    exact (pd_dynE k hk).2

end FiniteType

end QuiverMutation
