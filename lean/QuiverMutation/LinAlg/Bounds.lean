import QuiverMutation.LinAlg.Adjugate

/-!
# Size bounds for the coefficients of `χ_A` and of `adj (X·I − A)`

`Maj p q` (coefficientwise majorization, `|p_k| ≤ q_k`) is preserved by sums and products, so
expanding a determinant over permutations gives `Maj (det N) (N! • q^N)` when every entry of `N`
is majorized by `q` (`maj_det`). With `q = X + e`:

* `abs_charpoly_coeff_le`: if `|A i j| ≤ e` then `|χ_A.coeff k| ≤ N! * (e^(N-k) * C(N,k))`;
* `abs_adjCoeff_le`: if moreover `1 ≤ e`, the same bound holds for every entry of every
  `B_k` (the coefficients of `adj (X·I − A)`).

`natBound_le` turns `N! * ((E+1)^(N-k) * C(N,k))` into `(2 (N+1) (E+1))^N`.
-/

namespace QuiverMutation.LinAlg

open Matrix Polynomial
open scoped Nat

/-- `p` is coefficientwise majorized by `q`. -/
def Maj (p q : ℤ[X]) : Prop := ∀ k, |p.coeff k| ≤ q.coeff k

variable {p q p₁ p₂ q₁ q₂ : ℤ[X]}

lemma Maj.nonneg (h : Maj p q) (k : ℕ) : 0 ≤ q.coeff k := (abs_nonneg _).trans (h k)

lemma Maj.add (h₁ : Maj p₁ q₁) (h₂ : Maj p₂ q₂) : Maj (p₁ + p₂) (q₁ + q₂) := fun k => by
  rw [coeff_add, coeff_add]; exact (abs_add_le _ _).trans (add_le_add (h₁ k) (h₂ k))

lemma Maj.mul (h₁ : Maj p₁ q₁) (h₂ : Maj p₂ q₂) : Maj (p₁ * p₂) (q₁ * q₂) := fun k => by
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]; exact mul_le_mul (h₁ _) (h₂ _) (abs_nonneg _) (h₁.nonneg _)

lemma maj_zero : Maj 0 0 := fun k => by simp

lemma maj_one : Maj 1 1 := fun k => by rw [coeff_one]; split_ifs <;> simp

lemma Maj.units_smul (u : ℤˣ) (h : Maj p q) : Maj (u • p) q := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · intro k; simpa using h k

lemma maj_prod {ι : Type*} (s : Finset ι) (f g : ι → ℤ[X]) (h : ∀ i ∈ s, Maj (f i) (g i)) :
    Maj (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using maj_one
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

lemma maj_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ[X]) (h : ∀ i ∈ s, Maj (f i) (g i)) :
    Maj (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using maj_zero
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A determinant whose entries are all majorized by `q` is majorized by `N! • q^N`. -/
theorem maj_det (N : Matrix m m ℤ[X]) (q : ℤ[X]) (h : ∀ i j, Maj (N i j) q) :
    Maj N.det (C ((Fintype.card m)! : ℤ) * q ^ Fintype.card m) := by
  rw [det_apply]
  have key : ∀ σ : Equiv.Perm m, Maj (Equiv.Perm.sign σ • ∏ i, N (σ i) i) (q ^ Fintype.card m) := by
    intro σ
    have := (maj_prod Finset.univ (fun i => N (σ i) i) (fun _ => q) fun i _ => h _ _).units_smul
      (Equiv.Perm.sign σ)
    simpa [Finset.prod_const] using this
  have := maj_sum Finset.univ _ _ fun σ _ => key σ
  simpa [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul] using this

lemma coeff_X_add_C (e : ℤ) (k : ℕ) :
    (X + C e).coeff k = if k = 0 then e else if k = 1 then 1 else 0 := by
  rw [coeff_add, coeff_X, coeff_C]
  rcases k with _ | _ | k <;> simp

lemma maj_charmatrix {A : Matrix m m ℤ} {e : ℤ} (h : ∀ i j, |A i j| ≤ e) (i j : m) :
    Maj (charmatrix A i j) (X + C e) := by
  intro k
  rw [coeff_X_add_C]
  by_cases hij : i = j
  · subst hij
    rw [charmatrix_apply_eq, coeff_sub, coeff_X, coeff_C]
    rcases k with _ | _ | k <;> simp [h]
  · rw [charmatrix_apply_ne _ _ _ hij, coeff_neg, coeff_C]
    rcases k with _ | _ | k <;> simp [h]

lemma maj_charmatrix_updateRow {A : Matrix m m ℤ} {e : ℤ} (he : 1 ≤ e) (h : ∀ i j, |A i j| ≤ e)
    (i j : m) (r l : m) :
    Maj ((charmatrix A).updateRow j (Pi.single i 1) r l) (X + C e) := by
  rw [updateRow_apply]
  split_ifs with hr
  · intro k
    rw [coeff_X_add_C]
    by_cases hl : l = i
    · subst hl; rcases k with _ | _ | k <;> simp [coeff_one, he]
    · rw [Pi.single_eq_of_ne hl]; rcases k with _ | _ | k <;> simp; omega
  · exact maj_charmatrix h r l

lemma coeff_bound_eval (N : ℕ) (e : ℤ) (k : ℕ) :
    (C ((N)! : ℤ) * (X + C e) ^ N).coeff k = (N ! : ℤ) * (e ^ (N - k) * (N.choose k : ℤ)) := by
  rw [coeff_C_mul, coeff_X_add_C_pow]

/-- **Size of the coefficients of `χ_A`.** -/
theorem abs_charpoly_coeff_le {A : Matrix m m ℤ} {e : ℤ} (h : ∀ i j, |A i j| ≤ e) (k : ℕ) :
    |A.charpoly.coeff k| ≤
      ((Fintype.card m)! : ℤ) * (e ^ (Fintype.card m - k) * ((Fintype.card m).choose k : ℤ)) := by
  rw [← coeff_bound_eval]
  exact maj_det (charmatrix A) _ (maj_charmatrix h) k

/-- **Size of the coefficients of `adj (X·I − A)`.** -/
theorem abs_adjugate_charmatrix_coeff_le {A : Matrix m m ℤ} {e : ℤ} (he : 1 ≤ e)
    (h : ∀ i j, |A i j| ≤ e) (i j : m) (k : ℕ) :
    |(adjugate (charmatrix A) i j).coeff k| ≤
      ((Fintype.card m)! : ℤ) * (e ^ (Fintype.card m - k) * ((Fintype.card m).choose k : ℤ)) := by
  rw [← coeff_bound_eval, adjugate_apply]
  exact maj_det _ _ (maj_charmatrix_updateRow he h i j) k

theorem abs_adjCoeff_le {A : Matrix m m ℤ} {e : ℤ} (he : 1 ≤ e) (h : ∀ i j, |A i j| ≤ e)
    (k : ℕ) (i j : m) :
    |adjCoeff A k i j| ≤
      ((Fintype.card m)! : ℤ) * (e ^ (Fintype.card m - k) * ((Fintype.card m).choose k : ℤ)) := by
  rw [← coeff_adjugate_charmatrix]
  exact abs_adjugate_charmatrix_coeff_le he h i j k

/-- The bound `N! (E+1)^(N-k) C(N,k)` is at most `(2 (N+1) (E+1))^N`. -/
lemma natBound_le (N E k : ℕ) :
    N ! * ((E + 1) ^ (N - k) * N.choose k) ≤ (2 * (N + 1) * (E + 1)) ^ N := by
  have h1 : N ! ≤ (N + 1) ^ N := (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (by omega) N)
  have h2 : (E + 1) ^ (N - k) ≤ (E + 1) ^ N := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : N.choose k ≤ 2 ^ N := Nat.choose_le_two_pow N k
  calc N ! * ((E + 1) ^ (N - k) * N.choose k) ≤ (N + 1) ^ N * ((E + 1) ^ N * 2 ^ N) := by
        gcongr
    _ = (2 * (N + 1) * (E + 1)) ^ N := by rw [mul_pow, mul_pow]; ring

theorem abs_charpoly_coeff_le_nat {A : Matrix m m ℤ} {E : ℕ} (h : ∀ i j, |A i j| ≤ E) (k : ℕ) :
    |A.charpoly.coeff k| ≤ ((2 * (Fintype.card m + 1) * (E + 1)) ^ Fintype.card m : ℕ) := by
  have h' : ∀ i j, |A i j| ≤ ((E + 1 : ℕ) : ℤ) := fun i j => (h i j).trans (by push_cast; omega)
  refine (abs_charpoly_coeff_le h' k).trans ?_
  have := natBound_le (Fintype.card m) E k
  exact_mod_cast this

theorem abs_adjCoeff_le_nat {A : Matrix m m ℤ} {E : ℕ} (h : ∀ i j, |A i j| ≤ E) (k : ℕ)
    (i j : m) :
    |adjCoeff A k i j| ≤ ((2 * (Fintype.card m + 1) * (E + 1)) ^ Fintype.card m : ℕ) := by
  have h' : ∀ i j, |A i j| ≤ ((E + 1 : ℕ) : ℤ) := fun i j => (h i j).trans (by push_cast; omega)
  refine (abs_adjCoeff_le (by push_cast; omega) h' k i j).trans ?_
  have := natBound_le (Fintype.card m) E k
  exact_mod_cast this

end QuiverMutation.LinAlg
