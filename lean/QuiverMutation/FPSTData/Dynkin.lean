import QuiverMutation.FPSTData.CartanInv

/-!
# Dynkin quivers of types A, D, E and the determinants of their Cartan matrices

* `dynA n`: the linearly oriented path `0 → 1 → ⋯ → n-1`;
* `dynD n` (`n ≥ 4`): the path `0 → ⋯ → n-2` and the arrow `n-3 → n-1` (branch point `n-3`);
* `dynE n` (`n = 6, 7, 8`): the path `0 → ⋯ → n-2` and the arrow `n-4 → n-1` (arms `n-4, 2, 1`).

Each family is closed under deleting vertex `0` (the end of the longest arm): `(dynX (k+1)).submatrix succ succ =
dynX k`, so the Laplace expansion along row `0` gives the recurrence `d(k+2) = 2 d(k+1) − d(k)` for
`d k = det (cartan (dynX k))` (`det_prepend`). Hence `det cartan (dynA n) = n + 1`, `det cartan (dynD n) = 4`
(`n ≥ 4`), and `det cartan (dynE n) = 9 − n` (`n ≥ 5`; `E₆ ↦ 3`, `E₇ ↦ 2`, `E₈ ↦ 1`).

With `cartan_det_eq_of_mutEquiv` this separates all Dynkin types of the same rank (`A₃ = D₃` aside).
-/

namespace QuiverMutation.FPSTData

open Matrix

/-- Laplace expansion for a matrix whose vertex `0` is a leaf attached to vertex `1` (Cartan pattern). -/
lemma det_prepend {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ) (h00 : M 0 0 = 2) (h01 : M 0 1 = -1)
    (h10 : M 1 0 = -1) (h0j : ∀ j : Fin k, M 0 j.succ.succ = 0) (hj0 : ∀ j : Fin k, M j.succ.succ 0 = 0) :
    M.det = 2 * (M.submatrix Fin.succ Fin.succ).det -
      ((M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin k, (-1 : ℤ) ^ (j.succ.succ : ℕ) * M 0 j.succ.succ *
      (M.submatrix Fin.succ (Fin.succAbove j.succ.succ)).det = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [h0j j]; ring
  rw [hrest, add_zero]
  -- the minor of the entry (0, 1)
  set N := M.submatrix Fin.succ (Fin.succAbove (1 : Fin (k + 2)))
  have hN : N.det = -((M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have hrest2 : ∑ i : Fin k, (-1 : ℤ) ^ (i.succ : ℕ) * N i.succ 0 * (N.submatrix i.succ.succAbove Fin.succ).det
        = 0 := Finset.sum_eq_zero fun i _ => by
      have : N i.succ 0 = 0 := by
        simp only [N, submatrix_apply]
        have h1 : Fin.succAbove (1 : Fin (k + 2)) 0 = 0 := rfl
        rw [h1]; exact hj0 i
      rw [this]; ring
    rw [hrest2, add_zero]
    have hN00 : N 0 0 = -1 := by simp only [N, submatrix_apply]; exact h10
    have hsub : N.submatrix (Fin.succAbove 0) Fin.succ =
        (M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := by
      ext i j
      simp only [N, submatrix_apply, Fin.succAbove_zero]
      congr 1
    rw [hN00, hsub]; simp
  have e0 : Fin.succAbove (0 : Fin (k + 2)) = Fin.succ := by funext j; rfl
  simp only [Fin.val_zero, pow_zero, one_mul, e0, h00]
  have e1 : ((Fin.succ (0 : Fin (k + 1))) : Fin (k + 2)) = 1 := rfl
  rw [e1, h01]
  change 2 * (M.submatrix Fin.succ Fin.succ).det + (-1) ^ 1 * -1 * N.det = _
  rw [hN]; ring

/-! ### The families -/

/-- Linearly oriented `A_n`. -/
def dynA (n : ℕ) : Mat n := fun i j => if (i : ℕ) + 1 = j then 1 else if (j : ℕ) + 1 = i then -1 else 0

/-- Adjacency of `D_n`: path `0 - ⋯ - (n-2)` and the edge `(n-3) - (n-1)`. -/
def adjD (n : ℕ) (i j : ℕ) : Prop := (i + 1 = j ∧ j + 2 ≤ n) ∨ (i + 3 = n ∧ j + 1 = n)

instance (n i j : ℕ) : Decidable (adjD n i j) := by unfold adjD; infer_instance

/-- `D_n`, arrows along `adjD`. -/
def dynD (n : ℕ) : Mat n := fun i j => if adjD n i j then 1 else if adjD n j i then -1 else 0

/-- Adjacency of `E_n`: path `0 - ⋯ - (n-2)` and the edge `(n-4) - (n-1)`. -/
def adjE (n : ℕ) (i j : ℕ) : Prop := (i + 1 = j ∧ j + 2 ≤ n) ∨ (i + 4 = n ∧ j + 1 = n)

instance (n i j : ℕ) : Decidable (adjE n i j) := by unfold adjE; infer_instance

/-- `E_n` (`n = 6, 7, 8`), arrows along `adjE`. -/
def dynE (n : ℕ) : Mat n := fun i j => if adjE n i j then 1 else if adjE n j i then -1 else 0

lemma dynA_isSkew (n : ℕ) : IsSkew (dynA n) := fun i j => by
  unfold dynA; split_ifs <;> omega

lemma dynD_isSkew (n : ℕ) : IsSkew (dynD n) := fun i j => by
  unfold dynD; split_ifs <;> simp_all [adjD] <;> omega

lemma dynE_isSkew (n : ℕ) : IsSkew (dynE n) := fun i j => by
  unfold dynE; split_ifs <;> simp_all [adjE] <;> omega

lemma dynA_upper (n : ℕ) : UpperLabelled (dynA n) := fun i j hij => by
  unfold dynA; have : (i : ℕ) < j := hij; split_ifs <;> omega

lemma dynD_upper (n : ℕ) : UpperLabelled (dynD n) := fun i j hij => by
  unfold dynD; have : (i : ℕ) < j := hij; split_ifs <;> simp_all [adjD] <;> omega

lemma dynE_upper (n : ℕ) : UpperLabelled (dynE n) := fun i j hij => by
  unfold dynE; have : (i : ℕ) < j := hij; split_ifs <;> simp_all [adjE] <;> omega

/-! ### Determinants -/

lemma cartan_dynA_succ (k : ℕ) : (cartan (dynA (k + 1))).submatrix Fin.succ Fin.succ = cartan (dynA k) := by
  ext i j
  simp only [cartan, dynA, submatrix_apply, Fin.succ_inj, Fin.val_succ]
  split_ifs <;> omega

lemma cartan_dynD_succ (k : ℕ) : (cartan (dynD (k + 1))).submatrix Fin.succ Fin.succ = cartan (dynD k) := by
  ext i j
  simp only [cartan, dynD, adjD, submatrix_apply, Fin.succ_inj, Fin.val_succ]
  split_ifs <;> omega

lemma cartan_dynE_succ (k : ℕ) : (cartan (dynE (k + 1))).submatrix Fin.succ Fin.succ = cartan (dynE k) := by
  ext i j
  simp only [cartan, dynE, adjE, submatrix_apply, Fin.succ_inj, Fin.val_succ]
  split_ifs <;> omega

theorem det_cartan_dynA (n : ℕ) : (cartan (dynA n)).det = n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp [cartan, dynA]
    | k + 2 =>
      rw [det_prepend (cartan (dynA (k + 2))) (by simp [cartan]) (by simp [cartan, dynA])
        (by simp [cartan, dynA]) (fun j => by simp only [cartan, dynA, Fin.ext_iff, Fin.val_succ, Fin.val_zero]; split_ifs <;> first | contradiction | omega | simp_all)
        (fun j => by simp only [cartan, dynA, Fin.ext_iff, Fin.val_succ, Fin.val_zero]; split_ifs <;> first | contradiction | omega | simp_all), cartan_dynA_succ, cartan_dynA_succ,
        ih (k + 1) (by omega), ih k (by omega)]
      push_cast; ring

theorem det_cartan_dynD (n : ℕ) (hn : 4 ≤ n) : (cartan (dynD n)).det = 4 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 4, _ => rw [det_prepend _ (by simp [cartan]) (by decide) (by decide) (by decide) (by decide),
        cartan_dynD_succ, cartan_dynD_succ]; rw [det_fin_three]; decide
    | 5, _ => rw [det_prepend _ (by simp [cartan]) (by decide) (by decide) (by decide) (by decide),
        cartan_dynD_succ, cartan_dynD_succ, det_prepend _ (by simp [cartan]) (by decide) (by decide) (by decide)
        (by decide), cartan_dynD_succ, cartan_dynD_succ, det_fin_three, det_fin_two]; decide
    | k + 6, _ =>
      rw [det_prepend (cartan (dynD (k + 6))) (by simp [cartan]) (by simp [cartan, dynD, adjD])
        (by simp [cartan, dynD, adjD]) (fun j => by simp only [cartan, dynD, adjD, Fin.ext_iff, Fin.val_succ, Fin.val_zero]; split_ifs <;> first | contradiction | omega | simp_all)
        (fun j => by simp only [cartan, dynD, adjD, Fin.ext_iff, Fin.val_succ, Fin.val_zero]; split_ifs <;> first | contradiction | omega | simp_all), cartan_dynD_succ, cartan_dynD_succ,
        ih (k + 5) (by omega) (by omega), ih (k + 4) (by omega) (by omega)]
      norm_num

theorem det_cartan_dynE (n : ℕ) (hn : 5 ≤ n) : (cartan (dynE n)).det = 9 - n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 5, _ => rw [det_prepend _ (by simp [cartan]) (by decide) (by decide) (by decide) (by decide),
        cartan_dynE_succ, cartan_dynE_succ, det_succ_row_zero]
              simp only [Fin.sum_univ_succ, det_fin_three, Finset.univ_eq_empty, Finset.sum_empty]; decide
    | 6, _ => rw [det_prepend _ (by simp [cartan]) (by decide) (by decide) (by decide) (by decide),
        cartan_dynE_succ, cartan_dynE_succ, det_prepend _ (by simp [cartan]) (by decide) (by decide) (by decide)
        (by decide), cartan_dynE_succ, cartan_dynE_succ, det_succ_row_zero, det_fin_three]
              simp only [Fin.sum_univ_succ, det_fin_three, Finset.univ_eq_empty, Finset.sum_empty]; decide
    | k + 7, _ =>
      rw [det_prepend (cartan (dynE (k + 7))) (by simp [cartan]) (by simp [cartan, dynE, adjE])
        (by simp [cartan, dynE, adjE]) (fun j => by simp only [cartan, dynE, adjE, Fin.ext_iff, Fin.val_succ, Fin.val_zero]; split_ifs <;> first | contradiction | omega | simp_all)
        (fun j => by simp only [cartan, dynE, adjE, Fin.ext_iff, Fin.val_succ, Fin.val_zero]; split_ifs <;> first | contradiction | omega | simp_all), cartan_dynE_succ, cartan_dynE_succ,
        ih (k + 6) (by omega) (by omega), ih (k + 5) (by omega) (by omega)]
      push_cast; ring

end QuiverMutation.FPSTData
