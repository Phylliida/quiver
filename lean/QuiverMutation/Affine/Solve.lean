import QuiverMutation.Affine.MacroF

/-!
# The verified solver

* `gsolve_spec`: Gaussian elimination solves `M x = r` exactly when `M` is injective.
* `cramer_bound`: for an injective integer matrix `N` and an integer right-hand side `r`, the solution has
  `|x_i| ≤ k! · B^k` when all entries of `N` and `r` are `≤ B` (Cramer's rule and `Matrix.det_le`).
-/

namespace QuiverMutation

namespace Affine

open Matrix

set_option linter.unusedSectionVars false

/-- `M` is injective on rational vectors. -/
def Inj {k : ℕ} (M : Fin k → Fin k → ℚ) : Prop := ∀ x : Fin k → ℚ, (∀ i, ∑ j, M i j * x j = 0) → x = 0

lemma row_cases {k : ℕ} (i a : Fin (k + 1)) : a = i ∨ ∃ j, a = i.succAbove j := by
  rcases Fin.eq_self_or_eq_succAbove i a with h | ⟨j, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, h⟩

/-- **Gaussian elimination is correct on injective systems.** -/
theorem gsolve_spec : ∀ (k : ℕ) (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ), Inj M →
    ∀ i, ∑ j, M i j * gsolve k M r j = r i := by
  intro k
  induction k with
  | zero => intro M r _ i; exact i.elim0
  | succ k ih =>
    intro M r hM
    -- a pivot exists
    have hpiv : ∃ i, M i 0 ≠ 0 := by
      by_contra h; push Not at h
      have := hM (Pi.single 0 1) (fun i => by
        rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]; simp [h i])
      have h1 := congr_fun this 0
      simp at h1
    rcases hf : (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) with _ | i
    · exfalso
      obtain ⟨i, hi⟩ := hpiv
      have := List.find?_eq_none.1 hf i (List.mem_finRange i)
      simp only [ne_eq, decide_eq_true_eq, Decidable.not_not] at this
      exact hi this
    have hi : M i 0 ≠ 0 := by
      have := List.find?_some hf; simpa using this
    set M' : Fin k → Fin k → ℚ := fun j l => M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ
      with hM'
    set r' : Fin k → ℚ := fun j => r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i with hr'
    have hinj : Inj M' := by
      intro x' hx'
      set x0 : ℚ := -(∑ l, M i l.succ * x' l) / M i 0
      have hrow : ∀ a, ∑ j, M a j * (Fin.cons x0 x' : Fin (k + 1) → ℚ) j = 0 := by
        intro a
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hi0 : M i 0 * x0 + ∑ l, M i l.succ * x' l = 0 := by
          simp only [x0]; field_simp; ring
        rcases row_cases i a with rfl | ⟨j, rfl⟩
        · exact hi0
        · have := hx' j
          simp only [hM', sub_mul, Finset.sum_sub_distrib] at this
          have e : ∑ l, M (i.succAbove j) 0 / M i 0 * M i l.succ * x' l =
              M (i.succAbove j) 0 / M i 0 * ∑ l, M i l.succ * x' l := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          rw [e] at this
          have e2 : M (i.succAbove j) 0 * x0 = M (i.succAbove j) 0 / M i 0 * (M i 0 * x0) := by
            field_simp
          rw [e2]
          have : M i 0 * x0 = -∑ l, M i l.succ * x' l := by linarith
          rw [this]; linarith
      have := hM _ hrow
      funext l
      have := congr_fun this l.succ
      simpa using this
    have hsol := ih M' r' hinj
    intro a
    simp only [gsolve, hf]
    set x' := gsolve k M' r'
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hi0 : M i 0 * ((r i - ∑ l, M i l.succ * x' l) / M i 0) + ∑ l, M i l.succ * x' l = r i := by
      field_simp; ring
    rcases row_cases i a with rfl | ⟨j, rfl⟩
    · exact hi0
    · have := hsol j
      simp only [hM', hr', sub_mul, Finset.sum_sub_distrib] at this
      have e : ∑ l, M (i.succAbove j) 0 / M i 0 * M i l.succ * x' l =
          M (i.succAbove j) 0 / M i 0 * ∑ l, M i l.succ * x' l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [e] at this
      have e2 : M (i.succAbove j) 0 * ((r i - ∑ l, M i l.succ * x' l) / M i 0) =
          M (i.succAbove j) 0 / M i 0 * (r i - ∑ l, M i l.succ * x' l) := by
        field_simp
      rw [e2]
      linarith

/-- Solutions of injective systems are unique. -/
lemma Inj.unique {k : ℕ} {M : Fin k → Fin k → ℚ} (hM : Inj M) {x x' : Fin k → ℚ}
    (h : ∀ i, ∑ j, M i j * x j = ∑ j, M i j * x' j) : x = x' := by
  have := hM (x - x') (fun i => by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h i, sub_self])
  exact sub_eq_zero.1 this

/-- **Cramer bound.** -/
theorem cramer_bound {k : ℕ} (N : Matrix (Fin k) (Fin k) ℤ) (hN : Inj fun i j => (N i j : ℚ))
    (r : Fin k → ℤ) {x : Fin k → ℚ} (hx : ∀ i, ∑ j, (N i j : ℚ) * x j = r i) {B : ℕ}
    (hNB : ∀ i j, |N i j| ≤ B) (hrB : ∀ i, |r i| ≤ B) (i : Fin k) :
    |x i| ≤ (k.factorial * B ^ k : ℕ) := by
  set Nq : Matrix (Fin k) (Fin k) ℚ := N.map (Int.cast) with hNq
  have hdet : N.det ≠ 0 := by
    intro h0
    have h0q : Nq.det = 0 := by
      have e : Nq = (Int.castRingHom ℚ).mapMatrix N := rfl
      rw [e, ← RingHom.map_det, h0, map_zero]
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0q
    exact hv0 (hN v (fun i => by
      have := congr_fun hv i
      simpa [Nq, mulVec, dotProduct] using this))
  -- `det N · x = cramer N r`
  have hcr : (N.det : ℚ) • x = fun i => ((cramer N r i : ℤ) : ℚ) := by
    apply Inj.unique hN
    intro i
    have h1 := congr_fun (mulVec_cramer N r) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∑ j, (N i j : ℚ) * ((cramer N r j : ℤ) : ℚ) = (N.det : ℚ) * r i := by exact_mod_cast h1
    rw [h2]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hx i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hci : (N.det : ℚ) * x i = ((N.updateCol i r).det : ℚ) := by
    have := congr_fun hcr i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, cramer_apply]
  have hbound : |(N.updateCol i r).det| ≤ (k.factorial * B ^ k : ℕ) := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := N.updateCol i r) (x := (B : ℤ)) (fun a b => by
      simp only [AbsoluteValue.abs_apply, updateCol_apply]
      split_ifs
      · exact hrB a
      · exact hNB a b)
    simpa [Fintype.card_fin, nsmul_eq_mul] using this
  have hd1 : (1 : ℚ) ≤ |(N.det : ℚ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hdet
  have hxi : |x i| = |((N.updateCol i r).det : ℚ)| / |(N.det : ℚ)| := by
    rw [← abs_div, ← hci, mul_div_cancel_left₀ _ (by exact_mod_cast hdet)]
  rw [hxi]
  have hb' : |((N.updateCol i r).det : ℚ)| ≤ ((k.factorial * B ^ k : ℕ) : ℚ) := by
    rw [← Int.cast_abs]; exact_mod_cast hbound
  calc |((N.updateCol i r).det : ℚ)| / |(N.det : ℚ)| ≤ |((N.updateCol i r).det : ℚ)| :=
        div_le_self (abs_nonneg _) hd1
    _ ≤ _ := hb'

end Affine

end QuiverMutation
