import QuiverMutation.Tang.Frame

/-!
Probe 2 (BLUEPRINT-BITS, milestone B-F1): Tang's matrix `D` with a per-pair offset
`L_ij = |A_ij| / 2 + 4` instead of the global odd constant `Lodd`. Checks every property of `Dmat`
that `Frame.lean` uses.
-/

namespace Tang

open QuiverMutation Matrix

variable {m : ℕ} (v : Fin m → V4 → ℤ)

/-- The per-pair offset `L_ij = |A_ij| / 2 + 4` (odd when `A_ij ≡ 2 mod 4`). -/
def Lp (i j : Fin m) : ℤ := |Amat v i j| / 2 + 4

/-- Tang's `D` with per-pair offsets. -/
def DmatP : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 = t.1 then (if s.2 = t.2 then 2 else 0)
  else (if s.2 = t.2 then -Lp v s.1 t.1 + Amat v s.1 t.1 / 2 else -Lp v s.1 t.1 - Amat v s.1 t.1 / 2)

/-- The skew matrix with `Dof EmatP = DmatP`. -/
def EmatP : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 < t.1 then -DmatP v s t else if t.1 < s.1 then DmatP v s t else 0

variable {v}

lemma Lp_comm (i j : Fin m) : Lp v i j = Lp v j i := by
  simp only [Lp, Amat_comm i j]

lemma DmatP_symm (s t : Fin m × Bool) : DmatP v s t = DmatP v t s := by
  unfold DmatP
  by_cases h1 : s.1 = t.1
  · simp only [h1, if_true, eq_comm (a := s.2)]
  · have h1' : t.1 ≠ s.1 := Ne.symm h1
    simp only [h1, h1', if_false, eq_comm (a := s.2), Amat_comm s.1 t.1, Lp_comm s.1 t.1]

lemma DmatP_self (s : Fin m × Bool) : DmatP v s s = 2 := by simp [DmatP]

lemma DmatP_mate (i : Fin m) (b : Bool) : DmatP v (i, b) (i, !b) = 0 := by
  cases b <;> simp [DmatP]

variable (hv : FrameHyp m v)
include hv

/-- Off-block entries are `≤ −3` (in fact one of each pair is `−4`). -/
lemma DmatP_off_le {s t : Fin m × Bool} (h : s.1 ≠ t.1) : DmatP v s t ≤ -3 := by
  have h2 := two_mul_half hv s.1 t.1
  unfold DmatP Lp
  rw [if_neg h]
  rcases abs_cases (Amat v s.1 t.1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> split_ifs <;> omega

lemma DmatP_off_even {s t : Fin m × Bool} (h : s.1 ≠ t.1) : Even (DmatP v s t) := by
  have h2 := half_odd hv s.1 t.1
  have h3 := two_mul_half hv s.1 t.1
  unfold DmatP Lp
  rw [if_neg h, Int.even_iff]
  rcases abs_cases (Amat v s.1 t.1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> split_ifs <;> omega

lemma DmatP_diff (i : Fin m) (t : Fin m × Bool) :
    DmatP v (i, false) t - DmatP v (i, true) t = sgn t.2 * Amat v i t.1 := by
  obtain ⟨j, c⟩ := t
  by_cases hij : i = j
  · subst hij
    rw [Amat_self hv]
    cases c <;> simp [DmatP]
  · have h2 := two_mul_half hv i j
    cases c <;> simp [DmatP, hij] <;> omega

omit hv in
/-- `D(i,+) t + D(i,−) t` does not depend on the sign of `t`. -/
lemma DmatP_sum (i : Fin m) (t : Fin m × Bool) :
    DmatP v (i, false) t + DmatP v (i, true) t = if i = t.1 then 2 else -2 * Lp v i t.1 := by
  obtain ⟨j, c⟩ := t
  by_cases hij : i = j
  · subst hij
    cases c <;> simp [DmatP]
  · cases c <;> simp [DmatP, hij] <;> ring

/-- Column sums are negative, so `x₀ = −𝟙ᵀ D` is positive. -/
lemma DmatP_colsum_neg (t : Fin m × Bool) : ∑ u, DmatP v u t < 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have e : ∀ j : Fin m, DmatP v (j, true) t + DmatP v (j, false) t =
      if j = t.1 then 2 else -2 * Lp v j t.1 := fun j => by
    rw [add_comm]; exact DmatP_sum j t
  simp only [e]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.1), if_pos rfl]
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ t.1 := by
    haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hv.two
    exact exists_ne t.1
  have hle : ∀ j ∈ Finset.univ.erase t.1, (if j = t.1 then (2 : ℤ) else -2 * Lp v j t.1) ≤ -8 := by
    intro j hj'
    rw [if_neg (Finset.ne_of_mem_erase hj')]
    have : 0 ≤ |Amat v j t.1| / 2 := Int.ediv_nonneg (abs_nonneg _) (by norm_num)
    unfold Lp; omega
  have hmem : j ∈ Finset.univ.erase t.1 := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
  have h1 : ∑ j ∈ Finset.univ.erase t.1, (if j = t.1 then (2 : ℤ) else -2 * Lp v j t.1) ≤
      (if j = t.1 then (2 : ℤ) else -2 * Lp v j t.1) := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have : ∑ x ∈ (Finset.univ.erase t.1).erase j, (if x = t.1 then (2 : ℤ) else -2 * Lp v x t.1) ≤ 0 :=
      Finset.sum_nonpos fun x hx => by
        have := hle x (Finset.mem_of_mem_erase hx); omega
    linarith
  have := hle j hmem
  linarith

/-- Every row of `EmatP` has an entry of absolute value `4` (for `RowHyp` with `K* = 4`). -/
lemma EmatP_four (s : Fin m × Bool) : ∃ t, |EmatP v s t| = 4 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ s.1 := by
    haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hv.two
    exact exists_ne s.1
  have h2 := two_mul_half hv s.1 j
  have hne : s.1 ≠ j := Ne.symm hj
  -- pick the sign of `t` that makes `D s t = -4`
  by_cases hA : 0 ≤ Amat v s.1 j
  · refine ⟨(j, s.2), ?_⟩
    have hD : DmatP v s (j, s.2) = -4 := by
      simp only [DmatP, Lp, if_neg hne, if_true, abs_of_nonneg hA]; omega
    unfold EmatP
    split_ifs with h1 h3
    · simp [hD]
    · simp [hD]
    · exact (hne (le_antisymm (not_lt.1 h3) (not_lt.1 h1))).elim
  · refine ⟨(j, !s.2), ?_⟩
    have hD : DmatP v s (j, !s.2) = -4 := by
      have hb : s.2 ≠ !s.2 := by cases s.2 <;> simp
      simp only [DmatP, Lp, if_neg hne, if_neg hb, abs_of_neg (not_le.1 hA)]; omega
    unfold EmatP
    split_ifs with h1 h3
    · simp [hD]
    · simp [hD]
    · exact (hne (le_antisymm (not_lt.1 h3) (not_lt.1 h1))).elim

end Tang
