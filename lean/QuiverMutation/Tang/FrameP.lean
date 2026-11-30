import QuiverMutation.Tang.FrameG

/-!
# Tang's matrix `D` with per-pair offsets (bit-size reduction, milestone B-F2)

`docs/bitsize/BLUEPRINT-BITS.md`, §2.1 (reduction R1).

The committed `Dmat v` (`Tang/Frame.lean`) uses one global odd offset `Lodd = 2 max|A| + 3`, so every
off-block entry has the bit size of the largest Gram entry. Here the offset depends on the pair:
`L_ij = |A_ij| / 2 + 4` (odd, since `A_ij ≡ 2 mod 4`). The two off-block values of a block are then
`−4` and `−(|A_ij| + 4)`.

* `Lp`, `DmatP`, `EmatP`;
* `dhyp_DmatP : DHyp v (DmatP v)` (so `frame_iffG` applies), `DmatP_eq_Dof`, `ehyp_EmatP`;
* `EmatP_four`: every row of `EmatP` has an entry of absolute value `4` (for `RowHyp … 4`, i.e. small
  frozen scales in Q6);
* `abs_EmatP_le`: every entry is at most `|A_ij| + 4` in absolute value;
* **`frame_iffP`**.
-/

namespace Tang

open QuiverMutation Matrix

variable {m : ℕ} (v : Fin m → V4 → ℤ)

/-- The per-pair offset `L_ij = |A_ij| / 2 + 4`. -/
def Lp (i j : Fin m) : ℤ := |Amat v i j| / 2 + 4

/-- Tang's `D` with per-pair offsets. -/
def DmatP : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 = t.1 then (if s.2 = t.2 then 2 else 0)
  else (if s.2 = t.2 then -Lp v s.1 t.1 + Amat v s.1 t.1 / 2 else -Lp v s.1 t.1 - Amat v s.1 t.1 / 2)

/-- A skew matrix with `Dof EmatP = DmatP` (blocks oriented by the order on `Fin m`). -/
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

lemma DmatP_ft (i : Fin m) : DmatP v (i, false) (i, true) = 0 := by simp [DmatP]

/-- `D(i,+) t + D(i,−) t` does not depend on the sign of `t`. -/
lemma DmatP_sum (i : Fin m) (t : Fin m × Bool) :
    DmatP v (i, false) t + DmatP v (i, true) t = if i = t.1 then 2 else -2 * Lp v i t.1 := by
  obtain ⟨j, c⟩ := t
  by_cases hij : i = j
  · subst hij
    cases c <;> simp [DmatP]
  · cases c <;> simp [DmatP, hij] <;> ring

section Hyp

variable (hv : FrameHyp m v)
include hv

/-- Off-block entries are `≤ −3`. -/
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

/-- Off-block entries are at least `−(|A_ij| + 4)`. -/
lemma DmatP_off_ge {s t : Fin m × Bool} (h : s.1 ≠ t.1) : -(|Amat v s.1 t.1| + 4) ≤ DmatP v s t := by
  have h2 := two_mul_half hv s.1 t.1
  unfold DmatP Lp
  rw [if_neg h]
  rcases abs_cases (Amat v s.1 t.1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> split_ifs <;> omega

/-- `D(i,+) t − D(i,−) t = sgn · A`. -/
lemma DmatP_diff (i : Fin m) (t : Fin m × Bool) :
    DmatP v (i, false) t - DmatP v (i, true) t = sgn t.2 * Amat v i t.1 := by
  obtain ⟨j, c⟩ := t
  by_cases hij : i = j
  · subst hij
    rw [Amat_self hv]
    cases c <;> simp [DmatP]
  · have h2 := two_mul_half hv i j
    cases c <;> simp [DmatP, hij] <;> omega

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
    have : ∑ x ∈ (Finset.univ.erase t.1).erase j,
        (if x = t.1 then (2 : ℤ) else -2 * Lp v x t.1) ≤ 0 :=
      Finset.sum_nonpos fun x hx => by
        have := hle x (Finset.mem_of_mem_erase hx); omega
    linarith
  have := hle j hmem
  linarith

end Hyp

variable (v) in
/-- **`DmatP` satisfies the hypotheses of the frame argument.** -/
theorem dhyp_DmatP (hv : FrameHyp m v) : DHyp v (DmatP v) where
  self s := DmatP_self s
  mate i := DmatP_ft i
  symm s t := DmatP_symm s t
  off_le _ _ h := DmatP_off_le hv h
  diff i t := DmatP_diff hv i t
  sum i j := by rw [DmatP_sum, DmatP_sum]
  colsum t := DmatP_colsum_neg hv t

variable (v) in
theorem DmatP_eq_Dof (hv : FrameHyp m v) : DmatP v = Dof (EmatP v) := by
  funext s t
  by_cases hst : s = t
  · subst hst; simp [DmatP_self]
  rw [Dof_of_ne _ hst]
  by_cases h1 : s.1 = t.1
  · have h2 : s.2 ≠ t.2 := fun h => hst (Prod.ext h1 h)
    simp [DmatP, EmatP, h1, h2]
  · have hle := DmatP_off_le hv h1
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · simp only [EmatP, if_pos hlt, abs_neg]
      rw [abs_of_nonpos (by omega), neg_neg]
    · simp only [EmatP, if_neg (not_lt.2 hgt.le), if_pos hgt]
      rw [abs_of_nonpos (by omega), neg_neg]

private lemma exists_ne_finP (hv : FrameHyp m v) (i : Fin m) : ∃ j : Fin m, j ≠ i := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hv.two
  exact exists_ne i

private lemma EmatP_ne_zero (hv : FrameHyp m v) {s t : Fin m × Bool} (h : s.1 ≠ t.1) :
    EmatP v s t ≠ 0 := by
  have hle := DmatP_off_le hv h
  unfold EmatP
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [if_pos hlt]; omega
  · rw [if_neg (not_lt.2 hgt.le), if_pos hgt]; omega

/-- `|E s t| = −D s t` off the diagonal blocks. -/
lemma abs_EmatP (hv : FrameHyp m v) {s t : Fin m × Bool} (h : s.1 ≠ t.1) :
    |EmatP v s t| = -DmatP v s t := by
  have := congrFun (congrFun (DmatP_eq_Dof v hv) s) t
  have hst : s ≠ t := fun e => h (congrArg Prod.fst e)
  rw [Dof_of_ne _ hst] at this
  omega

variable (v) in
theorem ehyp_EmatP (hv : FrameHyp m v) : EHyp (EmatP v) where
  skew s t := by
    unfold EmatP
    rw [DmatP_symm t s]
    by_cases h1 : s.1 < t.1
    · rw [if_neg (not_lt.2 h1.le), if_pos h1, if_pos h1, neg_neg]
    · by_cases h2 : t.1 < s.1
      · rw [if_pos h2, if_neg h1, if_pos h2]
      · rw [if_neg h2, if_neg h2, if_neg h1, if_neg h1, neg_zero]
  even s t := by
    unfold EmatP
    by_cases h1 : s.1 < t.1
    · rw [if_pos h1]; exact (DmatP_off_even hv (ne_of_lt h1)).neg
    · by_cases h2 : t.1 < s.1
      · rw [if_neg h1, if_pos h2]; exact DmatP_off_even hv (ne_of_gt h2)
      · rw [if_neg h1, if_neg h2]; exact ⟨0, by simp⟩
  budget s := by
    obtain ⟨j, hj⟩ := exists_ne_finP hv s.1
    have hne : s.1 ≠ (j, false).1 := Ne.symm hj
    have h1 : |EmatP v s (j, false)| ≤ ∑ t, |EmatP v s t| :=
      Finset.single_le_sum (f := fun t => |EmatP v s t|) (fun t _ => abs_nonneg _) (Finset.mem_univ _)
    have h2 := abs_EmatP hv hne
    have h3 := DmatP_off_le hv hne
    omega
  conn s t := by
    by_cases h : s.1 = t.1
    · right
      obtain ⟨j, hj⟩ := exists_ne_finP hv s.1
      refine ⟨(j, false), EmatP_ne_zero hv (Ne.symm hj), EmatP_ne_zero hv ?_⟩
      rw [← h]; exact hj
    · left; exact EmatP_ne_zero hv h
  card := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := hv.two
    omega

/-- **Every row of `EmatP` has an entry of absolute value `4`** (so the old active rows of Tang's
matrix have row gcd `≤ 4`, and Q6 needs only frozen scales `> 4`). -/
theorem EmatP_four (hv : FrameHyp m v) (s : Fin m × Bool) : ∃ t, |EmatP v s t| = 4 := by
  obtain ⟨j, hj⟩ := exists_ne_finP hv s.1
  have h2 := two_mul_half hv s.1 j
  have hne : s.1 ≠ j := Ne.symm hj
  by_cases hA : 0 ≤ Amat v s.1 j
  · refine ⟨(j, s.2), ?_⟩
    have hD : DmatP v s (j, s.2) = -4 := by
      simp only [DmatP, Lp, if_neg hne, if_true, abs_of_nonneg hA]; omega
    rw [abs_EmatP hv hne, hD]; norm_num
  · refine ⟨(j, !s.2), ?_⟩
    have hD : DmatP v s (j, !s.2) = -4 := by
      have hb : s.2 ≠ !s.2 := by cases s.2 <;> simp
      simp only [DmatP, Lp, if_neg hne, if_neg hb, abs_of_neg (not_le.1 hA)]; omega
    rw [abs_EmatP (s := s) (t := (j, !s.2)) hv hne, hD]; norm_num

/-- Every entry of `EmatP` is at most `|A_ij| + 4` in absolute value. -/
theorem abs_EmatP_le (hv : FrameHyp m v) (s t : Fin m × Bool) :
    |EmatP v s t| ≤ |Amat v s.1 t.1| + 4 := by
  by_cases h : s.1 = t.1
  · have : EmatP v s t = 0 := by simp [EmatP, h]
    rw [this, abs_zero]; positivity
  · rw [abs_EmatP hv h]
    have := DmatP_off_ge hv h
    linarith

variable (v) in
/-- **Eq. (frame) with per-pair offsets.** -/
theorem frame_iffP (hv : FrameHyp m v) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1) (h2 : L' * L = 1) :
    RowOrbit (DmatP v) (fun a : V4 => fRow v (Pi.single a 1)) (fun a => fRow v (L *ᵥ Pi.single a 1))
      ↔ ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L :=
  frame_iffG hv (dhyp_DmatP v hv) L L' h1 h2

/-- The same with the skew matrix `EmatP` (`Dof EmatP = DmatP`), as used by the quiver side. -/
theorem frame_iffP' (hv : FrameHyp m v) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1) (h2 : L' * L = 1) :
    RowOrbit (Dof (EmatP v)) (fun a : V4 => fRow v (Pi.single a 1))
        (fun a => fRow v (L *ᵥ Pi.single a 1))
      ↔ ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L := by
  rw [← DmatP_eq_Dof v hv]
  exact frame_iffP v hv L L' h1 h2

end Tang

/-
Axiom check (`lean/scratch-BF/AxiomsF2.lean`, 2026-11-30): `dhyp_DmatP`, `DmatP_eq_Dof`, `ehyp_EmatP`,
`EmatP_four`, `abs_EmatP_le`, `frame_iffP`, `frame_iffP'` depend on [propext, Classical.choice, Quot.sound].
Smoke test (`lean/scratch-BF/SmokeF2.lean`): for `rels = ([] : List (Word 1))` (`mT = 6`), row `(0, false)` of
`EmatP (vT rels)` is `0, 4, 4, 4, 4, 4` on the `false` columns and `0, 6, 6, 6, 6, 6` on the `true`
columns (the committed `Emat` has `8198`).
-/
