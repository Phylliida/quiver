import QuiverMutation.Tang.SCInv

/-!
# Tang's matrix `D` with distinct per-pair offsets (self-cancelling stage 2, milestone SC2-1)

`docs/size-reduction/SELF-CANCEL.md`, claim 6 and the stage-2 Lean plan. The offsets of `Tang/FrameP.lean`
(`L_ij = |A_ij|/2 + 4`) are shifted by an even amount depending injectively on the unordered block pair:

`L_ij = |A_ij|/2 + 4 + 2κ(i,j)`,  `κ(i,j) = m · min(i,j) + max(i,j)`.

The two off-block magnitudes of the pair `{i,j}` are `4 + 2κ(i,j)` and `|A_ij| + 4 + 2κ(i,j)`, so the smaller one
identifies the pair (`smq_inj`). The matrix still satisfies `DHyp` (`dhyp_DmatQ`), hence `frame_iffQ'`, and the
stage-1 invertibility argument applies unchanged (`EmatQ_mulVec_inj`, for even `m`).

* `κq`, `Lq`, `DmatQ`, `EmatQ`; `dhyp_DmatQ`, `DmatQ_eq_Dof`, `ehyp_EmatQ`, `frame_iffQ'`, `EmatQ_mulVec_inj`;
* the weight facts used by the automorphism argument: `EmatQ_ne_zero` (off-block entries are nonzero),
  `EmatQ_blk`, `abs_EmatQ_flip_left/right` (flipping one sign changes the magnitude), `abs_EmatQ_flip_both`,
  `smq_le`, `smq_attained`, `smq_inj`; and the row bound `EmatQ_small` (`≤ 4 + 2 m²`).
-/

namespace Tang

open QuiverMutation Matrix

variable {m : ℕ}

/-- The pair code `m · min(i,j) + max(i,j)` (natural number). -/
def κn (i j : Fin m) : ℕ := m * min i.val j.val + max i.val j.val

/-- The pair code as an integer. -/
def κq (i j : Fin m) : ℤ := (κn i j : ℤ)

lemma κq_nonneg (i j : Fin m) : 0 ≤ κq i j := Int.natCast_nonneg _

lemma κq_comm (i j : Fin m) : κq i j = κq j i := by
  simp only [κq, κn, min_comm, max_comm]

lemma κn_lt (i j : Fin m) : κn i j < m * m := by
  unfold κn
  have hi := i.2; have hj := j.2
  have h1 : min i.val j.val ≤ m - 1 := by omega
  have h2 : max i.val j.val < m := by omega
  calc m * min i.val j.val + max i.val j.val < m * (m - 1) + m := by
        have := Nat.mul_le_mul_left m h1; omega
    _ = m * m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          simp; ring

lemma κn_inj {i j k l : Fin m} (h : κn i j = κn k l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  unfold κn at h
  have hm : 0 < m := Fin.pos i
  have hb : max i.val j.val < m := by have := i.2; have := j.2; omega
  have hd : max k.val l.val < m := by have := k.2; have := l.2; omega
  have hmod : max i.val j.val = max k.val l.val := by
    have e1 : (m * min i.val j.val + max i.val j.val) % m = max i.val j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have e2 : (m * min k.val l.val + max k.val l.val) % m = max k.val l.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    rw [← e1, ← e2, h]
  have hdiv : min i.val j.val = min k.val l.val := by
    rw [hmod] at h
    have := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_left hm this
  have hik : i.val ≤ j.val ∨ j.val < i.val := le_or_gt _ _
  have hkl : k.val ≤ l.val ∨ l.val < k.val := le_or_gt _ _
  rcases hik with h1 | h1 <;> rcases hkl with h2 | h2
  · left
    rw [min_eq_left h1, min_eq_left h2] at hdiv
    rw [max_eq_right h1, max_eq_right h2] at hmod
    exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
  · right
    rw [min_eq_left h1, min_eq_right h2.le] at hdiv
    rw [max_eq_right h1, max_eq_left h2.le] at hmod
    exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
  · right
    rw [min_eq_right h1.le, min_eq_left h2] at hdiv
    rw [max_eq_left h1.le, max_eq_right h2] at hmod
    exact ⟨Fin.ext hmod, Fin.ext hdiv⟩
  · left
    rw [min_eq_right h1.le, min_eq_right h2.le] at hdiv
    rw [max_eq_left h1.le, max_eq_left h2.le] at hmod
    exact ⟨Fin.ext hmod, Fin.ext hdiv⟩

variable (v : Fin m → V4 → ℤ)

/-- The distinct per-pair offset `|A_ij|/2 + 4 + 2κ(i,j)`. -/
def Lq (i j : Fin m) : ℤ := |Amat v i j| / 2 + 4 + 2 * κq i j

/-- Tang's `D` with distinct per-pair offsets. -/
def DmatQ : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 = t.1 then (if s.2 = t.2 then 2 else 0)
  else (if s.2 = t.2 then -Lq v s.1 t.1 + Amat v s.1 t.1 / 2 else -Lq v s.1 t.1 - Amat v s.1 t.1 / 2)

/-- A skew matrix with `Dof EmatQ = DmatQ` (blocks oriented by the order on `Fin m`). -/
def EmatQ : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t =>
  if s.1 < t.1 then -DmatQ v s t else if t.1 < s.1 then DmatQ v s t else 0

variable {v}

lemma Lq_comm (i j : Fin m) : Lq v i j = Lq v j i := by
  simp only [Lq, Amat_comm i j, κq_comm i j]

lemma DmatQ_symm (s t : Fin m × Bool) : DmatQ v s t = DmatQ v t s := by
  unfold DmatQ
  by_cases h1 : s.1 = t.1
  · simp only [h1, if_true, eq_comm (a := s.2)]
  · have h1' : t.1 ≠ s.1 := Ne.symm h1
    simp only [h1, h1', if_false, eq_comm (a := s.2), Amat_comm s.1 t.1, Lq_comm s.1 t.1]

lemma DmatQ_self (s : Fin m × Bool) : DmatQ v s s = 2 := by simp [DmatQ]

lemma DmatQ_ft (i : Fin m) : DmatQ v (i, false) (i, true) = 0 := by simp [DmatQ]

lemma DmatQ_sum (i : Fin m) (t : Fin m × Bool) :
    DmatQ v (i, false) t + DmatQ v (i, true) t = if i = t.1 then 2 else -2 * Lq v i t.1 := by
  obtain ⟨j, c⟩ := t
  by_cases hij : i = j
  · subst hij
    cases c <;> simp [DmatQ]
  · cases c <;> simp [DmatQ, hij] <;> ring

section Hyp

variable (hv : FrameHyp m v)
include hv

lemma DmatQ_off_le {s t : Fin m × Bool} (h : s.1 ≠ t.1) : DmatQ v s t ≤ -4 - 2 * κq s.1 t.1 := by
  have h2 := two_mul_half hv s.1 t.1
  unfold DmatQ Lq
  rw [if_neg h]
  rcases abs_cases (Amat v s.1 t.1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> split_ifs <;> omega

lemma DmatQ_off_even {s t : Fin m × Bool} (h : s.1 ≠ t.1) : Even (DmatQ v s t) := by
  have h3 := two_mul_half hv s.1 t.1
  unfold DmatQ Lq
  rw [if_neg h, Int.even_iff]
  rcases abs_cases (Amat v s.1 t.1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> split_ifs <;> omega

lemma DmatQ_diff (i : Fin m) (t : Fin m × Bool) :
    DmatQ v (i, false) t - DmatQ v (i, true) t = sgn t.2 * Amat v i t.1 := by
  obtain ⟨j, c⟩ := t
  by_cases hij : i = j
  · subst hij
    rw [Amat_self hv]
    cases c <;> simp [DmatQ]
  · have h2 := two_mul_half hv i j
    cases c <;> simp [DmatQ, hij] <;> omega

lemma DmatQ_colsum_neg (t : Fin m × Bool) : ∑ u, DmatQ v u t < 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have e : ∀ j : Fin m, DmatQ v (j, true) t + DmatQ v (j, false) t =
      if j = t.1 then 2 else -2 * Lq v j t.1 := fun j => by
    rw [add_comm]; exact DmatQ_sum j t
  simp only [e]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.1), if_pos rfl]
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ t.1 := by
    haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hv.two
    exact exists_ne t.1
  have hle : ∀ j ∈ Finset.univ.erase t.1, (if j = t.1 then (2 : ℤ) else -2 * Lq v j t.1) ≤ -8 := by
    intro j hj'
    rw [if_neg (Finset.ne_of_mem_erase hj')]
    have : 0 ≤ |Amat v j t.1| / 2 := Int.ediv_nonneg (abs_nonneg _) (by norm_num)
    have := κq_nonneg j t.1
    unfold Lq; omega
  have hmem : j ∈ Finset.univ.erase t.1 := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
  have h1 : ∑ j ∈ Finset.univ.erase t.1, (if j = t.1 then (2 : ℤ) else -2 * Lq v j t.1) ≤
      (if j = t.1 then (2 : ℤ) else -2 * Lq v j t.1) := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have : ∑ x ∈ (Finset.univ.erase t.1).erase j,
        (if x = t.1 then (2 : ℤ) else -2 * Lq v x t.1) ≤ 0 :=
      Finset.sum_nonpos fun x hx => by
        have := hle x (Finset.mem_of_mem_erase hx); omega
    linarith
  have := hle j hmem
  linarith

end Hyp

variable (v) in
/-- **`DmatQ` satisfies the hypotheses of the frame argument.** -/
theorem dhyp_DmatQ (hv : FrameHyp m v) : DHyp v (DmatQ v) where
  self s := DmatQ_self s
  mate i := DmatQ_ft i
  symm s t := DmatQ_symm s t
  off_le s t h := by have := DmatQ_off_le hv h; have := κq_nonneg s.1 t.1; omega
  diff i t := DmatQ_diff hv i t
  sum i j := by rw [DmatQ_sum, DmatQ_sum]
  colsum t := DmatQ_colsum_neg hv t

variable (v) in
theorem DmatQ_eq_Dof (hv : FrameHyp m v) : DmatQ v = Dof (EmatQ v) := by
  funext s t
  by_cases hst : s = t
  · subst hst; simp [DmatQ_self]
  rw [Dof_of_ne _ hst]
  by_cases h1 : s.1 = t.1
  · have h2 : s.2 ≠ t.2 := fun h => hst (Prod.ext h1 h)
    simp [DmatQ, EmatQ, h1, h2]
  · have hle := DmatQ_off_le hv h1
    have := κq_nonneg s.1 t.1
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · simp only [EmatQ, if_pos hlt, abs_neg]
      rw [abs_of_nonpos (by omega), neg_neg]
    · simp only [EmatQ, if_neg (not_lt.2 hgt.le), if_pos hgt]
      rw [abs_of_nonpos (by omega), neg_neg]

lemma exists_ne_finQ (hv : FrameHyp m v) (i : Fin m) : ∃ j : Fin m, j ≠ i := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hv.two
  exact exists_ne i

lemma EmatQ_ne_zero (hv : FrameHyp m v) {s t : Fin m × Bool} (h : s.1 ≠ t.1) :
    EmatQ v s t ≠ 0 := by
  have hle := DmatQ_off_le hv h
  have := κq_nonneg s.1 t.1
  unfold EmatQ
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [if_pos hlt]; omega
  · rw [if_neg (not_lt.2 hgt.le), if_pos hgt]; omega

lemma EmatQ_blk (i : Fin m) (b b' : Bool) : EmatQ v (i, b) (i, b') = 0 := by
  simp [EmatQ]

/-- `|E s t| = −D s t` off the diagonal blocks. -/
lemma abs_EmatQ (hv : FrameHyp m v) {s t : Fin m × Bool} (h : s.1 ≠ t.1) :
    |EmatQ v s t| = -DmatQ v s t := by
  have := congrFun (congrFun (DmatQ_eq_Dof v hv) s) t
  have hst : s ≠ t := fun e => h (congrArg Prod.fst e)
  rw [Dof_of_ne _ hst] at this
  omega

variable (v) in
theorem ehyp_EmatQ (hv : FrameHyp m v) : EHyp (EmatQ v) where
  skew s t := by
    unfold EmatQ
    rw [DmatQ_symm t s]
    by_cases h1 : s.1 < t.1
    · rw [if_neg (not_lt.2 h1.le), if_pos h1, if_pos h1, neg_neg]
    · by_cases h2 : t.1 < s.1
      · rw [if_pos h2, if_neg h1, if_pos h2]
      · rw [if_neg h2, if_neg h2, if_neg h1, if_neg h1, neg_zero]
  even s t := by
    unfold EmatQ
    by_cases h1 : s.1 < t.1
    · rw [if_pos h1]; exact (DmatQ_off_even hv (ne_of_lt h1)).neg
    · by_cases h2 : t.1 < s.1
      · rw [if_neg h1, if_pos h2]; exact DmatQ_off_even hv (ne_of_gt h2)
      · rw [if_neg h1, if_neg h2]; exact ⟨0, by simp⟩
  budget s := by
    obtain ⟨j, hj⟩ := exists_ne_finQ hv s.1
    have hne : s.1 ≠ (j, false).1 := Ne.symm hj
    have h1 : |EmatQ v s (j, false)| ≤ ∑ t, |EmatQ v s t| :=
      Finset.single_le_sum (f := fun t => |EmatQ v s t|) (fun t _ => abs_nonneg _) (Finset.mem_univ _)
    have h2 := abs_EmatQ hv hne
    have h3 := DmatQ_off_le hv hne
    have := κq_nonneg s.1 (j, false).1
    omega
  conn s t := by
    by_cases h : s.1 = t.1
    · right
      obtain ⟨j, hj⟩ := exists_ne_finQ hv s.1
      refine ⟨(j, false), EmatQ_ne_zero hv (Ne.symm hj), EmatQ_ne_zero hv ?_⟩
      rw [← h]; exact hj
    · left; exact EmatQ_ne_zero hv h
  card := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := hv.two
    omega

/-- **Eq. (frame) with distinct per-pair offsets.** -/
theorem frame_iffQ' (hv : FrameHyp m v) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1) (h2 : L' * L = 1) :
    RowOrbit (Dof (EmatQ v)) (fun a : V4 => fRow v (Pi.single a 1))
        (fun a => fRow v (L *ᵥ Pi.single a 1))
      ↔ ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L := by
  rw [← DmatQ_eq_Dof v hv]
  exact frame_iffG hv (dhyp_DmatQ v hv) L L' h1 h2

/-- **Invertibility** for even `m` (stage-1 argument, `Tang/SCInv.lean`). -/
theorem EmatQ_mulVec_inj (hv : FrameHyp m v) (hm : Even m) (z : Fin m × Bool → ℤ)
    (hz : EmatQ v *ᵥ z = 0) : z = 0 :=
  mulVec_inj_of_dhyp hv hm (dhyp_DmatQ v hv) (DmatQ_eq_Dof v hv).symm (ehyp_EmatQ v hv).even
    (ehyp_EmatQ v hv).skew z hz

/-! ### Weight facts for the automorphism argument -/

/-- The smaller magnitude of the block pair `{i, j}`. -/
def smq (i j : Fin m) : ℤ := 4 + 2 * κq i j

/-- Flipping the sign of the left index changes the magnitude (`A_ij ≠ 0`). -/
lemma abs_EmatQ_flip_left (hv : FrameHyp m v) {i j : Fin m} (hij : i ≠ j) (b' : Bool) :
    |EmatQ v (i, true) (j, b')| ≠ |EmatQ v (i, false) (j, b')| := by
  rw [abs_EmatQ hv hij, abs_EmatQ hv hij]
  have hd := DmatQ_diff hv i (j, b')
  have hA := hv.mod4 i j
  intro h
  have : sgn b' * Amat v i j = 0 := by simp only at hd; linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · cases b' <;> simp [sgn] at h0
  · unfold Amat at h0; rw [h0] at hA; norm_num at hA

/-- Flipping the sign of the right index changes the magnitude. -/
lemma abs_EmatQ_flip_right (hv : FrameHyp m v) {i j : Fin m} (hij : i ≠ j) (b : Bool) :
    |EmatQ v (i, b) (j, true)| ≠ |EmatQ v (i, b) (j, false)| := by
  have hs := (ehyp_EmatQ v hv).skew
  rw [hs (j, true) (i, b), hs (j, false) (i, b), abs_neg, abs_neg]
  exact abs_EmatQ_flip_left hv (Ne.symm hij) b

/-- Flipping both signs keeps the magnitude. -/
lemma abs_EmatQ_flip_both (hv : FrameHyp m v) {i j : Fin m} (hij : i ≠ j) (b b' : Bool) :
    |EmatQ v (i, !b) (j, !b')| = |EmatQ v (i, b) (j, b')| := by
  rw [abs_EmatQ hv hij, abs_EmatQ hv hij]
  simp only [DmatQ, if_neg hij]
  cases b <;> cases b' <;> simp

lemma smq_le (hv : FrameHyp m v) {i j : Fin m} (hij : i ≠ j) (b b' : Bool) :
    smq i j ≤ |EmatQ v (i, b) (j, b')| := by
  rw [abs_EmatQ hv hij]
  have h2 := two_mul_half hv i j
  unfold smq
  simp only [DmatQ, if_neg hij, Lq]
  rcases abs_cases (Amat v i j) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> split_ifs <;> omega

lemma smq_attained (hv : FrameHyp m v) {i j : Fin m} (hij : i ≠ j) :
    ∃ b b', |EmatQ v (i, b) (j, b')| = smq i j := by
  have h2 := two_mul_half hv i j
  by_cases hA : 0 ≤ Amat v i j
  · refine ⟨false, false, ?_⟩
    rw [abs_EmatQ hv hij]
    simp only [DmatQ, if_neg hij, if_true, Lq, abs_of_nonneg hA, smq]; omega
  · refine ⟨false, true, ?_⟩
    rw [abs_EmatQ hv hij]
    simp only [DmatQ, if_neg hij, Lq, abs_of_neg (not_le.1 hA), smq]
    simp only [Bool.false_eq_true, if_false]; omega

lemma smq_inj {i j k l : Fin m} (h : smq i j = smq k l) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  unfold smq κq at h
  exact κn_inj (by exact_mod_cast (by linarith : (κn i j : ℤ) = κn k l))

/-- Every row has a nonzero entry of absolute value `≤ 4 + 2 m²`. -/
theorem EmatQ_small (hv : FrameHyp m v) (s : Fin m × Bool) :
    ∃ t, EmatQ v s t ≠ 0 ∧ |EmatQ v s t| ≤ 4 + 2 * ((m : ℤ) * m) := by
  obtain ⟨i, e⟩ := s
  obtain ⟨j, hj⟩ := exists_ne_finQ hv i
  have hij : i ≠ j := Ne.symm hj
  obtain ⟨b, b', hb⟩ := smq_attained hv hij
  have hbound : smq i j ≤ 4 + 2 * ((m : ℤ) * m) := by
    unfold smq κq
    have := κn_lt i j
    have : (κn i j : ℤ) < (m : ℤ) * m := by exact_mod_cast this
    omega
  by_cases hbs : e = b
  · subst hbs
    exact ⟨(j, b'), EmatQ_ne_zero hv hij, hb ▸ hbound⟩
  · have he : e = !b := by cases e <;> cases b <;> simp_all
    subst he
    refine ⟨(j, !b'), EmatQ_ne_zero hv hij, ?_⟩
    rw [abs_EmatQ_flip_both hv hij, hb]; exact hbound

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsSC2.lean`, 2026-11-30): the main theorems of this file depend on
[propext, Classical.choice, Quot.sound].
-/
