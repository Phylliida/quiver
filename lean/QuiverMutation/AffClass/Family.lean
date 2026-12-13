import QuiverMutation.AffClass.Dynkin

/-!
# AFFCLASS: the simply-laced affine (Euclidean) diagrams and their null roots

`AffFamily` lists the connected simply-laced affine diagrams with standard orientations `Y.quiver n : Mat n`
(`n` = number of vertices) and null roots `Y.delta n` (Kac, *Infinite-dimensional Lie algebras*, 3rd ed.,
Theorem 4.8, Table Aff 1, simply-laced part; `δ` = the marks):

| family | `Valid n` | diagram | `δ` |
|---|---|---|---|
| `A1` | `n = 2` | `Ã₁`: one double edge (Kronecker quiver) | `(1, 1)` |
| `A` | `n ≥ 3` | `Ã_{n−1}`: the `n`-cycle `CKFin.cycQ n` | `(1, …, 1)` |
| `D` | `n ≥ 5` | `D̃_{n−1}` (`FiniteType.dtil (n−1)`) | `(1, 1, 2, …, 2, 1, 1)` |
| `E` | `n ∈ {7, 8, 9}` | `Ẽ₆`, `Ẽ₇`, `Ẽ₈` (`FiniteType.et6/et7/et8`) | see `delta` (centre first) |

Proved: `quiver_isSkew`, `delta_pos`, `cartan_mulVec_delta` (`δ` is a radical vector), `exists_delta_eq_one`
(`δ` is primitive), and the bounds `delta_le_six` (marks `≤ 6`) and `sum_delta_le` (`‖δ‖₁ ≤ 2n + 12`, sharp for
`Ẽ₈`: `n = 9`, `‖δ‖₁ = 30`).
-/

namespace QuiverMutation.AffClass

open Matrix FiniteType Gabriel

/-- The simply-laced affine diagrams. -/
inductive AffFamily where
  | A1
  | A
  | D
  | E
  deriving DecidableEq

namespace AffFamily

/-- The Kronecker quiver (two vertices, a double arrow `0 ⇉ 1`); zero beyond two vertices. -/
def kron (n : ℕ) : Mat n := fun i j =>
  if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 2 else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then -2 else 0

/-- `D̃_{n−1}` on `n` vertices (the standard `FiniteType.dtil (n − 1)`). -/
def dt (n : ℕ) : Mat n := fun i j => if adjDt (n - 1) i j then 1 else if adjDt (n - 1) j i then -1 else 0

/-- The standard orientations. -/
def quiver : AffFamily → (n : ℕ) → Mat n
  | A1, n => kron n
  | A, n => CKFin.cycQ n (fun _ => true)
  | D, n => dt n
  | E, 7 => et6
  | E, 8 => et7
  | E, 9 => et8
  | E, _ => 0

/-- The affine diagrams `Ã₁` (`n = 2`), `Ã_{n−1}` (`n ≥ 3`), `D̃_{n−1}` (`n ≥ 5`), `Ẽ₆`, `Ẽ₇`, `Ẽ₈`
(`n = 7, 8, 9`). -/
def Valid : AffFamily → ℕ → Prop
  | A1, n => n = 2
  | A, n => 3 ≤ n
  | D, n => 5 ≤ n
  | E, n => n = 7 ∨ n = 8 ∨ n = 9

/-- The null roots (primitive positive radical vectors). -/
def delta : AffFamily → (n : ℕ) → Vec n
  | A1, _ => 1
  | A, _ => 1
  | D, n => fun j => if (j : ℕ) < 2 ∨ n - 2 ≤ (j : ℕ) then 1 else 2
  | E, 7 => ![3, 2, 1, 2, 1, 2, 1]
  | E, 8 => ![4, 2, 3, 2, 1, 3, 2, 1]
  | E, 9 => ![6, 3, 4, 2, 5, 4, 3, 2, 1]
  | E, _ => 0

lemma dt_succ (k : ℕ) : dt (k + 1) = dtil k := rfl

lemma delta_D_succ {k : ℕ} (hk : 1 ≤ k) : delta D (k + 1) = deltaDt k := by
  funext j
  simp only [delta, deltaDt]
  have : k + 1 - 2 = k - 1 := by omega
  rw [this]

lemma quiver_isSkew {Y : AffFamily} {n : ℕ} (hY : Y.Valid n) : IsSkew (Y.quiver n) := by
  cases Y
  · simp only [Valid] at hY; subst hY; unfold IsSkew; decide
  · exact CKFin.cycQ_isSkew hY _
  · show IsSkew (dt n)
    intro i j; unfold dt; split_ifs <;> simp_all [adjDt] <;> omega
  · rcases hY with rfl | rfl | rfl
    · exact et6_isSkew
    · exact et7_isSkew
    · exact et8_isSkew

lemma delta_pos {Y : AffFamily} {n : ℕ} (hY : Y.Valid n) (i : Fin n) : 0 < Y.delta n i := by
  cases Y
  · simp [delta]
  · simp [delta]
  · simp only [delta]; split_ifs <;> norm_num
  · rcases hY with rfl | rfl | rfl <;> revert i <;> decide

lemma exists_delta_eq_one {Y : AffFamily} {n : ℕ} (hY : Y.Valid n) : ∃ i, Y.delta n i = 1 := by
  cases Y
  · simp only [Valid] at hY; subst hY; exact ⟨0, rfl⟩
  · exact ⟨⟨0, by simp only [Valid] at hY; omega⟩, rfl⟩
  · exact ⟨⟨0, by simp only [Valid] at hY; omega⟩, by simp [delta]⟩
  · rcases hY with rfl | rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨8, rfl⟩

lemma delta_le_six {Y : AffFamily} {n : ℕ} (hY : Y.Valid n) (i : Fin n) : Y.delta n i ≤ 6 := by
  cases Y
  · simp [delta]
  · simp [delta]
  · simp only [delta]; split_ifs <;> norm_num
  · rcases hY with rfl | rfl | rfl <;> revert i <;> decide

lemma sum_delta_le {Y : AffFamily} {n : ℕ} (hY : Y.Valid n) : ∑ i, Y.delta n i ≤ 2 * n + 12 := by
  cases Y
  · simp [delta]; omega
  · simp [delta]; omega
  · calc ∑ i, delta D n i ≤ ∑ _i : Fin n, (2 : ℤ) :=
          Finset.sum_le_sum fun i _ => by simp only [delta]; split_ifs <;> norm_num
      _ = 2 * n := by simp [mul_comm]
      _ ≤ 2 * n + 12 := by omega
  · rcases hY with rfl | rfl | rfl <;> decide

/-- Sharpness of the bounds: `Ẽ₈` has `‖δ‖₁ = 30 = 2·9 + 12` and the mark `6`. -/
lemma delta_E8_sharp : ∑ i, delta E 9 i = 2 * 9 + 12 ∧ delta E 9 0 = 6 := by decide

/-! ### The null roots are radical vectors -/

lemma cartan_mulVec_one_cycQ {n : ℕ} (hn : 3 ≤ n) (s : Fin n → Bool) :
    cartan (CKFin.cycQ n s) *ᵥ (1 : Vec n) = 0 := by
  funext i
  have hsk := CKFin.cycQ_isSkew hn s
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply, cartan_eq_sub hsk,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, CKFin.abs_cycQ hn]
  have hab : finRotate n i ≠ (finRotate n).symm i := by
    intro h
    have := congrArg (finRotate n) h
    rw [Equiv.apply_symm_apply] at this
    exact CKFin.finRotate_finRotate_ne hn i this
  have hsplit : ∀ j, (if j = finRotate n i ∨ i = finRotate n j then (1 : ℤ) else 0) =
      (if finRotate n i = j then 1 else 0) + (if (finRotate n).symm i = j then 1 else 0) := fun j => by
    have e : i = finRotate n j ↔ (finRotate n).symm i = j := (Equiv.symm_apply_eq _).symm
    by_cases h1 : finRotate n i = j
    · subst h1; rw [if_pos (Or.inl rfl), if_pos rfl, if_neg (Ne.symm hab)]; norm_num
    · have h1' : ¬ j = finRotate n i := fun h => h1 h.symm
      simp only [e, h1', h1, false_or, if_false, zero_add]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  norm_num

lemma cartan_mulVec_deltaDt (m : ℕ) (hm : 4 ≤ m) : cartan (dtil m) *ᵥ deltaDt m = 0 := by
  funext i
  simp only [Pi.zero_apply, mulVec, dotProduct]
  -- the row sum is `2 δ_i - Σ_{j ∼ i} δ_j` (as in `Gabriel.hasNullRoot_dtil`)
  have hrow : ∀ j, cartan (dtil m) i j * deltaDt m j =
      (if i = j then 2 * deltaDt m i else 0) -
        (if adjDt m i j ∨ adjDt m j i then deltaDt m j else 0) := fun j => by
    unfold cartan
    rw [abs_dtil]
    by_cases hij : i = j
    · subst hij
      simp [adjDt_irrefl]
    · rw [if_neg hij, if_neg hij]
      split_ifs <;> ring
  simp only [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hi := i.isLt
  set g : Fin (m + 1) → ℤ := fun j => if adjDt m i j ∨ adjDt m j i then deltaDt m j else 0 with hg
  have gpos : ∀ (a : ℕ) (ha : a < m + 1), (adjDt m i a ∨ adjDt m a i) →
      g ⟨a, ha⟩ = if a < 2 ∨ m - 1 ≤ a then 1 else 2 := fun a ha h => by
    simp only [hg]; rw [if_pos h]; rfl
  have gzero : ∀ (S : Finset (Fin (m + 1))),
      (∀ j : Fin (m + 1), j ∉ S → ¬ (adjDt m i j ∨ adjDt m j i)) → ∑ j, g j = ∑ j ∈ S, g j :=
    fun S hS => sum_of_support S g fun j hj => by simp only [hg]; rw [if_neg (hS j hj)]
  have key : Finset.univ.sum g = 2 * deltaDt m i := by
    have hdi : deltaDt m i = if (i : ℕ) < 2 ∨ m - 1 ≤ (i : ℕ) then 1 else 2 := rfl
    rw [hdi]
    by_cases h01 : (i : ℕ) < 2
    · rw [gzero {⟨2, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_singleton, Fin.ext_iff] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_singleton, gpos 2 (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
    by_cases hlast : m - 1 ≤ (i : ℕ)
    · rw [gzero {⟨m - 2, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_singleton, Fin.ext_iff] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_singleton, gpos (m - 2) (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
    by_cases h4 : m = 4
    · subst h4
      rw [gzero {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_insert (fin_notMem_insert (by simp) (fin_notMem_insert (by simp)
          (fin_notMem_singleton (by simp)))),
        Finset.sum_insert (fin_notMem_insert (by simp) (fin_notMem_singleton (by simp))),
        Finset.sum_insert (fin_notMem_singleton (by simp)), Finset.sum_singleton]
      rw [gpos 0 (by omega) (by unfold adjDt; omega), gpos 1 (by omega) (by unfold adjDt; omega),
        gpos 3 (by omega) (by unfold adjDt; omega), gpos 4 (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
    by_cases h2 : (i : ℕ) = 2
    · rw [gzero {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_insert (fin_notMem_insert (by simp) (fin_notMem_singleton (by simp))),
        Finset.sum_insert (fin_notMem_singleton (by simp)), Finset.sum_singleton]
      rw [gpos 0 (by omega) (by unfold adjDt; omega), gpos 1 (by omega) (by unfold adjDt; omega),
        gpos 3 (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
    by_cases hm2 : (i : ℕ) = m - 2
    · rw [gzero {⟨m - 3, by omega⟩, ⟨m - 1, by omega⟩, ⟨m, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_insert (fin_notMem_insert (by simp only [Fin.val_mk]; omega)
          (fin_notMem_singleton (by simp only [Fin.val_mk]; omega))),
        Finset.sum_insert (fin_notMem_singleton (by simp only [Fin.val_mk]; omega)), Finset.sum_singleton]
      rw [gpos (m - 3) (by omega) (by unfold adjDt; omega), gpos (m - 1) (by omega) (by unfold adjDt; omega),
        gpos m (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
    · rw [gzero {⟨(i : ℕ) - 1, by omega⟩, ⟨(i : ℕ) + 1, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_insert (fin_notMem_singleton (by simp only [Fin.val_mk]; omega)),
        Finset.sum_singleton]
      rw [gpos ((i : ℕ) - 1) (by omega) (by unfold adjDt; omega),
        gpos ((i : ℕ) + 1) (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
  rw [key]; ring

/-- **The null roots are radical vectors.** -/
theorem cartan_mulVec_delta {Y : AffFamily} {n : ℕ} (hY : Y.Valid n) :
    cartan (Y.quiver n) *ᵥ Y.delta n = 0 := by
  cases Y
  · simp only [Valid] at hY; subst hY; decide
  · exact cartan_mulVec_one_cycQ hY _
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [Valid] at hY; omega⟩
    simp only [Valid] at hY
    rw [show quiver D (k + 1) = dtil k from rfl, delta_D_succ (by omega)]
    exact cartan_mulVec_deltaDt k (by omega)
  · rcases hY with rfl | rfl | rfl <;> decide

end AffFamily

end QuiverMutation.AffClass
