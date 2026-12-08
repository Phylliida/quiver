import QuiverMutation.Gabriel.Acyclic
import QuiverMutation.FiniteType.LeafD

/-!
# Euclidean diagrams: null roots and infinite type (GAB, part 2)

The positive radical vectors (null roots `δ`, [CB, §4]) of the Euclidean trees `Ẽ₆`, `Ẽ₇`, `Ẽ₈`
(`FiniteType.et6/et7/et8`) and `D̃_m` (`FiniteType.dtil m`, `m ≥ 4`):
`δ(Ẽ₆) = (3,2,1,2,1,2,1)`, `δ(Ẽ₇) = (4,2,3,2,1,3,2,1)`, `δ(Ẽ₈) = (6,3,4,2,5,4,3,2,1)` (centre first) and
`δ(D̃_m) = (1,1,2,…,2,1,1)`.

`hasIndecSeq_of_embed`: an acyclic skew quiver containing a full subquiver whose underlying graph has a positive
radical vector has infinitely many indecomposables, over any field (`hasIndecSeq_of_radical` on the
subquiver, then extension by zero).
-/

namespace QuiverMutation.Gabriel

open Matrix FiniteType

variable {n : ℕ}

/-- A positive radical vector. -/
def HasNullRoot {m : ℕ} (E : Mat m) : Prop := ∃ δ : Vec m, (∀ i, 0 < δ i) ∧ cartan E *ᵥ δ = 0

lemma hasNullRoot_et6 : HasNullRoot et6 := ⟨![3, 2, 1, 2, 1, 2, 1], by decide, by decide⟩
lemma hasNullRoot_et7 : HasNullRoot et7 := ⟨![4, 2, 3, 2, 1, 3, 2, 1], by decide, by decide⟩
lemma hasNullRoot_et8 : HasNullRoot et8 := ⟨![6, 3, 4, 2, 5, 4, 3, 2, 1], by decide, by decide⟩

/-! ### `D̃_m` -/

/-- `δ(D̃_m) = (1, 1, 2, …, 2, 1, 1)`. -/
def deltaDt (m : ℕ) (j : Fin (m + 1)) : ℤ := if (j : ℕ) < 2 ∨ m - 1 ≤ (j : ℕ) then 1 else 2

lemma sum_of_support {N : ℕ} (S : Finset (Fin N)) (g : Fin N → ℤ) (h : ∀ j, j ∉ S → g j = 0) :
    ∑ j, g j = ∑ j ∈ S, g j :=
  (Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => h j hj)).symm

lemma adjDt_irrefl (m i : ℕ) : ¬ adjDt m i i := by unfold adjDt; omega

lemma fin_notMem_insert {N : ℕ} {a b : Fin N} {S : Finset (Fin N)} (h1 : (a : ℕ) ≠ b) (h2 : a ∉ S) :
    a ∉ insert b S := by
  rw [Finset.mem_insert, not_or]; exact ⟨fun h => h1 (by rw [h]), h2⟩

lemma fin_notMem_singleton {N : ℕ} {a b : Fin N} (h : (a : ℕ) ≠ b) : a ∉ ({b} : Finset (Fin N)) := by
  rw [Finset.mem_singleton]; exact fun h' => h (by rw [h'])

theorem hasNullRoot_dtil (m : ℕ) (hm : 4 ≤ m) : HasNullRoot (dtil m) := by
  refine ⟨deltaDt m, fun i => by unfold deltaDt; split_ifs <;> norm_num, ?_⟩
  funext i
  simp only [Pi.zero_apply, mulVec, dotProduct]
  -- the row sum is `2 δ_i - Σ_{j ∼ i} δ_j`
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
  -- compute the neighbour sum case by case
  have hi := i.isLt
  set g : Fin (m + 1) → ℤ := fun j => if adjDt m i j ∨ adjDt m j i then deltaDt m j else 0 with hg
  have gpos : ∀ (a : ℕ) (ha : a < m + 1), (adjDt m i a ∨ adjDt m a i) →
      g ⟨a, ha⟩ = if a < 2 ∨ m - 1 ≤ a then 1 else 2 := fun a ha h => by
    simp only [hg, Fin.val_mk]; rw [if_pos h]; rfl
  have gzero : ∀ (S : Finset (Fin (m + 1))),
      (∀ j : Fin (m + 1), j ∉ S → ¬ (adjDt m i j ∨ adjDt m j i)) → ∑ j, g j = ∑ j ∈ S, g j :=
    fun S hS => sum_of_support S g fun j hj => by simp only [hg]; rw [if_neg (hS j hj)]
  have key : Finset.univ.sum g = 2 * deltaDt m i := by
    have hdi : deltaDt m i = if (i : ℕ) < 2 ∨ m - 1 ≤ (i : ℕ) then 1 else 2 := rfl
    rw [hdi]
    by_cases h01 : (i : ℕ) < 2
    · rw [gzero {⟨2, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_mk] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_singleton, gpos 2 (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
    by_cases hlast : m - 1 ≤ (i : ℕ)
    · rw [gzero {⟨m - 2, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_mk] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_singleton, gpos (m - 2) (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
    by_cases h4 : m = 4
    · subst h4
      rw [gzero {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_mk, not_or] at hj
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
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_mk, not_or] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_insert (fin_notMem_insert (by simp) (fin_notMem_singleton (by simp))),
        Finset.sum_insert (fin_notMem_singleton (by simp)), Finset.sum_singleton]
      rw [gpos 0 (by omega) (by unfold adjDt; omega), gpos 1 (by omega) (by unfold adjDt; omega),
        gpos 3 (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
    by_cases hm2 : (i : ℕ) = m - 2
    · rw [gzero {⟨m - 3, by omega⟩, ⟨m - 1, by omega⟩, ⟨m, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_mk, not_or] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_insert (fin_notMem_insert (by simp only [Fin.val_mk]; omega)
          (fin_notMem_singleton (by simp only [Fin.val_mk]; omega))),
        Finset.sum_insert (fin_notMem_singleton (by simp only [Fin.val_mk]; omega)), Finset.sum_singleton]
      rw [gpos (m - 3) (by omega) (by unfold adjDt; omega), gpos (m - 1) (by omega) (by unfold adjDt; omega),
        gpos m (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
    · rw [gzero {⟨(i : ℕ) - 1, by omega⟩, ⟨(i : ℕ) + 1, by omega⟩} (fun j hj => by
        have := j.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_mk, not_or] at hj
        unfold adjDt; omega)]
      rw [Finset.sum_insert (fin_notMem_singleton (by simp only [Fin.val_mk]; omega)),
        Finset.sum_singleton]
      rw [gpos ((i : ℕ) - 1) (by omega) (by unfold adjDt; omega),
        gpos ((i : ℕ) + 1) (by omega) (by unfold adjDt; omega)]
      split_ifs <;> omega
  rw [key]; ring

/-! ### Infinite type from an embedded Euclidean diagram -/

/-- **An acyclic quiver containing a full subquiver with a positive radical vector has infinitely many
indecomposables** (any field). -/
theorem hasIndecSeq_of_embed {k : Type} [Field k] {B : Mat n} (hB : IsSkew B) (ha : IsAcyclic B)
    {m : ℕ} (hm : 0 < m) {E : Mat m} (hE : HasNullRoot E) {f : Fin m → Fin n} (hf : Function.Injective f)
    (habs : ∀ i j, |E i j| = |B (f i) (f j)|) : HasIndecSeq k B := by
  obtain ⟨δ, hδ, hrad⟩ := hE
  have hC : IsSkew (B.submatrix f f) := isSkew_submatrix hB f
  have haC : IsAcyclic (B.submatrix f f) := isAcyclic_submatrix hB ha hf
  have hcart : cartan (B.submatrix f f) = cartan E := by
    funext i j; simp only [cartan, submatrix_apply, habs]
  obtain ⟨sq⟩ := exists_sinkSeq hC haC hm
  exact HasIndecSeq.of_submatrix hf (hasIndecSeq_of_radical sq δ (by rw [hcart]; exact hrad) hδ hm)

end QuiverMutation.Gabriel
