import QuiverMutation.SignCoherence.Checkpoint

/-!
# Block letters map checkpoints to checkpoints (sign-coherence counterexample, S1)

**`letter_step`** (Steps 1–2 of `ESC-COUNTEREXAMPLE-PROOF.md`): mutating block `(P, i)` of `ckM X π y` gives
`ckM (stepX P i X) (stepπ P π) (stepy P i y)`.
-/

namespace SignCoherence

open QuiverMutation Tang Matrix

variable (X : Matrix (Fin 2) (Fin 2) ℤ) (π y : Fin 2 → ℤ)

theorem letter_entry (hπ : ∀ Q, |π Q| = 1) (P i : Fin 2) (α β : JI) :
    mutateSeq (blkL P i) (ckM X π y) (idx α) (idx β) =
      ckE (stepX P i X) (stepπ P π) (stepy P i y) α β := by
  rw [mut_blk_entry]
  by_cases hb : inBlk P i α ∨ inBlk P i β
  · rw [if_pos hb]
    fin_cases P <;> fin_cases i <;>
    rcases α with ⟨Q, j, t, f⟩ | g <;> rcases β with ⟨Q', j', t', f'⟩ | g' <;>
    (try fin_cases Q) <;> (try fin_cases j) <;> (try fin_cases Q') <;> (try fin_cases j') <;>
    simp [inBlk, ckE, mm, stepX, stepπ, stepy, Rm, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at hb ⊢ <;> ring
  · rw [if_neg hb, corr_dispatch X π y hπ (not_or.1 hb).1 (not_or.1 hb).2]
    fin_cases P <;> fin_cases i <;>
    rcases α with ⟨Q, j, t, f⟩ | g <;> rcases β with ⟨Q', j', t', f'⟩ | g' <;>
    (try fin_cases Q) <;> (try fin_cases j) <;> (try fin_cases Q') <;> (try fin_cases j') <;>
    simp [inBlk, isE, tsg, ckE, mm, stepX, stepπ, stepy, Rm, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at hb ⊢ <;> ring

/-- **Block letters map checkpoints to checkpoints.** -/
theorem letter_step (hπ : ∀ Q, |π Q| = 1) (P i : Fin 2) :
    mutateSeq (blkL P i) (ckM X π y) = ckM (stepX P i X) (stepπ P π) (stepy P i y) := by
  ext x z
  rw [← idx_dex x, ← idx_dex z, letter_entry X π y hπ, ckM_idx]

end SignCoherence
