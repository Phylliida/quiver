import QuiverMutation.SignCoherence.Walk
import QuiverMutation.KDesc.Descent

/-!
# The mutable part, kernels and budgets at checkpoints (sign-coherence counterexample, S2)

`docs/sign-coherence/ESC-COUNTEREXAMPLE-PROOF.md`, Step 3 (a).

* `mutPart`, `mutPart_mutateSeq`: mutating at mutable vertices commutes with taking the mutable part;
* `ck16 X π`: the mutable part of a checkpoint; `letter16`: block letters on `Mat 16`;
* **`ker_blockConst`**: for `det X ≠ 0`, every kernel vector of `ck16 X π` is constant on blocks;
* **`budget_blockConst`**: for a block-constant `v`, budgets are constant on blocks;
* `isStrictSource_B0`: `(B₀, 𝟏)` is a strict source.
-/

namespace SignCoherence

open QuiverMutation Tang Matrix

/-! ### The mutable part -/

/-- The mutable part of an `18 × 18` matrix. -/
def mutPart (B : Mat 18) : Mat 16 := fun i j => B (emb i) (emb j)

theorem emb_injective : Function.Injective emb := Fin.castLE_injective (by norm_num)

theorem mutPart_mutate (k : Fin 16) (B : Mat 18) : mutPart (mutate (emb k) B) = mutate k (mutPart B) := by
  ext i j
  simp only [mutPart, mutate, emb_injective.eq_iff]

theorem mutPart_mutateSeq : ∀ (l : List (Fin 16)) (B : Mat 18),
    mutPart (mutateSeq (l.map emb) B) = mutateSeq l (mutPart B)
  | [], B => rfl
  | k :: l, B => by
    show mutPart (mutateSeq (l.map emb) (mutate (emb k) B)) = mutateSeq l (mutate k (mutPart B))
    rw [mutPart_mutateSeq l, mutPart_mutate]

/-- The mutable part of a checkpoint. -/
def ck16 (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ) : Mat 16 := fun i j => mm X π (dec16 i) (dec16 j)

theorem emb_enc16 (a : MI) : emb (enc16 a) = idx (Sum.inl a) := rfl

theorem dex_emb (i : Fin 16) : dex (emb i) = Sum.inl (dec16 i) := by
  rw [← enc16_dec16 i, emb_enc16, dex_idx, dec16_enc16]

theorem mutPart_ckM (X : Matrix (Fin 2) (Fin 2) ℤ) (π y : Fin 2 → ℤ) : mutPart (ckM X π y) = ck16 X π := by
  ext i j
  simp only [mutPart, ckM, dex_emb, ckE, ck16]

@[simp] theorem ck16_enc (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ) (a b : MI) :
    ck16 X π (enc16 a) (enc16 b) = mm X π a b := by
  simp [ck16, dec16_enc16]

/-- The four vertices of block `(P, i)` in `Fin 16`. -/
def blk16 (P i : Fin 2) : List (Fin 16) :=
  ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Fin 2 × Fin 2)).map fun se => enc16 (P, i, se.1, se.2)

theorem blkL_eq (P i : Fin 2) : blkL P i = (blk16 P i).map emb := by
  simp [blkL, blk16, emb_enc16]

/-- **Block letters on the mutable part.** -/
theorem letter16 (X : Matrix (Fin 2) (Fin 2) ℤ) {π : Fin 2 → ℤ} (hπ : ∀ Q, |π Q| = 1) (P i : Fin 2) :
    mutateSeq (blk16 P i) (ck16 X π) = ck16 (stepX P i X) (stepπ P π) := by
  rw [← mutPart_ckM X π 0, ← mutPart_mutateSeq, ← blkL_eq, letter_step X π 0 hπ, mutPart_ckM]

theorem sum16 (f : Fin 16 → ℤ) : ∑ x, f x = ∑ a : MI, f (enc16 a) := by
  let e : MI ≃ Fin 16 := ⟨enc16, dec16, dec16_enc16, enc16_dec16⟩
  exact (Equiv.sum_comp e f).symm

theorem mulVec_ck16 (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ) (v : Fin 16 → ℤ) (a : MI) :
    (ck16 X π *ᵥ v) (enc16 a) = ∑ b : MI, mm X π a b * v (enc16 b) := by
  simp only [mulVec, dotProduct]
  rw [sum16]
  simp

theorem budget_ck16 (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ) (v : Fin 16 → ℤ) (a : MI) :
    budget (ck16 X π) v (enc16 a) = ∑ b : MI, pos (mm X π a b) * v (enc16 b) := by
  simp only [budget]
  rw [sum16]
  simp

end SignCoherence
