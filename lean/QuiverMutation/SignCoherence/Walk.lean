import QuiverMutation.SignCoherence.Letter

/-!
# The counterexample and its walk; Theorem 2 (sign-coherence counterexample, S1)

`docs/sign-coherence/ESC-COUNTEREXAMPLE-PROOF.md`. `escB : Mat 18` is the explicit matrix (mutable vertices
`0–15`, frozen `16, 17`), `escSeq t = t % 16`, and `escB_t t` mutates `escB` at the first `t` letters.

* `escB_eq`: `escB` is the checkpoint with `X = 4I`, `π = 1`, `y = (1, 1)`;
* `escB_t_four`: `escB_t (4m)` is the checkpoint `par m` (one block letter per four steps);
* **`frozen_neg`, `not_signCoherent`** (Theorem 2): at every block endpoint the two frozen rows are exact negatives,
  and some mutable vertex has a positive and a negative frozen entry;
* `escSeq_reduced`, `escSeq_balanced`.
-/

namespace SignCoherence

open QuiverMutation Tang Matrix

/-- **The counterexample**: rows `0–15` mutable, `16, 17` frozen. -/
def escB : Mat 18 := !![0, 0, 0, 0, 8, -8, 4, -4, 4, 4, -4, -4, 0, 0, 0, 0, -1, 1;
    0, 0, 0, 0, -8, 8, -4, 4, 4, 4, -4, -4, 0, 0, 0, 0, -1, 1;
    0, 0, 0, 0, 4, -4, 8, -8, -4, -4, 4, 4, 0, 0, 0, 0, 1, -1;
    0, 0, 0, 0, -4, 4, -8, 8, -4, -4, 4, 4, 0, 0, 0, 0, 1, -1;
    -8, 8, -4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, -4, -4, -1, 1;
    8, -8, 4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, -4, -4, -1, 1;
    -4, 4, -8, 8, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 4, 4, 1, -1;
    4, -4, 8, -8, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 4, 4, 1, -1;
    -4, -4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 8, -8, 4, -4, 0, 0;
    -4, -4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, -8, 8, -4, 4, 0, 0;
    4, 4, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4, 8, -8, 0, 0;
    4, 4, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, -8, 8, 0, 0;
    0, 0, 0, 0, -4, -4, 4, 4, -8, 8, -4, 4, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -4, -4, 4, 4, 8, -8, 4, -4, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 4, 4, -4, -4, -4, 4, -8, 8, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 4, 4, -4, -4, 4, -4, 8, -8, 0, 0, 0, 0, 0, 0;
    1, 1, -1, -1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, -1, 1, 1, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The mutation sequence `(1, …, 16)^∞` (0-based). -/
def escSeq (t : ℕ) : Fin 16 := ⟨t % 16, Nat.mod_lt _ (by norm_num)⟩

/-- Mutable vertices inside `Fin 18`. -/
def emb (i : Fin 16) : Fin 18 := Fin.castLE (by norm_num) i

/-- The first `t` letters, as vertices of `Fin 18`. -/
def escWord (t : ℕ) : List (Fin 18) := (List.range t).map fun s => emb (escSeq s)

/-- `escB` mutated at the first `t` letters. -/
def escB_t (t : ℕ) : Mat 18 := mutateSeq (escWord t) escB

/-- The initial coupling `X = 4I`. -/
def X0 : Matrix (Fin 2) (Fin 2) ℤ := !![4, 0; 0, 4]

set_option maxRecDepth 4000 in
theorem escB_eq : escB = ckM X0 (fun _ => 1) ![1, 1] := by
  decide +kernel

/-- The block letter used at step `m`: `(P, i)` from `m mod 4`. -/
def bP (m : ℕ) : Fin 2 := ⟨m % 4 / 2, by omega⟩
def bI (m : ℕ) : Fin 2 := ⟨m % 4 % 2, by omega⟩

/-- The checkpoint parameters after `m` block letters. -/
def par : ℕ → Matrix (Fin 2) (Fin 2) ℤ × (Fin 2 → ℤ) × (Fin 2 → ℤ)
  | 0 => (X0, fun _ => 1, ![1, 1])
  | m + 1 => (stepX (bP m) (bI m) (par m).1, stepπ (bP m) (par m).2.1, stepy (bP m) (bI m) (par m).2.2)

theorem par_abs : ∀ m, ∀ Q, |(par m).2.1 Q| = 1
  | 0 => fun _ => by simp [par]
  | m + 1 => stepπ_abs (par_abs m) _

theorem escWord_four_succ (m : ℕ) : escWord (4 * (m + 1)) = escWord (4 * m) ++ blkL (bP m) (bI m) := by
  have h : 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 := by ring
  rw [escWord, h, List.range_succ, List.range_succ, List.range_succ, List.range_succ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  rw [← escWord]
  congr 1
  simp only [blkL, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply Fin.ext
    simp only [emb, escSeq, idx, enc16, bP, bI, Fin.coe_castLE]
    omega

theorem escB_t_four : ∀ m, escB_t (4 * m) = ckM (par m).1 (par m).2.1 (par m).2.2
  | 0 => by simp [escB_t, escWord, mutateSeq, par, escB_eq]
  | m + 1 => by
    rw [escB_t, escWord_four_succ, mutateSeq, List.foldl_append, ← mutateSeq, ← mutateSeq, ← escB_t,
      escB_t_four m, letter_step _ _ _ (par_abs m)]
    rfl

/-! ### Theorem 2 -/

theorem Rm_mul_self (i : Fin 2) : Rm i * Rm i = 1 := by
  fin_cases i <;> decide

theorem par_y_ne : ∀ m, (par m).2.2 ≠ 0
  | 0 => by
    intro h; have := congrFun h 0; simp [par] at this
  | m + 1 => by
    intro h
    apply par_y_ne m
    simp only [par, stepy] at h
    split_ifs at h
    · have := congrArg (Rm (bI m) *ᵥ ·) h
      simpa [Matrix.mulVec_mulVec, Rm_mul_self] using this
    · exact h

/-- At block endpoints the two frozen rows are exact negatives. -/
theorem frozen_neg (m : ℕ) (x : Fin 18) : escB_t (4 * m) 17 x = -escB_t (4 * m) 16 x := by
  rw [escB_t_four, ← idx_dex x]
  have h16 : (16 : Fin 18) = idx (Sum.inr 0) := rfl
  have h17 : (17 : Fin 18) = idx (Sum.inr 1) := rfl
  rw [h16, h17, ckM_idx, ckM_idx]
  rcases dex x with ⟨Q, j, t, f⟩ | g <;> simp [ckE] <;> split_ifs <;> simp

/-- **Theorem 2**: at every block endpoint some mutable vertex has a positive entry in frozen row 16 and a negative
one in frozen row 17, so the frozen configuration is not sign-coherent. -/
theorem not_signCoherent (m : ℕ) : ∃ i : Fin 16, 0 < escB_t (4 * m) 16 (emb i) ∧ escB_t (4 * m) 17 (emb i) < 0 := by
  obtain ⟨j, hj⟩ : ∃ j, (par m).2.2 j ≠ 0 := by
    by_contra h; push Not at h; exact par_y_ne m (funext h)
  have h16 : (16 : Fin 18) = idx (Sum.inr 0) := rfl
  have h17 : (17 : Fin 18) = idx (Sum.inr 1) := rfl
  rcases lt_or_gt_of_ne hj with hn | hp
  · refine ⟨enc16 (0, j, 1, 0), ?_⟩
    have he : emb (enc16 (0, j, 1, 0)) = idx (Sum.inl (0, j, 1, 0)) := rfl
    rw [escB_t_four, he, h16, h17, ckM_idx, ckM_idx]
    simp [ckE]; exact hn
  · refine ⟨enc16 (0, j, 0, 0), ?_⟩
    have he : emb (enc16 (0, j, 0, 0)) = idx (Sum.inl (0, j, 0, 0)) := rfl
    rw [escB_t_four, he, h16, h17, ckM_idx, ckM_idx]
    simp [ckE]; exact hp

/-- Theorem 2 at the times `t = 16N + 4r`, `r < 4`. -/
theorem not_signCoherent' (N r : ℕ) (_hr : r < 4) :
    ∃ i : Fin 16, 0 < escB_t (16 * N + 4 * r) 16 (emb i) ∧ escB_t (16 * N + 4 * r) 17 (emb i) < 0 := by
  have : 16 * N + 4 * r = 4 * (4 * N + r) := by ring
  rw [this]; exact not_signCoherent _

/-! ### Reduced and balanced -/

theorem escSeq_reduced (t : ℕ) : escSeq t ≠ escSeq (t + 1) := by
  intro h
  have := congrArg Fin.val h
  simp only [escSeq] at this
  omega

theorem escSeq_balanced (i : Fin 16) (N : ℕ) : escSeq (16 * N + i) = i := by
  apply Fin.ext
  simp only [escSeq]
  omega

end SignCoherence
