import QuiverMutation.SignCoherence.Descent
import QuiverMutation.SignCoherence.Group

/-!
# Monotonicity and the headline (sign-coherence counterexample, S3)

`docs/sign-coherence/ESC-COUNTEREXAMPLE-PROOF.md`, Step 3 (g) and the conclusion.

* `applyB_X`: a block word acts on the coupling by `X ↦ g X hᵀ`, `g`, `h` the products of its left and right
  letters;
* `par_X`: along the walk, `X_N = Cᴺ (4I) (Cᵀ)ᴺ`;
* **`lower_16N`**: every word from `B₀` to `B^(16N)` has at least `16N` letters (`shortest_block`, then
  `G ∩ Gᵀ = {I}` and the length of `Dᴺ`);
* **`monotone`** (Theorem 1): every word from `B₀` to `B^(t)` has at least `t` letters (prefix argument), and the walk
  has exactly `t` (`walk_reaches`);
* **`esc_counterexample`**: the headline.
-/

namespace SignCoherence

open QuiverMutation Matrix KDesc

/-! ### Block words act by `X ↦ g X hᵀ` -/

/-- The left letters of a block word. -/
def leftL : List (Fin 2 × Fin 2) → List (Fin 2)
  | [] => []
  | b :: bs => if b.1 = 0 then b.2 :: leftL bs else leftL bs

/-- The right letters of a block word. -/
def rightL : List (Fin 2 × Fin 2) → List (Fin 2)
  | [] => []
  | b :: bs => if b.1 = 0 then rightL bs else b.2 :: rightL bs

theorem length_leftL_rightL : ∀ bs : List (Fin 2 × Fin 2), (leftL bs).length + (rightL bs).length = bs.length
  | [] => rfl
  | b :: bs => by
    have := length_leftL_rightL bs
    simp only [leftL, rightL]
    split_ifs <;> simp <;> omega

theorem applyB_X : ∀ (bs : List (Fin 2 × Fin 2)) (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ),
    (applyB bs (X, π)).1 = prodR (leftL bs).reverse * X * (prodR (rightL bs).reverse)ᵀ
  | [], X, π => by simp [applyB, leftL, rightL]
  | ⟨P, i⟩ :: bs, X, π => by
    rw [applyB, applyB_X bs]
    fin_cases P
    · simp only [leftL, rightL, stepX, Fin.zero_eta, Fin.isValue, if_true, ite_true, List.reverse_cons,
        prodR_append, prodR_cons, prodR_nil, mul_one, mul_assoc]
    · simp only [leftL, rightL, stepX, Fin.mk_one, Fin.isValue, one_ne_zero, if_false, List.reverse_cons,
        prodR_append, prodR_cons, prodR_nil, mul_one, transpose_mul, mul_assoc]

/-! ### The walk's checkpoints -/

theorem bP_bI (N : ℕ) : bP (4 * N) = 0 ∧ bI (4 * N) = 0 ∧ bP (4 * N + 1) = 0 ∧ bI (4 * N + 1) = 1 ∧
    bP (4 * N + 2) = 1 ∧ bI (4 * N + 2) = 0 ∧ bP (4 * N + 3) = 1 ∧ bI (4 * N + 3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Fin.ext <;> simp [bP, bI] <;> omega

theorem par_four (N : ℕ) : (par (4 * (N + 1))).1 = Cm * (par (4 * N)).1 * Cmᵀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bP_bI N
  have e : 4 * (N + 1) = 4 * N + 3 + 1 := by ring
  rw [e, par, par, par, par]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, stepX, if_true, Fin.isValue, one_ne_zero, if_false, Cm,
    transpose_mul, mul_assoc]

theorem par_X (N : ℕ) : (par (4 * N)).1 = Cm ^ N * X0 * (Cm ^ N)ᵀ := by
  induction N with
  | zero => simp [par]
  | succ N ih =>
    rw [par_four, ih, pow_succ', transpose_mul]
    simp only [mul_assoc]

theorem par_det : ∀ m, (par m).1.det = 16 ∨ (par m).1.det = -16
  | 0 => by left; simp [par, X0, Matrix.det_fin_two]
  | m + 1 => by
    simp only [par]
    rw [det_stepX]
    rcases par_det m with h | h <;> rw [h] <;> norm_num

theorem par_pm (m : ℕ) : ∀ Q, (par m).2.1 Q = 1 ∨ (par m).2.1 Q = -1 := fun Q => by
  have := par_abs m Q
  rcases abs_eq (zero_le_one) |>.1 this with h | h <;> simp [h]

/-- The first `t` letters as vertices of `Fin 16`. -/
def escWord16 (t : ℕ) : List (Fin 16) := (List.range t).map escSeq

theorem mutPart_escB_t (t : ℕ) : mutPart (escB_t t) = mutateSeq (escWord16 t) B0 := by
  rw [escB_t, escWord, show (List.range t).map (fun s => emb (escSeq s)) = (escWord16 t).map emb by
    simp [escWord16, List.map_map], mutPart_mutateSeq, mutPart_escB]

theorem mutPart_escB_t_four (m : ℕ) : mutPart (escB_t (4 * m)) = ck16 (par m).1 (par m).2.1 := by
  rw [escB_t_four, mutPart_ckM]

/-! ### Counting block letters -/

/-- `(R₂R₁)ᴺ` as a word. -/
def cw (N : ℕ) : List (Fin 2) := (List.replicate N [1, 0]).flatten

theorem prodR_cw : ∀ N, prodR (cw N) = Cm ^ N
  | 0 => rfl
  | N + 1 => by
    rw [cw, List.replicate_succ, List.flatten_cons, ← cw, prodR_append, prodR_cw N, pow_succ']
    simp [Cm, mul_assoc]

theorem X0_eq : X0 = (4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide

/-- **Every word from `B₀` to `B^(16N)` has at least `16N` letters.** -/
theorem lower_16N (N : ℕ) (w : List (Fin 16)) (hw : mutateSeq w B0 = mutPart (escB_t (16 * N))) :
    16 * N ≤ w.length := by
  rw [show 16 * N = 4 * (4 * N) by ring, mutPart_escB_t_four] at hw
  obtain ⟨bs, hlen, hX⟩ := shortest_block w _ _ hw
    (by rcases par_det (4 * N) with h | h <;> rw [h] <;> norm_num) (par_pm _)
  rw [applyB_X, par_X] at hX
  set lL := (leftL bs).reverse
  set lR := (rightL bs).reverse
  -- `g Cᴺ (h Cᴺ)ᵀ = I`
  have hI : prodR (lL ++ cw N) * (prodR (lR ++ cw N))ᵀ = 1 := by
    rw [prodR_append, prodR_append, prodR_cw, transpose_mul]
    have h4 : (4 : ℤ) • (prodR lL * Cm ^ N * ((Cm ^ N)ᵀ * (prodR lR)ᵀ)) = (4 : ℤ) • 1 := by
      rw [← X0_eq, ← hX, X0_eq]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, mul_assoc]
    exact smul_right_injective _ (by norm_num : (4 : ℤ) ≠ 0) h4
  set x := prodR (lL ++ cw N)
  set y := prodR (lR ++ cw N)
  have hy' : prodR (lR ++ cw N).reverse * y = 1 := prodR_reverse_mul _
  have hx : x = (prodR (lR ++ cw N).reverse)ᵀ := by
    calc x = x * (yᵀ * (prodR (lR ++ cw N).reverse)ᵀ) := by rw [← transpose_mul, hy', transpose_one, mul_one]
      _ = (prodR (lR ++ cw N).reverse)ᵀ := by rw [← mul_assoc, hI, one_mul]
  have hx1 : x = 1 := GGt _ _ hx
  have hy1 : y = 1 := by
    rw [hx1, one_mul] at hI
    rw [← transpose_transpose y, hI, transpose_one]
  have hDL : prodR lL = Dm ^ N := by
    have : prodR lL * Cm ^ N = 1 := by rw [← prodR_cw, ← prodR_append]; exact hx1
    calc prodR lL = prodR lL * (Cm ^ N * Dm ^ N) := by rw [Cpow_Dpow, mul_one]
      _ = Dm ^ N := by rw [← mul_assoc, this, one_mul]
  have hDR : prodR lR = Dm ^ N := by
    have : prodR lR * Cm ^ N = 1 := by rw [← prodR_cw, ← prodR_append]; exact hy1
    calc prodR lR = prodR lR * (Cm ^ N * Dm ^ N) := by rw [Cpow_Dpow, mul_one]
      _ = Dm ^ N := by rw [← mul_assoc, this, one_mul]
  have hL := length_of_prodR_eq_Dpow lL N hDL
  have hR := length_of_prodR_eq_Dpow lR N hDR
  have hsum := length_leftL_rightL bs
  simp only [lL, lR, List.length_reverse] at hL hR
  omega

/-! ### Theorem 1 -/

theorem walk_reaches (t : ℕ) : mutateSeq (escWord16 t) (mutPart escB) = mutPart (escB_t t) := by
  rw [mutPart_escB, mutPart_escB_t]

theorem length_escWord16 (t : ℕ) : (escWord16 t).length = t := by simp [escWord16]

/-- **Theorem 1 (monotone on the mutable part)**: every word taking `B₀` to the labelled matrix `B^(t)` has at least
`t` letters; with `walk_reaches`, `d(B₀, B^(t)) = t`. -/
theorem monotone (t : ℕ) (w : List (Fin 16)) (hw : mutateSeq w (mutPart escB) = mutPart (escB_t t)) :
    t ≤ w.length := by
  rw [mutPart_escB] at hw
  set rest := (List.range' t (16 * t - t)).map escSeq
  have hsplit : escWord16 (16 * t) = escWord16 t ++ rest := by
    simp only [escWord16, rest, ← List.map_append, List.range_eq_range']
    congr 1
    have e := @List.range'_append 0 t (16 * t - t) 1
    rw [show 0 + 1 * t = t by ring, show t + (16 * t - t) = 16 * t by omega] at e
    exact e.symm
  have h16 : mutateSeq (w ++ rest) B0 = mutPart (escB_t (16 * t)) := by
    rw [mutPart_escB_t, hsplit, mutateSeq, List.foldl_append, ← mutateSeq, ← mutateSeq, hw, mutPart_escB_t,
      mutateSeq, mutateSeq, mutateSeq, List.foldl_append]
  have := lower_16N t (w ++ rest) h16
  simp only [List.length_append, rest, List.length_map, List.length_range'] at this
  omega

/-! ### The headline -/

theorem escB_skew : IsSkew escB := by decide +kernel

/-- **The sign-coherence counterexample.** The 16 + 2 vertex quiver `escB` with the sequence `(1, …, 16)^∞`:
* is skew-symmetric;
* is monotone on the mutable part: every word from `B₀` to `B^(t)` has length `≥ t`, and the walk reaches it in `t`
  steps;
* is never sign-coherent at block endpoints `t = 16N + 4r` (`r < 4`), where the two frozen rows are exact negatives;
* is reduced and balanced. -/
theorem esc_counterexample :
    IsSkew escB ∧
    (∀ t (w : List (Fin 16)), mutateSeq w (mutPart escB) = mutPart (escB_t t) → t ≤ w.length) ∧
    (∀ t, mutateSeq ((List.range t).map escSeq) (mutPart escB) = mutPart (escB_t t)) ∧
    (∀ N r, r < 4 → ∃ i : Fin 16,
      0 < escB_t (16 * N + 4 * r) 16 (emb i) ∧ escB_t (16 * N + 4 * r) 17 (emb i) < 0) ∧
    (∀ N r (x : Fin 18), r < 4 → escB_t (16 * N + 4 * r) 17 x = -escB_t (16 * N + 4 * r) 16 x) ∧
    (∀ t, escSeq t ≠ escSeq (t + 1)) ∧
    (∀ (i : Fin 16) N, escSeq (16 * N + i) = i) := by
  refine ⟨escB_skew, monotone, walk_reaches, fun N r hr => not_signCoherent' N r hr, fun N r x _ => ?_,
    escSeq_reduced, fun i N => escSeq_balanced i N⟩
  rw [show 16 * N + 4 * r = 4 * (4 * N + r) by ring]
  exact frozen_neg _ x

end SignCoherence
