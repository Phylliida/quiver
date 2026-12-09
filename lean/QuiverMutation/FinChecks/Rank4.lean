import QuiverMutation.FinChecks.Transport
import QuiverMutation.FinChecks.LinCert
import QuiverMutation.FinChecks.Spectrum

/-!
# The rank-4 register `P₃` on 12 vertices (wiki CONSTRUCTIONS "rank-4 P₃")

`docs/kernel-descent/rank4_spectral_check.py`: `P₃ = [[0, A⊗D], [−(A⊗D)ᵀ, 0]]`, `A_ij = 4(i−j)`,
`D = [[1,−1],[−1,1]]`.

* `qrank_P3r`: rank 4 (corank 8); `P3_one`, `budget_P3`: `P𝟏 = 0` with strict budgets.
* `mutateSeq_T3`, `TM_T3`, `charpoly_T3`: `T = L R` (all left, then all right vertices) restores `P`; its
  transport on the 6-dimensional pair-constant kernel subspace has characteristic polynomial
  `(λ² − 62λ + 1)(λ⁴ − 124λ³ + 774λ² − 124λ + 1)`; `expanding_T3`: **three expanding eigenvalues**.
* `mutateSeq_w3`, `TM_w3`, `charpoly_w3`: the 24-mutation pair word `w`; `expanding_w3`: three expanding
  eigenvalues, `negative_expanding_w3`: two of them negative.
-/

namespace FinChecks

open QuiverMutation Matrix Polynomial

def P3r : Mat 12 := !![0, 0, 0, 0, 0, 0, 0, 0, -4, 4, -8, 8;
    0, 0, 0, 0, 0, 0, 0, 0, 4, -4, 8, -8;
    0, 0, 0, 0, 0, 0, 4, -4, 0, 0, -4, 4;
    0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 4, -4;
    0, 0, 0, 0, 0, 0, 8, -8, 4, -4, 0, 0;
    0, 0, 0, 0, 0, 0, -8, 8, -4, 4, 0, 0;
    0, 0, -4, 4, -8, 8, 0, 0, 0, 0, 0, 0;
    0, 0, 4, -4, 8, -8, 0, 0, 0, 0, 0, 0;
    4, -4, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0;
    -4, 4, 0, 0, 4, -4, 0, 0, 0, 0, 0, 0;
    8, -8, 4, -4, 0, 0, 0, 0, 0, 0, 0, 0;
    -8, 8, -4, 4, 0, 0, 0, 0, 0, 0, 0, 0]

lemma isSkew_P3r : IsSkew P3r := by decide +kernel

def P3r_K : Matrix (Fin 12) (Fin 8) ℤ := !![1, 0, 1, -1, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, -2, 2, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 1, -1;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, -2, 2;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- Rank `4` over `ℚ` (corank `8`). -/
theorem qrank_P3r : qrank P3r = 4 :=
  qrank_eq P3r (by norm_num) ![0, 2, 6, 8] ![0, 2, 6, 8] (by rw [det_eq_berk]; decide +kernel)
    P3r_K (by decide +kernel) ![0, 1, 2, 4, 6, 7, 8, 10] (by rw [det_eq_berk]; decide +kernel)

theorem P3_one : P3r *ᵥ (fun _ => 1) = 0 := by decide +kernel
theorem budget_P3 (k : Fin 12) : 2 < Tang.budget P3r (fun _ => 1) k := by revert k; decide +kernel

def T3 : List (Fin 12) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def w3 : List (Fin 12) := [0, 1, 2, 3, 8, 9, 10, 11, 2, 3, 4, 5, 10, 11, 6, 7, 4, 5, 0, 1, 6, 7, 8, 9]

theorem mutateSeq_T3 : mutateSeq T3 P3r = P3r := by decide +kernel
theorem mutateSeq_w3 : mutateSeq w3 P3r = P3r := by decide +kernel

/-- The pair-constant subspace. -/
def Epair3 : Matrix (Fin 12) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0;
    0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 1]

theorem P3_Epair : P3r * Epair3 = 0 := by decide +kernel

def MT3 : Matrix (Fin 6) (Fin 6) ℤ := !![-1, 0, 0, 0, 4, 8;
    0, -1, 0, 4, 0, 4;
    0, 0, -1, 8, 4, 0;
    0, -4, -8, 79, 32, 16;
    -4, 0, -4, 32, 31, 32;
    -8, -4, 0, 16, 32, 79]
def Mw3 : Matrix (Fin 6) (Fin 6) ℤ := !![-1039, -448, 16, 1920, 4152, 9984;
    -32, -15, 0, 64, 128, 312;
    -2048, -480, 961, 2544, 7936, 18176;
    -16256, -3840, 7568, 20289, 63008, 144384;
    -12344, -3712, 3904, 17856, 48337, 112608;
    -128, -56, 0, 240, 512, 1233]

theorem TM_T3 : TM T3 P3r * Epair3 = Epair3 * MT3 := by decide +kernel
theorem TM_w3 : TM w3 P3r * Epair3 = Epair3 * Mw3 := by decide +kernel

theorem charpoly_T3 : MT3.charpoly = X ^ 6 - 186 * X ^ 5 + 8463 * X ^ 4 - 48236 * X ^ 3 + 8463 * X ^ 2 - 186 * X + 1 := by
  rw [charpoly_eq_of_berk MT3 [1, -186, 8463, -48236, 8463, -186, 1] (by decide +kernel)]
  simp [Finset.sum_range_succ]
  ring

theorem charpoly_T3_factor : MT3.charpoly =
    (X ^ 2 - 62 * X + 1) * (X ^ 4 - 124 * X ^ 3 + 774 * X ^ 2 - 124 * X + 1) := by
  rw [charpoly_T3]; ring

theorem charpoly_w3 : Mw3.charpoly = X ^ 6 - 69766 * X ^ 5 - 125283825 * X ^ 4 - 268337940 * X ^ 3 - 125283825 * X ^ 2 - 69766 * X + 1 := by
  rw [charpoly_eq_of_berk Mw3 [1, -69766, -125283825, -268337940, -125283825, -69766, 1] (by decide +kernel)]
  simp [Finset.sum_range_succ]
  ring

/-- The characteristic polynomial as a real function. -/
noncomputable def fT3 (x : ℝ) : ℝ := x ^ 6 - 186 * x ^ 5 + 8463 * x ^ 4 - 48236 * x ^ 3 + 8463 * x ^ 2 - 186 * x + 1

lemma eval_T3 (z : ℂ) : (MT3.charpoly.map (Int.castRingHom ℂ)).eval z = z ^ 6 - 186 * z ^ 5 + 8463 * z ^ 4 - 48236 * z ^ 3 + 8463 * z ^ 2 - 186 * z + 1 := by
  rw [charpoly_T3]; simp

/-- **Exactly 3 eigenvalues of modulus `> 1`**; all six eigenvalues are real, in the stated intervals. -/
theorem expanding_T3 : ((MT3.charpoly.map (Int.castRingHom ℂ)).roots.filter fun z => 1 < ‖z‖).card = 3 := by
  have hf : Continuous fT3 := by unfold fT3; fun_prop
  obtain ⟨r0, ⟨a0, b0⟩, h0⟩ := exists_root_Ioo hf (a := (1 / 125 : ℝ)) (b := (9 / 1000 : ℝ)) (by norm_num)
    (by norm_num [fT3])
  obtain ⟨r1, ⟨a1, b1⟩, h1⟩ := exists_root_Ioo hf (a := (2 / 125 : ℝ)) (b := (17 / 1000 : ℝ)) (by norm_num)
    (by norm_num [fT3])
  obtain ⟨r2, ⟨a2, b2⟩, h2⟩ := exists_root_Ioo hf (a := (3 / 20 : ℝ)) (b := (4 / 25 : ℝ)) (by norm_num)
    (by norm_num [fT3])
  obtain ⟨r3, ⟨a3, b3⟩, h3⟩ := exists_root_Ioo hf (a := (32 / 5 : ℝ)) (b := (13 / 2 : ℝ)) (by norm_num)
    (by norm_num [fT3])
  obtain ⟨r4, ⟨a4, b4⟩, h4⟩ := exists_root_Ioo hf (a := (619 / 10 : ℝ)) (b := (621 / 10 : ℝ)) (by norm_num)
    (by norm_num [fT3])
  obtain ⟨r5, ⟨a5, b5⟩, h5⟩ := exists_root_Ioo hf (a := (587 / 5 : ℝ)) (b := (235 / 2 : ℝ)) (by norm_num)
    (by norm_num [fT3])
  have hq0 : MT3.charpoly.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.Monic.map _ (Matrix.charpoly_monic _)).ne_zero
  have hdeg : (MT3.charpoly.map (Int.castRingHom ℂ)).natDegree = 6 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hroot : ∀ i, (MT3.charpoly.map (Int.castRingHom ℂ)).IsRoot ((![r0, r1, r2, r3, r4, r5] : Fin 6 → ℝ) i) := by
    intro i
    have key : ∀ x : ℝ, fT3 x = 0 → (MT3.charpoly.map (Int.castRingHom ℂ)).IsRoot (x : ℂ) := by
      intro x hx
      rw [Polynomial.IsRoot, eval_T3]
      have := congrArg (fun y : ℝ => (y : ℂ)) hx
      simp only [fT3] at this
      push_cast at this
      exact this
    fin_cases i
    all_goals first | exact key _ h0 | exact key _ h1 | exact key _ h2 | exact key _ h3 | exact key _ h4 | exact key _ h5
  have hinj : Function.Injective (![r0, r1, r2, r3, r4, r5] : Fin 6 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  rw [card_expanding _ hq0 hdeg _ hinj hroot]
  rw [show (Finset.univ.filter fun i => 1 < |(![r0, r1, r2, r3, r4, r5] : Fin 6 → ℝ) i|) =
    {3, 4, 5} by
    ext i; fin_cases i <;> simp <;> (try rw [abs_of_pos (by linarith)]) <;> (try rw [abs_of_neg (by linarith)]) <;>
      norm_num <;> linarith]
  rfl


/-- The characteristic polynomial as a real function. -/
noncomputable def fw3 (x : ℝ) : ℝ := x ^ 6 - 69766 * x ^ 5 - 125283825 * x ^ 4 - 268337940 * x ^ 3 - 125283825 * x ^ 2 - 69766 * x + 1

lemma eval_w3 (z : ℂ) : (Mw3.charpoly.map (Int.castRingHom ℂ)).eval z = z ^ 6 - 69766 * z ^ 5 - 125283825 * z ^ 4 - 268337940 * z ^ 3 - 125283825 * z ^ 2 - 69766 * z + 1 := by
  rw [charpoly_w3]; simp

/-- **Exactly 3 eigenvalues of modulus `> 1`**; all six eigenvalues are real, in the stated intervals. -/
theorem expanding_w3 : ((Mw3.charpoly.map (Int.castRingHom ℂ)).roots.filter fun z => 1 < ‖z‖).card = 3 := by
  have hf : Continuous fw3 := by unfold fw3; fun_prop
  obtain ⟨r0, ⟨a0, b0⟩, h0⟩ := exists_root_Ioo hf (a := (-1750 : ℝ)) (b := (-1749 : ℝ)) (by norm_num)
    (by norm_num [fw3])
  obtain ⟨r1, ⟨a1, b1⟩, h1⟩ := exists_root_Ioo hf (a := (-73 / 50 : ℝ)) (b := (-29 / 20 : ℝ)) (by norm_num)
    (by norm_num [fw3])
  obtain ⟨r2, ⟨a2, b2⟩, h2⟩ := exists_root_Ioo hf (a := (-69 / 100 : ℝ)) (b := (-17 / 25 : ℝ)) (by norm_num)
    (by norm_num [fw3])
  obtain ⟨r3, ⟨a3, b3⟩, h3⟩ := exists_root_Ioo hf (a := (-3 / 5000 : ℝ)) (b := (-1 / 2000 : ℝ)) (by norm_num)
    (by norm_num [fw3])
  obtain ⟨r4, ⟨a4, b4⟩, h4⟩ := exists_root_Ioo hf (a := (139 / 10000000 : ℝ)) (b := (7 / 500000 : ℝ)) (by norm_num)
    (by norm_num [fw3])
  obtain ⟨r5, ⟨a5, b5⟩, h5⟩ := exists_root_Ioo hf (a := (71517 : ℝ)) (b := (71518 : ℝ)) (by norm_num)
    (by norm_num [fw3])
  have hq0 : Mw3.charpoly.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.Monic.map _ (Matrix.charpoly_monic _)).ne_zero
  have hdeg : (Mw3.charpoly.map (Int.castRingHom ℂ)).natDegree = 6 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hroot : ∀ i, (Mw3.charpoly.map (Int.castRingHom ℂ)).IsRoot ((![r0, r1, r2, r3, r4, r5] : Fin 6 → ℝ) i) := by
    intro i
    have key : ∀ x : ℝ, fw3 x = 0 → (Mw3.charpoly.map (Int.castRingHom ℂ)).IsRoot (x : ℂ) := by
      intro x hx
      rw [Polynomial.IsRoot, eval_w3]
      have := congrArg (fun y : ℝ => (y : ℂ)) hx
      simp only [fw3] at this
      push_cast at this
      exact this
    fin_cases i
    all_goals first | exact key _ h0 | exact key _ h1 | exact key _ h2 | exact key _ h3 | exact key _ h4 | exact key _ h5
  have hinj : Function.Injective (![r0, r1, r2, r3, r4, r5] : Fin 6 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  rw [card_expanding _ hq0 hdeg _ hinj hroot]
  rw [show (Finset.univ.filter fun i => 1 < |(![r0, r1, r2, r3, r4, r5] : Fin 6 → ℝ) i|) =
    {0, 1, 5} by
    ext i; fin_cases i <;> simp <;> (try rw [abs_of_pos (by linarith)]) <;> (try rw [abs_of_neg (by linarith)]) <;>
      norm_num <;> linarith]
  rfl

/-- Two of the expanding eigenvalues of `w` are negative (in `(−1750, −1749)` and `(−1.46, −1.45)`). -/
theorem negative_expanding_w3 : ∃ r₁ r₂ : ℝ, r₁ < -1 ∧ r₂ < -1 ∧ r₁ ≠ r₂ ∧
    (Mw3.charpoly.map (Int.castRingHom ℂ)).IsRoot (r₁ : ℂ) ∧ (Mw3.charpoly.map (Int.castRingHom ℂ)).IsRoot (r₂ : ℂ) := by
  have hf : Continuous fw3 := by unfold fw3; fun_prop
  obtain ⟨r0, ⟨a0, b0⟩, h0⟩ := exists_root_Ioo hf (a := (-1750 : ℝ)) (b := (-1749 : ℝ)) (by norm_num)
    (by norm_num [fw3])
  obtain ⟨r1, ⟨a1, b1⟩, h1⟩ := exists_root_Ioo hf (a := (-146 / 100 : ℝ)) (b := (-145 / 100 : ℝ)) (by norm_num)
    (by norm_num [fw3])
  have key : ∀ x : ℝ, fw3 x = 0 → (Mw3.charpoly.map (Int.castRingHom ℂ)).IsRoot (x : ℂ) := by
    intro x hx
    rw [Polynomial.IsRoot, eval_w3]
    have := congrArg (fun y : ℝ => (y : ℂ)) hx
    simp only [fw3] at this
    push_cast at this
    exact this
  exact ⟨r0, r1, by linarith, by linarith, by intro h; linarith, key _ h0, key _ h1⟩

end FinChecks
