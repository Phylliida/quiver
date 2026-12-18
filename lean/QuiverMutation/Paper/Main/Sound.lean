import QuiverMutation.Paper.Main.Alg

/-!
# Paper Theorem 8.2, "yes answers are correct", for steps 1 and 3–6

`runCore_sound`: if steps 1 and 3–6 of Algorithm 8.1 answer yes on a quiver `B`, then `B` is
mutation-acyclic (every input; no connectedness needed). This is the first part of the proof of
Theorem 8.2: by step 4, `f_U = f`, so `ρ` is the largest real root of `f_U`, simple and `> 1`; `x` is a
left eigenvector of `c_U` for `ρ` (`xRow_eig`; the paper argues through the rank of `U + ρUᵀ`, here the
identity `(U + ρUᵀ) adj(U + ρUᵀ) = f_U(ρ) I = 0` suffices); so step 5 performed the sign test of
Definition 4.5 (`PassesSignTest`). In step 6, Proposition 5.4 gives a frame `(E, W⁻¹)` with
`E = WᵀUW`; by the check `E` is connected and `G_E` indefinite, and Proposition 4.6 applies.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n m : ℕ}

/-- `det(U + tUᵀ) = f_U(t)`. -/
lemma det_pen (U : Mat n) (t : ℝ) : (pen U t).det = (realP (fU U)).eval t := by
  rw [realP, eval_map, ← algebraMap_int_eq, ← aeval_def, aeval_fU]
  rfl

/-- The check of step 4 identifies `f_U` with `f`. -/
lemma fU_eq_of_det {U : Mat n} {F : ℤ[X]} (h : ∀ t : ℝ, (pen U t).det = (realP F).eval t) : fU U = F := by
  have hR : realP (fU U) = realP F := Polynomial.funext fun t => by rw [← det_pen, h]
  exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective hR

/-- **`x` is a left eigenvector of `c_U` for every root `ρ` of `f_U`** (proof of Theorem 8.2): with
`A = adj(U + ρUᵀ)` and `v = (AU)e₁`, `x = -vᵀU`, and `(U + ρUᵀ)v = f_U(ρ)Ue₁ = 0`. -/
lemma xRow_eig {U : Mat (m + 1)} (hU : IsUnitri U) {ρ : ℝ} (hρ : (realP (fU U)).IsRoot ρ) :
    xRow U ρ ᵥ* toReal (cU U) = ρ • xRow U ρ := by
  set U' := toReal U
  set P := pen U ρ
  set A := adjugate P
  set v : Fin (m + 1) → ℝ := fun k => (A * U') k 0 with hv
  have hx : xRow U ρ = -(v ᵥ* U') := by
    ext i
    simp only [xRow, KU, Pi.neg_apply, vecMul, dotProduct, hv]
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_assoc, Matrix.mul_apply]
    simp [Matrix.transpose_apply, mul_comm, U']
    rfl
  have hdet : P.det = 0 := by rw [det_pen]; exact hρ
  have hPv : P *ᵥ v = 0 := by
    ext r
    have : (P * A * U') r 0 = 0 := by
      rw [Matrix.mul_adjugate, hdet, zero_smul, Matrix.zero_mul]; rfl
    rw [Matrix.mul_assoc, Matrix.mul_apply] at this
    simpa [mulVec, dotProduct, hv] using this
  have hUc : U' * toReal (cU U) = -U'ᵀ := by
    rw [← toReal_mul, mul_cU hU, toReal_neg, toReal_transpose]
  -- `v (U'ᵀ + ρU') = 0`
  have hvP : v ᵥ* (U'ᵀ + ρ • U') = 0 := by
    have : (U'ᵀ + ρ • U') = Pᵀ := by
      simp only [P, pen, transpose_add, transpose_smul, transpose_transpose, U']
    rw [this, vecMul_transpose, hPv]
  rw [hx, neg_vecMul, vecMul_vecMul, hUc, vecMul_neg, neg_neg, smul_neg]
  rw [vecMul_add, vecMul_smul] at hvP
  linear_combination hvP

/-- `companion (Eᵀ - E) = E` for an upper unitriangular `E`. -/
lemma companion_transpose_sub_self {E : Mat n} (hE : IsUnitri E) : companion (Eᵀ - E) = E := by
  ext a b
  simp only [companion, sub_apply, transpose_apply]
  split_ifs with h1 h2
  · subst h1; rw [hE.diag]
  · rw [hE.lower b a h2]; ring
  · rw [hE.lower a b (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))]

/-- **A Paper frame gives a library frame.** If `(E, L)` is a frame for `U` (Definition 2.5), then
`Q = Eᵀ - E` is skew-symmetric and upper labelled, `companion Q = E`, and `L` is a frame of `U` with
target `Q` in the sense of `Frames.IsFrame`. -/
lemma frames_of_isFrame {U E L : Mat n} (h : IsFrame U E L) :
    IsSkew (Eᵀ - E) ∧ UpperLabelled (Eᵀ - E) ∧ companion (Eᵀ - E) = E ∧ Frames.IsFrame U (Eᵀ - E) L := by
  obtain ⟨⟨hEu, hEo⟩, hU, hR⟩ := h
  have hsk : IsSkew (Eᵀ - E) := fun i j => by simp only [sub_apply, transpose_apply]; ring
  have hup : UpperLabelled (Eᵀ - E) := fun i j hij => by
    simp only [sub_apply, transpose_apply, hEu.lower j i hij]; linarith [hEo i j hij]
  have hc := companion_transpose_sub_self hEu
  refine ⟨hsk, hup, hc, ?_, fun k => ?_⟩
  · rw [hc, hU]
  · rw [cartan_eq_companion_add hsk hup, hc, ← col_eq_mulVec]; exact hR k

/-- **Theorem 8.2, yes answers are correct (steps 1 and 3–6).** -/
theorem runCore_sound {C : Choices} {B : Mat (m + 1)} (hB : IsSkew B) (h : runCore C B = true) :
    MutationAcyclic B := by
  obtain ⟨F, ρ, c, hF, hρ, h1, hmult, -, -, -, hdet, ⟨hK, hx0, η, hη, hst⟩, j, -, -, hw0, W, hW, hconn,
    hind⟩ := runCore_eq_true.1 h
  set o := ordOf C B ρ c
  set U := companionAt B o
  have hU : IsUnitri U := companionAt_isUnitri B o
  have hfU : fU U = F := fU_eq_of_det hdet
  have hPR : PerronRoot U ρ := by rw [PerronRoot, hfU]; exact ⟨hρ, h1, hmult⟩
  -- step 5 performed the sign test
  have hxne : xRow U ρ ≠ 0 := fun e => hx0 0 (by rw [e]; rfl)
  have hpass : PassesSignTest U :=
    ⟨ρ, hPR, xRow U ρ, hxne, xRow_eig hU (hfU ▸ hρ.1), hx0, η, hη, hst⟩
  -- step 6: Proposition 5.4
  obtain ⟨-, hfr⟩ := prop_5_4 hU hw0 hW
  obtain ⟨hsk, hup, hc, hfr'⟩ := frames_of_isFrame hfr
  set V := Wᵀ * U * W
  have hstand : Standing (Vᵀ - V) := ⟨hsk, hup, hconn, by rw [hc]; exact hind⟩
  exact prop_4_6 hB hpass hstand hfr'

end QuiverMutation.Paper
