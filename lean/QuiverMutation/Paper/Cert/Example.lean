import QuiverMutation.Paper.Cert.Intro
import QuiverMutation.Paper.Cert.Certificate

/-!
# Paper §2.2: Example 2.8 (for every `m ≥ 0`, in particular every `m ≥ 1`)

`L = W_m⁻¹` is a frame for `U_m` with column signs `+, -, +`, violating both clauses of (2.5);
`Φ = c_E`; `-ΦL` is a frame with signs `+, +, -` satisfying (2.5); so `Q_m` is mutation-acyclic.

Real roots: `(j+1, j, 0)` and `(j, j+1, 0)` are real roots of `E` (induction, `s_1`, `s_2`), and
`r_m = (m+1, m, 2m) = s_3 s_2 s_1 (m+3, m+2, 0)`; the columns of `L` are `e_3`, `-r_{m+1}`, `r_m`.
-/

namespace QuiverMutation.Paper

open Matrix

/-- `Φ = c_E` for `E = E3`. -/
def Phi3 : Mat 3 := !![3, 6, -4; 2, 3, -2; 0, 2, -1]

lemma E3_isEuler : IsEuler E3 := sec_1_2_E.2.2

lemma cox_E3 : cox E3 = Phi3 := by
  have hU := E3_isEuler.1
  have h : E3 * Phi3 = -E3ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E3, Phi3, Matrix.mul_apply, Fin.sum_univ_three]
  calc cox E3 = E3⁻¹ * (E3 * cox E3) := by
        rw [← Matrix.mul_assoc, inv_mul_self_of_unitri hU, Matrix.one_mul]
    _ = E3⁻¹ * (E3 * Phi3) := by rw [mul_cox hU, h]
    _ = Phi3 := by rw [← Matrix.mul_assoc, inv_mul_self_of_unitri hU, Matrix.one_mul]

/-- `G_E = E + Eᵀ`. -/
private abbrev S3 : Mat 3 := E3 + E3ᵀ

private lemma refl_apply (i : Fin 3) (v : Vec 3) :
    reflMat S3 (simple i) *ᵥ v = v - (S3 *ᵥ v) i • simple i := by
  rw [reflMat_mulVec, bil_simple_left]

private lemma root_ab : ∀ j : ℕ, IsRealRoot S3 ![(j : ℤ) + 1, j, 0] ∧ IsRealRoot S3 ![(j : ℤ), j + 1, 0]
  | 0 => by
    refine ⟨?_, ?_⟩
    · have : ![((0 : ℕ) : ℤ) + 1, ((0 : ℕ) : ℤ), 0] = simple 0 := by
        ext i; fin_cases i <;> simp [simple]
      rw [this]; exact .simple 0
    · have : ![((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ) + 1, 0] = simple 1 := by
        ext i; fin_cases i <;> simp [simple]
      rw [this]; exact .simple 1
  | j + 1 => by
    obtain ⟨ha, hb⟩ := root_ab j
    refine ⟨?_, ?_⟩
    · have : ![((j + 1 : ℕ) : ℤ) + 1, ((j + 1 : ℕ) : ℤ), 0] = reflMat S3 (simple 0) *ᵥ ![(j : ℤ), j + 1, 0] := by
        rw [refl_apply]
        ext i; fin_cases i <;> simp [S3, E3, simple, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      rw [this]; exact .reflect 0 hb
    · have : ![((j + 1 : ℕ) : ℤ), ((j + 1 : ℕ) : ℤ) + 1, 0] = reflMat S3 (simple 1) *ᵥ ![(j : ℤ) + 1, j, 0] := by
        rw [refl_apply]
        ext i; fin_cases i <;> simp [S3, E3, simple, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      rw [this]; exact .reflect 1 ha

/-- `r_m = (m+1, m, 2m)` is a real root of `E` for every `m ≥ 0`. -/
lemma root_r (m : ℕ) : IsRealRoot S3 ![(m : ℤ) + 1, m, 2 * m] := by
  have h := (root_ab (m + 2)).1
  have e1 : reflMat S3 (simple 0) *ᵥ ![((m + 2 : ℕ) : ℤ) + 1, ((m + 2 : ℕ) : ℤ), 0] =
      ![(m : ℤ) + 1, m + 2, 0] := by
    rw [refl_apply]
    ext i; fin_cases i <;> simp [S3, E3, simple, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have e2 : reflMat S3 (simple 1) *ᵥ ![(m : ℤ) + 1, m + 2, 0] = ![(m : ℤ) + 1, m, 0] := by
    rw [refl_apply]
    ext i; fin_cases i <;> simp [S3, E3, simple, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have e3 : reflMat S3 (simple 2) *ᵥ ![(m : ℤ) + 1, m, 0] = ![(m : ℤ) + 1, m, 2 * m] := by
    rw [refl_apply]
    ext i; fin_cases i <;> simp [S3, E3, simple, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have := IsRealRoot.reflect 2 (IsRealRoot.reflect 1 (IsRealRoot.reflect 0 h))
  rwa [e1, e2, e3] at this

lemma Lm_col (m : ℤ) : col (Lm m) 0 = ![0, 0, 1] ∧ col (Lm m) 1 = -![m + 2, m + 1, 2 * m + 2] ∧
    col (Lm m) 2 = ![m + 1, m, 2 * m] := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [col, Lm]) <;> ring

/-- The frame `(E, L)` of Example 2.8, for `m ≥ 0`. -/
lemma Lm_frame (m : ℕ) : IsFrame (Um m) E3 (Lm m) := by
  refine ⟨E3_isEuler, ?_, fun i => ?_⟩
  · have h := sec_1_2_eq_1_2 m
    rw [Lm_eq_inv]
    have hW : IsUnit (Wm m).det := by rw [sec_1_2_eq_1_3]; exact isUnit_one
    have hWL : Wm m * (Wm m)⁻¹ = 1 := mul_nonsing_inv _ hW
    have : ((Wm m)⁻¹)ᵀ * (Wm m)ᵀ = 1 := by rw [← transpose_mul, hWL, transpose_one]
    rw [← h]
    calc Um m = (((Wm m)⁻¹)ᵀ * (Wm m)ᵀ) * Um m * (Wm m * (Wm m)⁻¹) := by
          rw [this, hWL, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  · obtain ⟨h0, h1, h2⟩ := Lm_col m
    fin_cases i
    · show IsRealRoot S3 (col (Lm m) 0)
      rw [h0]
      have : (![0, 0, 1] : Vec 3) = simple 2 := by ext i; fin_cases i <;> simp [simple]
      rw [this]; exact .simple 2
    · show IsRealRoot S3 (col (Lm m) 1)
      rw [h1]
      have := root_r (m + 1)
      have e : ![((m + 1 : ℕ) : ℤ) + 1, ((m + 1 : ℕ) : ℤ), 2 * ((m + 1 : ℕ) : ℤ)] =
          ![(m : ℤ) + 2, m + 1, 2 * m + 2] := by
        ext i; fin_cases i <;> simp <;> ring
      rw [e] at this
      exact this.neg E3_isEuler.cartanLike
    · show IsRealRoot S3 (col (Lm m) 2)
      rw [h2]; exact root_r m

/-- `-ΦL`. -/
def Lm' (m : ℤ) : Mat 3 := !![4, m + 4, -m - 3; 2, m + 3, -m - 2; 1, 0, 0]

lemma Lm'_eq (m : ℤ) : Lm' m = (-1 : ℤ) • (coxPow E3_isEuler.1 1 * Lm m) := by
  rw [coxPow_one_eq, cox_E3]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Lm', Lm, Phi3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma companionAt_one {n : ℕ} (B : Mat n) : companionAt B 1 = companion B := by
  simp [companionAt, relabel]

/-- A quiver mutation equivalent (up to relabelling) to an acyclic quiver is mutation-acyclic. -/
lemma mutationAcyclic_of_mutEquiv {n : ℕ} {B B0 : Mat n} (h : MutEquiv B B0) (h0 : IsAcyclic B0) :
    MutationAcyclic B := by
  obtain ⟨ks, π, hks⟩ := h
  exact ⟨ks, by rw [hks, isAcyclic_relabel_iff]; exact h0⟩

/-- **Example 2.8** (`ex:frame`), for every `m ≥ 1`. With `E` the companion of `1 --2--> 2 --2--> 3`:
`L = W_m⁻¹` is a frame for `U_m` with column signs `+, -, +`; these violate both clauses of (2.5)
(`U₁₃ = 2m > 0` for a pair of positive columns, `U₂₃ = -2 ≠ 0` for a negative column followed by a positive
one); the Coxeter transformation of `E` is `Φ = Phi3`; `-ΦL` is another frame, with signs `+, +, -`, which
satisfies (2.5); so Proposition 2.6 confirms that `Q_m` is mutation-acyclic. -/
theorem ex_2_8 (m : ℕ) (hm : 1 ≤ m) :
    Lm m = (Wm m)⁻¹ ∧ IsFrame (Um m) E3 (Lm m) ∧
    (Nonneg (col (Lm m) 0) ∧ Nonpos (col (Lm m) 1) ∧ Nonneg (col (Lm m) 2)) ∧
    (SameSign (col (Lm m) 0) (col (Lm m) 2) ∧ Um m 0 2 = 2 * m ∧ 0 < Um m 0 2) ∧
    (Nonpos (col (Lm m) 1) ∧ Nonneg (col (Lm m) 2) ∧ Um m 1 2 = -2) ∧
    ¬ SignCond (Um m) (Lm m) ∧
    cox E3 = Phi3 ∧ Lm' m = -(cox E3 * Lm m) ∧ IsFrame (Um m) E3 (Lm' m) ∧
    (Nonneg (col (Lm' m) 0) ∧ Nonneg (col (Lm' m) 1) ∧ Nonpos (col (Lm' m) 2)) ∧
    SignCond (Um m) (Lm' m) ∧
    MutEquiv (Qm m) (E3ᵀ - E3) ∧ MutationAcyclic (Qm m) := by
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨h0, h1, h2⟩ := Lm_col m
  have p0 : Nonneg (col (Lm m) 0) := by rw [h0]; intro i; fin_cases i <;> simp
  have p1 : Nonpos (col (Lm m) 1) := by rw [h1]; intro i; fin_cases i <;> simp <;> omega
  have p2 : Nonneg (col (Lm m) 2) := by rw [h2]; intro i; fin_cases i <;> simp <;> omega
  have hcolL' : col (Lm' m) 0 = ![4, 2, 1] ∧ col (Lm' m) 1 = ![(m : ℤ) + 4, m + 3, 0] ∧
      col (Lm' m) 2 = ![-(m : ℤ) - 3, -m - 2, 0] := by
    refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [col, Lm'])
  obtain ⟨g0, g1, g2⟩ := hcolL'
  have q0 : Nonneg (col (Lm' m) 0) := by rw [g0]; intro i; fin_cases i <;> simp
  have q1 : Nonneg (col (Lm' m) 1) := by rw [g1]; intro i; fin_cases i <;> simp <;> omega
  have q2 : Nonpos (col (Lm' m) 2) := by rw [g2]; intro i; fin_cases i <;> simp <;> omega
  have nq0 : ¬ Nonpos (col (Lm' m) 0) := fun h => by have := h 0; rw [g0] at this; simp at this
  have nq1 : ¬ Nonpos (col (Lm' m) 1) := fun h => by have := h 0; rw [g1] at this; simp at this; omega
  have nq2 : ¬ Nonneg (col (Lm' m) 2) := fun h => by have := h 0; rw [g2] at this; simp at this; omega
  have hfr : IsFrame (Um m) E3 (Lm' m) := by
    rw [Lm'_eq]; exact frame_coxPow (Lm_frame m) 1 (Or.inr rfl)
  have hsc : SignCond (Um m) (Lm' m) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij
    · refine ⟨fun _ => by simp [Um]; omega, fun h => absurd h.1 nq0⟩
    · refine ⟨fun h => ?_, fun h => absurd h.1 nq0⟩
      rcases h with h | h
      · exact absurd h.2 nq2
      · exact absurd h.1 nq0
    · refine ⟨fun h => ?_, fun h => absurd h.1 nq1⟩
      rcases h with h | h
      · exact absurd h.2 nq2
      · exact absurd h.1 nq1
  have hme : MutEquiv (Qm m) (E3ᵀ - E3) :=
    (prop_2_6 (Qm_skew m) E3_isEuler).2 ⟨1, Lm' m, by
      rw [companionAt_one, (sec_1_2_companion m).1]; exact ⟨hfr, hsc⟩⟩
  refine ⟨Lm_eq_inv m, Lm_frame m, ⟨p0, p1, p2⟩, ⟨Or.inl ⟨p0, p2⟩, by simp [Um], by simp [Um]; omega⟩,
    ⟨p1, p2, by simp [Um]⟩, ?_, cox_E3, ?_, hfr, ⟨q0, q1, q2⟩, hsc, hme, ?_⟩
  · intro h
    have := (h 0 2 (by decide)).1 (Or.inl ⟨p0, p2⟩)
    simp [Um] at this; omega
  · rw [Lm'_eq, coxPow_one_eq, neg_one_smul]
  · refine mutationAcyclic_of_mutEquiv hme ?_
    rw [sec_1_2_E.2.1]
    exact UpperLabelled.isAcyclic (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [A3, Fin.lt_def])

end QuiverMutation.Paper
