import QuiverMutation.Laurent.Rings

/-!
# The extended exchange matrix has an integer left inverse (Laurent phenomenon, part 3)

For a seed `s = (B; C)` (a `2n × n` extended exchange matrix), `HasLeftInv s` says that there are
integer matrices `L₁, L₂` with `L₁ B + L₂ C = 1`. It holds at the initial seed `(B⁰; I)` and is
preserved by mutation (`HasLeftInv.mutate`), because mutation at `k` factors as

  `B̃' = Ẽ B̃ F`,   `Ẽ = [[E₁₁, 0], [E₂₁, 1]]`,   `Ẽ² = 1`,   `F² = 1`

(the sign choice `ε = +` in [BFZ, (3.2)]; `B_kk = 0`). Its rows give additive functionals `λ_i` on
`ℤ^{2n}` with `λ_i(b̃_j) = δ_ij` (`exists_lam`), which make the exchange binomials prime
(`Eval.lean`) and separate distinct columns.

[BFZ] A. Berenstein, S. Fomin, A. Zelevinsky, *Cluster algebras III*, Duke Math. J. 126 (2005),
arXiv:math/0305434, Lemma 3.2.
-/

namespace QuiverMutation.Laurent

open QuiverMutation Matrix

variable {n : ℕ}

/-- The extended exchange matrix `(B; C)` of `s` has an integer left inverse. -/
def HasLeftInv (s : Seed n) : Prop := ∃ L1 L2 : Mat n, L1 * s.B + L2 * s.C = 1

section Factor

variable (s : Seed n) (k : Fin n)

/-- `u_r = [−b_rk]₊` (`r ≠ k`), `u_k = −2`. -/
def uv : Fin n → ℤ := fun r => if r = k then -2 else pos (-s.B r k)

/-- `v_t = [b_kt]₊` (`t ≠ k`), `v_k = −2`. -/
def vv : Fin n → ℤ := fun t => if t = k then -2 else pos (s.B k t)

/-- `w_r = [−c_rk]₊`. -/
def wv : Fin n → ℤ := fun r => pos (-s.C r k)

/-- `E₁₁ = 1 + u e_kᵀ`. -/
def E11 : Mat n := 1 + vecMulVec (uv s k) (Pi.single k 1)

/-- `E₂₁ = w e_kᵀ`. -/
def E21 : Mat n := vecMulVec (wv s k) (Pi.single k 1)

/-- `F = 1 + e_k vᵀ`. -/
def F1 : Mat n := 1 + vecMulVec (Pi.single k 1) (vv s k)

lemma E11_sq : E11 s k * E11 s k = 1 := by
  ext r t
  simp only [E11, add_mul, mul_add, one_mul, mul_one, vecMulVec_mul_vecMulVec, single_dotProduct]
  simp [vecMulVec_apply, uv, Pi.single_apply]
  split_ifs <;> ring

lemma F1_sq : F1 s k * F1 s k = 1 := by
  ext r t
  simp only [F1, add_mul, mul_add, one_mul, mul_one, vecMulVec_mul_vecMulVec, dotProduct_single]
  simp [vecMulVec_apply, vv, Pi.single_apply]
  split_ifs <;> ring

lemma E21_E11 : E21 s k * E11 s k + E21 s k = 0 := by
  ext r t
  simp only [E11, E21, mul_add, mul_one, vecMulVec_mul_vecMulVec, single_dotProduct]
  simp [vecMulVec_apply, uv, Pi.single_apply]
  split_ifs <;> ring

/-- `[b_rk]₊[b_kt]₊ − [−b_rk]₊[−b_kt]₊ = [−b_rk]₊ b_kt + b_rk [b_kt]₊`. -/
lemma pos_identity (p q : ℤ) : pos p * pos q - pos (-p) * pos (-q) = pos (-p) * q + p * pos q := by
  unfold pos
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq <;>
    simp [hp, hq]

variable {s k}

lemma mutate_B_eq (hk : s.B k k = 0) : (s.mutate k).B = E11 s k * s.B * F1 s k := by
  ext r t
  simp only [E11, F1, add_mul, mul_add, one_mul, mul_one, vecMulVec_mul, mul_vecMulVec,
    single_vecMul, Matrix.add_apply, vecMulVec_apply]
  simp only [Seed.mutate, mutate, uv, vv, mulVec, dotProduct, Pi.single_apply, Matrix.row,
    Pi.smul_apply, smul_eq_mul]
  by_cases hr : r = k <;> by_cases ht : t = k
  · subst hr ht; simp [hk, vecMulVec_apply]
  · subst hr; simp [ht, hk, vecMulVec_apply]; ring
  · subst ht; simp [hr, hk, vecMulVec_apply]; ring
  · simp [hr, ht, hk, vecMulVec_apply]
    linarith [pos_identity (s.B r k) (s.B k t)]

lemma mutate_C_eq (hk : s.B k k = 0) :
    (s.mutate k).C = (E21 s k * s.B + s.C) * F1 s k := by
  ext r t
  simp only [E21, F1, add_mul, mul_add, mul_one, vecMulVec_mul, mul_vecMulVec,
    single_vecMul, Matrix.add_apply, vecMulVec_apply]
  simp only [Seed.mutate, wv, vv, mulVec, dotProduct, Pi.single_apply, Matrix.row,
    Pi.smul_apply, smul_eq_mul]
  by_cases ht : t = k
  · subst ht; simp [hk, vecMulVec_apply]; ring
  · simp [ht, hk, vecMulVec_apply]
    linarith [pos_identity (s.C r k) (s.B k t)]

/-- **Mutation preserves the existence of an integer left inverse.** -/
theorem HasLeftInv.mutate (hk : s.B k k = 0) (h : HasLeftInv s) : HasLeftInv (s.mutate k) := by
  obtain ⟨L1, L2, hL⟩ := h
  refine ⟨F1 s k * (L1 * E11 s k + L2 * E21 s k), F1 s k * L2, ?_⟩
  rw [mutate_B_eq hk, mutate_C_eq hk]
  have e : F1 s k * (L1 * E11 s k + L2 * E21 s k) * (E11 s k * s.B * F1 s k) +
      F1 s k * L2 * ((E21 s k * s.B + s.C) * F1 s k) =
      F1 s k * (L1 * (E11 s k * E11 s k) * s.B + L2 * ((E21 s k * E11 s k + E21 s k) * s.B) +
        (L2 * s.C)) * F1 s k := by
    noncomm_ring
  rw [e, E11_sq, E21_E11, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_one, hL,
    Matrix.mul_one, F1_sq]

end Factor

lemma hasLeftInv_init (B0 : Mat n) : HasLeftInv (⟨B0, 1⟩ : Seed n) :=
  ⟨0, 1, by simp⟩

lemma seedOf_append_singleton (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    seedOf B0 (ks ++ [k]) = (seedOf B0 ks).mutate k := by
  simp [seedOf, List.foldl_append]

/-- Every seed of the principal-coefficient pattern at a skew-symmetric `B⁰` has an extended
exchange matrix with an integer left inverse. -/
theorem hasLeftInv_seedOf {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) :
    HasLeftInv (seedOf B0 ks) := by
  induction ks using List.reverseRecOn with
  | nil => exact hasLeftInv_init B0
  | append_singleton ks k ih =>
    rw [seedOf_append_singleton]
    refine ih.mutate ?_
    rw [seedOf_B]
    exact FK.diag_zero_of_isSkew (mutateSeq_isSkew ks hB0) k

/-- The functional `(a, h) ↦ p ⬝ a + q ⬝ h`. -/
def linF (p q : Fin n → ℤ) : LExp n →+ ℤ where
  toFun e := p ⬝ᵥ e.1 + q ⬝ᵥ e.2
  map_zero' := by simp
  map_add' a b := by simp [dotProduct_add]; ring

/-- The rows of a left inverse give functionals with `λ_i(b̃_j) = δ_ij`. -/
theorem exists_lam {s : Seed n} (h : HasLeftInv s) :
    ∃ lam : Fin n → (LExp n →+ ℤ), ∀ i j, lam i (col s j) = if i = j then 1 else 0 := by
  obtain ⟨L1, L2, hL⟩ := h
  refine ⟨fun i => linF (L1 i) (L2 i), fun i j => ?_⟩
  have := congrFun (congrFun hL i) j
  simp only [Matrix.add_apply, mul_apply, one_apply] at this
  simpa [linF, col, dotProduct] using this

end QuiverMutation.Laurent
