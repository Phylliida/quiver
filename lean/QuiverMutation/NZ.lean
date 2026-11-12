import QuiverMutation.Axioms.Literature

/-!
# Exchange matrices from `c`-vectors

Writeup Theorem 2.2(b): `B^t = C_tᵀ B⁰ C_t`. We derive it from sign-coherence of `c`-vectors, by
the argument of Nakanishi–Zelevinsky. Sign-coherence holds because `c`-vectors are real roots (the
"only if" half of `speyerThomas`) and real roots are positive or negative
(`realRoot_nonneg_or_nonpos`).

The induction step: if column `k` of `C` has sign `s = ±1`, then, with `F = 1 + E` where `E` is
zero outside row `k`, `E k k = -2` and `E k j = [s b_kj]₊` for `j ≠ k`,
* `μ_k(B) = Fᵀ B F` (`mutate_eq_transpose_mul_mul`), and
* the mutated `C`-matrix is `C F` (`mutate_C_eq_mul`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The row-`k` perturbation `E` (see the module docstring). -/
def rowE (s : ℤ) (k : Fin n) (B : Mat n) : Mat n := fun a j =>
  if a = k then (if j = k then -2 else pos (s * B k j)) else 0

lemma transpose_rowE_mul_apply (s : ℤ) (k : Fin n) (B M : Mat n) (i j : Fin n) :
    ((rowE s k B)ᵀ * M) i j = rowE s k B k i * M k j := by
  rw [mul_apply, Finset.sum_eq_single k]
  · rfl
  · intro a _ ha; simp [rowE, ha]
  · simp

lemma mul_rowE_apply (s : ℤ) (k : Fin n) (B M : Mat n) (i j : Fin n) :
    (M * rowE s k B) i j = M i k * rowE s k B k j := by
  rw [mul_apply, Finset.sum_eq_single k]
  · intro a _ ha; simp [rowE, ha]
  · simp

lemma pos_identity (s x y : ℤ) (hs : s = 1 ∨ s = -1) :
    x * pos (s * y) + pos (-(s * x)) * y = pos x * pos y - pos (-x) * pos (-y) := by
  unfold pos
  rcases hs with rfl | rfl <;>
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
  simp [hx, hy]

/-- `μ_k(B) = Fᵀ B F` for skew `B`. -/
lemma mutate_eq_transpose_mul_mul {B : Mat n} (hB : IsSkew B) (k : Fin n) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    mutate k B = (1 + rowE s k B)ᵀ * B * (1 + rowE s k B) := by
  have hkk : B k k = 0 := by have := hB k k; omega
  have expand : (1 + rowE s k B)ᵀ * B * (1 + rowE s k B) =
      B + (rowE s k B)ᵀ * B + B * rowE s k B + (rowE s k B)ᵀ * B * rowE s k B := by
    simp only [transpose_add, transpose_one, add_mul, mul_add, one_mul, mul_one]
    abel
  rw [expand]
  ext i j
  simp only [add_apply, transpose_rowE_mul_apply, mul_rowE_apply, mul_assoc]
  rw [hkk]
  simp only [rowE, if_true, mul_zero, zero_mul, add_zero, mutate]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; simp [hkk]
  · subst hi; simp [hj, hkk]; ring
  · subst hj; simp [hi, hkk]; ring
  · have h1 : ¬ (i = k ∨ j = k) := by tauto
    rw [if_neg h1, if_neg hi, if_neg hj, hB i k, mul_neg]
    linarith [pos_identity s (B i k) (B k j) hs]

/-- If column `k` of `C` has sign `s`, the mutated `C`-matrix is `C F`. -/
lemma mutate_C_eq_mul (t : Seed n) (k : Fin n) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsign : ∀ i, 0 ≤ s * t.C i k) :
    (t.mutate k).C = t.C * (1 + rowE s k t.B) := by
  ext i j
  simp only [Seed.mutate, mul_add, mul_one, add_apply, mul_rowE_apply, rowE, if_true]
  have h := hsign i
  by_cases hj : j = k
  · subst hj; simp; ring
  · rw [if_neg hj, if_neg hj]
    unfold pos
    rcases hs with rfl | rfl
    · have : 0 ≤ t.C i k := by simpa using h
      rw [max_eq_left this, max_eq_right (by linarith : -t.C i k ≤ 0)]; simp
    · have : t.C i k ≤ 0 := by simpa using h
      rw [max_eq_right this, max_eq_left (by linarith : 0 ≤ -t.C i k)]; simp

/-- Sign-coherence of `c`-vectors for an upper labelled acyclic initial quiver. -/
theorem cvec_signCoherent {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (a : Fin n) :
    Nonneg ((seedOf B0 ks).cvec a) ∨ Nonpos ((seedOf B0 ks).cvec a) := by
  have := (speyerThomas B0 hskew hup (seedOf B0 ks).cvec).1 ⟨ks, 1, fun _ => rfl⟩
  exact realRoot_nonneg_or_nonpos B0 hskew (this.1 a)

lemma seedOf_append_singleton (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    seedOf B0 (ks ++ [k]) = (seedOf B0 ks).mutate k := by
  simp [seedOf, List.foldl_append]

/-- **Writeup Theorem 2.2(b)**: `B^t = C_tᵀ B⁰ C_t`. -/
theorem exchange_eq_cT_mul_mul_c (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) :
    (seedOf B0 ks).B = (seedOf B0 ks).Cᵀ * B0 * (seedOf B0 ks).C := by
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton ks k ih =>
    set t := seedOf B0 ks
    have hBskew : IsSkew t.B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hskew
    obtain ⟨s, hs, hsign⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i, 0 ≤ s * t.C i k := by
      rcases cvec_signCoherent hskew hup ks k with h | h
      · exact ⟨1, Or.inl rfl, fun i => by simpa using h i⟩
      · exact ⟨-1, Or.inr rfl, fun i => by simpa using h i⟩
    rw [seedOf_append_singleton]
    change mutate k t.B = (t.mutate k).Cᵀ * B0 * (t.mutate k).C
    rw [mutate_eq_transpose_mul_mul hBskew k hs, mutate_C_eq_mul t k hs hsign, ih,
      transpose_mul]
    simp only [Matrix.mul_assoc]

end QuiverMutation
