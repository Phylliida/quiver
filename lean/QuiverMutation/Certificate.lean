import QuiverMutation.NZ

/-!
# Certificates of mutation-acyclicity

Writeup §4 (Theorem A), in a direct form. A certificate for `B` consists of an upper labelled
acyclic quiver `B⁰`, `n` vectors `r a`, listed positives first, and a labelling `σ`. It is valid if
the `r a` satisfy the three conditions of Speyer–Thomas for `B⁰`, and if the exchange matrix that
the `c`-vector formula predicts is `B`, relabelled by `σ`. Validity implies that `B` is mutation
equivalent to `B⁰`, using `speyerThomas` and the formula `B^t = C_tᵀ B⁰ C_t` (`NZ.lean`).

The algorithmic Theorem A (a basis obtained by descent moves, a triangular Gram matrix and the
coordinates of `c^m e_k`) produces such a certificate: see `TheoremA.lean`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- A candidate certificate that a quiver is mutation-acyclic. -/
structure Certificate (n : ℕ) where
  /-- The acyclic quiver, upper labelled. -/
  B0 : Mat n
  /-- The candidate `c`-vectors, positive ones first. -/
  r : Fin n → Vec n
  /-- `r a` is the `c`-vector at vertex `σ a` of `B`. -/
  σ : Equiv.Perm (Fin n)

/-- Validity of a certificate for `B`. -/
structure Certificate.Valid (c : Certificate n) (B : Mat n) : Prop where
  skew : IsSkew c.B0
  upper : UpperLabelled c.B0
  /-- Speyer–Thomas (1): real roots. -/
  roots : ∀ a, IsRealRoot (cartan c.B0) (c.r a)
  /-- Speyer–Thomas (2): same-sign pairs are obtuse. -/
  obtuse : ∀ a b, a ≠ b → SameSign (c.r a) (c.r b) → bil (cartan c.B0) (c.r a) (c.r b) ≤ 0
  /-- Speyer–Thomas (3), first half: no negative vector before a positive one. -/
  posFirst : ∀ a b, a < b → ¬ (Nonpos (c.r a) ∧ Nonneg (c.r b))
  /-- Speyer–Thomas (3), second half: the reflections multiply to the Coxeter element. -/
  coxeter : reflProd (cartan c.B0) c.r = coxeter c.B0
  /-- The predicted exchange matrix `Cᵀ B⁰ C` is `B`, relabelled. -/
  exchange : ∀ a b, B (c.σ a) (c.σ b) = c.r a ⬝ᵥ (c.B0 *ᵥ c.r b)

lemma transpose_mul_mul_apply (C B0 : Mat n) (i j : Fin n) :
    (Cᵀ * B0 * C) i j = (fun k => C k i) ⬝ᵥ (B0 *ᵥ fun l => C l j) := by
  simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

/-- **Theorem A (direct form).** A valid certificate exhibits `B`, up to relabelling, as the
exchange matrix of a seed of the cluster pattern of `B⁰`. -/
theorem Certificate.Valid.exists_seed {c : Certificate n} {B : Mat n} (h : c.Valid B) :
    ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), mutateSeq ks c.B0 = relabel π B := by
  obtain ⟨ks, ℓ, hℓ⟩ := (speyerThomas c.B0 h.skew h.upper c.r).2
    ⟨h.roots, h.obtuse, 1, by simpa using h.posFirst, by simpa using h.coxeter⟩
  have hNZ := exchange_eq_cT_mul_mul_c c.B0 h.skew h.upper ks
  refine ⟨ks, ℓ.symm.trans c.σ, ?_⟩
  ext i j
  have hi := hℓ (ℓ.symm i)
  have hj := hℓ (ℓ.symm j)
  simp only [Equiv.apply_symm_apply] at hi hj
  rw [← seedOf_B, hNZ, transpose_mul_mul_apply, relabel_apply]
  simp only [Equiv.trans_apply]
  rw [h.exchange, ← hi, ← hj]
  rfl

/-- `exists_seed`, recording that the `C`-matrix of the seed consists of the rows of the
certificate. -/
theorem Certificate.Valid.exists_seed_C {c : Certificate n} {B : Mat n} (h : c.Valid B) :
    ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), mutateSeq ks c.B0 = relabel π B ∧
      ∀ i j, ∃ a, (seedOf c.B0 ks).C i j = c.r a i := by
  obtain ⟨ks, ℓ, hℓ⟩ := (speyerThomas c.B0 h.skew h.upper c.r).2
    ⟨h.roots, h.obtuse, 1, by simpa using h.posFirst, by simpa using h.coxeter⟩
  have hNZ := exchange_eq_cT_mul_mul_c c.B0 h.skew h.upper ks
  refine ⟨ks, ℓ.symm.trans c.σ, ?_, fun i j => ⟨ℓ.symm j, ?_⟩⟩
  · ext i j
    have hi := hℓ (ℓ.symm i)
    have hj := hℓ (ℓ.symm j)
    simp only [Equiv.apply_symm_apply] at hi hj
    rw [← seedOf_B, hNZ, transpose_mul_mul_apply, relabel_apply]
    simp only [Equiv.trans_apply]
    rw [h.exchange, ← hi, ← hj]
    rfl
  · have := hℓ (ℓ.symm j)
    simp only [Equiv.apply_symm_apply] at this
    rw [← this]; rfl

/-- **Theorem A (direct form), corollary.** A quiver with a valid certificate is
mutation-acyclic. -/
theorem Certificate.Valid.mutationAcyclic {c : Certificate n} {B : Mat n} (h : c.Valid B) :
    MutationAcyclic B := by
  obtain ⟨ks, π, hks⟩ := h.exists_seed
  exact mutationAcyclic_of_mutateSeq h.upper.isAcyclic ks π hks

end QuiverMutation
