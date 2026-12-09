import QuiverMutation.Skew.ST.MainS

/-!
# Mutation-acyclicity certificates for skew-symmetrizable matrices

The source weights `d0` refer to the upper-labelled seed `B0`. The input weights `d` refer to the
original vertex labelling of `B`. The diagonal of the Euler Gram matrix matches the lengths of
certified roots with their input vertices. The triangular Gram lemma gives the Coxeter product, and
Speyer–Thomas and the weighted exchange identity recover a mutation sequence.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew
open QuiverMutation.ST (colMat transpose_colMat_mul_mul_apply)

variable {n : ℕ}

/-- A candidate certificate for mutation-acyclicity. -/
structure CertificateS (n : ℕ) where
  /-- The upper-labelled exchange matrix. -/
  B0 : Mat n
  /-- The candidate `c`-vectors, positive vectors first. -/
  r : Fin n → Vec n
  /-- The candidate `r a` belongs to input vertex `σ a`. -/
  σ : Equiv.Perm (Fin n)

/-- Validity at source weights `d0` and input weights `d`. The Euler Gram matrix of `r` is upper
triangular with diagonal `d ∘ σ`. -/
structure CertificateS.Valid (c : CertificateS n) (d0 d : Fin n → ℤ) (B : Mat n) : Prop where
  symz : IsSymz d0 c.B0
  upper : UpperLabelled c.B0
  roots : ∀ a, IsRealRoot (cartan c.B0) (c.r a)
  obtuse : ∀ a b, a ≠ b → SameSign (c.r a) (c.r b) → bil (Skew.symz d0 c.B0) (c.r a) (c.r b) ≤ 0
  posFirst : ∀ a b, a < b → ¬ (Nonpos (c.r a) ∧ Nonneg (c.r b))
  gramLower : ∀ a b, b < a → bil (companionS d0 c.B0) (c.r a) (c.r b) = 0
  gramDiag : ∀ a, bil (companionS d0 c.B0) (c.r a) (c.r a) = d (c.σ a)
  /-- The entries of the input's weighted exchange matrix in the certificate order. -/
  exchange : ∀ a b, Om d B (c.σ a) (c.σ b) = bil (Om d0 c.B0) (c.r a) (c.r b)

variable {c : CertificateS n} {d0 d : Fin n → ℤ} {B : Mat n}

/-- Pairing with the transpose reverses the two arguments. -/
lemma bil_transposeS (G : Mat n) (x y : Vec n) : bil Gᵀ x y = bil G y x := by
  simp only [bil]
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

/-- The symmetric form is the sum of the two Euler pairings. -/
lemma bil_symz_addS {Q : Mat n} (h : IsSymz d0 Q) (hup : UpperLabelled Q) (x y : Vec n) :
    bil (symz d0 Q) x y = bil (companionS d0 Q) x y + bil (companionS d0 Q) y x := by
  rw [symz_eq_companionS_add h hup, ← bil_transposeS (companionS d0 Q) x y]
  simp only [bil, add_mulVec, dotProduct_add]

lemma CertificateS.Valid.rootLen_eq (h : c.Valid d0 d B) (a : Fin n) :
    rootLen d0 c.B0 (c.r a) = d (c.σ a) := by
  rw [rootLen, bil_symz_addS h.symz h.upper, h.gramDiag]
  omega

/-- Triangular Gram data furnish the reflection-product condition of Speyer–Thomas. -/
theorem CertificateS.Valid.coxeter (h : c.Valid d0 d B) :
    reflProdS d0 c.B0 c.r = QuiverMutation.coxeter c.B0 := by
  apply reflProdS_eq_coxeter_of_gram h.symz h.upper
  refine ⟨?_, ?_, fun a => (realRoot_rootLen_pos h.symz (h.roots a)).ne', ?_⟩
  · intro a b hba
    rw [transpose_colMat_mul_mul_apply]
    exact h.gramLower a b hba
  · intro a
    rw [transpose_colMat_mul_mul_apply, h.rootLen_eq]
    exact h.gramDiag a
  · intro a j
    rw [vecMul_symz_apply]
    exact realRoot_rootLen_dvd h.symz (h.roots a) (simple j)

/-- The direct form of Theorem A with the certified `c`-vectors recorded in their original order.
The permutation `ℓ` places these vectors in the seed and `ℓ.symm.trans c.σ` relabels the input. -/
theorem CertificateS.Valid.exists_seed_C (h : c.Valid d0 d B) :
    ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)),
      mutateSeq ks c.B0 = relabel (ℓ.symm.trans c.σ) B ∧
        ∀ a, (seedOf c.B0 ks).cvec (ℓ a) = c.r a := by
  obtain ⟨ks, ℓ, hr⟩ := (speyerThomasS d0 c.B0 h.symz h.upper c.r).2
    ⟨h.roots, h.obtuse, 1, by simpa using h.posFirst, by simpa using h.coxeter⟩
  have hd (a : Fin n) : d0 (ℓ a) = d (c.σ a) := by
    rw [← rootLen_cvec h.symz h.upper ks (ℓ a), hr a, h.rootLen_eq]
  have hentry (a b : Fin n) : (seedOf c.B0 ks).B (ℓ a) (ℓ b) = B (c.σ a) (c.σ b) := by
    apply mul_left_cancel₀ (h.symz.pos (ℓ a)).ne'
    rw [om_seed_apply h.symz ks, hr a, hr b, ← h.exchange a b, Om_apply, hd]
  refine ⟨ks, ℓ, ?_, hr⟩
  ext i j
  simpa only [Equiv.apply_symm_apply, seedOf_B, relabel_apply, Equiv.trans_apply] using
    hentry (ℓ.symm i) (ℓ.symm j)

/-- A valid certificate exhibits the input, up to relabelling, as an exchange matrix in the
cluster pattern of its upper-labelled matrix. -/
theorem CertificateS.Valid.exists_seed (h : c.Valid d0 d B) :
    ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), mutateSeq ks c.B0 = relabel π B := by
  obtain ⟨ks, ℓ, hks, -⟩ := h.exists_seed_C
  exact ⟨ks, ℓ.symm.trans c.σ, hks⟩

/-- **Theorem A, direct form** (the writeup's soundness theorem, for skew-symmetrizable matrices).
A valid certificate proves mutation-acyclicity of the input exchange matrix. -/
theorem CertificateS.Valid.mutationAcyclic (h : c.Valid d0 d B) : MutationAcyclic B := by
  obtain ⟨ks, π, hks⟩ := h.exists_seed
  exact mutationAcyclic_of_mutateSeq h.upper.isAcyclic ks π hks

end QuiverMutation.SkewSel
