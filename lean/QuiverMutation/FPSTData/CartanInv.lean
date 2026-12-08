import QuiverMutation.UnitAdmissible
import QuiverMutation.UnitBase
import QuiverMutation.UnitUnique
import QuiverMutation.ST.OnlyIf
import QuiverMutation.FK.RootNZ
import QuiverMutation.ReflClass

/-!
# The determinant of the Cartan matrix is a mutation invariant of acyclic quivers

**Theorem** (`cartan_det_eq_of_mutEquiv`). If two acyclic skew-symmetric quivers `Q₀`, `Q₁` are mutation
equivalent (up to relabelling), then `det (cartan Q₀) = det (cartan Q₁)`, where `cartan Q = 2I − |Q|` is the
symmetric Cartan (Tits form) matrix (`Roots.lean`).

This is the determinant part of A. Seven's theorem that the admissible quasi-Cartan companion of a
mutation-acyclic quiver is a mutation invariant up to `ℤ`-equivalence (A. Seven, *Cluster algebras and symmetric
matrices*, Proc. AMS 143 (2015); arXiv:1201.4413, Thm 1.4 / Cor. 1.5). The proof uses only results already
formalized in the library:
* `cGram_admissible` (`UnitAdmissible.lean`): the Gram matrix `Cᵀ · cartan Q₀ · C` of the `c`-vectors of any seed
  of an acyclic `Q₀` is an admissible companion of the exchange matrix of the seed;
* `admissible_unique` (`UnitUnique.lean`): admissible companions are unique up to simultaneous sign changes;
* `ST.cvec_signCoherent'` (`ST/OnlyIf.lean`, sign-coherence for acyclic initial seeds) and
  `FK.cmat_det_isUnit` (`FK/RootNZ.lean`): the `C`-matrix is unimodular.

Used in `FPSTData/ADE.lean` to separate the ADE types of equal Milnor number (`det` of the Cartan matrices:
`A_n ↦ n+1`, `D_n ↦ 4`, `E_6 ↦ 3`, `E_7 ↦ 2`, `E_8 ↦ 1`), where rank arguments do not suffice.
-/

namespace QuiverMutation.FPSTData

open Matrix

variable {n : ℕ}

lemma cartan_relabel (σ : Equiv.Perm (Fin n)) (Q : Mat n) :
    cartan (relabel σ Q) = relabel σ (cartan Q) := by
  ext i j
  simp only [cartan, relabel, submatrix_apply, σ.injective.eq_iff]

lemma det_relabel (σ : Equiv.Perm (Fin n)) (M : Mat n) : (relabel σ M).det = M.det := by
  unfold relabel
  exact det_submatrix_equiv_self σ M

/-- Admissibility is compatible with relabelling. -/
lemma admissible_relabel {S B : Mat n} (σ : Equiv.Perm (Fin n)) (h : Admissible S B) :
    Admissible (relabel σ S) (relabel σ B) := by
  obtain ⟨hd, habs, hcyc⟩ := h
  refine ⟨fun i => by simp [relabel, hd], fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · simp only [relabel, submatrix_apply]
    exact habs _ _ (fun h => hij (σ.injective h))
  · have hw' : IsChordlessCycle B (σ ∘ w) := by
      refine ⟨hw.three, σ.injective.comp hw.inj, fun i => ?_, fun i j h1 h2 h3 => ?_⟩
      · have := hw.adj i; simpa [relabel] using this
      · have := hw.chordless i j h1 h2 h3; simpa [relabel] using this
    have := hcyc ℓ (σ ∘ w) hw'
    simpa [relabel, IsFwd, IsBwd] using this

/-- The `c`-vector Gram matrix is `Cᵀ · cartan · C`. -/
lemma cGram_eq_mul (Q0 : Mat n) (ks : List (Fin n)) :
    cGram Q0 ks = (seedOf Q0 ks).Cᵀ * cartan Q0 * (seedOf Q0 ks).C := by
  ext i j
  simp only [cGram, bil, Seed.cvec, mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma cGram_nil (Q0 : Mat n) : cGram Q0 [] = cartan Q0 := by
  ext i j
  simp only [cGram, seedOf_nil, bil, Seed.cvec, dotProduct, mulVec, one_apply]
  simp [Finset.sum_ite_eq', ite_mul, mul_ite]

lemma cGram_symm {Q0 : Mat n} (hQ : IsSkew Q0) (ks : List (Fin n)) (i j : Fin n) :
    cGram Q0 ks i j = cGram Q0 ks j i := by
  rw [cGram_eq_mul]
  have hs : (cartan Q0)ᵀ = cartan Q0 := by ext a b; exact cartan_symm hQ b a
  have h1 : ((seedOf Q0 ks).Cᵀ * cartan Q0 * (seedOf Q0 ks).C)ᵀ =
      (seedOf Q0 ks).Cᵀ * cartan Q0 * (seedOf Q0 ks).C := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
  have h2 := congrFun (congrFun h1 i) j
  rw [transpose_apply] at h2
  exact h2.symm

lemma det_cGram {Q0 : Mat n} (hQ : IsSkew Q0) (hup : UpperLabelled Q0) (ks : List (Fin n)) :
    (cGram Q0 ks).det = (cartan Q0).det := by
  have hsc : FK.RootSC Q0 := fun q a => ST.cvec_signCoherent' hQ hup q a
  have hu := FK.cmat_det_isUnit hQ hsc ks
  rw [cGram_eq_mul, det_mul, det_mul, det_transpose]
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [h] <;> ring

/-- Sign changes preserve the determinant. -/
lemma det_signs (S : Mat n) (ε : Fin n → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (Matrix.of fun i j => ε i * ε j * S i j).det = S.det := by
  have : (Matrix.of fun i j => ε i * ε j * S i j) = diagonal ε * S * diagonal ε := by
    ext i j; simp [diagonal_mul, mul_diagonal]; ring
  rw [this, det_mul, det_mul, det_diagonal]
  have h2 : (∏ i, ε i) * (∏ i, ε i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rcases hε i with h | h <;> rw [h] <;> norm_num
  calc (∏ i, ε i) * S.det * ∏ i, ε i = ((∏ i, ε i) * (∏ i, ε i)) * S.det := by ring
    _ = S.det := by rw [h2, one_mul]

/-- **The determinant of the Cartan matrix of an upper-labelled quiver is a mutation invariant.** -/
theorem cartan_det_eq_of_mutEquiv_upper {Q0 Q1 : Mat n} (h0 : IsSkew Q0) (u0 : UpperLabelled Q0)
    (h1 : IsSkew Q1) (u1 : UpperLabelled Q1) (h : MutEquiv Q0 Q1) :
    (cartan Q0).det = (cartan Q1).det := by
  obtain ⟨ks, π, hks⟩ := h
  have hA0 : Admissible (cGram Q0 ks) (mutateSeq ks Q0) := by
    have := cGram_admissible h0 u0 ks; rwa [seedOf_B] at this
  have hA1 : Admissible (relabel π (cartan Q1)) (mutateSeq ks Q0) := by
    have := cGram_admissible h1 u1 []
    rw [cGram_nil, seedOf_B, mutateSeq_nil] at this
    rw [hks]; exact admissible_relabel π this
  have hsk : IsSkew (mutateSeq ks Q0) := mutateSeq_isSkew ks h0
  obtain ⟨ε, hε, hS⟩ := admissible_unique hsk hA0 hA1 (cGram_symm h0 ks)
    (fun i j => by simp only [relabel, submatrix_apply]; exact cartan_symm h1 _ _)
  have hdet : (relabel π (cartan Q1)).det = (cGram Q0 ks).det := by
    have : relabel π (cartan Q1) = Matrix.of fun i j => ε i * ε j * cGram Q0 ks i j := by
      ext i j; exact hS i j
    rw [this, det_signs _ ε hε]
  rw [det_relabel] at hdet
  rw [hdet, det_cGram h0 u0]

/-- **The determinant of the Cartan matrix of an acyclic quiver is a mutation invariant** (Seven's companion
invariant, determinant part; see the module docstring). -/
theorem cartan_det_eq_of_mutEquiv {Q0 Q1 : Mat n} (h0 : IsSkew Q0) (a0 : IsAcyclic Q0)
    (h1 : IsSkew Q1) (a1 : IsAcyclic Q1) (h : MutEquiv Q0 Q1) :
    (cartan Q0).det = (cartan Q1).det := by
  obtain ⟨σ0, u0⟩ := a0
  obtain ⟨σ1, u1⟩ := a1
  have e0 : MutEquiv (relabel σ0 Q0) Q0 := ⟨[], σ0, by rw [mutateSeq_nil]⟩
  have e1 : MutEquiv Q1 (relabel σ1 Q1) := ⟨[], σ1.symm, by rw [mutateSeq_nil, relabel_symm]⟩
  have hs0 : IsSkew (relabel σ0 Q0) := fun i j => by simp only [relabel, submatrix_apply]; exact h0 _ _
  have hs1 : IsSkew (relabel σ1 Q1) := fun i j => by simp only [relabel, submatrix_apply]; exact h1 _ _
  have := cartan_det_eq_of_mutEquiv_upper hs0 u0 hs1 u1 ((e0.trans h).trans e1)
  rwa [cartan_relabel, cartan_relabel, det_relabel, det_relabel] at this

end QuiverMutation.FPSTData
