import QuiverMutation.CKFin.Flip
import QuiverMutation.UnitAdmissible
import QuiverMutation.SmallSeed

/-!
# Transport between acyclic quivers of one mutation class (CKFin)

* `inLambda_of_upper`: a topological order of an acyclic quiver lies in `Λ` (every chordless cycle has
  winding number `0` and none is oriented).
* Relabelling the Cartan form (`cartan_relabel`, `bil_relabel_comp`, `isPSD_cartan_relabel_iff`),
  `isSkew_of_mutEquiv`, and basic facts on transport data (`gram_cartan_of_transport`, `isWgen_neg`);
  shared with `CKWild`.
* `exists_transport`: for upper labelled `Q₀` and an acyclic `Q'` with `μ_ks Q₀ = π·Q'`, and a
  topological order `o` of `Q'`, there is `L` with `Lᵀ U(Q₀) L = U(o·Q')`, whose columns are real roots
  of `cartan Q₀` generating `W` (from `isTransport_of_inLambda'`, Fomin–Neville proper orders).
* `chi2`: the determinant of `3I − 2B⁺ − (B⁺)ᵀ`; for upper labelled `B` this is `det (2U + Uᵀ)` with
  `U` the unipotent companion, i.e. the Coxeter polynomial at `2`. It is a relabelling invariant and
  equal on mutation-equivalent acyclic quivers (`chi2_eq_of_mutEquiv`).
-/

namespace QuiverMutation

namespace CKFin

open Matrix

variable {n : ℕ}

/-- In a topological order, an arrow goes forward. -/
lemma opos_lt_of_pos {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (hup : UpperLabelled (relabel o B)) {v x : Fin n} (h : 0 < B v x) : opos o v < opos o x := by
  unfold opos
  rcases lt_trichotomy (o.symm v) (o.symm x) with hlt | heq | hgt
  · exact hlt
  · exfalso; have := o.symm.injective heq; subst this; have := hB v v; omega
  · exfalso
    have := hup _ _ hgt
    simp only [relabel_apply, Equiv.apply_symm_apply] at this
    have := hB v x; omega

/-- **Topological orders lie in `Λ`.** -/
theorem inLambda_of_upper {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (hup : UpperLabelled (relabel o B)) : InLambda B o := by
  intro ℓ w hw
  have hfwd : ∀ i, 0 < B (w i) (w (finRotate ℓ i)) → opos o (w i) < opos o (w (finRotate ℓ i)) :=
    fun i h => opos_lt_of_pos hB hup h
  have hbwd : ∀ i, B (w i) (w (finRotate ℓ i)) < 0 →
      opos o (w (finRotate ℓ i)) < opos o (w i) := fun i h =>
    opos_lt_of_pos hB hup (by rw [hB]; linarith)
  have hwind : wind B o w = 0 := by
    unfold wind
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (fun h => absurd (hfwd i h.1) (not_lt.2 h.2.le)),
      if_neg (fun h => absurd (hbwd i h.1) (not_lt.2 h.2.le))]
    simp
  have hℓ : 0 < ℓ := by have := hw.three; omega
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have hnf : ¬ IsFwd B w := by
    intro hF
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => opos o (w i)) hne
    have := hfwd i (hF i)
    have := hi (finRotate ℓ i) (Finset.mem_univ _)
    omega
  have hnb : ¬ IsBwd B w := by
    intro hF
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => opos o (w i)) hne
    have := hbwd i (hF i)
    have := hi (finRotate ℓ i) (Finset.mem_univ _)
    omega
  rw [hwind, if_neg hnf, if_neg hnb]

/-! ### Relabelling the Cartan form; skewness along mutation equivalence -/

lemma bil_relabel_comp (τ : Equiv.Perm (Fin n)) (S : Mat n) (x y : Vec n) :
    bil (relabel τ S) (x ∘ τ) (y ∘ τ) = bil S x y := by
  simp only [bil, dotProduct, mulVec, relabel_apply, Function.comp_apply]
  rw [← Equiv.sum_comp τ (fun i => x i * ∑ j, S i j * y j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp τ (fun j => S (τ i) j * y j)]

lemma cartan_relabel (τ : Equiv.Perm (Fin n)) (Q : Mat n) :
    cartan (relabel τ Q) = relabel τ (cartan Q) := by
  ext i j
  simp only [cartan, relabel_apply, τ.injective.eq_iff]

/-- Positive semidefiniteness of the Cartan form does not depend on the labelling. -/
lemma isPSD_cartan_relabel_iff (τ : Equiv.Perm (Fin n)) (Q : Mat n) :
    IsPSD (cartan (relabel τ Q)) ↔ IsPSD (cartan Q) := by
  rw [cartan_relabel]
  constructor
  · intro h v
    have := h (v ∘ τ)
    rwa [bil_relabel_comp] at this
  · intro h v
    have := bil_relabel_comp τ (cartan Q) (v ∘ τ.symm) (v ∘ τ.symm)
    have e : (v ∘ τ.symm) ∘ τ = v := by funext i; simp
    rw [e] at this
    rw [this]; exact h _

lemma isSkew_of_mutEquiv {Q Q' : Mat n} (hskew : IsSkew Q) (h : MutEquiv Q Q') : IsSkew Q' := by
  obtain ⟨ks, π, hks⟩ := h
  have h1 : IsSkew (relabel π Q') := by rw [← hks]; exact mutateSeq_isSkew ks hskew
  have := isSkew_relabel h1 π.symm
  rwa [relabel_symm] at this

/-! ### Basic facts on transport data -/

lemma gram_cartan_of_transport {Q0 Q1 L : Mat n} (h0s : IsSkew Q0) (h0u : UpperLabelled Q0)
    (h1s : IsSkew Q1) (h1u : UpperLabelled Q1) (hL : Lᵀ * companion Q0 * L = companion Q1) :
    Lᵀ * cartan Q0 * L = cartan Q1 := by
  rw [cartan_eq_companion_add h0s h0u, cartan_eq_companion_add h1s h1u, ← hL]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

lemma isWgen_neg {S : Mat n} {Γ : Fin n → Vec n} {M : Mat n} (h : IsWgen S Γ M) :
    IsWgen S (fun a => -Γ a) M := by
  induction h with
  | one => exact .one
  | @mul i M _ ih =>
    have : reflMat S (Γ i) = reflMat S (-Γ i) := (reflMat_neg (Γ i)).symm
    rw [this]; exact .mul i ih

/-- Transport data between an upper labelled `Q₀` and a topologically ordered acyclic `Q'` of its
mutation class. -/
theorem exists_transport {m : ℕ} {Q0 Q' : Mat (m + 1)} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks Q0 = relabel π Q')
    {o : Equiv.Perm (Fin (m + 1))} (ho : UpperLabelled (relabel o Q')) :
    ∃ L : Mat (m + 1), IsTransport Q0 (companion (relabel o Q')) L :=
  isTransport_of_inLambda' hskew hup hks
    (inLambda_of_upper (isSkew_of_mutEquiv hskew ⟨ks, π, hks⟩) ho)

/-! ### The Coxeter polynomial at `2` -/

/-- `3I − 2B⁺ − (B⁺)ᵀ`. -/
def chi2Mat (B : Mat n) : Mat n := fun i j => if i = j then 3 else -(2 * pos (B i j)) - pos (B j i)

/-- The Coxeter polynomial at `2` (for an acyclic quiver, in any labelling). -/
def chi2 (B : Mat n) : ℤ := (chi2Mat B).det

lemma chi2Mat_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) :
    chi2Mat (relabel σ B) = (chi2Mat B).submatrix σ σ := by
  ext i j; simp [chi2Mat, σ.injective.eq_iff]

lemma chi2_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) : chi2 (relabel σ B) = chi2 B := by
  rw [chi2, chi2Mat_relabel, det_submatrix_equiv_self, chi2]

lemma chi2Mat_eq_companion {B : Mat n} (hB : IsSkew B) (hup : UpperLabelled B) :
    chi2Mat B = 2 • companion B + (companion B)ᵀ := by
  ext i j
  simp only [chi2Mat, companion, add_apply, smul_apply, transpose_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne, if_neg h.ne, if_pos h, if_neg h.ne', if_neg (not_lt.2 h.le)]
    have h1 := hup i j h
    have h2 : pos (B j i) = 0 := by rw [hB i j]; simp [pos]; linarith
    rw [h2, show pos (B i j) = B i j from max_eq_left h1]; ring
  · simp
  · rw [if_neg h.ne', if_neg h.ne', if_neg (not_lt.2 h.le), if_neg h.ne, if_pos h]
    have h1 := hup j i h
    have h2 : pos (B i j) = 0 := by rw [hB j i]; simp [pos]; linarith
    rw [h2, show pos (B j i) = B j i from max_eq_left h1]; ring

/-- Congruent companions have equal `det (2U + Uᵀ)`. -/
lemma det_two_add_transpose_of_gram {U V L : Mat n} (hU : IsUnitri U) (hV : IsUnitri V)
    (h : Lᵀ * U * L = V) : (2 • U + Uᵀ).det = (2 • V + Vᵀ).det := by
  have hdet : L.det * L.det = 1 := by
    have h1 := congrArg det h
    rw [det_mul, det_mul, det_transpose, det_eq_one_of_unitri hU, det_eq_one_of_unitri hV] at h1
    linarith
  have hV' : Lᵀ * (2 • U + Uᵀ) * L = 2 • V + Vᵀ := by
    rw [← h]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  rw [← hV', det_mul, det_mul, det_transpose]
  calc (2 • U + Uᵀ).det = L.det * L.det * (2 • U + Uᵀ).det := by rw [hdet, one_mul]
    _ = L.det * (2 • U + Uᵀ).det * L.det := by ring

/-- **`chi2` is equal on mutation-equivalent acyclic quivers.** -/
theorem chi2_eq_of_mutEquiv {Q Q' : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q) (ha' : IsAcyclic Q')
    (hm : MutEquiv Q Q') : chi2 Q = chi2 Q' := by
  rcases n with _ | m
  · simp [chi2, Matrix.det_isEmpty]
  obtain ⟨σ, hσ⟩ := ha
  obtain ⟨o, ho⟩ := ha'
  set Q0 := relabel σ Q
  have hQ0 : IsSkew Q0 := isSkew_relabel hQ σ
  have hm0 : MutEquiv Q0 Q' := mutEquiv_relabel_left hm σ
  have hQ'skew : IsSkew Q' := isSkew_of_mutEquiv hQ0 hm0
  obtain ⟨ks, π, hks⟩ := hm0
  obtain ⟨L, hL, -, -⟩ := exists_transport hQ0 hσ hks ho
  have h1 := det_two_add_transpose_of_gram (companion_isUnitri _) (companion_isUnitri _) hL
  rw [← chi2_relabel σ Q, ← chi2_relabel o Q', chi2, chi2, chi2Mat_eq_companion hQ0 hσ,
    chi2Mat_eq_companion (isSkew_relabel hQ'skew o) ho]
  exact h1

end CKFin

end QuiverMutation
