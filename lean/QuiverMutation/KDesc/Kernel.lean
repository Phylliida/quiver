import QuiverMutation.KDesc.Descent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Kernel-vector descent, part 2: kernels via the adjugate (BLUEPRINT-K, milestone K2)

See `docs/kernel-descent/BLUEPRINT-K.md`, §2.4. Conventions: `Matrix.adjugate_apply` says
`adjugate A i j = det (A.updateRow j (Pi.single i 1))`, so `fun r => adjugate A r i` is the `i`-th column and
`adjugate A j i` is the cofactor with row `i` replaced by `e_j`.

* **Lemma K** (any domain): `eq_zero_of_adjugate_ne_zero` (a nonzero cofactor makes `x ↦ x j` injective on
  `ker A`), `mulVec_adjugate_col`, `ker_line` (`c_j • u = u_j • c`).
* **Adjugate under mutation**: `adjugate_gmutate` (`adj (μ_k B) = F adj(B) Fᵀ`),
  `adjugate_mutate_ne_zero_iff`, `adjugate_mutateSeq_ne_zero_iff`, `adjugate_relabel`.
* **Bridge**: `KerDimOne` (`finrank_ℚ ker = 1`), `kerDimOne_of_adjugate`, `adjugate_ne_zero_of_kerDimOne`,
  `kerDimOne_iff`, and invariance `kerDimOne_mutateSeq_iff`, `kerDimOne_relabel_iff`.
* **Proportionality**: `pos_ker_proportional`, `adjugate_col_sign`, `det_eq_zero_of_mulVec`,
  `exists_ker_mutateSeq`.
-/

namespace KDesc

open QuiverMutation Matrix Tang

variable {n : ℕ}

/-! ### Lemma K -/

theorem mulVec_updateRow_single {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (i j : Fin n)
    (x : Fin n → R) (r : Fin n) :
    (A.updateRow i (Pi.single j 1) *ᵥ x) r = if r = i then x j else (A *ᵥ x) r := by
  by_cases h : r = i
  · subst h; simp [mulVec, updateRow_self]
  · simp [mulVec, h]

/-- A nonzero cofactor makes `x ↦ x j` injective on `ker A`. -/
theorem eq_zero_of_adjugate_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin n) (Fin n) R} {i j : Fin n} (h : adjugate A j i ≠ 0)
    {x : Fin n → R} (hx : A *ᵥ x = 0) (hxj : x j = 0) : x = 0 := by
  set M := A.updateRow i (Pi.single j 1) with hM
  have hdet : M.det ≠ 0 := by rwa [adjugate_apply] at h
  have hMx : M *ᵥ x = 0 := by
    funext r; rw [hM, mulVec_updateRow_single]; split_ifs
    · exact hxj
    · rw [hx]
  have : M.det • x = 0 := by
    rw [← one_smul R x, ← smul_assoc, smul_eq_mul, mul_one, ← one_mulVec x, ← smul_mulVec,
      ← adjugate_mul, ← mulVec_mulVec, hMx, mulVec_zero]
  exact (smul_eq_zero.mp this).resolve_left hdet

/-- When `det A = 0`, every column of `adj A` is a kernel vector. -/
theorem mulVec_adjugate_col {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R} (hdet : A.det = 0)
    (i : Fin n) : A *ᵥ (fun r => adjugate A r i) = 0 := by
  have := congrArg (fun M => M *ᵥ Pi.single i 1) (mul_adjugate A)
  simp only [hdet, zero_smul, zero_mulVec, ← mulVec_mulVec] at this
  convert this using 2; funext r; simp [mulVec, dotProduct, Pi.single_apply]

/-- Kernel line: `c_j • u = u_j • c` for `c` the `i`-th column of `adj A` (when `det A = 0`). -/
theorem ker_line {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin n) (Fin n) R} (hdet : A.det = 0) {i j : Fin n} (h : adjugate A j i ≠ 0)
    {u : Fin n → R} (hu : A *ᵥ u = 0) :
    adjugate A j i • u = u j • (fun r => adjugate A r i) := by
  have hc := mulVec_adjugate_col hdet i
  have := eq_zero_of_adjugate_ne_zero h (x := adjugate A j i • u - u j • (fun r => adjugate A r i))
    (by rw [mulVec_sub, mulVec_smul, mulVec_smul, hu, hc]; simp) (by simp [mul_comm])
  exact sub_eq_zero.mp this

/-- `adj F = det F • F` when `F * F = 1`. -/
theorem adjugate_of_involutive {R : Type*} [CommRing R] {F : Matrix (Fin n) (Fin n) R} (hF : F * F = 1) :
    adjugate F = F.det • F := by
  calc adjugate F = adjugate F * (F * F) := by rw [hF, Matrix.mul_one]
    _ = (adjugate F * F) * F := by rw [Matrix.mul_assoc]
    _ = F.det • F := by rw [adjugate_mul, smul_mul_assoc, Matrix.one_mul]

/-- **Adjugate under mutation** (BLUEPRINT-K §2.4): `adj (μ_k B) = F adj(B) Fᵀ`. -/
theorem adjugate_gmutate {B : Mat n} (hB : GIsSkew B) (k : Fin n) :
    adjugate (gmutate k B) = Fmat k B * adjugate B * (Fmat k B)ᵀ := by
  have hF := Fmat_mul_self k B
  have hd : (Fmat k B).det * (Fmat k B).det = 1 := by rw [← det_mul, hF, det_one]
  rw [gmutate_eq_FT_mul_mul hB, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_of_involutive hF,
    ← adjugate_transpose, adjugate_of_involutive hF, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
  rw [hd, one_smul]

/-- `ker (B ⊗ ℚ)` is one-dimensional. -/
def KerDimOne (B : Mat n) : Prop :=
  Module.finrank ℚ (LinearMap.ker (B.map (Int.cast : ℤ → ℚ)).mulVecLin) = 1

lemma map_mulVec_cast (B : Mat n) (v : Vec n) :
    (B.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (v i : ℚ)) = fun i => ((B *ᵥ v) i : ℚ) := by
  funext i; simp [mulVec, dotProduct]

lemma adjugate_map_cast (B : Mat n) (i j : Fin n) :
    adjugate (B.map (Int.cast : ℤ → ℚ)) i j = (adjugate B i j : ℚ) := by
  have := RingHom.map_adjugate (Int.castRingHom ℚ) B
  have h2 := congrFun (congrFun this i) j
  simpa [RingHom.mapMatrix_apply] using h2.symm

/-- **Bridge (⇐).** A nonzero cofactor and a nonzero kernel vector give `KerDimOne`. -/
theorem kerDimOne_of_adjugate {B : Mat n} {v : Vec n} (hv : B *ᵥ v = 0) (hv0 : v ≠ 0)
    {i j : Fin n} (h : adjugate B j i ≠ 0) : KerDimOne B := by
  set Bq := B.map (Int.cast : ℤ → ℚ)
  have hq : adjugate Bq j i ≠ 0 := by rw [adjugate_map_cast]; exact_mod_cast h
  set K := LinearMap.ker Bq.mulVecLin
  -- the evaluation at `j` is injective on `K`
  let f : K →ₗ[ℚ] ℚ := (LinearMap.proj j).comp K.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxK : Bq *ᵥ (x : Fin n → ℚ) = 0 := x.2
    exact Subtype.ext (eq_zero_of_adjugate_ne_zero hq hxK hx)
  have hle : Module.finrank ℚ K ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  have hne : K ≠ ⊥ := by
    intro hK
    have hmem : (fun i => (v i : ℚ)) ∈ K := by
      show Bq *ᵥ _ = 0; rw [map_mulVec_cast, hv]; rfl
    rw [hK, Submodule.mem_bot] at hmem
    apply hv0; funext i; simpa using congrFun hmem i
  have hge := Submodule.one_le_finrank_iff.mpr hne
  exact le_antisymm hle hge

/-- **Bridge (⇒).** For skew `B` with a nonzero kernel vector, `KerDimOne B` gives a nonzero diagonal
cofactor. -/
theorem adjugate_ne_zero_of_kerDimOne {B : Mat n} (hB : IsSkew B) {v : Vec n} (hv : B *ᵥ v = 0)
    (hv0 : v ≠ 0) (hk : KerDimOne B) : ∃ i, adjugate B i i ≠ 0 := by
  set Bq := B.map (Int.cast : ℤ → ℚ)
  set vq : Fin n → ℚ := fun i => (v i : ℚ)
  have hvq : Bq *ᵥ vq = 0 := by rw [map_mulVec_cast, hv]; rfl
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  refine ⟨i, ?_⟩
  set K := LinearMap.ker Bq.mulVecLin
  have hvK : vq ∈ K := hvq
  have hvK0 : (⟨vq, hvK⟩ : K) ≠ 0 := by
    intro h; apply hi; have := congrArg (fun x : K => (x : Fin n → ℚ) i) h; simpa [vq] using this
  have hline := (finrank_eq_one_iff_of_nonzero' _ hvK0).mp hk
  set M := Bq.updateRow i (Pi.single i 1)
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hxi : x i = 0 := by
      have := congrFun hMx i; rwa [mulVec_updateRow_single, if_pos rfl] at this
    have hrow : ∀ r, r ≠ i → (Bq *ᵥ x) r = 0 := by
      intro r hr; have := congrFun hMx r; rwa [mulVec_updateRow_single, if_neg hr] at this
    -- skewness: `vq ⬝ᵥ (Bq *ᵥ x) = 0`
    have hskew : vq ⬝ᵥ (Bq *ᵥ x) = 0 := by
      rw [dotProduct_mulVec]
      have : vq ᵥ* Bq = -(Bq *ᵥ vq) := by
        funext c; simp only [vecMul, mulVec, dotProduct, Pi.neg_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Bq, map_apply, vq]; rw [hB r c]; push_cast; ring
      rw [this, hvq, neg_zero, zero_dotProduct]
    have hBxi : (Bq *ᵥ x) i = 0 := by
      rw [dotProduct, Finset.sum_eq_single i (fun r _ hr => by rw [hrow r hr, mul_zero])
        (by simp)] at hskew
      exact (mul_eq_zero.mp hskew).resolve_left (by simpa [vq] using hi)
    have hBx : Bq *ᵥ x = 0 := by
      funext r; by_cases hr : r = i
      · subst hr; exact hBxi
      · exact hrow r hr
    obtain ⟨c, hc⟩ := hline ⟨x, hBx⟩
    have hc' : c • vq = x := congrArg Subtype.val hc
    have : c * vq i = 0 := by rw [← hxi, ← hc']; rfl
    have hc0 : c = 0 := (mul_eq_zero.mp this).resolve_right (by simpa [vq] using hi)
    apply hx0; rw [← hc', hc0, zero_smul]
  have : adjugate Bq i i ≠ 0 := by rwa [adjugate_apply]
  rw [adjugate_map_cast] at this; exact_mod_cast this

/-! ### Determinant, invariance of `adjugate ≠ 0` -/

/-- A nonzero kernel vector forces `det = 0` (over a domain). -/
theorem det_eq_zero_of_mulVec {R : Type*} [CommRing R] [IsDomain R] {A : Matrix (Fin n) (Fin n) R}
    {v : Fin n → R} (hv : A *ᵥ v = 0) (hv0 : v ≠ 0) : A.det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hv⟩

lemma adjugate_ne_zero_iff_exists {A : Mat n} : adjugate A ≠ 0 ↔ ∃ j i, adjugate A j i ≠ 0 := by
  constructor
  · intro h; by_contra h'; push Not at h'; exact h (funext fun j => funext fun i => h' j i)
  · rintro ⟨j, i, h⟩ h0; exact h (by rw [h0]; rfl)

/-- `adjugate ≠ 0` is invariant under mutation of a skew matrix. -/
theorem adjugate_mutate_ne_zero_iff {B : Mat n} (hB : IsSkew B) (k : Fin n) :
    adjugate (mutate k B) ≠ 0 ↔ adjugate B ≠ 0 := by
  rw [mutate_eq_gmutate, adjugate_gmutate hB k]
  have hF := Fmat_mul_self k B
  have hFT : (Fmat k B)ᵀ * (Fmat k B)ᵀ = 1 := by rw [← transpose_mul, hF, transpose_one]
  constructor
  · intro h h0; apply h; rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  · intro h h0
    apply h
    calc adjugate B = Fmat k B * (Fmat k B * adjugate B * (Fmat k B)ᵀ) * (Fmat k B)ᵀ := by
          simp only [← Matrix.mul_assoc, hF, Matrix.one_mul]
          rw [Matrix.mul_assoc, hFT, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

theorem adjugate_mutateSeq_ne_zero_iff {B : Mat n} (hB : IsSkew B) (ks : List (Fin n)) :
    adjugate (mutateSeq ks B) ≠ 0 ↔ adjugate B ≠ 0 := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => rw [mutateSeq_cons, ih (mutate_isSkew hB), adjugate_mutate_ne_zero_iff hB k]

/-- The adjugate commutes with relabelling. -/
theorem adjugate_relabel (π : Equiv.Perm (Fin n)) (B : Mat n) :
    adjugate (relabel π B) = relabel π (adjugate B) :=
  adjugate_submatrix_equiv_self π B

theorem adjugate_relabel_ne_zero_iff (π : Equiv.Perm (Fin n)) (B : Mat n) :
    adjugate (relabel π B) ≠ 0 ↔ adjugate B ≠ 0 := by
  rw [adjugate_relabel]
  constructor
  · intro h h0; apply h; rw [h0]; rfl
  · intro h h0; apply h
    have := congrArg (relabel π.symm) h0
    rwa [relabel_symm] at this

/-! ### The bridge and its invariance -/

/-- **Bridge** (BLUEPRINT-K §2.4): for skew `B` with a nonzero integer kernel vector,
`dim_ℚ ker B = 1 ↔ adj B ≠ 0`. -/
theorem kerDimOne_iff {B : Mat n} (hB : IsSkew B) {v : Vec n} (hv : B *ᵥ v = 0) (hv0 : v ≠ 0) :
    KerDimOne B ↔ adjugate B ≠ 0 := by
  constructor
  · intro hk
    obtain ⟨i, hi⟩ := adjugate_ne_zero_of_kerDimOne hB hv hv0 hk
    exact adjugate_ne_zero_iff_exists.2 ⟨i, i, hi⟩
  · intro h
    obtain ⟨j, i, hji⟩ := adjugate_ne_zero_iff_exists.1 h
    exact kerDimOne_of_adjugate hv hv0 hji

/-- Transport of a nonzero kernel vector along a word (skew `B`, no evenness needed). -/
theorem exists_ker_mutateSeq {B : Mat n} (hB : IsSkew B) {v : Vec n} (hv : B *ᵥ v = 0) (hv0 : v ≠ 0)
    (ks : List (Fin n)) : ∃ w, mutateSeq ks B *ᵥ w = 0 ∧ w ≠ 0 := by
  induction ks generalizing B v with
  | nil => exact ⟨v, hv, hv0⟩
  | cons k ks ih =>
    have hk : (B *ᵥ v) k = 0 := by rw [hv]; rfl
    have hw : mutate k B *ᵥ transport B v k = 0 := by
      rw [mutate_eq_gmutate, mulVec_gmutate_transport hB hk, hv]
    have hw0 : transport B v k ≠ 0 := by
      intro h0
      apply hv0
      rw [← transport_transport hB hk, h0]
      funext j
      by_cases hj : j = k
      · subst hj; simp [budget]
      · simp [transport_apply_of_ne _ _ hj]
    rw [mutateSeq_cons]
    exact ih (mutate_isSkew hB) hw hw0

/-- `KerDimOne` is mutation-invariant (skew `B` with a nonzero kernel vector). -/
theorem kerDimOne_mutateSeq_iff {B : Mat n} (hB : IsSkew B) {v : Vec n} (hv : B *ᵥ v = 0) (hv0 : v ≠ 0)
    (ks : List (Fin n)) : KerDimOne (mutateSeq ks B) ↔ KerDimOne B := by
  obtain ⟨w, hw, hw0⟩ := exists_ker_mutateSeq hB hv hv0 ks
  rw [kerDimOne_iff (mutateSeq_isSkew ks hB) hw hw0, kerDimOne_iff hB hv hv0,
    adjugate_mutateSeq_ne_zero_iff hB]

/-- `KerDimOne` is relabelling-invariant (skew `B` with a nonzero kernel vector). -/
theorem kerDimOne_relabel_iff {B : Mat n} (hB : IsSkew B) {v : Vec n} (hv : B *ᵥ v = 0) (hv0 : v ≠ 0)
    (π : Equiv.Perm (Fin n)) : KerDimOne (relabel π B) ↔ KerDimOne B := by
  have hv' : relabel π B *ᵥ (v ∘ π) = 0 := by rw [mulVec_relabel, hv]; rfl
  have hv0' : v ∘ π ≠ 0 := by
    intro h0; apply hv0; funext j
    have := congrFun h0 (π.symm j)
    simpa using this
  rw [kerDimOne_iff (isSkew_relabel π hB) hv' hv0', kerDimOne_iff hB hv hv0,
    adjugate_relabel_ne_zero_iff]

/-! ### Proportionality of positive kernel vectors -/

/-- Sign coherence of an adjugate column in the presence of a positive kernel vector. -/
theorem adjugate_col_sign {A : Mat n} (hdet : A.det = 0) {i j : Fin n} (h : adjugate A j i ≠ 0)
    {u : Vec n} (hu : A *ᵥ u = 0) (hpos : ∀ r, 0 < u r) :
    (0 < adjugate A j i → ∀ r, 0 < adjugate A r i) ∧
      (adjugate A j i < 0 → ∀ r, adjugate A r i < 0) := by
  have hl := ker_line hdet h hu
  have key : ∀ r, adjugate A j i * u r = u j * adjugate A r i := by
    intro r; have := congrFun hl r; simpa using this
  have huj := hpos j
  refine ⟨fun hc r => ?_, fun hc r => ?_⟩
  · have h1 : 0 < u j * adjugate A r i := by rw [← key r]; exact mul_pos hc (hpos r)
    exact pos_of_mul_pos_right h1 (le_of_lt huj)
  · have h1 : u j * adjugate A r i < 0 := by rw [← key r]; exact mul_neg_of_neg_of_pos hc (hpos r)
    by_contra hge; push Not at hge
    have := mul_nonneg (le_of_lt huj) hge
    linarith

/-- Two positive kernel vectors of a matrix with `adj ≠ 0` are positively proportional. -/
theorem pos_ker_proportional {A : Mat n} (hA : adjugate A ≠ 0) {u u' : Vec n} (hu : A *ᵥ u = 0)
    (hu' : A *ᵥ u' = 0) (hpos : ∀ i, 0 < u i) (hpos' : ∀ i, 0 < u' i) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a • u = b • u' := by
  obtain ⟨j, i, hji⟩ := adjugate_ne_zero_iff_exists.1 hA
  have hu0 : u ≠ 0 := fun h0 => by have := hpos j; rw [h0] at this; exact lt_irrefl _ this
  have hdet := det_eq_zero_of_mulVec hu hu0
  have h1 := ker_line hdet hji hu
  have h2 := ker_line hdet hji hu'
  refine ⟨u' j, u j, hpos' j, hpos j, ?_⟩
  apply smul_right_injective (Fin n → ℤ) hji
  simp only
  rw [smul_comm (adjugate A j i) (u' j) u, h1, smul_comm (adjugate A j i) (u j) u', h2, smul_smul,
    smul_smul, mul_comm]

end KDesc
