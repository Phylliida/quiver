import QuiverMutation.Tang.GMat
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
open QuiverMutation Matrix Tang
namespace KDesc
variable {n : ℕ}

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

/-- Kernel line: `c_j • u = u_j • c` for `c` the `i`-th column of `adj A` (when `det A = 0`). -/
theorem ker_line {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin n) (Fin n) R} (hdet : A.det = 0) {i j : Fin n} (h : adjugate A j i ≠ 0)
    {u : Fin n → R} (hu : A *ᵥ u = 0) :
    adjugate A j i • u = u j • (fun r => adjugate A r i) := by
  have hc : A *ᵥ (fun r => adjugate A r i) = 0 := by
    have := congrArg (fun M => M *ᵥ Pi.single i 1) (mul_adjugate A)
    simp only [hdet, zero_smul, zero_mulVec, ← mulVec_mulVec] at this
    convert this using 2; funext r; simp [mulVec, dotProduct, Pi.single_apply]
  have := eq_zero_of_adjugate_ne_zero h (x := adjugate A j i • u - u j • (fun r => adjugate A r i))
    (by rw [mulVec_sub, mulVec_smul, mulVec_smul, hu, hc]; simp) (by simp [mul_comm])
  exact sub_eq_zero.mp this

/-- `adj F = det F • F` when `F * F = 1`. -/
theorem adjugate_of_involutive {R : Type*} [CommRing R] {F : Matrix (Fin n) (Fin n) R} (hF : F * F = 1) :
    adjugate F = F.det • F := by
  calc adjugate F = adjugate F * (F * F) := by rw [hF, Matrix.mul_one]
    _ = (adjugate F * F) * F := by rw [Matrix.mul_assoc]
    _ = F.det • F := by rw [adjugate_mul, smul_mul_assoc, Matrix.one_mul]

theorem adjugate_gmutate {B : Mat n} (hB : GIsSkew B) (k : Fin n) :
    adjugate (gmutate k B) = Fmat k B * adjugate B * (Fmat k B)ᵀ := by
  have hF := Fmat_mul_self k B
  have hd : (Fmat k B).det * (Fmat k B).det = 1 := by rw [← det_mul, hF, det_one]
  rw [gmutate_eq_FT_mul_mul hB, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_of_involutive hF,
    ← adjugate_transpose, adjugate_of_involutive hF, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
  rw [hd, one_smul]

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
end KDesc
#print axioms KDesc.ker_line
#print axioms KDesc.adjugate_gmutate
#print axioms KDesc.kerDimOne_of_adjugate
#print axioms KDesc.adjugate_ne_zero_of_kerDimOne
