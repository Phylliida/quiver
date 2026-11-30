import QuiverMutation.UserImpl.No
import QuiverMutation.ST.Prelim

/-!
# Lemma P: the beacon pencil is `Aut(χ)`-stable (WP7 of `TERMINATION-LEAN-BLUEPRINT.md`)

`docs/adjacent-descent/fable/REPORT.md` §3.1. For an integer matrix `M` with `Mᵀ U M = U` (an automorphism of
the Euler form `χ(x, y) = xᵀ U y`, acting on vectors by `x ↦ M x`), and left eigenvectors `v₊, v₋` of the
Coxeter matrix `c` for `λ₊, λ₋`:
* `aut_comm`: `M c = c M` (from `U c = −Uᵀ`, `mul_reflProd_simple`);
* `aut_eig`: `v ᵥ* M` is again a left eigenvector for the same eigenvalue;
* `bform_aut`: the form `β(x, y) = x ⬝ U⁻ᵀ y` on covectors (so `signForm U w = β(w, w)`) is invariant under
  `x ↦ x ᵥ* N` for every real `N` with `Nᵀ U N = U`, in particular `M` and `c`;
* `lemmaP`: if the two eigenlines are one-dimensional and `λ₊², λ₋² ≠ 1`, then `v₊ ᵥ* M = κ v₊` and
  `v₋ ᵥ* M = κ⁻¹ v₋` for one `κ ≠ 0`. Here `κκ′ = 1` comes from `β(v₊ + v₋, v₊ + v₋) ≠ 0` (Sage's sign rule,
  part of `EigenOK`) and the isotropy of both eigenvectors.
-/

namespace QuiverMutation.UserImpl

open Matrix

variable {n : ℕ}

/-- `M` is an automorphism of `χ`. -/
def IsAut (U M : Mat n) : Prop := Mᵀ * U * M = U

/-- The real Coxeter matrix `c = s_1 ⋯ s_n = −U⁻¹Uᵀ`. -/
noncomputable def coxR (U : Mat n) : Matrix (Fin n) (Fin n) ℝ := toReal (reflProd (U + Uᵀ) simple)

/-- The form `β(x, y) = x ⬝ U⁻ᵀ y` on covectors. -/
noncomputable def bform (U : Mat n) (x y : Fin n → ℝ) : ℝ := x ⬝ᵥ (((toReal U)ᵀ)⁻¹ *ᵥ y)

lemma signForm_eq_bform (U : Mat n) (w : Fin n → ℝ) : signForm U w = bform U w w := rfl

lemma toReal_mul' (A B : Mat n) : toReal (A * B) = toReal A * toReal B := Matrix.map_mul
lemma toReal_transpose' (A : Mat n) : toReal Aᵀ = (toReal A)ᵀ := (Matrix.transpose_map).symm
lemma toReal_neg' (A : Mat n) : toReal (-A) = -toReal A := by ext i j; simp [toReal]

lemma det_toReal' (A : Mat n) : (toReal A).det = (A.det : ℝ) := by
  rw [show toReal A = (Int.castRingHom ℝ).mapMatrix A from rfl, ← RingHom.map_det]; rfl

lemma U_coxR {U : Mat n} (hU : IsUnitri U) : toReal U * coxR U = -(toReal U)ᵀ := by
  have := congrArg toReal (mul_reflProd_simple hU)
  rwa [toReal_mul', toReal_neg', toReal_transpose'] at this

lemma det_toReal_unitri {U : Mat n} (hU : IsUnitri U) : (toReal U).det = 1 := by
  rw [det_toReal', ST.det_of_isUnitri hU]; simp

lemma coxR_aut {U : Mat n} (hU : IsUnitri U) : (coxR U)ᵀ * toReal U * coxR U = toReal U := by
  rw [Matrix.mul_assoc, U_coxR hU, Matrix.mul_neg, ← transpose_mul, U_coxR hU, transpose_neg,
    transpose_transpose, neg_neg]

lemma det_coxR_ne {U : Mat n} (hU : IsUnitri U) : (coxR U).det ≠ 0 := by
  intro h
  have := congrArg det (U_coxR hU)
  rw [det_mul, h, mul_zero, det_neg, det_transpose, det_toReal_unitri hU, mul_one] at this
  exact absurd this.symm (pow_ne_zero _ (by norm_num))

lemma aut_real {U M : Mat n} (hM : IsAut U M) : (toReal M)ᵀ * toReal U * toReal M = toReal U := by
  have := congrArg toReal hM; rwa [toReal_mul', toReal_mul', toReal_transpose'] at this

lemma det_aut_ne {U M : Mat n} (hU : IsUnitri U) (hM : IsAut U M) : (toReal M).det ≠ 0 := by
  intro h
  have := congrArg det (aut_real hM)
  rw [det_mul, det_mul, det_transpose, h, zero_mul, zero_mul, det_toReal_unitri hU] at this
  exact zero_ne_one this

/-- **Automorphisms commute with the Coxeter matrix.** -/
theorem aut_comm {U M : Mat n} (hU : IsUnitri U) (hM : IsAut U M) :
    toReal M * coxR U = coxR U * toReal M := by
  set Mr := toReal M
  set Ur := toReal U
  set cr := coxR U
  have hM' : Mrᵀ * Ur * Mr = Ur := aut_real hM
  have hMT : Mrᵀ * Urᵀ * Mr = Urᵀ := by
    have := congrArg transpose hM'
    rwa [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at this
  have hinv : IsUnit (Mrᵀ * Ur).det := by
    rw [det_mul, det_transpose, det_toReal_unitri hU, mul_one]
    exact isUnit_iff_ne_zero.2 (det_aut_ne hU hM)
  have key : (Mrᵀ * Ur) * (Mr * cr) = (Mrᵀ * Ur) * (cr * Mr) := by
    calc (Mrᵀ * Ur) * (Mr * cr) = (Mrᵀ * Ur * Mr) * cr := by simp only [Matrix.mul_assoc]
      _ = -Urᵀ := by rw [hM', U_coxR hU]
      _ = -(Mrᵀ * Urᵀ * Mr) := by rw [hMT]
      _ = Mrᵀ * (Ur * cr) * Mr := by
        rw [U_coxR hU]; simp only [Matrix.mul_neg, Matrix.neg_mul]; rfl
      _ = (Mrᵀ * Ur) * (cr * Mr) := by simp only [Matrix.mul_assoc]
  calc Mr * cr = (Mrᵀ * Ur)⁻¹ * ((Mrᵀ * Ur) * (Mr * cr)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hinv, Matrix.one_mul]
    _ = (Mrᵀ * Ur)⁻¹ * ((Mrᵀ * Ur) * (cr * Mr)) := by rw [key]
    _ = cr * Mr := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hinv, Matrix.one_mul]

/-- An automorphism maps left eigenvectors of `c` to left eigenvectors for the same eigenvalue. -/
lemma aut_eig {U M : Mat n} (hU : IsUnitri U) (hM : IsAut U M) {l : ℝ} {v : Fin n → ℝ}
    (hv : v ᵥ* coxR U = l • v) : (v ᵥ* toReal M) ᵥ* coxR U = l • (v ᵥ* toReal M) := by
  rw [vecMul_vecMul, aut_comm hU hM, ← vecMul_vecMul, hv, smul_vecMul]

/-- **`β` is invariant** under `x ↦ x ᵥ* N` for every real `N` with `Nᵀ U N = U`. -/
lemma bform_aut {U : Mat n} (hU : IsUnitri U) {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : Nᵀ * toReal U * N = toReal U) (hNd : N.det ≠ 0) (x y : Fin n → ℝ) :
    bform U (x ᵥ* N) (y ᵥ* N) = bform U x y := by
  set Ur := toReal U
  have hNT : Nᵀ * Urᵀ * N = Urᵀ := by
    have := congrArg transpose hN
    rwa [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at this
  have hNu : IsUnit N.det := isUnit_iff_ne_zero.2 hNd
  have hNTu : IsUnit Nᵀ.det := by rwa [det_transpose]
  have hUrT : IsUnit Urᵀ.det := by rw [det_transpose, det_toReal_unitri hU]; exact isUnit_one
  have hA : Nᵀ * Urᵀ = Urᵀ * N⁻¹ := by
    calc Nᵀ * Urᵀ = Nᵀ * Urᵀ * (N * N⁻¹) := by rw [mul_nonsing_inv N hNu, Matrix.mul_one]
      _ = (Nᵀ * Urᵀ * N) * N⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Urᵀ * N⁻¹ := by rw [hNT]
  have hone : (N * Urᵀ⁻¹ * Nᵀ) * Urᵀ = 1 := by
    rw [Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_assoc Urᵀ⁻¹, nonsing_inv_mul _ hUrT,
      Matrix.one_mul, mul_nonsing_inv N hNu]
  have hkey : N * Urᵀ⁻¹ * Nᵀ = Urᵀ⁻¹ := (Matrix.inv_eq_left_inv hone).symm
  have e1 : y ᵥ* N = Nᵀ *ᵥ y := (mulVec_transpose N y).symm
  unfold bform
  rw [e1, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hkey]

/-- Eigenvectors with `l² ≠ 1` are `β`-isotropic. -/
lemma bform_isotropic {U : Mat n} (hU : IsUnitri U) {l : ℝ} {v : Fin n → ℝ}
    (hv : v ᵥ* coxR U = l • v) (hl : l ^ 2 ≠ 1) : bform U v v = 0 := by
  have h := bform_aut hU (coxR_aut hU) (det_coxR_ne hU) v v
  rw [hv] at h
  unfold bform at h ⊢
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  set q := v ⬝ᵥ (((toReal U)ᵀ)⁻¹ *ᵥ v)
  have : (l ^ 2 - 1) * q = 0 := by nlinarith [h]
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd (by linarith) hl
  · exact h0

/-- **Lemma P.** -/
theorem lemmaP {U M : Mat n} (hU : IsUnitri U) (hM : IsAut U M) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm)
    (hsp : ∀ w, w ᵥ* coxR U = lp • w → ∃ a : ℝ, w = a • vp)
    (hsm : ∀ w, w ᵥ* coxR U = lm • w → ∃ a : ℝ, w = a • vm)
    (hlp : lp ^ 2 ≠ 1) (hlm : lm ^ 2 ≠ 1) :
    ∃ κ : ℝ, κ ≠ 0 ∧ vp ᵥ* toReal M = κ • vp ∧ vm ᵥ* toReal M = κ⁻¹ • vm := by
  obtain ⟨-, hvp, -, hvm, -, -, -, -, hsign⟩ := he
  rw [coxQ_real hU] at hvp hvm
  change vp ᵥ* coxR U = lp • vp at hvp
  change vm ᵥ* coxR U = lm • vm at hvm
  obtain ⟨κ, hκ⟩ := hsp _ (aut_eig hU hM hvp)
  obtain ⟨κ', hκ'⟩ := hsm _ (aut_eig hU hM hvm)
  have hip := bform_isotropic hU hvp hlp
  have him := bform_isotropic hU hvm hlm
  -- `β(v₊ + v₋, v₊ + v₋) = β(v₊, v₋) + β(v₋, v₊) =: S ≠ 0`
  have hS : bform U vp vm + bform U vm vp ≠ 0 := by
    have : signForm U (vp + vm) = bform U vp vm + bform U vm vp := by
      rw [signForm_eq_bform]; unfold bform at *
      simp only [mulVec_add, dotProduct_add, add_dotProduct]; linarith
    rw [← this]; exact hsign
  have hinv := bform_aut hU (aut_real hM) (det_aut_ne hU hM) (vp + vm) (vp + vm)
  rw [add_vecMul, hκ, hκ'] at hinv
  have hexp : bform U (κ • vp + κ' • vm) (κ • vp + κ' • vm) =
      κ * κ' * (bform U vp vm + bform U vm vp) := by
    unfold bform at *
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hip, him]; ring
  have hexp' : bform U (vp + vm) (vp + vm) = bform U vp vm + bform U vm vp := by
    unfold bform at *
    simp only [mulVec_add, dotProduct_add, add_dotProduct]; linarith
  rw [hexp, hexp'] at hinv
  have hkk : κ * κ' = 1 := by
    have := mul_right_cancel₀ hS (hinv.trans (one_mul _).symm); linarith
  have hκ0 : κ ≠ 0 := left_ne_zero_of_mul_eq_one hkk
  refine ⟨κ, hκ0, hκ, ?_⟩
  rw [hκ', eq_inv_of_mul_eq_one_right hkk]
end QuiverMutation.UserImpl
