import QuiverMutation.UserImpl.Yes
import QuiverMutation.TheoremBT2
import QuiverMutation.CoxInv
import QuiverMutation.Gset
import QuiverMutation.ProperOrders
import QuiverMutation.Discharged

/-!
# (N) and (T): on mutation-acyclic wild input the program halts and returns `True`

Let `B` be mutation equivalent (`mutateSeq ks B⁰ = relabel π B`) to a connected wild acyclic upper
labelled `B⁰`, and `U = U(B, σ) = companionAt B σ`.

**The beacon (part (a)).**
* `eigenOK_lambda`, `eigenOK_theoremB` (the beacon lemma): if `c_U` has the Coxeter polynomial
  of `B⁰`, Sage's eigenvalues are `λ₊ = ρ`, `λ₋ = ρ⁻¹` ("Eigen tie" + strict dominance (H5),
  `spectral_dominant`; `λ₋⁻¹` is a root of `charpoly c⁻¹ = charpoly c`), and after Sage's sign flip
  `v₊`, `v₋` satisfy the hypotheses of `TF.theoremB` (`w·U⁻ᵀw = 0` at eigenvectors with eigenvalue
  `≠ -1`, so the flip of `v₋` changes the sign of `w·U⁻ᵀw`: `signForm_sageVm_pos`).
* `eigenOK_unique`: Sage's echelonized eigenvectors are unique (`ρ` is a simple root).
* `beaconOK_exists`: `beacon_vector` returns (no assert fails) for every `s > 0`.

**(N)+(T) at the order of `TF.theoremB` (part (b)).** `no` (and `no_runsWith`, `no_of_eigenOK`
for every `s`-independent eigen choice): there is `σ` such that among any `n + 1` distinct positive
rationals some `s` has: no infinite descent chain (`NoInfiniteDescent`, whatever pairs are
chosen), the loop halts (`Halts`), and the program returns `True` for every window `mmax ≥ M`.
No axioms beyond Lean's standard ones (since 2026-11-20; before, `clusterModel_exists` and
`fuKeller_gvec_mutation` entered through `TF.signstable`).

**Every order of the selected classes (part (c)).** `no_best_class`: the same at EVERY
`σ ∈ Λ(B)` at which Sage's `v₊` passes the `λ₊` sign test (the class `O⁺` of Algorithm `Select`) or
`v₋` the `λ₋` test (`O⁻`), with the explicit window `mmax ≥ sageWindow s λ₊ v₊ v₋`; no axioms
beyond Lean's (via `theoremB_at`, `TF.theoremB`'s proof at a given transported order).
`halts_lambda`: (T), and `tri_order` at the exit, at every `σ ∈ Λ(B)`, no test needed.
`selected_plus_exists`, `selected_plus_sameOr`, `no_plus_class` (Theorem `select`; standard axioms
only since 2026-11-20): `O⁺` is nonempty and is one class (orders up to exchanges of adjacent unjoined
vertices).

**The window (part (d)).** `WindowOK θ ρ λ₊ λ₋ M`: `θρ^{2M} > |λ₋(e_k)/λ₊(e_k)|` and
`θρ^{-2M} < |λ₋(e_k)/λ₊(e_k)|` for all `k`; `sageWindow s λ₊ v₊ v₋` is the least such `M` for
`θ = s²`, `ρ = λ₊`. `certify_window` (from Lemma `gset`): `certify` succeeds with every window
`≥ M` as soon as it succeeds at some `m`. `certify_window_exact`: for EVERY input (no assumption
on `B`) with `λ₊ > 0`, no zero entry in `v±`, nonzero final heights and a successful `tri_order`,
`certify` with the computed window agrees with an unbounded search.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial

variable {n : ℕ}

/-! ### Sage's matrices over `ℝ` -/

lemma toR_eq_toReal (M : Mat n) : toR M = toReal M := rfl

/-- Sage's `c` over `ℝ` is the project's Coxeter matrix `c_U`. -/
lemma coxQ_real {U : Mat n} (hU : IsUnitri U) :
    (coxQ U).map (Rat.cast : ℚ → ℝ) = toReal (reflProd (U + Uᵀ) simple) := by
  rw [coxQ_eq hU]; ext i j; simp [toQ, toReal]

/-- The roots of Sage's `charpoly c` are those of the Coxeter polynomial of `B⁰`. -/
lemma aeval_charpoly_coxQ {U : Mat n} (hU : IsUnitri U) {B0 : Mat n}
    (hcp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter B0).charpoly) (μ : ℂ) :
    aeval μ (coxQ U).charpoly = 0 ↔ (coxPoly ℂ B0).IsRoot μ := by
  rw [coxQ_eq hU, toQ, Matrix.charpoly_map, hcp, IsRoot.def, coxPoly, eval_map,
    show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap, aeval_def]
  rfl

/-- A real left eigenvalue of an integer matrix with the Coxeter polynomial of `B⁰` is a root of
it. -/
lemma isRoot_of_left_eig {M B0 : Mat n} (hcp : M.charpoly = (coxeter B0).charpoly)
    {v : Fin n → ℝ} {l : ℝ} (hv0 : v ≠ 0) (hv : v ᵥ* toReal M = l • v) :
    (coxPoly ℂ B0).IsRoot (l : ℂ) := by
  have h1 : (toReal M)ᵀ *ᵥ v = l • v := by rw [mulVec_transpose, hv]
  have h2 := isRoot_of_realEig hv0 h1
  rw [charpoly_transpose, toReal, Matrix.charpoly_map, hcp] at h2
  exact isRoot_complex_of_real h2

lemma isUnit_det_toReal {U : Mat n} (hU : IsUnitri U) : IsUnit (toReal U).det := by
  rw [show (toReal U).det = ((U.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) U).symm,
    det_eq_one_of_unitri hU]; simp

/-- `c⁻¹` (over `ℤ`) and the inverse of a left eigenvalue. -/
lemma vecMul_coxInv {U : Mat n} (hU : IsUnitri U) {v : Fin n → ℝ} {l : ℝ} (hl : l ≠ 0)
    (hv : v ᵥ* toReal (reflProd (U + Uᵀ) simple) = l • v) :
    v ᵥ* toReal (coxPow hU (-1)) = l⁻¹ • v := by
  have hcci : reflProd (U + Uᵀ) simple * coxPow hU (-1) = 1 := by
    have := (coxPow_inv hU 1).2; rwa [coxPow_one'] at this
  have h : v ᵥ* toReal (reflProd (U + Uᵀ) simple) ᵥ* toReal (coxPow hU (-1)) = v := by
    rw [vecMul_vecMul, ← toReal_mul, hcci, toReal_one, vecMul_one]
  rw [hv, smul_vecMul] at h
  calc v ᵥ* toReal (coxPow hU (-1)) = l⁻¹ • (l • v ᵥ* toReal (coxPow hU (-1))) := by
        rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
    _ = l⁻¹ • v := by rw [h]

/-- A left eigenvector of `c` (invertible) has a nonzero eigenvalue. -/
lemma eigval_ne_zero {U : Mat n} (hU : IsUnitri U) {v : Fin n → ℝ} {l : ℝ} (hv0 : v ≠ 0)
    (hv : v ᵥ* toReal (reflProd (U + Uᵀ) simple) = l • v) : l ≠ 0 := by
  rintro rfl
  apply hv0
  have hcci : reflProd (U + Uᵀ) simple * coxPow hU (-1) = 1 := by
    have := (coxPow_inv hU 1).2; rwa [coxPow_one'] at this
  have h : v ᵥ* toReal (reflProd (U + Uᵀ) simple) ᵥ* toReal (coxPow hU (-1)) = v := by
    rw [vecMul_vecMul, ← toReal_mul, hcci, toReal_one, vecMul_one]
  rw [hv, zero_smul, zero_vecMul] at h
  exact h.symm

/-! ### The beacon lemma: `λ₊ = ρ`, `λ₋ = ρ⁻¹` -/

section Beacon

variable {B0 : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
  (hwild0 : IsWild B0) (sd : SpectralData B0)

include hskew0 hup0 hconn0 hwild0 in
/-- **Sage's eigenvalues** (beacon lemma, part 1). If `c = c_U` (`U = U(B', id)`, e.g.
`U = companionAt B σ`) has the Coxeter polynomial of `B⁰`, then "Eigen tie" and the choice of
`Vs[0]` force `λ₊ = ρ` and `λ₋ = ρ⁻¹`: `λ₊` and `ρ` are roots, and each is strictly dominant (the
assert, resp. (H5)); `ρ⁻¹` is a root (`y⁻`), so `|λ₋| ≤ ρ⁻¹`, while `λ₋⁻¹` is a root (an eigenvalue
of `c⁻¹`, which has the same characteristic polynomial), so `|λ₋⁻¹| ≤ ρ` with equality only at
`ρ`. -/
theorem eigenOK_lambda (B' : Mat n)
    (hcp : (reflProd (companion B' + (companion B')ᵀ) simple).charpoly = (coxeter B0).charpoly)
    {lp lm : ℝ} {vp vm : Fin n → ℝ} (h : EigenOK (companion B') lp lm vp vm) :
    lp = sd.ρ ∧ lm = sd.ρ⁻¹ := by
  obtain ⟨hvp0, hvp, hvm0, hvm, -, htie, hmin, -, -⟩ := h
  have hU : IsUnitri (companion B') := companion_isUnitri B'
  rw [coxQ_real hU] at hvp hvm
  have hroot := aeval_charpoly_coxQ hU hcp
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hρroot : (coxPoly ℂ B0).IsRoot (sd.ρ : ℂ) := isRoot_complex_of_real sd.isRoot
  have hdom := spectral_dominant hskew0 hup0 hconn0 hwild0 sd
  -- `λ₊ = ρ`
  have hlp : lp = sd.ρ := by
    by_contra hne
    have hlproot := isRoot_of_left_eig hcp hvp0 hvp
    have h1 := htie sd.ρ ((hroot _).2 hρroot) (by exact_mod_cast (Ne.symm hne))
    have h2 := hdom lp hlproot (by exact_mod_cast hne)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0] at h1
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  -- `λ₋ = ρ⁻¹`
  have hlm0 : lm ≠ 0 := eigval_ne_zero hU hvm0 hvm
  have hcpi : (coxPow hU (-1)).charpoly = (coxeter B0).charpoly := by
    rw [charpoly_coxInv' B', hcp]
  have hlmi_root := isRoot_of_left_eig hcpi hvm0 (vecMul_coxInv hU hlm0 hvm)
  have hρi_root : (coxPoly ℂ B0).IsRoot ((sd.ρ⁻¹ : ℝ) : ℂ) := by
    have hym0 : sd.ym ≠ 0 := vec_ne_zero_of_pos (pos_of_spectralData sd) sd.ym_pos
    have := isRoot_of_realEig hym0 sd.ym_eig
    rw [charpoly_toReal_coxeter] at this
    exact isRoot_complex_of_real this
  have h1 := hmin _ ((hroot _).2 hρi_root)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ0)] at h1
  have hlm' : lm⁻¹ = sd.ρ := by
    by_contra hne
    have h2 := hdom _ hlmi_root (by exact_mod_cast hne)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv] at h2
    have habs : 0 < |lm| := abs_pos.2 hlm0
    have h3 : sd.ρ ≤ |lm|⁻¹ := by
      rw [le_inv_comm₀ hρ0 habs]; exact h1
    linarith
  exact ⟨hlp, by rw [← hlm', inv_inv]⟩

end Beacon

/-! ### The sign rule -/

/-- `v₋` after Sage's sign flip: `if w * x < 0: v_minus = -v_minus` (with the OLD `w`, `x`). -/
noncomputable def sageVm (U : Mat n) (vp vm : Fin n → ℝ) : Fin n → ℝ :=
  if signForm U (vp + vm) < 0 then -vm else vm

lemma beaconOf_eq (U : Mat n) (s : ℚ) (vp vm : Fin n → ℝ) :
    beaconOf U s vp vm = (s : ℝ) • vp + (s : ℝ)⁻¹ • sageVm U vp vm := by
  rw [beaconOf, sageVm, one_div]

/-- `w·U⁻ᵀw = 0` for a left eigenvector `w` of `c_U` with eigenvalue `λ ≠ -1`: with `y = U⁻ᵀw`,
`w c = -Uy` and `λ w = λ Uᵀy`, so `-yᵀUy = λ yᵀUy`. -/
lemma signForm_eig {U : Mat n} (hU : IsUnitri U) {v : Fin n → ℝ} {l : ℝ} (hl : l ≠ -1)
    (hv : v ᵥ* toReal (reflProd (U + Uᵀ) simple) = l • v) : signForm U v = 0 := by
  have hdetT : IsUnit (toReal U)ᵀ.det := by rw [det_transpose]; exact isUnit_det_toReal hU
  set y := ((toReal U)ᵀ)⁻¹ *ᵥ v with hy_def
  have hy : (toReal U)ᵀ *ᵥ y = v := by
    rw [hy_def, mulVec_mulVec, mul_nonsing_inv _ hdetT, one_mulVec]
  have hUc : toReal U * toReal (reflProd (U + Uᵀ) simple) = -(toReal U)ᵀ := by
    rw [← toReal_mul, mul_reflProd_simple hU, toReal_neg, toReal_transpose]
  have h1 : -(toReal U *ᵥ y) = l • ((toReal U)ᵀ *ᵥ y) := by
    rw [hy, ← hv, ← hy, mulVec_transpose, vecMul_vecMul, hUc, vecMul_neg, vecMul_transpose]
  have h2 : y ⬝ᵥ ((toReal U)ᵀ *ᵥ y) = y ⬝ᵥ (toReal U *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h3 := congrArg (fun z => y ⬝ᵥ z) h1
  simp only [dotProduct_neg, dotProduct_smul, smul_eq_mul, h2] at h3
  have h4 : (1 + l) * (y ⬝ᵥ (toReal U *ᵥ y)) = 0 := by linarith
  have hl' : 1 + l ≠ 0 := fun h => hl (by linarith)
  have h5 := (mul_eq_zero.1 h4).resolve_left hl'
  unfold signForm
  rw [toR_eq_toReal, ← hy_def]
  calc v ⬝ᵥ y = ((toReal U)ᵀ *ᵥ y) ⬝ᵥ y := by rw [hy]
    _ = y ⬝ᵥ ((toReal U)ᵀ *ᵥ y) := dotProduct_comm _ _
    _ = 0 := by rw [h2, h5]

lemma signForm_add_add_sub (U : Mat n) (a b : Fin n → ℝ) :
    signForm U (a + b) + signForm U (a - b) = 2 * signForm U a + 2 * signForm U b := by
  simp only [signForm, mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub,
    sub_dotProduct]
  ring

/-- **Sage's sign rule gives the positive sign.** If `w·U⁻ᵀw` vanishes at `v₊` and at `v₋`, it is
odd in `v₋` on `v₊ ± v₋`; Sage tests the old `w = v₊ + v₋` and flips `v₋` when the value is
negative, so after the flip the value is positive (it is `≠ 0` by the assert). -/
lemma signForm_sageVm_pos (U : Mat n) {vp vm : Fin n → ℝ} (hp : signForm U vp = 0)
    (hm : signForm U vm = 0) (hne : signForm U (vp + vm) ≠ 0) :
    0 < signForm U (vp + sageVm U vp vm) := by
  unfold sageVm
  split_ifs with h
  · have := signForm_add_add_sub U vp vm
    rw [hp, hm] at this
    rw [← sub_eq_add_neg]; linarith
  · exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)

/-- `w·U⁻ᵀw = χ_U(x, x)` with `w = χ_U(x, -)`, `x = U⁻ᵀw` (Sage's comment). -/
lemma chiR_signForm {U : Mat n} (hU : IsUnitri U) (w : Fin n → ℝ) :
    (∀ z, w ⬝ᵥ z = chiR U (((toR U)ᵀ)⁻¹ *ᵥ w) z) ∧
      chiR U (((toR U)ᵀ)⁻¹ *ᵥ w) (((toR U)ᵀ)⁻¹ *ᵥ w) = signForm U w := by
  have hdetT : IsUnit (toReal U)ᵀ.det := by rw [det_transpose]; exact isUnit_det_toReal hU
  have hx : (toReal U)ᵀ *ᵥ (((toR U)ᵀ)⁻¹ *ᵥ w) = w := by
    rw [toR_eq_toReal, mulVec_mulVec, mul_nonsing_inv _ hdetT, one_mulVec]
  have key : ∀ z, chiR U (((toR U)ᵀ)⁻¹ *ᵥ w) z = w ⬝ᵥ z := by
    intro z
    rw [chiR, dotProduct_mulVec, ← mulVec_transpose, hx]
  refine ⟨fun z => (key z).symm, ?_⟩
  rw [key]; rfl

section Beacon2

variable {B0 : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
  (hwild0 : IsWild B0) (sd : SpectralData B0)

include hskew0 hup0 hconn0 hwild0 in
/-- **The beacon lemma.** For `U = U(B', id)` (e.g. `companionAt B σ`) whose Coxeter matrix has
the Coxeter polynomial of `B⁰`, Sage's eigen data satisfy exactly the hypotheses of `TF.theoremB`
with `λ₊ = v₊` and `λ₋ = v₋` after the sign flip: the eigen-equations for `ρ` and `ρ⁻¹`, and
`v₊ + v₋ = χ_U(x₀, -)` with `χ_U(x₀, x₀) > 0`. -/
theorem eigenOK_theoremB (B' : Mat n)
    (hcp : (reflProd (companion B' + (companion B')ᵀ) simple).charpoly = (coxeter B0).charpoly)
    {lp lm : ℝ} {vp vm : Fin n → ℝ} (h : EigenOK (companion B') lp lm vp vm) :
    lp = sd.ρ ∧ lm = sd.ρ⁻¹ ∧
    (∀ x, vp ⬝ᵥ (toReal (reflProd (companion B' + (companion B')ᵀ) simple) *ᵥ x) =
      sd.ρ * (vp ⬝ᵥ x)) ∧
    (∀ x, sageVm (companion B') vp vm ⬝ᵥ
      (toReal (reflProd (companion B' + (companion B')ᵀ) simple) *ᵥ x) =
      sd.ρ⁻¹ * (sageVm (companion B') vp vm ⬝ᵥ x)) ∧
    ∃ x0, (∀ z, (vp + sageVm (companion B') vp vm) ⬝ᵥ z = chiR (companion B') x0 z) ∧
      0 < chiR (companion B') x0 x0 := by
  obtain ⟨hlp, hlm⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd B' hcp h
  obtain ⟨-, hvp, -, hvm, -, -, -, -, hne⟩ := h
  have hU : IsUnitri (companion B') := companion_isUnitri B'
  rw [coxQ_real hU] at hvp hvm
  set c := toReal (reflProd (companion B' + (companion B')ᵀ) simple)
  have hρ1 := sd.one_lt
  have hvm' : sageVm (companion B') vp vm ᵥ* c = lm • sageVm (companion B') vp vm := by
    unfold sageVm; split_ifs
    · rw [neg_vecMul, hvm, smul_neg]
    · exact hvm
  have heig : ∀ (v : Fin n → ℝ) (l : ℝ), v ᵥ* c = l • v → ∀ x, v ⬝ᵥ (c *ᵥ x) = l * (v ⬝ᵥ x) := by
    intro v l hv x
    rw [dotProduct_mulVec, hv, smul_dotProduct, smul_eq_mul]
  refine ⟨hlp, hlm, hlp ▸ heig vp lp hvp, hlm ▸ heig _ lm hvm', ?_⟩
  have hp0 : signForm (companion B') vp = 0 := signForm_eig hU (by linarith) hvp
  have hm0 : signForm (companion B') vm = 0 := by
    refine signForm_eig hU ?_ hvm
    rw [hlm]; have := inv_pos.2 (show (0 : ℝ) < sd.ρ by linarith); linarith
  obtain ⟨hx1, hx2⟩ := chiR_signForm hU (vp + sageVm (companion B') vp vm)
  exact ⟨_, hx1, hx2 ▸ signForm_sageVm_pos _ hp0 hm0 hne⟩

/-! ### Uniqueness of Sage's eigenvectors -/

/-- Two echelonized vectors on the same line are equal. -/
lemma IsEchelon.eq_of_eq_smul {v w : Fin n → ℝ} (hv : IsEchelon v) (hw : IsEchelon w) {t : ℝ}
    (h : w = t • v) : w = v := by
  obtain ⟨k, hk1, hk0⟩ := hv
  obtain ⟨k', hk1', hk0'⟩ := hw
  have hwj : ∀ j, w j = t * v j := fun j => by rw [h]; rfl
  have hkk : k = k' := by
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · have := hk0' k hlt
      rw [hwj, hk1, mul_one] at this
      have := hwj k'
      rw [hk1', ‹t = 0›, zero_mul] at this
      exact absurd this one_ne_zero
    · exact heq
    · have := hwj k'
      rw [hk1', hk0 k' hgt, mul_zero] at this
      exact absurd this one_ne_zero
  subst hkk
  have ht : t = 1 := by have := hwj k; rw [hk1', hk1, mul_one] at this; exact this.symm
  rw [h, ht, one_smul]

include hskew0 hup0 hconn0 hwild0 sd in
/-- **Sage's eigenvectors are unique**: `ρ` is a simple root of the Coxeter polynomial, so the
left eigenspaces of `c` for `ρ` and (via `c⁻¹`) for `ρ⁻¹` are lines, and the echelon form picks
one vector on each. -/
theorem eigenOK_unique (B' : Mat n)
    (hcp : (reflProd (companion B' + (companion B')ᵀ) simple).charpoly = (coxeter B0).charpoly)
    {lp lm lp' lm' : ℝ} {vp vm vp' vm' : Fin n → ℝ} (h : EigenOK (companion B') lp lm vp vm)
    (h' : EigenOK (companion B') lp' lm' vp' vm') (ep : IsEchelon vp) (em : IsEchelon vm)
    (ep' : IsEchelon vp') (em' : IsEchelon vm') : vp' = vp ∧ vm' = vm := by
  obtain ⟨hlp, hlm⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd B' hcp h
  obtain ⟨hlp', hlm'⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd B' hcp h'
  obtain ⟨hvp0, hvp, hvm0, hvm, -⟩ := h
  obtain ⟨-, hvp', -, hvm', -⟩ := h'
  have hU : IsUnitri (companion B') := companion_isUnitri B'
  rw [coxQ_real hU] at hvp hvm hvp' hvm'
  subst hlp hlm hlp' hlm'
  set c := reflProd (companion B' + (companion B')ᵀ) simple
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  -- `ρ`: the line of `v₊`
  have hs1 : ((toReal c)ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, toReal, Matrix.charpoly_map, hcp]; exact sd.simple
  obtain ⟨t, ht⟩ := eq_smul_of_eigvec hs1 (by rw [mulVec_transpose, hvp]) hvp0
    (by rw [mulVec_transpose, hvp'])
  -- `ρ⁻¹`: the line of `v₋`, as the `ρ`-eigenline of `c⁻¹`
  have hs2 : ((toReal (coxPow hU (-1)))ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, toReal, Matrix.charpoly_map, charpoly_coxInv' B', hcp]
    exact sd.simple
  have hi : ∀ v : Fin n → ℝ, v ᵥ* toReal c = sd.ρ⁻¹ • v →
      (toReal (coxPow hU (-1)))ᵀ *ᵥ v = sd.ρ • v := by
    intro v hv
    rw [mulVec_transpose, vecMul_coxInv hU (inv_ne_zero hρ0) hv, inv_inv]
  obtain ⟨t', ht'⟩ := eq_smul_of_eigvec hs2 (hi vm hvm) hvm0 (hi vm' hvm')
  exact ⟨ep.eq_of_eq_smul ep' ht, em.eq_of_eq_smul em' ht'⟩

end Beacon2

/-! ### `beacon_vector` does not fail -/

/-- A real root of `charpoly M` has a real left eigenvector. -/
lemma exists_left_eig {M : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} (h : M.charpoly.IsRoot r) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ᵥ* M = r • v := by
  rw [← charpoly_transpose, IsRoot.def, Matrix.eval_charpoly] at h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv0, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at hv
  rw [← mulVec_transpose, ← hv]
  ext i; simp [Matrix.scalar_apply, mulVec_diagonal]

/-- Every nonzero vector has an echelonized multiple. -/
lemma exists_echelon {v : Fin n → ℝ} (hv : v ≠ 0) : ∃ t : ℝ, t ≠ 0 ∧ IsEchelon (t • v) := by
  classical
  have hne : (Finset.univ.filter fun j => v j ≠ 0).Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    exact ⟨j, by simp [hj]⟩
  set k := (Finset.univ.filter fun j => v j ≠ 0).min' hne
  have hk : v k ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  refine ⟨(v k)⁻¹, inv_ne_zero hk, k, by simp [hk], fun j hj => ?_⟩
  have : v j = 0 := by
    by_contra h
    have hmem : j ∈ (Finset.univ.filter fun j => v j ≠ 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
    have := Finset.min'_le _ j hmem
    exact absurd hj (not_lt.2 this)
  simp [this]

/-- Root inversion: if `M Mi = 1` and `charpoly Mi = charpoly M`, the complex roots of `charpoly M`
are nonzero and closed under `μ ↦ μ⁻¹`. -/
lemma isRoot_inv_of_inv {M Mi : Mat n} (hM : M * Mi = 1) (hcp : Mi.charpoly = M.charpoly)
    {μ : ℂ} (hμ : (M.charpoly.map (Int.castRingHom ℂ)).IsRoot μ) :
    μ ≠ 0 ∧ (M.charpoly.map (Int.castRingHom ℂ)).IsRoot μ⁻¹ := by
  set Mc := M.map (Int.castRingHom ℂ)
  set Mic := Mi.map (Int.castRingHom ℂ)
  have hMc : Mic * Mc = 1 := by
    rw [← Matrix.map_mul, mul_eq_one_comm.1 hM, Matrix.map_one _ (map_zero _) (map_one _)]
  have hsc : ∀ (t : ℂ) (w : Fin n → ℂ), Matrix.scalar (Fin n) t *ᵥ w = t • w := by
    intro t w; ext i; simp [Matrix.scalar_apply, mulVec_diagonal]
  rw [← Matrix.charpoly_map, IsRoot.def, Matrix.eval_charpoly] at hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hμ
  rw [sub_mulVec, sub_eq_zero, hsc] at hv
  have hback : Mic *ᵥ (Mc *ᵥ v) = v := by rw [mulVec_mulVec, hMc, one_mulVec]
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [← hv, zero_smul, mulVec_zero] at hback
    exact hv0 hback.symm
  refine ⟨hμ0, ?_⟩
  have hvi : Mic *ᵥ v = μ⁻¹ • v := by
    rw [← hv, mulVec_smul] at hback
    calc Mic *ᵥ v = μ⁻¹ • (μ • Mic *ᵥ v) := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      _ = μ⁻¹ • v := by rw [hback]
  rw [← hcp, ← Matrix.charpoly_map, IsRoot.def, Matrix.eval_charpoly]
  exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, by rw [sub_mulVec, hvi, hsc, sub_self]⟩

/-- For a left eigenvector `v` of `c_U` (eigenvalue `l ≠ 0`), `z = U⁻ᵀv` satisfies `Uz = -l v` and
is a right eigenvector of `c_U` for `l⁻¹`. -/
lemma right_eig_of_left {U : Mat n} (hU : IsUnitri U) {v : Fin n → ℝ} {l : ℝ} (hl : l ≠ 0)
    (hv : v ᵥ* toReal (reflProd (U + Uᵀ) simple) = l • v) :
    toReal U *ᵥ (((toR U)ᵀ)⁻¹ *ᵥ v) = -(l • v) ∧
      toReal (reflProd (U + Uᵀ) simple) *ᵥ (((toR U)ᵀ)⁻¹ *ᵥ v) = l⁻¹ • (((toR U)ᵀ)⁻¹ *ᵥ v) := by
  have hdet := isUnit_det_toReal hU
  have hdetT : IsUnit (toReal U)ᵀ.det := by rw [det_transpose]; exact hdet
  set y := ((toR U)ᵀ)⁻¹ *ᵥ v with hy_def
  have hy : (toReal U)ᵀ *ᵥ y = v := by
    rw [hy_def, toR_eq_toReal, mulVec_mulVec, mul_nonsing_inv _ hdetT, one_mulVec]
  have hUc : toReal U * toReal (reflProd (U + Uᵀ) simple) = -(toReal U)ᵀ := by
    rw [← toReal_mul, mul_reflProd_simple hU, toReal_neg, toReal_transpose]
  have h1 : -(toReal U *ᵥ y) = l • ((toReal U)ᵀ *ᵥ y) := by
    rw [hy, ← hv, ← hy, mulVec_transpose, vecMul_vecMul, hUc, vecMul_neg, vecMul_transpose]
  have h1' : toReal U *ᵥ y = -(l • v) := by rw [← hy, ← h1, neg_neg]
  refine ⟨h1', ?_⟩
  have h2 : toReal U *ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ y) = toReal U *ᵥ (l⁻¹ • y) := by
    rw [mulVec_mulVec, hUc, neg_mulVec, mulVec_smul, h1', hy, smul_neg, smul_smul,
      inv_mul_cancel₀ hl, one_smul]
  have h3 := congrArg (fun w => (toReal U)⁻¹ *ᵥ w) h2
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul,
    one_mulVec] at h3
  exact h3

section Exists

variable {B0 : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
  (hwild0 : IsWild B0) (sd : SpectralData B0)

include hskew0 hup0 hconn0 hwild0 sd in
/-- **`beacon_vector` returns** (no assert fails, no `IndexError`), for every `s > 0`, at every
`U = U(B', id)` whose Coxeter matrix has the Coxeter polynomial of a connected wild acyclic `B⁰`:
`ρ` and `ρ⁻¹` are real roots with echelonized real eigenvectors; "Eigen tie" is strict dominance
(H5); `ρ⁻¹` has the least modulus (the roots are closed under `μ ↦ μ⁻¹`); and
`w·U⁻ᵀw = (1 - ρ) v₊(U⁻ᵀv₋) ≠ 0` (left and right eigenvectors of the simple eigenvalue `ρ` pair
nontrivially). So the conclusions of (N) below are not vacuous. -/
theorem beaconOK_exists (B' : Mat n)
    (hcp : (reflProd (companion B' + (companion B')ᵀ) simple).charpoly = (coxeter B0).charpoly)
    {s : ℚ} (hs : 0 < s) : ∃ ψ, BeaconOK (companion B') s ψ := by
  have hU : IsUnitri (companion B') := companion_isUnitri B'
  set c := reflProd (companion B' + (companion B')ᵀ) simple with hc
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hcR : (toReal c).charpoly = coxPoly ℝ B0 := by
    rw [toReal, Matrix.charpoly_map, hcp]; rfl
  have hρi : (coxPoly ℝ B0).IsRoot sd.ρ⁻¹ := by
    have hym0 : sd.ym ≠ 0 := vec_ne_zero_of_pos (pos_of_spectralData sd) sd.ym_pos
    have := isRoot_of_realEig hym0 sd.ym_eig
    rwa [charpoly_toReal_coxeter] at this
  obtain ⟨vp0, hvp0, hvp⟩ := exists_left_eig (hcR ▸ sd.isRoot)
  obtain ⟨vm0, hvm0, hvm⟩ := exists_left_eig (hcR ▸ hρi)
  obtain ⟨tp, htp, ep⟩ := exists_echelon hvp0
  obtain ⟨tm, htm, em⟩ := exists_echelon hvm0
  have hvp' : (tp • vp0) ᵥ* toReal c = sd.ρ • (tp • vp0) := by
    rw [smul_vecMul, hvp, smul_comm]
  have hvm' : (tm • vm0) ᵥ* toReal c = sd.ρ⁻¹ • (tm • vm0) := by
    rw [smul_vecMul, hvm, smul_comm]
  set vp := tp • vp0
  set vm := tm • vm0
  have hvpne : vp ≠ 0 := smul_ne_zero htp hvp0
  have hvmne : vm ≠ 0 := smul_ne_zero htm hvm0
  have hroot := aeval_charpoly_coxQ hU hcp
  have hdom := spectral_dominant hskew0 hup0 hconn0 hwild0 sd
  have hcoxC : coxPoly ℂ B0 = c.charpoly.map (Int.castRingHom ℂ) := by rw [coxPoly, hcp]
  -- the sign form
  have hsf : signForm (companion B') (vp + vm) ≠ 0 := by
    have hp0 : signForm (companion B') vp = 0 := signForm_eig hU (by linarith) hvp'
    have hm0 : signForm (companion B') vm = 0 :=
      signForm_eig hU (by have := inv_pos.2 hρ0; linarith) hvm'
    obtain ⟨hzp, -⟩ := right_eig_of_left hU hρ0.ne' hvp'
    obtain ⟨-, hzm⟩ := right_eig_of_left hU (inv_ne_zero hρ0.ne') hvm'
    rw [inv_inv] at hzm
    set zp := ((toR (companion B'))ᵀ)⁻¹ *ᵥ vp
    set zm := ((toR (companion B'))ᵀ)⁻¹ *ᵥ vm
    have hdetT : IsUnit (toReal (companion B'))ᵀ.det := by
      rw [det_transpose]; exact isUnit_det_toReal hU
    have hvmz : (toReal (companion B'))ᵀ *ᵥ zm = vm := by
      simp only [zm, toR_eq_toReal]
      rw [mulVec_mulVec, mul_nonsing_inv _ hdetT, one_mulVec]
    have hcross : vm ⬝ᵥ zp = -sd.ρ * (vp ⬝ᵥ zm) := by
      rw [← hvmz, ← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec, hzp,
        dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_comm]
      ring
    have hval : signForm (companion B') (vp + vm) = (1 - sd.ρ) * (vp ⬝ᵥ zm) := by
      have e1 : signForm (companion B') (vp + vm) =
          signForm (companion B') vp + signForm (companion B') vm + vp ⬝ᵥ zm + vm ⬝ᵥ zp := by
        simp only [signForm, zp, zm, mulVec_add, dotProduct_add, add_dotProduct]; ring
      rw [e1, hp0, hm0, hcross]; ring
    have hsimple : (toReal c).charpoly.rootMultiplicity sd.ρ = 1 := by rw [hcR]; exact sd.simple
    have hzm0 : zm ≠ 0 := by
      intro h; apply hvmne; rw [← hvmz, h, mulVec_zero]
    have hne := dot_left_right_ne_zero hsimple hzm hzm0
      (fun x => by rw [dotProduct_mulVec, hvp', smul_dotProduct, smul_eq_mul]) hvpne
    rw [hval]
    exact mul_ne_zero (by linarith) hne
  refine ⟨_, hs, sd.ρ, sd.ρ⁻¹, vp, vm, ⟨hvpne, by rw [coxQ_real hU]; exact hvp', hvmne,
    by rw [coxQ_real hU]; exact hvm', ?_, ?_, ?_, ?_, hsf⟩, ep, em, rfl⟩
  · refine ⟨((sd.ρ⁻¹ : ℝ) : ℂ), (hroot _).2 (isRoot_complex_of_real hρi), ?_⟩
    intro h
    have : sd.ρ⁻¹ = sd.ρ := by exact_mod_cast h
    have : sd.ρ⁻¹ < sd.ρ := by
      rw [inv_lt_iff_one_lt_mul₀ hρ0]; nlinarith
    linarith
  · intro μ hμ hne
    rw [abs_of_pos hρ0]
    exact hdom μ ((hroot μ).1 hμ) hne
  · intro μ hμ
    have hμ' := (hroot μ).1 hμ
    rw [hcoxC] at hμ'
    have hcci : c * coxPow hU (-1) = 1 := by
      have := (coxPow_inv hU 1).2; rwa [coxPow_one'] at this
    obtain ⟨hμ0, hμi⟩ := isRoot_inv_of_inv hcci (charpoly_coxInv' B') hμ'
    rw [← hcoxC] at hμi
    have h1 := sd.maximal _ hμi
    rw [norm_inv] at h1
    have hn0 : 0 < ‖μ‖ := norm_pos_iff.2 hμ0
    rw [abs_of_pos (inv_pos.2 hρ0)]
    rw [inv_le_comm₀ hn0 hρ0] at h1
    exact h1
  · rw [abs_of_pos hρ0, one_div, inv_inv, abs_of_pos hρ0, sub_self, abs_zero]; norm_num

end Exists

/-! ### The `certify` window (Lemma `gset`) -/

/-- `M` is a sufficient `certify` window for the axis parameter `θ` (writeup Lemma `gset`): at
`m = M` the parameter `θρ^{2m}` lies above every breakpoint `|λ₋(e_k)/λ₊(e_k)|`, and at `m = -M`
below every breakpoint. -/
def WindowOK (θ ρ : ℝ) (lp lm : Fin n → ℝ) (M : ℕ) : Prop :=
  (∀ k, |lm k| < θ * ρ ^ (2 * (M : ℤ)) * |lp k|) ∧
    ∀ k, θ * ρ ^ (2 * (-(M : ℤ))) * |lp k| < |lm k|

open Classical in
/-- The least sufficient window (`0` if there is none). -/
noncomputable def window (θ ρ : ℝ) (lp lm : Fin n → ℝ) : ℕ :=
  if h : ∃ M, WindowOK θ ρ lp lm M then Nat.find h else 0

lemma window_spec {θ ρ : ℝ} {lp lm : Fin n → ℝ} (h : ∃ M, WindowOK θ ρ lp lm M) :
    WindowOK θ ρ lp lm (window θ ρ lp lm) := by
  classical
  unfold window; rw [dif_pos h]; convert Nat.find_spec h

lemma window_min {θ ρ : ℝ} {lp lm : Fin n → ℝ} {M : ℕ} (h : WindowOK θ ρ lp lm M) :
    window θ ρ lp lm ≤ M := by
  classical
  unfold window; rw [dif_pos ⟨M, h⟩]; convert Nat.find_min' ⟨M, h⟩ h

/-- A window exists when no entry of `λ₊`, `λ₋` vanishes. -/
lemma exists_windowOK {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 1 < ρ) {lp lm : Fin n → ℝ}
    (hp : ∀ k, lp k ≠ 0) (hm : ∀ k, lm k ≠ 0) : ∃ M, WindowOK θ ρ lp lm M := by
  set f : Fin n → ℝ := fun k => |lm k| / (θ * |lp k|) + θ * |lp k| / |lm k|
  set X := ∑ k, f k
  have hρ2 : 1 < ρ ^ 2 := one_lt_pow₀ hρ two_ne_zero
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt X hρ2
  have hρ0 : 0 < ρ := by linarith
  have hz : ρ ^ (2 * (N : ℤ)) = (ρ ^ 2) ^ N := by
    rw [_root_.zpow_mul, zpow_natCast, zpow_ofNat]
  have hz' : ρ ^ (2 * (-(N : ℤ))) = ((ρ ^ 2) ^ N)⁻¹ := by
    rw [mul_neg, _root_.zpow_neg, hz]
  have hfX : ∀ k, f k ≤ X := fun k =>
    Finset.single_le_sum (f := f) (fun j _ => by positivity) (Finset.mem_univ k)
  refine ⟨N, fun k => ?_, fun k => ?_⟩
  · have hpk : 0 < |lp k| := abs_pos.2 (hp k)
    have h1 : |lm k| / (θ * |lp k|) < (ρ ^ 2) ^ N :=
      lt_of_le_of_lt (le_trans (le_add_of_nonneg_right (by positivity)) (hfX k)) hN
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [hz]; linarith
  · have hpk : 0 < |lp k| := abs_pos.2 (hp k)
    have hmk : 0 < |lm k| := abs_pos.2 (hm k)
    have h1 : θ * |lp k| / |lm k| < (ρ ^ 2) ^ N :=
      lt_of_le_of_lt (le_trans (le_add_of_nonneg_left (by positivity)) (hfX k)) hN
    rw [div_lt_iff₀ hmk] at h1
    have hpow : 0 < (ρ ^ 2) ^ N := by positivity
    rw [hz', mul_comm θ, mul_assoc, inv_mul_lt_iff₀ hpow]
    linarith

/-- **`certify` window** (from Lemma `gset`): for a basis `C` reached by moves, with obtuse
unitriangular Gram matrix in the order `π`, eigen-functionals `λ±` for `ρ^{±1}` and an axis
parameter `θ > 0` positive on `C` (`θλ₊(γ_i) + λ₋(γ_i) > 0`): if `certify` succeeds at some
`m ∈ ℤ`, it succeeds with every window `mmax ≥ M` for `WindowOK θ ρ λ₊ λ₋ M`. (Beyond `±M` the
sign patterns, hence the verdicts, are those at `±M`: `certify_stable_big`, `_small`.) -/
theorem certify_window {B : Mat n} (σ : Equiv.Perm (Fin n)) {C : Fin n → Vec n}
    (hC : Reachable (companionAt B σ + (companionAt B σ)ᵀ) C) (π : Equiv.Perm (Fin n))
    (hG1 : IsUnitri ((colMat (C ∘ π))ᵀ * companionAt B σ * colMat (C ∘ π)))
    (hG2 : ∀ a b, a < b → ((colMat (C ∘ π))ᵀ * companionAt B σ * colMat (C ∘ π)) a b ≤ 0)
    {ρ : ℝ} (hρ : 1 < ρ) {lp lm : Fin n → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      ρ * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      ρ⁻¹ * (lm ⬝ᵥ x))
    {θ : ℝ} (hθ : 0 < θ) (hpos : ∀ i, 0 < θ * (lp ⬝ᵥ vR (C i)) + lm ⬝ᵥ vR (C i))
    {M mmax : ℕ} (hM : WindowOK θ ρ lp lm M) (hmmax : M ≤ mmax) {m : ℤ}
    (hcert : CertifyAt B σ π C m) :
    (certify (companionAt B σ) (Matrix.of C) mmax).isSome := by
  have hU : IsUnitri (companionAt B σ) := companion_isUnitri (relabel σ B)
  have hρ0 : 0 < ρ := by linarith
  have key : ∀ m' : ℤ, m'.natAbs ≤ mmax → CertifyAt B σ π C m' →
      (certify (companionAt B σ) (Matrix.of C) mmax).isSome := by
    rintro m' hm' ⟨g, r, hg, hr, hne, hsc, hst⟩
    exact certify_complete hU π hm' hg r hr hne hsc hst
  by_cases h1 : m.natAbs ≤ mmax
  · exact key m h1 hcert
  push Not at h1
  rcases le_or_gt 0 m with h0 | h0
  · -- `m > M`: the pattern is `sgn λ₊`, as at `M`
    have hmM : (M : ℤ) ≤ m := by omega
    have hbig : ∀ k, |lm k| < θ * ρ ^ (2 * m) * |lp k| := by
      intro k
      have hle : ρ ^ (2 * (M : ℤ)) ≤ ρ ^ (2 * m) := zpow_le_zpow_right₀ hρ.le (by omega)
      have := hM.1 k
      have h2 : θ * ρ ^ (2 * (M : ℤ)) * |lp k| ≤ θ * ρ ^ (2 * m) * |lp k| := by
        gcongr
      linarith
    have := (certify_stable_big σ hρ0 hlp hlm hC hC hG1 hG2 hG1 hG2 hpos hpos hbig hM.1).1 hcert
    exact key M (by simpa using hmmax) this
  · -- `m < -M`: the pattern is `sgn λ₋`, as at `-M`
    have hmM : m ≤ -(M : ℤ) := by omega
    have hsmall : ∀ k, θ * ρ ^ (2 * m) * |lp k| < |lm k| := by
      intro k
      have hle : ρ ^ (2 * m) ≤ ρ ^ (2 * (-(M : ℤ))) := zpow_le_zpow_right₀ hρ.le (by omega)
      have := hM.2 k
      have h2 : θ * ρ ^ (2 * m) * |lp k| ≤ θ * ρ ^ (2 * (-(M : ℤ))) * |lp k| := by
        gcongr
      linarith
    have := (certify_stable_small σ hρ0 hlp hlm hC hC hG1 hG2 hG1 hG2 hpos hpos
      (by positivity) (by positivity) hsmall hM.2).1 hcert
    exact key (-(M : ℤ)) (by simpa using hmmax) this

/-- **The `certify` window computed from Sage's beacon data**: the least `M ∈ ℕ` such that
`s²λ₊^{2M}|v₊_k| > |v₋_k|` and `s²λ₊^{-2M}|v₊_k| < |v₋_k|` for all `k` (`0` if there is none). -/
noncomputable def sageWindow (s : ℚ) (lp : ℝ) (vp vm : Fin n → ℝ) : ℕ :=
  window ((s : ℝ) ^ 2) lp vp vm

lemma windowOK_abs {θ ρ : ℝ} {lp lm lm' : Fin n → ℝ} (h : ∀ k, |lm' k| = |lm k|) (M : ℕ) :
    WindowOK θ ρ lp lm' M ↔ WindowOK θ ρ lp lm M := by
  simp only [WindowOK, h]

lemma abs_sageVm (U : Mat n) (vp vm : Fin n → ℝ) (k : Fin n) : |sageVm U vp vm k| = |vm k| := by
  unfold sageVm; split_ifs <;> simp

/-! ### The window is exact for every input (no assumption on `B`) -/

/-- The roots of Sage's `charpoly c`, for any unitriangular `U`. -/
lemma aeval_charpoly_coxQ' {U : Mat n} (hU : IsUnitri U) (μ : ℂ) :
    aeval μ (coxQ U).charpoly = 0 ↔
      ((reflProd (U + Uᵀ) simple).charpoly.map (Int.castRingHom ℂ)).IsRoot μ := by
  rw [coxQ_eq hU, toQ, Matrix.charpoly_map, IsRoot.def, eval_map,
    show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap, aeval_def]
  rfl

lemma isRoot_of_left_eig' {M : Mat n} {v : Fin n → ℝ} {l : ℝ} (hv0 : v ≠ 0)
    (hv : v ᵥ* toReal M = l • v) : (M.charpoly.map (Int.castRingHom ℂ)).IsRoot (l : ℂ) := by
  have h1 : (toReal M)ᵀ *ᵥ v = l • v := by rw [mulVec_transpose, hv]
  have h2 := isRoot_of_realEig hv0 h1
  rw [charpoly_transpose, toReal, Matrix.charpoly_map] at h2
  have h3 := h2.map (f := Complex.ofRealHom)
  rwa [Polynomial.map_map] at h3

/-- For every `U = U(B', id)`, Sage's asserts force `λ₋ = λ₊⁻¹` ("Eigen tie" and the closure of the
roots under `μ ↦ μ⁻¹`), and `λ₊ > 1` when `λ₊ > 0`. -/
lemma eigenOK_lm_eq (B' : Mat n) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (h : EigenOK (companion B') lp lm vp vm) (hlp : 0 < lp) : lm = lp⁻¹ ∧ 1 < lp := by
  obtain ⟨hvp0, hvp, hvm0, hvm, ⟨μ0, hμ0, hμ0ne⟩, htie, hmin, -, -⟩ := h
  have hU : IsUnitri (companion B') := companion_isUnitri B'
  rw [coxQ_real hU] at hvp hvm
  have hroot := aeval_charpoly_coxQ' hU
  have hcci : reflProd (companion B' + (companion B')ᵀ) simple * coxPow hU (-1) = 1 := by
    have := (coxPow_inv hU 1).2; rwa [coxPow_one'] at this
  have hinv := fun μ (hμ : _) => isRoot_inv_of_inv hcci (charpoly_coxInv' B') (μ := μ) hμ
  have hlm0 : lm ≠ 0 := eigval_ne_zero hU hvm0 hvm
  -- `λ₋⁻¹` and `λ₊⁻¹` are roots
  have hlmi : ((reflProd (companion B' + (companion B')ᵀ) simple).charpoly.map
      (Int.castRingHom ℂ)).IsRoot ((lm : ℂ)⁻¹) := (hinv _ (isRoot_of_left_eig' hvm0 hvm)).2
  have hlpi : ((reflProd (companion B' + (companion B')ᵀ) simple).charpoly.map
      (Int.castRingHom ℂ)).IsRoot ((lp : ℂ)⁻¹) := (hinv _ (isRoot_of_left_eig' hvp0 hvp)).2
  have h1 := hmin _ ((hroot _).2 hlpi)
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlp] at h1
  have habs : 0 < |lm| := abs_pos.2 hlm0
  have heq : lm⁻¹ = lp := by
    by_contra hne
    have h2 := htie _ ((hroot _).2 hlmi) (by
      rw [← Complex.ofReal_inv]; exact_mod_cast hne)
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlp] at h2
    have h3 : lp ≤ |lm|⁻¹ := by rw [le_inv_comm₀ hlp habs]; exact h1
    linarith
  have hlm : lm = lp⁻¹ := by rw [← heq, inv_inv]
  refine ⟨hlm, ?_⟩
  have h4 := htie μ0 hμ0 hμ0ne
  have h5 := hmin μ0 hμ0
  rw [abs_of_pos hlp] at h4
  rw [hlm, abs_inv, abs_of_pos hlp] at h5
  have h6 : lp⁻¹ < lp := lt_of_le_of_lt h5 h4
  rw [inv_lt_iff_one_lt_mul₀ hlp] at h6
  nlinarith

/-- **The window is exact (for every input).** Let `U = U(B', id)` (`n ≥ 2`), `ψ` a beacon of
`beacon_vector(c, s, U)` with `λ₊ > 0` and no zero entry in `v₊`, `v₋`, and let the loop exit with
`C` such that no height `ψ(γ_i)` is `0` and `tri_order` succeeds. If `certify` succeeds for some
window, it succeeds for every window `mmax ≥ sageWindow s λ₊ v₊ v₋`. So replacing Sage's
`mmax = 40` by the computed window gives the answer of an unbounded search. -/
theorem certify_window_exact (B' : Mat n) (hn : 2 ≤ n) {s : ℚ} (hs : 0 < s) {lp lm : ℝ}
    {vp vm : Fin n → ℝ} (h : EigenOK (companion B') lp lm vp vm) (hlp : 0 < lp)
    (hvp : ∀ k, vp k ≠ 0) (hvm : ∀ k, vm k ≠ 0) {C : Fin n → Vec n}
    (hC : LoopEnds (companion B') (beaconOf (companion B') s vp vm) C)
    (hh : ∀ i, ev (beaconOf (companion B') s vp vm) (C i) ≠ 0)
    (htri : (tri_order (Matrix.of C * companion B' * (Matrix.of C)ᵀ)).isSome)
    (hcert : ∃ mmax, (certify (companion B') (Matrix.of C) mmax).isSome) :
    ∀ mmax, sageWindow s lp vp vm ≤ mmax → (certify (companion B') (Matrix.of C) mmax).isSome := by
  intro mmax hm
  set U := companion B'
  have hU : IsUnitri U := companion_isUnitri B'
  obtain ⟨hlm, hlp1⟩ := eigenOK_lm_eq B' h hlp
  obtain ⟨-, hvpe, -, hvme, -⟩ := h
  rw [coxQ_real hU] at hvpe hvme
  set vm' := sageVm U vp vm
  have hvme' : vm' ᵥ* toReal (reflProd (U + Uᵀ) simple) = lp⁻¹ • vm' := by
    simp only [vm', sageVm]; split_ifs
    · rw [neg_vecMul, hvme, hlm, smul_neg]
    · rw [hvme, hlm]
  have heig : ∀ (v : Fin n → ℝ) (l : ℝ), v ᵥ* toReal (reflProd (U + Uᵀ) simple) = l • v →
      ∀ x, v ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = l * (v ⬝ᵥ x) := by
    intro v l hv x
    rw [dotProduct_mulVec, hv, smul_dotProduct, smul_eq_mul]
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 htri
  obtain ⟨π', -, hG1, hG2⟩ := tri_order_sound_gram hl
  obtain ⟨mmax0, hm0⟩ := hcert
  obtain ⟨m, hcm⟩ := Option.isSome_iff_exists.1 hm0
  have hγ : IsUnit (colMat C).det := isUnit_det_of_gram hU hG1
  obtain ⟨-, g, r, hg, hr, hne, hsc, hst⟩ := certify_sound hU hγ π' hcm
  have hreach := hC.reachable hU hn
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hθpos : ∀ i, 0 < (s : ℝ) ^ 2 * (vp ⬝ᵥ vR (C i)) + vm' ⬝ᵥ vR (C i) := by
    intro i
    have h0 := hC.spec.2.1 i
    have h1 : 0 < ev (beaconOf U s vp vm) (C i) := lt_of_le_of_ne h0 (Ne.symm (hh i))
    rw [beaconOf_eq, ev_eq_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul] at h1
    have h2 := mul_pos hs0 h1
    have e : (s : ℝ) * ((s : ℝ) * (vp ⬝ᵥ vR (C i)) + (s : ℝ)⁻¹ * (vm' ⬝ᵥ vR (C i))) =
        (s : ℝ) ^ 2 * (vp ⬝ᵥ vR (C i)) + vm' ⬝ᵥ vR (C i) := by
      field_simp
    linarith
  have hwin : WindowOK ((s : ℝ) ^ 2) lp vp vm' (sageWindow s lp vp vm) := by
    rw [windowOK_abs (abs_sageVm U vp vm), sageWindow]
    exact window_spec (exists_windowOK (by positivity) hlp1 hvp hvm)
  exact certify_window (B := B') (1 : Equiv.Perm (Fin n)) hreach π' hG1 hG2 hlp1
    (heig vp lp hvpe) (heig vm' lp⁻¹ hvme') (by positivity) hθpos hwin hm
    ⟨g, r, hg, hr, hne, hsc, hst⟩

/-! ### Descent at a transported order (every order of `Λ(B)`) -/

/-- The sign test of the writeup for a functional `l` at `U` (independent of the scale of `l`):
no zero entry, and `StOk` for the sign pattern of `l` up to a global sign. The `λ₊` test selects
the class `O⁺`, the `λ₋` test the class `O⁻` (writeup Theorem `select`). -/
def SignTest (U : Mat n) (l : Fin n → ℝ) : Prop :=
  (∀ k, l k ≠ 0) ∧ ∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ (l k))

lemma sgnZ_neg {x : ℝ} (hx : x ≠ 0) : sgnZ (-x) = -sgnZ x := by
  unfold sgnZ
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_pos (by linarith), if_neg (by linarith)]; norm_num
  · rw [if_neg (by linarith), if_pos h]

lemma signTest_neg {U : Mat n} {l : Fin n → ℝ} (h : SignTest U l) : SignTest U (-l) := by
  obtain ⟨hne, g, hg, hst⟩ := h
  refine ⟨fun k => by simpa using hne k, -g, by rcases hg with rfl | rfl <;> simp, ?_⟩
  convert hst using 2 with k
  simp only [Pi.neg_apply, sgnZ_neg (hne k)]; ring

lemma signTest_sageVm {U : Mat n} {vp vm : Fin n → ℝ} (h : SignTest U vm) :
    SignTest U (sageVm U vp vm) := by
  unfold sageVm; split_ifs
  · exact signTest_neg h
  · exact h

/-- Along the descent at a transported order with `ψ = η (φ_u ∘ L)`, `η > 0`, generic `u`, every
reached family has positive heights (its image under `L` lies in the positive system of `φ_u`). -/
lemma heights_pos_of_transport {B0 : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) (sd : SpectralData B0) (i0 : Fin n)
    {L U : Mat n} (hgram : Lᵀ * companion B0 * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B0) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B0) (fun a => L *ᵥ simple a) (reflMat (cartan B0) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    ∀ Γ, Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) Γ →
      ∀ i, 0 < ev ψ (Γ i) := by
  have hiso : Lᵀ * cartan B0 * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew0 hup0, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  have hφgen := phiU_generic' hskew0 hup0 hconn0 hwild0 sd hu hugen
  have hinv0 := TF.descent_start_inv hskew0 hup0 hconn0 hwild0 sd i0 hgram hU hroots hgen hη hu hugen hψ
  have hinv : ∀ Γ, Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) Γ →
      DInv B0 (phiU sd u) (fun a => L *ᵥ Γ a) := by
    intro Γ h
    induction h with
    | refl => exact hinv0
    | tail _ hstep ih => exact (dstep_transport hiso hη hψ hstep).inv hskew0 hφgen ih
  intro Γ h i
  rw [hψ]
  exact mul_pos hη ((hinv Γ h).pos i).2

/-- **Theorem B at a given transported order** (`TF.theoremB` with the seed order replaced by any
order `σ` with transport data `L`, e.g. any `σ ∈ Λ(B)`; the seed order's sign stability is
replaced by the `λ₊` or the `λ₋` sign test). Also: the entries of `λ±` are nonzero, and the
reached families have positive heights. -/
theorem theoremB_at {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) (sd : SpectralData B0) (σ : Equiv.Perm (Fin n))
    {L : Mat n} (hL : IsTransport B0 (companionAt B σ) L) :
    (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly = (coxeter B0).charpoly ∧
    ∀ (lp lm x0 : Fin n → ℝ),
      (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
        sd.ρ * (lp ⬝ᵥ x)) →
      (∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
        sd.ρ⁻¹ * (lm ⬝ᵥ x)) →
      (∀ z, (lp + lm) ⬝ᵥ z = chiR (companionAt B σ) x0 z) → 0 < chiR (companionAt B σ) x0 x0 →
      (∀ k, lp k ≠ 0) ∧ (∀ k, lm k ≠ 0) ∧
      ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
        (∀ chain : ℕ → (Fin n → Vec n),
          chain 0 = (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) →
          ¬ ∀ k, DStep (companionAt B σ + (companionAt B σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm)
            (chain k) (chain (k + 1))) ∧
        ∀ Γ, Relation.ReflTransGen
            (DStep (companionAt B σ + (companionAt B σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm))
            (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) Γ →
          (∀ i, 0 < ev ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (Γ i)) ∧
          ((∀ Γ', ¬ DStep (companionAt B σ + (companionAt B σ)ᵀ)
            ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) Γ Γ') →
          ∃ π' : Equiv.Perm (Fin n), IsUnitri (gramOf (companionAt B σ) Γ π') ∧
            (∀ a b, a < b → gramOf (companionAt B σ) Γ π' a b ≤ 0) ∧
            (SignTest (companionAt B σ) lp ∨ SignTest (companionAt B σ) lm →
              CertifyOK B σ π' Γ)) := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd⟩⟩
  have hF := axisFacts hskew0 hup0 hconn0 hwild0 sd
  obtain ⟨hgram, hroots, hgenL⟩ := hL
  set U := companionAt B σ
  have hUunit : IsUnitri U := companion_isUnitri _
  have hcox : coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hUunit hgram
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew0 hup0]
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter B0).charpoly :=
    (charpoly_eq_of_conj hdetL hcox).symm
  refine ⟨hcharp, fun lp lm x0 hlp hlm hx0 hpos => ?_⟩
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    TF.transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hcox hlp hlm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  have hκm : κm ≠ 0 := fun h => by rw [h, mul_zero] at hκ; exact lt_irrefl _ hκ
  have hLe : ∀ k, toReal L *ᵥ (Pi.single k 1 : Fin n → ℝ) = vR (L *ᵥ simple k) := by
    intro k
    rw [show (Pi.single k 1 : Fin n → ℝ) = vR (simple k) by
      ext j; simp [vR, simple, Pi.single_apply], toReal_mulVec]
  have hlpk : ∀ k, lp k = -κp * ev (pF sd) (L *ᵥ simple k) := by
    intro k
    have := hlp' (Pi.single k 1)
    rw [dotProduct_single, mul_one, hLe] at this
    rw [this, ev_eq_dotProduct, pF, neg_dotProduct]; ring
  have hlmk : ∀ k, lm k = -κm * ev (qF sd) (L *ᵥ simple k) := by
    intro k
    have := hlm' (Pi.single k 1)
    rw [dotProduct_single, mul_one, hLe] at this
    rw [this, ev_eq_dotProduct, qF, neg_dotProduct]; ring
  have hlp0 : ∀ k, lp k ≠ 0 := fun k => by
    rw [hlpk]; exact mul_ne_zero (neg_ne_zero.2 hκp) (hF.pq_ne (hroots k)).1
  have hlm0 : ∀ k, lm k ≠ 0 := fun k => by
    rw [hlmk]; exact mul_ne_zero (neg_ne_zero.2 hκm) (hF.pq_ne (hroots k)).2
  refine ⟨hlp0, hlm0, fun S hS hSpos => ?_⟩
  -- a generic value of `s`
  set A := -κm / κp
  have hA : 0 < A := by
    simp only [A]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hκp with h | h
    · right; exact ⟨by nlinarith, h⟩
    · left; exact ⟨by nlinarith, h⟩
  obtain ⟨s, hsS, hsgen⟩ := TF.exists_generic_s hskew0 hup0 sd hA S hS hSpos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
  obtain ⟨hu, hψ⟩ := DerivedModel.transport_axis sd hκ hlp' hlm' hs0
  have huA : -κm / (κp * (s : ℝ) ^ 2) = A / (s : ℝ) ^ 2 := by
    simp only [A]; field_simp
  rw [huA] at hu hψ
  refine ⟨s, hsS, ?_⟩
  set ψ := (s : ℝ) • lp + (s : ℝ)⁻¹ • lm
  set u := A / (s : ℝ) ^ 2
  have hψv : ∀ v : Vec n, ev ψ v = ((s : ℝ) * κp) * ev (phiU sd u) (L *ᵥ v) := by
    intro v; rw [ev_eq_dotProduct, ev_eq_dotProduct, hψ, toReal_mulVec]
  have hφgen := phiU_generic' hskew0 hup0 hconn0 hwild0 sd hu hsgen
  have hψe : ∀ a, ev ψ (simple a) ≠ 0 := by
    intro a; rw [hψv]
    exact mul_ne_zero (mul_ne_zero hs0.ne' hκp) (hφgen _ (hroots a))
  -- the final step: certificates at the output
  have hfinish : ∀ (Γ : Fin n → Vec n) (π' : Equiv.Perm (Fin n)),
      IsUnitri (gramOf U Γ π') → (∀ a b, a < b → gramOf U Γ π' a b ≤ 0) →
      (∃ (ks' : List (Fin n)) (π0 : Equiv.Perm (Fin n)),
        mutateSeq ks' B0 = relabel π0 (quiverOfGram (gramOf U Γ π'))) →
      (SignTest U lp ∨ SignTest U lm) → CertifyOK B σ π' Γ := by
    intro Γ π' hG1 hG2 ⟨ks', π0, hmut⟩ htest
    set G := gramOf U Γ π'
    have hconnQ : IsConnected (quiverOfGram G) := isConnected_of_mutateSeq_eq hconn0 hmut
    have hQskew := quiverOfGram_isSkew G
    have hQup := quiverOfGram_upper hG2
    have hcoxQ : reflProd (U + Uᵀ) simple * colMat (Γ ∘ π') =
        colMat (Γ ∘ π') * coxeter (quiverOfGram G) := by
      have := coxeter_conj_of_gram hUunit hG1 rfl
      rwa [coxeter, cartan_eq_companion_add hQskew hQup, companion_quiverOfGram hG1]
    have hdetP := det_isUnit_of_gram hUunit hG1 rfl
    have hcpQ : (coxeter (quiverOfGram G)).charpoly = (coxeter B0).charpoly := by
      rw [← charpoly_eq_of_conj hdetP hcoxQ, hcharp]
    have hpolyQ : coxPoly ℂ B0 = coxPoly ℂ (quiverOfGram G) :=
      coxPoly_eq_of_charpoly hcpQ.symm ℂ
    have hwildQ := isWild_of_coxPoly_eq hpolyQ hwild0
    obtain ⟨sdQ⟩ := spectralData_nonempty hQskew hQup hconnQ hwildQ
    have hρ : sd.ρ = sdQ.ρ := rho_eq_of_coxPoly_eq hpolyQ sd sdQ
    rcases htest with ⟨hne, g, hg, hst⟩ | ⟨hne, g, hg, hst⟩
    · exact certexists_plus σ π' rfl hG1 hG2 hconnQ hwildQ sdQ (lam := lp)
        (fun x => by rw [hlp x, hρ]) hne hg hst
    · exact certexists_minus σ π' rfl hG1 hG2 hconnQ hwildQ sdQ (lam := lm)
        (fun x => by rw [hlm x, hρ]) hne hg hst
  rcases lt_or_gt_of_ne hκp with hneg | hposκ
  · -- `η < 0`: run the descent for `-ψ` and negate
    have hψ' : ∀ v : Vec n, ev (-ψ) v = (-((s : ℝ) * κp)) * ev (phiU sd u) (L *ᵥ v) := by
      intro v; rw [ev_neg_fun, hψv]; ring
    have hη' : 0 < -((s : ℝ) * κp) := by nlinarith
    obtain ⟨hterm, hout⟩ := TF.prop_descent hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hroots
      hgenL hη' hu hsgen hψ'
    have hht := heights_pos_of_transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hroots
      hgenL hη' hu hsgen hψ'
    have hΓ0 : (fun a => -normPos ψ (simple a)) = fun a => normPos (-ψ) (simple a) := by
      funext a
      unfold normPos
      rw [ev_neg_fun]
      rcases lt_or_gt_of_ne (hψe a) with h | h
      · rw [if_pos h, if_neg (by linarith), neg_neg]
      · rw [if_neg (by linarith), if_pos (by linarith)]
    refine ⟨fun chain h0 hchain => ?_, fun Γ hreach => ?_⟩
    · refine hterm (fun k i => -chain k i) ?_ (fun k => dstep_neg (hchain k))
      rw [← hΓ0]; funext a; simp [h0]
    · have hreach' : Relation.ReflTransGen (DStep (U + Uᵀ) (-ψ))
          (fun a => normPos (-ψ) (simple a)) (fun i => -Γ i) := by
        rw [← hΓ0]
        induction hreach with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail (dstep_neg hstep)
      refine ⟨fun i => ?_, fun hΓterm => ?_⟩
      · have := hht _ hreach' i
        rwa [ev_neg_neg] at this
      have hterm' : ∀ Γ', ¬ DStep (U + Uᵀ) (-ψ) (fun i => -Γ i) Γ' := by
        intro Γ' h
        have := dstep_neg h
        simp only [neg_neg] at this
        exact hΓterm _ this
      obtain ⟨π', hG1, hG2, hmut⟩ := hout _ hreach' hterm'
      rw [show (colMat ((fun i => -Γ i) ∘ π'))ᵀ * U * colMat ((fun i => -Γ i) ∘ π') =
        gramOf U Γ π' from gramOf_neg U Γ π'] at hG1 hG2 hmut
      exact ⟨π', hG1, hG2, hfinish Γ π' hG1 hG2 hmut⟩
  · have hη : 0 < (s : ℝ) * κp := mul_pos hs0 hposκ
    obtain ⟨hterm, hout⟩ := TF.prop_descent hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hroots
      hgenL hη hu hsgen hψv
    have hht := heights_pos_of_transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hroots
      hgenL hη hu hsgen hψv
    refine ⟨hterm, fun Γ hreach => ⟨hht Γ hreach, fun hΓterm => ?_⟩⟩
    obtain ⟨π', hG1, hG2, hmut⟩ := hout Γ hreach hΓterm
    exact ⟨π', hG1, hG2, hfinish Γ π' hG1 hG2 hmut⟩

/-! ### Termination -/

/-- No infinite chain of descent steps starts at the normalized simple family, whichever pairs are
chosen (in particular `descend`'s first pairs). -/
def NoInfiniteDescent (U : Mat n) (ψ : Fin n → ℝ) : Prop :=
  ∀ chain : ℕ → (Fin n → Vec n), chain 0 = initFamily ψ →
    ¬ ∀ k, DStep (U + Uᵀ) ψ (chain k) (chain (k + 1))

lemma iterDescend_succ (A : Mat n) (ψ : Fin n → ℝ) (k : ℕ) (C : Fin n → Vec n) :
    iterDescend A ψ (k + 1) C =
      (iterDescend A ψ k C).bind fun C' => (descend A ψ C').map fun r => r.2.2 := by
  rw [iterDescend_add]
  congr 1; funext C'
  simp only [iterDescend]
  cases descend A ψ C' <;> rfl

/-- **(T) from the absence of infinite descent chains**: the `while True` loop halts. -/
theorem halts_of_noInfiniteDescent {U : Mat n} {ψ : Fin n → ℝ} (h : NoInfiniteDescent U ψ) :
    Halts U ψ := by
  by_contra hH
  have hnext : ∀ k C, iterDescend (U + Uᵀ) ψ k (initFamily ψ) = some C →
      descend (U + Uᵀ) ψ C ≠ none := by
    intro k C hk hd
    exact hH ⟨C, k, hk, hd⟩
  have hex : ∀ k, ∃ C, iterDescend (U + Uᵀ) ψ k (initFamily ψ) = some C := by
    intro k
    induction k with
    | zero => exact ⟨_, rfl⟩
    | succ k ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨⟨i, j, C'⟩, hd⟩ := Option.ne_none_iff_exists'.1 (hnext k C hC)
      exact ⟨C', by rw [iterDescend_succ, hC, Option.bind_some, hd]; rfl⟩
  choose chain hchain using hex
  have h0 : chain 0 = initFamily ψ := by
    have := hchain 0
    simp only [iterDescend, Option.some.injEq] at this
    exact this.symm
  refine h chain h0 fun k => ?_
  have hk := hchain k
  have hk1 := hchain (k + 1)
  rw [iterDescend_succ, hk, Option.bind_some] at hk1
  obtain ⟨⟨i, j, C'⟩, hd, he⟩ := Option.map_eq_some_iff.1 hk1
  simp only at he
  subst he
  exact descend_some_dstep (iterDescend_spec k (initFamily_heights ψ) hk).2 hd

/-! ### (N) + (T) -/

/-- The core statement: `TF.theoremB`'s order `σ`, its characteristic polynomial, and (N)+(T) for
every `s`-independent eigen choice. -/
theorem no_core {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) (sd : SpectralData B0) :
    ∃ σ : Equiv.Perm (Fin n),
      (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly = (coxeter B0).charpoly ∧
      ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm →
      ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
        NoInfiniteDescent (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        Halts (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        ∃ M : ℕ, ∀ mmax, M ≤ mmax →
          Returns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax true := by
  obtain ⟨σ, hcp, hB⟩ := TF.theoremB hskew0 hup0 hconn0 hwild0 hks sd
  refine ⟨σ, hcp, fun lp lm vp vm h S hS hSpos => ?_⟩
  obtain ⟨-, -, hvp, hvm, x0, hx0, hpos⟩ :=
    eigenOK_theoremB hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp h
  obtain ⟨-, -, hSs⟩ := hB vp (sageVm (companionAt B σ) vp vm) x0 hvp hvm hx0 hpos
  obtain ⟨s, hsS, hterm, hout⟩ := hSs S hS hSpos
  set U := companionAt B σ
  have hψ : beaconOf U s vp vm = (s : ℝ) • vp + (s : ℝ)⁻¹ • sageVm U vp vm := beaconOf_eq U s vp vm
  have hnoinf : NoInfiniteDescent U (beaconOf U s vp vm) := by
    rw [hψ]; exact hterm
  have hhalt := halts_of_noInfiniteDescent hnoinf
  refine ⟨s, hsS, hnoinf, hhalt, ?_⟩
  obtain ⟨C, hC⟩ := hhalt
  obtain ⟨hch, -, hfin⟩ := hC.spec
  rw [hψ] at hch hfin
  obtain ⟨π', hG1, hG2, -, m, g, r, hg, hr, hne, hsc, hst⟩ := hout C hch hfin
  refine ⟨m.natAbs, fun mmax hm => ⟨C, hC, ?_⟩⟩
  have hU : IsUnitri U := companion_isUnitri _
  simp only [finalTest, Bool.and_eq_true]
  exact ⟨tri_order_complete_gram ⟨π', hG1, hG2⟩, certify_complete hU π' hm hg r hr hne hsc hst⟩

/-- **(N)+(T) for every eigenvector choice made before `s` is read** (any algorithm, not only
Sage's echelon form). Let `B` be mutation equivalent to a connected wild acyclic upper labelled
`B⁰`. There is an order `σ` such that for every choice of eigen data `(λ±, v±)` passing the
asserts of `beacon_vector` for `U = U(B, σ)`, among any `n + 1` distinct positive rationals some
`s` gives a beacon `ψ = beaconOf U s v₊ v₋` with: no infinite descent chain (T), the loop halts,
and `Returns U ψ mmax true` for all `mmax ≥ M` (N). -/
theorem no_of_eigenOK {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ),
      EigenOK (companionAt B σ) lp lm vp vm →
      ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
        NoInfiniteDescent (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        Halts (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        ∃ M : ℕ, ∀ mmax, M ≤ mmax →
          Returns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax true := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨σ, -, h⟩ := no_core hskew0 hup0 hconn0 hwild0 hks sd
  exact ⟨σ, h⟩

/-- **(N)+(T) for the program as written** (beacons of `beacon_vector`, `BeaconOK`). Let `B` be
mutation equivalent to a connected wild acyclic upper labelled `B⁰`. There is an order `σ` such
that, for `U = U(B, σ)`, among any `n + 1` distinct positive rationals some `s` has: Sage's
`beacon_vector(c, s, U)` returns (no assert fails), and for every beacon `ψ` it can return, no
infinite descent chain starts at the normalized simple family (T), the loop halts, and the program
returns `True` for every `certify` window `mmax ≥ M` (N). (`ψ` is in fact unique:
`eigenOK_unique`.) -/
theorem no {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) :
    ∃ σ : Equiv.Perm (Fin n), ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
      ∃ M : ℕ, (∃ ψ, BeaconOK (companionAt B σ) s ψ) ∧ ∀ ψ, BeaconOK (companionAt B σ) s ψ →
        NoInfiniteDescent (companionAt B σ) ψ ∧ Halts (companionAt B σ) ψ ∧
        ∀ mmax, M ≤ mmax → Returns (companionAt B σ) ψ mmax true := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨σ, hcp, h⟩ := no_core hskew0 hup0 hconn0 hwild0 hks sd
  refine ⟨σ, fun S hS hSpos => ?_⟩
  obtain ⟨ψ1, -, lp, lm, vp, vm, he, ep, em, -⟩ :=
    beaconOK_exists hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp one_pos
  obtain ⟨s, hsS, hnoinf, hhalt, M, hM⟩ := h lp lm vp vm he S hS hSpos
  refine ⟨s, hsS, M, beaconOK_exists hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp (hSpos s hsS),
    fun ψ hψ => ?_⟩
  obtain ⟨-, lp', lm', vp', vm', he', ep', em', rfl⟩ := hψ
  obtain ⟨rfl, rfl⟩ :=
    eigenOK_unique hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he he' ep em ep' em'
  exact ⟨hnoinf, hhalt, hM⟩

/-- (N) for `RunsWith`: on such `s`, for `mmax ≥ M` the program returns `True` (for some, indeed
every, beacon Sage can compute), and never `False`. -/
theorem no_runsWith {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) :
    ∃ σ : Equiv.Perm (Fin n), ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
      ∃ M : ℕ, ∀ mmax, M ≤ mmax →
        RunsWith (companionAt B σ) s mmax true ∧ ¬ RunsWith (companionAt B σ) s mmax false := by
  obtain ⟨σ, h⟩ := no hskew0 hup0 hconn0 hwild0 hks
  refine ⟨σ, fun S hS hSpos => ?_⟩
  obtain ⟨s, hsS, M, ⟨ψ0, hψ0⟩, hM⟩ := h S hS hSpos
  refine ⟨s, hsS, M, fun mmax hm => ⟨⟨ψ0, hψ0, (hM ψ0 hψ0).2.2 mmax hm⟩, fun ⟨ψ, hψ, hret⟩ => ?_⟩⟩
  have := Returns.unique hret ((hM ψ hψ).2.2 mmax hm)
  exact Bool.false_ne_true this

/-! ### (N)+(T) at every order of the selected classes, with an explicit window -/

lemma two_le_of_wild {B0 : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hwild0 : IsWild B0) : 2 ≤ n := by
  obtain ⟨z, hz⟩ := wild_deg3 hskew0 hup0 hwild0
  by_contra h
  push Not at h
  have hall : ∀ x : Fin n, x = z := fun x => Fin.ext (by omega)
  have hzz : B0 z z = 0 := by have := hskew0 z z; omega
  have : ∑ x, |B0 z x| = 0 := Finset.sum_eq_zero fun x _ => by rw [hall x, hzz, abs_zero]
  omega

/-- **(N)+(T) at a transported order, with the explicit window.** For an order `σ` with transport
data (e.g. any `σ ∈ Λ(B)`), every `s`-independent eigen choice passing the `λ₊` or the `λ₋` sign
test, and `n + 1` distinct positive rationals: some `s` gives no infinite descent chain, a halting
loop, and `Returns U ψ mmax true` for every `mmax ≥ sageWindow s λ₊ v₊ v₋`. -/
theorem no_at {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) (sd : SpectralData B0) (σ : Equiv.Perm (Fin n))
    {L : Mat n} (hL : IsTransport B0 (companionAt B σ) L) :
    (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly = (coxeter B0).charpoly ∧
    ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm →
      SignTest (companionAt B σ) vp ∨ SignTest (companionAt B σ) vm →
      ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
        NoInfiniteDescent (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        Halts (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        ∀ mmax, sageWindow s lp vp vm ≤ mmax →
          Returns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax true := by
  obtain ⟨hcp, hB⟩ := theoremB_at hskew0 hup0 hconn0 hwild0 sd σ hL
  refine ⟨hcp, fun lp lm vp vm h htest S hS hSpos => ?_⟩
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri _
  obtain ⟨hlpρ, -, hvp, hvm, x0, hx0, hpos⟩ :=
    eigenOK_theoremB hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp h
  obtain ⟨hp0, hm0, hrest⟩ := hB vp (sageVm U vp vm) x0 hvp hvm hx0 hpos
  have htest' : SignTest U vp ∨ SignTest U (sageVm U vp vm) :=
    htest.imp id signTest_sageVm
  obtain ⟨s, hsS, hterm, hout⟩ := hrest S hS hSpos
  have hψ : beaconOf U s vp vm = (s : ℝ) • vp + (s : ℝ)⁻¹ • sageVm U vp vm := beaconOf_eq U s vp vm
  have hnoinf : NoInfiniteDescent U (beaconOf U s vp vm) := by rw [hψ]; exact hterm
  have hhalt := halts_of_noInfiniteDescent hnoinf
  refine ⟨s, hsS, hnoinf, hhalt, fun mmax hm => ?_⟩
  obtain ⟨C, hC⟩ := hhalt
  refine ⟨C, hC, ?_⟩
  have hreachC := hC.reachable hU (two_le_of_wild hskew0 hup0 hwild0)
  obtain ⟨hch, -, hfin⟩ := hC.spec
  rw [hψ] at hch hfin
  obtain ⟨hheights, hterminal⟩ := hout C hch
  obtain ⟨π', hG1, hG2, hcert⟩ := hterminal hfin
  obtain ⟨m, g, r, hg, hr, hne, hsc, hst⟩ := hcert htest'
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
  have hθpos : ∀ i, 0 < (s : ℝ) ^ 2 * (vp ⬝ᵥ vR (C i)) + sageVm U vp vm ⬝ᵥ vR (C i) := by
    intro i
    have h1 := hheights i
    rw [ev_eq_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at h1
    have h2 := mul_pos hs0 h1
    have e : (s : ℝ) * ((s : ℝ) * (vp ⬝ᵥ vR (C i)) + (s : ℝ)⁻¹ * (sageVm U vp vm ⬝ᵥ vR (C i))) =
        (s : ℝ) ^ 2 * (vp ⬝ᵥ vR (C i)) + sageVm U vp vm ⬝ᵥ vR (C i) := by
      field_simp
    linarith
  have hm0' : ∀ k, vm k ≠ 0 := fun k h0 => hm0 k (by
    rw [← abs_eq_zero, abs_sageVm, h0, abs_zero])
  have hwin : WindowOK ((s : ℝ) ^ 2) sd.ρ vp (sageVm U vp vm) (sageWindow s lp vp vm) := by
    rw [windowOK_abs (abs_sageVm U vp vm), sageWindow, hlpρ]
    exact window_spec (exists_windowOK (by positivity) sd.one_lt hp0 hm0')
  simp only [finalTest, Bool.and_eq_true]
  exact ⟨tri_order_complete_gram ⟨π', hG1, hG2⟩,
    certify_window σ hreachC π' hG1 hG2 sd.one_lt hvp hvm (by positivity) hθpos hwin hm
      ⟨g, r, hg, hr, hne, hsc, hst⟩⟩

/-- `U` is in a class selected by the Perron rule: Sage's eigen data at `U` exist and pass the
`λ₊` sign test (`U ∈ O⁺`, the class of the writeup's Algorithm `Select`) or the `λ₋` sign test
(`U ∈ O⁻`). By Theorem `select`, each of `O⁺`, `O⁻` is one class of `Λ(B)` (orders up to exchanges
of adjacent unjoined vertices). -/
def SageSelected (U : Mat n) : Prop :=
  ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK U lp lm vp vm ∧ IsEchelon vp ∧ IsEchelon vm ∧
    (SignTest U vp ∨ SignTest U vm)

/-- **(N)+(T) at every order of the selected classes, with the explicit window.** Let `B` be
mutation equivalent to a connected wild acyclic upper labelled `B⁰`, and let `σ ∈ Λ(B)` be an order
whose class passes the `λ₊` or the `λ₋` sign test (`SageSelected`: the user's "best class"). Then
among any `n + 1` distinct positive rationals some `s` has: `beacon_vector(c, s, U)` returns, and
for every beacon it can return (eigen data `λ±`, `v±`), no infinite descent chain starts at the
normalized simple family, the loop halts, and the program returns `True` for every `certify`
window `mmax ≥ sageWindow s λ₊ v₊ v₋`. -/
theorem no_best_class {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ)
    (hsel : SageSelected (companionAt B σ)) :
    ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
      (∃ ψ, BeaconOK (companionAt B σ) s ψ) ∧
      ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp →
        IsEchelon vm →
        NoInfiniteDescent (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        Halts (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        ∀ mmax, sageWindow s lp vp vm ≤ mmax →
          Returns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax true := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (pos_of_wild hwild0).ne'
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew0 hup0 hks hσ
  obtain ⟨hcp, h⟩ := no_at hskew0 hup0 hconn0 hwild0 sd σ hL
  obtain ⟨lp, lm, vp, vm, he, ep, em, htest⟩ := hsel
  intro S hS hSpos
  obtain ⟨s, hsS, hnoinf, hhalt, hret⟩ := h lp lm vp vm he htest S hS hSpos
  refine ⟨s, hsS, beaconOK_exists hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp (hSpos s hsS),
    fun lp' lm' vp' vm' he' ep' em' => ?_⟩
  obtain ⟨rfl, rfl⟩ :=
    eigenOK_unique hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he he' ep em ep' em'
  obtain ⟨hlp, -⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he
  obtain ⟨hlp', -⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he'
  rw [show lp' = lp by rw [hlp, hlp']]
  exact ⟨hnoinf, hhalt, hret⟩

/-- **(T) at every order of `Λ(B)`** (no sign test needed). For every `σ ∈ Λ(B)` and every
eigen choice of `beacon_vector`, among any `n + 1` distinct positive rationals some `s` gives: no
infinite descent chain, a halting loop, and an exit family that passes `tri_order` (obtuse and
unitriangular in some order). Only `certify` needs the selected class. -/
theorem halts_lambda {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ) :
    ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm →
      ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
        NoInfiniteDescent (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        ∃ C, LoopEnds (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) C ∧
          (tri_order (Matrix.of C * companionAt B σ * (Matrix.of C)ᵀ)).isSome := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (pos_of_wild hwild0).ne'
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew0 hup0 hks hσ
  obtain ⟨hcp, hB⟩ := theoremB_at hskew0 hup0 hconn0 hwild0 sd σ hL
  intro lp lm vp vm h S hS hSpos
  set U := companionAt B σ
  obtain ⟨-, -, hvp, hvm, x0, hx0, hpos⟩ :=
    eigenOK_theoremB hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp h
  obtain ⟨-, -, hrest⟩ := hB vp (sageVm U vp vm) x0 hvp hvm hx0 hpos
  obtain ⟨s, hsS, hterm, hout⟩ := hrest S hS hSpos
  have hψ : beaconOf U s vp vm = (s : ℝ) • vp + (s : ℝ)⁻¹ • sageVm U vp vm := beaconOf_eq U s vp vm
  have hnoinf : NoInfiniteDescent U (beaconOf U s vp vm) := by rw [hψ]; exact hterm
  obtain ⟨C, hC⟩ := halts_of_noInfiniteDescent hnoinf
  refine ⟨s, hsS, hnoinf, C, hC, ?_⟩
  obtain ⟨hch, -, hfin⟩ := hC.spec
  rw [hψ] at hch hfin
  obtain ⟨π', hG1, hG2, -⟩ := (hout C hch).2 hfin
  exact tri_order_complete_gram ⟨π', hG1, hG2⟩

/-! ### The class `O⁺` (Theorem `select`) -/

lemma isSkew_of_mutateSeq {B0 B : Mat n} (hskew0 : IsSkew B0) {ks : List (Fin n)}
    {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B) : IsSkew B := by
  have h := isSkew_relabel (hks ▸ mutateSeq_isSkew ks hskew0) π.symm
  rwa [relabel_symm] at h

lemma coxeter_mul_transport {B0 U L : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hL : IsTransport B0 U L) (hU : IsUnitri U) :
    coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
  have := coxeter_conj_of_gram (companion_isUnitri B0) hU hL.1
  show reflProd (cartan B0) simple * _ = _
  rwa [cartan_eq_companion_add hskew0 hup0]

/-- Sage's `v₊` at a transported order is `κ₊ (ℓ⁺ ∘ L)` with `κ₊ ≠ 0`. -/
lemma vp_eq_transport {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) (sd : SpectralData B0) {σ : Equiv.Perm (Fin n)}
    {L : Mat n} (hL : IsTransport B0 (companionAt B σ) L)
    (hcp : (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly =
      (coxeter B0).charpoly)
    {lp lm : ℝ} {vp vm : Fin n → ℝ} (h : EigenOK (companionAt B σ) lp lm vp vm) :
    (∀ x, vp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ * (vp ⬝ᵥ x)) ∧
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ v, vp ⬝ᵥ v = κ * (ellP sd ⬝ᵥ (toReal L *ᵥ v)) := by
  obtain ⟨-, -, hvp, hvm, x0, hx0, hpos⟩ :=
    eigenOK_theoremB hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp h
  have hU : IsUnitri (companionAt B σ) := companion_isUnitri _
  obtain ⟨κp, κm, hκ, hlp', -⟩ := TF.transport hskew0 hup0 hconn0 hwild0 sd
    ⟨0, pos_of_spectralData sd⟩ hL.1 hU (coxeter_mul_transport hskew0 hup0 hL hU) hvp hvm hx0 hpos
  exact ⟨hvp, κp, fun h0 => by rw [h0, zero_mul] at hκ; exact lt_irrefl _ hκ, hlp'⟩

/-- **`O⁺` is a single class** (Theorem `select`, uniqueness): two orders of `Λ(B)` at which
Sage's `v₊` passes the `λ₊` sign test induce the same orientation of every arrow of `B` (they
differ by exchanges of adjacent unjoined vertices). -/
theorem selected_plus_sameOr {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) {σ1 σ2 : Equiv.Perm (Fin n)} (h1 : InLambda B σ1)
    (h2 : InLambda B σ2)
    (ht1 : ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ1) lp lm vp vm ∧
      SignTest (companionAt B σ1) vp)
    (ht2 : ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ2) lp lm vp vm ∧
      SignTest (companionAt B σ2) vp) :
    SameOr B σ1 σ2 := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  have hB := isSkew_of_mutateSeq hskew0 hks
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (pos_of_wild hwild0).ne'
  obtain ⟨L1, hL1⟩ := isTransport_of_inLambda' hskew0 hup0 hks h1
  obtain ⟨L2, hL2⟩ := isTransport_of_inLambda' hskew0 hup0 hks h2
  have hcp1 := (theoremB_at hskew0 hup0 hconn0 hwild0 sd σ1 hL1).1
  have hcp2 := (theoremB_at hskew0 hup0 hconn0 hwild0 sd σ2 hL2).1
  obtain ⟨lp1, lm1, vp1, vm1, he1, hne1, g1, hg1, hst1⟩ := ht1
  obtain ⟨lp2, lm2, vp2, vm2, he2, hne2, g2, hg2, hst2⟩ := ht2
  obtain ⟨heig1, κ1, hκ1, hκv1⟩ := vp_eq_transport hskew0 hup0 hconn0 hwild0 sd hL1 hcp1 he1
  obtain ⟨heig2, κ2, hκ2, hκv2⟩ := vp_eq_transport hskew0 hup0 hconn0 hwild0 sd hL2 hcp2 he2
  have hz : ∀ (σ : Equiv.Perm (Fin (m + 1))) (v : Fin (m + 1) → ℝ), ∃ z : Fin (m + 1) → ℝ,
      ∀ w, chiR (companionAt B σ) z w = v ⬝ᵥ w := fun σ v =>
    ⟨_, fun w => ((chiR_signForm (companion_isUnitri _) v).1 w).symm⟩
  obtain ⟨z1, hz1⟩ := hz σ1 vp1
  obtain ⟨z2, hz2⟩ := hz σ2 vp2
  refine select_unique' hskew0 hup0 hconn0 hwild0 sd 0 hB (fun ℓ w hw => ?_) hL1 hL2 hκ1 hκ2
    hκv1 hκv2 heig1 heig2 hne1 hne2 hg1 hg2 hst1 hst2 hz1 hz2
  rw [h1 ℓ w hw, h2 ℓ w hw]

/-- **`O⁺` is nonempty** (Theorem `select`, existence): some order of `Λ(B)` is selected, with
Sage's `v₊` passing the `λ₊` sign test. -/
theorem selected_plus_exists {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) :
    ∃ σ, InLambda B σ ∧ ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ),
      EigenOK (companionAt B σ) lp lm vp vm ∧ IsEchelon vp ∧ IsEchelon vm ∧
      SignTest (companionAt B σ) vp := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨o, L, ho, hL, hne, hst⟩ :=
    select_exists' hskew0 hup0 hconn0 hwild0 sd ⟨0, pos_of_spectralData sd⟩ hks
  have hcp := (theoremB_at hskew0 hup0 hconn0 hwild0 sd o hL).1
  obtain ⟨ψ, -, lp, lm, vp, vm, he, ep, em, -⟩ :=
    beaconOK_exists hskew0 hup0 hconn0 hwild0 sd (relabel o B) hcp one_pos
  obtain ⟨-, κ, hκ, hκv⟩ := vp_eq_transport hskew0 hup0 hconn0 hwild0 sd hL hcp he
  have hvpk : ∀ a, vp a = κ * ev (ellP sd) (L *ᵥ simple a) := by
    intro a
    have := hκv (Pi.single a 1)
    rw [dotProduct_single, mul_one] at this
    rw [this, ev_eq_dotProduct, ← toReal_mulVec]
    congr 3
    ext j; simp [vR, simple, Pi.single_apply]
  refine ⟨o, ho, lp, lm, vp, vm, he, ep, em, fun a => ?_, sgnZ κ, sgnZ_pm κ, ?_⟩
  · rw [hvpk]; exact mul_ne_zero hκ (hne a)
  · have hsq : sgnZ κ * sgnZ κ = 1 := by rcases sgnZ_pm κ with h | h <;> rw [h] <;> norm_num
    convert hst using 2 with a
    rw [hvpk, sgnZ_mul hκ (hne a), ← mul_assoc, hsq, one_mul]
    rfl

/-- **(N)+(T) at the class `O⁺`**, packaged: `O⁺` (the orders of `Λ(B)` at which Sage's `v₊`
passes the `λ₊` test) is nonempty, is one class, and at each of its orders (N)+(T) hold with the
explicit window (`no_best_class`). -/
theorem no_plus_class {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) :
    (∃ σ, InLambda B σ ∧ SageSelected (companionAt B σ)) ∧
    (∀ σ1 σ2, InLambda B σ1 → InLambda B σ2 →
      (∃ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ1) lp lm vp vm ∧
        SignTest (companionAt B σ1) vp) →
      (∃ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ2) lp lm vp vm ∧
        SignTest (companionAt B σ2) vp) → SameOr B σ1 σ2) ∧
    ∀ σ, InLambda B σ → SageSelected (companionAt B σ) →
      ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
        (∃ ψ, BeaconOK (companionAt B σ) s ψ) ∧
        ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp →
          IsEchelon vm →
          NoInfiniteDescent (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
          Halts (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
          ∀ mmax, sageWindow s lp vp vm ≤ mmax →
            Returns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax true := by
  refine ⟨?_, fun σ1 σ2 h1 h2 ht1 ht2 =>
    selected_plus_sameOr hskew0 hup0 hconn0 hwild0 hks h1 h2 ht1 ht2,
    fun σ hσ hsel => no_best_class hskew0 hup0 hconn0 hwild0 hks hσ hsel⟩
  obtain ⟨σ, hσ, lp, lm, vp, vm, he, ep, em, ht⟩ := selected_plus_exists hskew0 hup0 hconn0 hwild0 hks
  exact ⟨σ, hσ, lp, lm, vp, vm, he, ep, em, Or.inl ht⟩

end QuiverMutation.UserImpl
