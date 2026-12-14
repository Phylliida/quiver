import QuiverMutation.DyadicDecide.Scope

/-!
# Python's cleared beacon row is a nonzero multiple of Sage's beacon (DYAD2)

`xRow_eq_beacon`: `x = κ • beaconOfR U (sageS n) v₊ v₋` with `κ = sgn(a)|a||b| s ≠ 0`, where `λ₊ = a v₊`,
`λ₋ = b v₋`. Sage's flip `sageVm` equals `sgn(a) sgn(b) v₋` because Python's relative sign makes
`(λ₊ + λ₋)U⁻¹(λ₊ + λ₋)ᵀ > 0`, and `signForm(v₊ + v₋)` is that form divided by `ab` (all four vectors are
isotropic eigenvectors).
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

lemma toReal_inv_of {U Ui : Mat n} (hUi : Ui * U = 1) : toReal Ui = (toReal U)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← toReal_mul, hUi]; ext i j; simp [toReal, Matrix.one_apply]

lemma bqR_eq_signForm {U Ui : Mat n} (hUi : Ui * U = 1) (w : Fin n → ℝ) :
    bqR Ui w w = UserImpl.signForm U w := by
  rw [bqR_eq, UserImpl.signForm, toReal_inv_of hUi, show UserImpl.toR U = toReal U from rfl,
    ← Matrix.transpose_nonsing_inv, dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- The first nonzero entry of a multiple of an echelon vector is the multiplier. -/
lemma first_eq_mult {lam v : Fin n → ℝ} {a : ℝ} (ha : a ≠ 0) (hv : UserImpl.IsEchelon v) (h : lam = a • v) {i : Fin n}
    (hi0 : lam i ≠ 0) (hlt : ∀ j, j < i → lam j = 0) : lam i = a := by
  obtain ⟨k0, hk1, hk0⟩ := hv
  rcases lt_trichotomy i k0 with h1 | h1 | h1
  · exact absurd (by rw [h, Pi.smul_apply, hk0 i h1, smul_zero]) hi0
  · rw [h1, h, Pi.smul_apply, hk1, smul_eq_mul, mul_one]
  · have := hlt k0 h1
    rw [h, Pi.smul_apply, hk1, smul_eq_mul, mul_one] at this
    exact absurd this ha

section Beacon

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (sd : SpectralData B0) {L : Mat n} {e : EO n}
  (hgram : Lᵀ * companion B0 * L = e.U) (hU : IsUnitri e.U)

include hskew hup hgram hU in
/-- **Python's cleared beacon row is `s a |b|` times Sage's beacon.** -/
theorem xRow_eq_beacon (hUi : e.Ui * e.U = 1) (heps : e.eps = 1 ∨ e.eps = -1)
    (hq : 0 < (e.eps : ℝ) * LP.eval sd.ρ (qPoly e.Ui fun j => LP.add (lpPoly e.U e.rp j) (lmPoly e.U e.rm j)))
    {vp0 vm0 : Fin n → ℝ} (ep : UserImpl.IsEchelon vp0) (em : UserImpl.IsEchelon vm0) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hPa : lamP e sd.ρ = a • vp0) (hMb : lamM e sd.ρ = b • vm0)
    {pr : Fin n → List ℤ × List ℤ} {i j : Fin n} (hi : firstNZ e.U (lpRow e) = some i)
    (hj : firstNZ e.U (lmRow e) = some j)
    (hev : ∀ k, LP.eval sd.ρ (pr k).1 = LP.eval sd.ρ (lpRow e k) * |LP.eval sd.ρ (lmRow e j)| ∧
      LP.eval sd.ρ (pr k).2 = LP.eval sd.ρ (lmRow e k) * |LP.eval sd.ρ (lpRow e i)|) :
    xRow pr sd.ρ = (UserImpl.sageS n * a * |b|) • UserImpl.beaconOfR e.U (UserImpl.sageS n) vp0 vm0 := by
  have hexact := sgnR_eq hskew hup sd hgram hU
  -- the first nonzero entries are `a` and `b`
  have hPi : lamP e sd.ρ i = a := by
    refine first_eq_mult ha ep hPa ?_ (fun j hj' => ?_)
    · have := List.find?_some hi; simp only [bne_iff_ne, ne_eq] at this
      rw [hexact] at this; exact sign_ne_zero.1 this
    · have := firstNZ_lt hi j hj'; rw [hexact] at this; exact sign_eq_zero_iff.1 this
  have hMj : lamM e sd.ρ j = b := by
    refine first_eq_mult hb em hMb ?_ (fun k hk => ?_)
    · have := List.find?_some hj; simp only [bne_iff_ne, ne_eq] at this
      rw [hexact] at this; exact sign_ne_zero.1 this
    · have := firstNZ_lt hj k hk; rw [hexact] at this; exact sign_eq_zero_iff.1 this
  -- isotropy and the sign of `signForm (v₊ + v₋)`
  have hPe := lamP_eig hskew hup sd hgram hU
  have hMe := lamM_eig hskew hup sd hgram hU
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  have isoP : bqR e.Ui (lamP e sd.ρ) (lamP e sd.ρ) = 0 := by
    rw [bqR_eq_signForm hUi]; exact UserImpl.signForm_eig hU (by linarith) hPe
  have isoM : bqR e.Ui (lamM e sd.ρ) (lamM e sd.ρ) = 0 := by
    rw [bqR_eq_signForm hUi]; exact UserImpl.signForm_eig hU (by have := inv_pos.2 hρ0; linarith) hMe
  have hepsR : (e.eps : ℝ) * e.eps = 1 := by rcases heps with h | h <;> rw [h] <;> norm_num
  have hlm : (fun j => LP.eval sd.ρ (lmPoly e.U e.rm j)) = (e.eps : ℝ) • lamM e sd.ρ := by
    funext k; simp only [lamM, lmRow, Pi.smul_apply, smul_eq_mul]
    rw [lp_eval_scale, ← mul_assoc, hepsR, one_mul]
  have hqv : LP.eval sd.ρ (qPoly e.Ui fun j => LP.add (lpPoly e.U e.rp j) (lmPoly e.U e.rm j)) =
      (e.eps : ℝ) * (bqR e.Ui (lamP e sd.ρ) (lamM e sd.ρ) + bqR e.Ui (lamM e sd.ρ) (lamP e sd.ρ)) := by
    rw [eval_qPoly]
    have : (fun j => LP.eval sd.ρ (LP.add (lpPoly e.U e.rp j) (lmPoly e.U e.rm j))) =
        lamP e sd.ρ + (e.eps : ℝ) • lamM e sd.ρ := by
      funext k; rw [lp_eval_add, Pi.add_apply, ← congrFun hlm k]; rfl
    rw [this, bqR_add_add, isoP]
    have e1 : (e.eps : ℝ) • lamM e sd.ρ = (e.eps : ℝ) • lamM e sd.ρ := rfl
    rw [show bqR e.Ui ((e.eps : ℝ) • lamM e sd.ρ) ((e.eps : ℝ) • lamM e sd.ρ) =
        (e.eps : ℝ) * e.eps * bqR e.Ui (lamM e sd.ρ) (lamM e sd.ρ) from bqR_smul _ _ _ _ _, isoM,
      show bqR e.Ui (lamP e sd.ρ) ((e.eps : ℝ) • lamM e sd.ρ) = 1 * e.eps * bqR e.Ui (lamP e sd.ρ) (lamM e sd.ρ) from
        by rw [← bqR_smul]; simp,
      show bqR e.Ui ((e.eps : ℝ) • lamM e sd.ρ) (lamP e sd.ρ) = e.eps * 1 * bqR e.Ui (lamM e sd.ρ) (lamP e sd.ρ) from
        by rw [← bqR_smul]; simp]
    ring
  set C := bqR e.Ui (lamP e sd.ρ) (lamM e sd.ρ) + bqR e.Ui (lamM e sd.ρ) (lamP e sd.ρ) with hC
  have hCpos : 0 < C := by
    rw [hqv, ← mul_assoc, hepsR, one_mul] at hq; exact hq
  have hsf : UserImpl.signForm e.U (vp0 + vm0) = C / (a * b) := by
    have hvp : vp0 = a⁻¹ • lamP e sd.ρ := by rw [hPa, smul_smul, inv_mul_cancel₀ ha, one_smul]
    have hvm : vm0 = b⁻¹ • lamM e sd.ρ := by rw [hMb, smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [← bqR_eq_signForm hUi, bqR_add_add, hvp, hvm, bqR_smul, bqR_smul, bqR_smul, bqR_smul, isoP, isoM, hC]
    field_simp
    ring
  -- the flip
  have hflip : (if UserImpl.signForm e.U (vp0 + vm0) < 0 then -vm0 else vm0) =
      (SignType.sign a * SignType.sign b : ℝ) • vm0 := by
    rw [hsf]
    rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
    · rw [if_neg (not_lt.2 (div_pos hCpos (mul_pos_of_neg_of_neg ha' hb')).le), sign_neg ha', sign_neg hb']; simp
    · rw [if_pos (div_neg_of_pos_of_neg hCpos (mul_neg_of_neg_of_pos ha' hb')), sign_neg ha', sign_pos hb']; simp
    · rw [if_pos (div_neg_of_pos_of_neg hCpos (mul_neg_of_pos_of_neg ha' hb')), sign_pos ha', sign_neg hb']; simp
    · rw [if_neg (not_lt.2 (div_pos hCpos (mul_pos ha' hb')).le), sign_pos ha', sign_pos hb']; simp
  -- assemble
  have hs := UserImpl.sageS_pos n
  have hs2 : UserImpl.sageS n ^ 2 = tR n := by rw [UserImpl.sageS_sq]; rfl
  funext k
  have hk := hev k
  have hPk : LP.eval sd.ρ (lpRow e k) = a * vp0 k := by
    have := congrFun hPa k; simpa [lamP] using this
  have hMk : LP.eval sd.ρ (lmRow e k) = b * vm0 k := by
    have := congrFun hMb k; simpa [lamM] using this
  have hPi' : LP.eval sd.ρ (lpRow e i) = a := hPi
  have hMj' : LP.eval sd.ρ (lmRow e j) = b := hMj
  simp only [xRow, hk.1, hk.2, hPk, hMk, hPi', hMj', UserImpl.beaconOfR, hflip, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  rw [← hs2]
  have hsa : (SignType.sign a : ℝ) * |a| = a := by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [sign_neg h, abs_of_neg h]; simp
    · rw [sign_pos h, abs_of_pos h]; simp
  have hsb : (SignType.sign b : ℝ) * |b| = b := by
    rcases lt_or_gt_of_ne hb with h | h
    · rw [sign_neg h, abs_of_neg h]; simp
    · rw [sign_pos h, abs_of_pos h]; simp
  have hsa2 : (SignType.sign a : ℝ) * SignType.sign a = 1 := by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [sign_neg h]; simp
    · rw [sign_pos h]; simp
  have h1 : a * SignType.sign a = |a| := by
    calc a * (SignType.sign a : ℝ) = (SignType.sign a : ℝ) * |a| * SignType.sign a := by rw [hsa]
      _ = (SignType.sign a : ℝ) * SignType.sign a * |a| := by ring
      _ = |a| := by rw [hsa2, one_mul]
  have key : a * |b| * ((SignType.sign a : ℝ) * SignType.sign b) = |a| * b := by
    calc a * |b| * ((SignType.sign a : ℝ) * SignType.sign b)
        = (a * SignType.sign a) * ((SignType.sign b : ℝ) * |b|) := by ring
      _ = |a| * b := by rw [h1, hsb]
  have hinv : UserImpl.sageS n * (1 / UserImpl.sageS n) = 1 := by field_simp
  linear_combination (-(vm0 k)) * key +
    (-(a * |b| * ((SignType.sign a : ℝ) * SignType.sign b) * vm0 k)) * hinv

end Beacon

end QuiverMutation.Dyadic
