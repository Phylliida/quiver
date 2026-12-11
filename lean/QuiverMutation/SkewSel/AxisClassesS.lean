import QuiverMutation.SkewSel.AxisTransferS
import QuiverMutation.Skew.ST.ReflS

/-! # Projection of transjective classes -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

lemma Sm_mul_PmS (h : IsSymz d B) : Sm d * Pm d = diagonal d := by
  ext i j
  simp only [Sm, Pm, mul_apply, of_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  by_cases hij : i = j
  · subst j
    have he : ∀ a ∈ Finset.univ.filter (fun a => ob (d := d) a = i),
        (if ob a = i then (1 : ℤ) else 0) = 1 := fun a ha => if_pos (Finset.mem_filter.1 ha).2
    rw [Finset.sum_congr rfl he, sum_ob_eq (fun _ => (1 : ℤ)) i, diagonal_apply_eq]
    simpa [dn] using Int.toNat_of_nonneg (h.pos i).le
  · have he : ∀ a ∈ Finset.univ.filter (fun a => ob (d := d) a = i),
        (if ob a = j then (1 : ℤ) else 0) = 0 := by
      intro a ha
      rw [(Finset.mem_filter.1 ha).2, if_neg hij]
    rw [Finset.sum_congr rfl he, Finset.sum_const_zero, diagonal_apply_ne _ hij]

lemma companionTranspose_mulVec_injectiveS (B : Mat n) : Function.Injective ((companion B)ᵀ *ᵥ ·) := by
  intro v w hvw
  have he := congrArg ((companionInv B)ᵀ *ᵥ ·) hvw
  have hinv : (companionInv B)ᵀ * (companion B)ᵀ = 1 := by
    rw [← transpose_mul, mul_eq_one_comm.1 (companionInv_mul B), transpose_one]
  simpa only [mulVec_mulVec, hinv, one_mulVec] using he

lemma Sv_projClass_BtS (h : IsSymz d B) (hup : UpperLabelled B) (a : Fin (NL d)) :
    Sv (projClass (Bt d B) a) = projClass B (ob a) := by
  have he := congrArg Matrix.transpose (companionBt_mul_PmS h hup)
  simp only [transpose_mul, transpose_Pm_eq_SmS] at he
  apply companionTranspose_mulVec_injectiveS B
  dsimp only
  rw [companion_transpose_mulVec_projClass, ← Sm_mulVec, mulVec_mulVec, ← he, ← mulVec_mulVec,
    companion_transpose_mulVec_projClass, Sm_mulVec, Sv_simpleS]

lemma diagonal_mulVec_projClassS (h : IsSymz d B) (i : Fin n) :
    diagonal d *ᵥ projClassS B i = d i • projClass B i := by
  apply companionTranspose_mulVec_injectiveS B
  dsimp only
  rw [mulVec_mulVec, ← diagonal_transpose d, ← transpose_mul, ← companionS_eq_diagonal_mul,
    companionS_transpose_mulVec_projClassS h, mulVec_smul,
    companion_transpose_mulVec_projClass]

private def coxTUnitS (B : Mat n) : (Mat n)ˣ := by
  let l := (List.finRange n).map (Kac.r (cartan B)ᵀ)
  have hsq (x : Mat n) (hx : x ∈ l) : x * x = 1 := by
    rcases List.mem_map.1 hx with ⟨a, -, rfl⟩
    rw [ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, one_mulVec, Kac.r_mulVec]
    let c := ((cartan B)ᵀ *ᵥ v) a
    have hd : ((cartan B)ᵀ *ᵥ simple a) a = 2 := by
      change ((cartan B)ᵀ *ᵥ Pi.single a 1) a = 2
      rw [mulVec_single_one]
      simp [col, cartan]
    have hh : ((cartan B)ᵀ *ᵥ (v - c • simple a)) a = -c := by
      rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hd]
      change c - c * 2 = -c
      ring
    rw [Kac.r_mulVec, hh, neg_smul, sub_neg_eq_add, sub_add_cancel]
  exact ⟨l.prod, l.reverse.prod, list_prod_mul_prod_reverse hsq, list_prod_reverse_mul_prod hsq⟩

/-- Intertwining over the integers also intertwines negative powers of the units. -/
private lemma mul_zpow_intertwineS {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℤ)
    (A : (Mat m)ˣ) (C : (Mat k)ˣ) (h : M * C.val = A.val * M) (j : ℤ) :
    M * (C ^ j).val = (A ^ j).val * M := by
  have hi : M * C.inv = A.inv * M := calc
    M * C.inv = (A.inv * A.val) * M * C.inv := by rw [A.inv_val, Matrix.one_mul]
    _ = A.inv * (A.val * M) * C.inv := by rw [Matrix.mul_assoc A.inv]
    _ = A.inv * M := by rw [← h, Matrix.mul_assoc A.inv, Matrix.mul_assoc M, C.val_inv, Matrix.mul_one]
  have hp (X : (Mat m)ˣ) (Y : (Mat k)ˣ) (he : M * Y.val = X.val * M) (j : ℕ) :
      M * (Y ^ j).val = (X ^ j).val * M := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc M, ih,
        Matrix.mul_assoc, he, ← Matrix.mul_assoc]
  rcases Int.eq_nat_or_neg j with ⟨u, rfl | rfl⟩
  · simpa only [zpow_natCast] using hp A C h u
  · simpa only [_root_.zpow_neg, zpow_natCast, ← inv_pow] using hp A⁻¹ C⁻¹ hi u

/-- The orbit projection intertwines the two Coxeter actions after rescaling by the weights. -/
lemma fold_coxPowS (h : IsSymz d B) (hup : UpperLabelled B) {i : Fin n}
    {v : Vec n} {z : Vec (NL d)} (hproj : diagonal d *ᵥ v = d i • Sv z) (j : ℤ) :
    diagonal d *ᵥ (coxPowS B j *ᵥ v) = d i • Sv (coxPow (companion_isUnitri (Bt d B)) j *ᵥ z) := by
  let A := coxTUnitS B
  let C := coxUnitS B
  let T := coxUnit (companion_isUnitri (Bt d B))
  have hTC : T.val = coxeter (Bt d B) := by
    change reflProd (companion (Bt d B) + (companion (Bt d B))ᵀ) simple = coxeter (Bt d B)
    rw [← cartan_eq_companion_add (Bt_skew h) Bt_upper]
    rfl
  have hS : Sm d * T.val = A.val * Sm d := by
    rw [hTC]
    exact Sm_mul_coxeter_Bt h
  have hD : diagonal d * C.val = A.val * diagonal d := by
    change diagonal d * (coxUnitS B).val = coxT B * diagonal d
    rw [coxUnitS_val_eq h hup, coxT_mul_diag h]
  change diagonal d *ᵥ ((C ^ j).val *ᵥ v) = d i • Sv ((T ^ j).val *ᵥ z)
  rw [← Sm_mulVec, mulVec_mulVec, mulVec_mulVec, mul_zpow_intertwineS _ _ _ hD,
    mul_zpow_intertwineS _ _ _ hS, ← mulVec_mulVec, ← mulVec_mulVec, hproj, ← Sm_mulVec,
    mulVec_smul]

/-- The projection of an unfolded transjective is the normalized transjective of its orbit. -/
lemma diagonal_mulVec_tclassS (h : IsSymz d B) (hup : UpperLabelled B) (j : ℤ) (a : Fin (NL d)) :
    diagonal d *ᵥ tclassS B j (ob a) = d (ob a) • Sv (tclass (Bt d B) j a) := by
  apply fold_coxPowS h hup _ j
  rw [diagonal_mulVec_projClassS h, Sv_projClass_BtS h hup]

/-- Divisibility of every coordinate of a multiple of a real root forces divisibility of the
scalar. This uses that the Weyl word reaching a real root is invertible over the integers. -/
lemma dvd_of_dvd_scaled_rootS {v : Vec n} (hv : IsRealRoot (cartan B) v) {c e : ℤ}
    (hd : ∀ i, c ∣ e * v i) : c ∣ e := by
  induction hv with
  | simple i => simpa [simple] using hd i
  | @reflect j w hw ih =>
    apply ih
    intro i
    have h0 : ∀ l, c ∣ (e • (rS B j *ᵥ w)) l := hd
    have h1 := Skew.dvd_mulVec_apply (rS B j) h0 i
    rwa [mulVec_smul, rS_rS] at h1

/-- Positive proportionality coefficients of integral real roots agree, and so do the roots. -/
lemma realRoot_eq_of_scaled_eqS {v w : Vec n} (hv : IsRealRoot (cartan B) v)
    (hw : IsRealRoot (cartan B) w) {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (he : a • v = b • w) : v = w := by
  have hdiv (i : Fin n) : a * v i = b * w i := congrFun he i
  have hb' := dvd_of_dvd_scaled_rootS hv (fun i => ⟨w i, hdiv i⟩)
  have ha' := dvd_of_dvd_scaled_rootS hw (fun i => ⟨v i, (hdiv i).symm⟩)
  have hab := le_antisymm (Int.le_of_dvd hb ha') (Int.le_of_dvd ha hb')
  funext i
  exact mul_left_cancel₀ ha.ne' (hab ▸ hdiv i)

end QuiverMutation.SkewSel
