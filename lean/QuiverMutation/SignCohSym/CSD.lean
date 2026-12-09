import QuiverMutation.SignCohSym.Sym

/-!
# The cluster scattering element with rescaled dilogarithms (P3 §1)

For an integer skew matrix `Ω` (the form `ω` in seed coordinates) and nonzero integers `d_k`:
* `dH d k = (1/d_k) Σ_{j ≥ 1} (-1)^{j+1} y_k^j / j²`, `PsiS hΩ d k = exp {dH d k, ·}` (the element `Ψ_s[e_k]`);
* `csdS hΩ d ∈ G Ω Sall`: the unique element whose diagonal data is `Σ_k dH d k` (GHKK Thm 1.21: incoming walls
  `(e_k^⊥, Ψ_s[e_k])`, all other `ψ`-data trivial);
* `WzS hΩ d z`: the middle factor of `csdS` at the functional `z`;
* constancy on `e_k^⊥` (`WzS_eq_PsiS`) and the `U`-values of `Ψ_s[e_k]^{±1}` (`U_PsiS`, `U_PsiS_inv`).
Generalizes `SignCoh/CSD.lean` and the `Ψ`-part of `SignCoh/MIPsi.lean` (the case `d = 1`).
-/

namespace QuiverMutation.SignCohSym

open QuiverMutation QuiverMutation.SignCoh MvPowerSeries Finset

variable {n : ℕ} {Ω : Mat n} (d : Fin n → ℤ)

/-- The rescaled dilogarithm Hamiltonian `(1/d_k) Li₂`-type series of `e_k`. -/
noncomputable def dH (k : Fin n) : PS n := ((d k : ℚ)⁻¹) • dilogH k

lemma coeff_dH (k : Fin n) (a : Fin n →₀ ℕ) : coeff a (dH d k) = (d k : ℚ)⁻¹ * coeff a (dilogH k) := by
  rw [dH, coeff_smul]

lemma dH_coeff_zero (k : Fin n) : coeff 0 (dH d k) = 0 := by
  rw [coeff_dH, dilogH_coeff_zero, mul_zero]

lemma dH_ray (k : Fin n) (a : Fin n →₀ ℕ) (ha : coeff a (dH d k) ≠ 0) : a ≠ 0 ∧ Par (eb k) a :=
  dilogH_ray k a fun h => ha (by rw [coeff_dH, h, mul_zero])

lemma dH_supp (k : Fin n) : SuppIn (Sall n) (dH d k) := fun a ha _ => ha

lemma dH_supp_ray (k : Fin n) : SuppIn (raySet (Sall n) (eb k)) (dH d k) := fun a ha hc =>
  ⟨ha, ha, (dH_ray d k a hc).2⟩

lemma dH_raySupp (k : Fin n) : RaySupp (eb k) (dH d k) := fun a ha => (dH_ray d k a ha).2

lemma dH_ne_zero {k : Fin n} (hk : d k ≠ 0) : dH d k ≠ 0 := by
  intro h
  have := congrArg (coeff (eb k)) h
  rw [coeff_dH, coeff_dilogH, map_zero] at this
  have hk' : (d k : ℚ) ≠ 0 := by exact_mod_cast hk
  simp [eb] at this
  exact hk this

lemma euler_dH (k : Fin n) (m : Wt n) : euler m (dH d k) = ((d k : ℚ)⁻¹ * (m k : ℚ)) • Lk k := by
  rw [dH, map_smul, euler_dilogH, smul_smul]

/-- The diagonal data `Σ_k (1/d_k) dilog_k`. -/
noncomputable def csdThetaS : PS n := ∑ k, dH d k

lemma csdThetaS_supp : SuppIn (Sall n) (csdThetaS d) := fun a ha _ => ha

lemma csdThetaS_coeff_zero : coeff 0 (csdThetaS d) = 0 := by
  simp [csdThetaS, map_sum, dH_coeff_zero]

lemma coeff_csdThetaS (a : Fin n →₀ ℕ) : coeff a (csdThetaS d) = ∑ i, coeff a (dH d i) := by
  rw [csdThetaS, map_sum]

variable (hΩ : IsSkew Ω)

/-- **The cluster scattering element** `g_s` of a skew-symmetrizable seed. -/
noncomputable def csdS : (OpFam n)ˣ :=
  (thetaD_surjective AddClosed.sall zero_not_mem_sall hΩ (csdThetaS_supp d) (csdThetaS_coeff_zero d)).choose

lemma csdS_mem : csdS d hΩ ∈ G Ω (Sall n) AddClosed.sall :=
  (thetaD_surjective AddClosed.sall zero_not_mem_sall hΩ (csdThetaS_supp d)
    (csdThetaS_coeff_zero d)).choose_spec.1

lemma csdS_thetaD : ThetaD Ω (Sall n) AddClosed.sall (csdS d hΩ) = csdThetaS d :=
  (thetaD_surjective AddClosed.sall zero_not_mem_sall hΩ (csdThetaS_supp d)
    (csdThetaS_coeff_zero d)).choose_spec.2

/-- The wall element `Ψ_s[e_k] = exp((1/d_k) Σ_j (-1)^{j+1} z^{j e_k}/j²)`. -/
noncomputable def PsiS (k : Fin n) : (OpFam n)ˣ :=
  expU hΩ AddClosed.sall (dH_coeff_zero d k) (dH_supp d k)

lemma PsiS_ne_one {k : Fin n} (hk : d k ≠ 0) : PsiS d hΩ k ≠ 1 := by
  intro h
  have h1 : expG Ω (dH d k) = expG Ω 0 := by
    rw [expG_zero]; exact congrArg Units.val h
  exact dH_ne_zero d hk (expG_injective hΩ AddClosed.sall (dH_coeff_zero d k) (by simp)
    (dH_supp d k) (fun _ _ h => absurd rfl h) h1)

/-- The parallel part of `csdS` along `e_k` is that of `Ψ_s[e_k]`. -/
theorem parT_csdS (k : Fin n) (m : Wt n) : parT (eb k) (csdS d hΩ).val m = euler m (dH d k) := by
  classical
  have hm := csdS_mem d hΩ
  have key : ∀ j, j ≠ 0 → ∀ m, euler m (thetaR Ω (Sall n) AddClosed.sall (Finsupp.single k j) (csdS d hΩ)) =
      parT (eb k) (csdS d hΩ).val m := by
    intro j hj m
    have hv : Finsupp.single k j ≠ 0 := by simpa using hj
    have hz : zval (zfun Ω (Finsupp.single k j)) (eb k) = 0 := by
      rw [zval_zfun]
      exact om_eq_zero_of_par (eb_ne_zero k) ((par_eb_iff k _).2 (by simp))
        (om_self Ω hΩ (eb k))
    rw [euler_thetaR AddClosed.sall zero_not_mem_sall hΩ hv hm, parT, projR_single hj,
      ← parT, ← parT_zeroPart_basis hΩ AddClosed.sall zero_not_mem_sall hz hm]
  set T := thetaR Ω (Sall n) AddClosed.sall (eb k) (csdS d hΩ)
  have hT : T = dH d k := by
    ext a
    by_cases ha : a ≠ 0 ∧ Par (eb k) a
    · have hak : a = Finsupp.single k (a k) := (par_eb_iff k a).1 ha.2
      have hj : a k ≠ 0 := fun h0 => ha.1 (by rw [hak, h0]; simp)
      have hTj : T = thetaR Ω (Sall n) AddClosed.sall a (csdS d hΩ) := by
        have h1 := thetaR_supp AddClosed.sall zero_not_mem_sall hΩ (eb_ne_zero k) hm
        have h2 := thetaR_supp AddClosed.sall zero_not_mem_sall hΩ ha.1 hm
        refine sub_eq_zero.1 (euler_injective_off_const (fun m => ?_) (by rw [map_sub, h1.2, h2.2, sub_self]))
        rw [map_sub, key 1 one_ne_zero m,
          show thetaR Ω (Sall n) AddClosed.sall a (csdS d hΩ) =
            thetaR Ω (Sall n) AddClosed.sall (Finsupp.single k (a k)) (csdS d hΩ) by rw [← hak],
          key (a k) hj m, sub_self]
      have := congrArg (coeff a) (csdS_thetaD d hΩ)
      rw [coeff_ThetaD, if_neg ha.1, ← hTj] at this
      rw [this, coeff_csdThetaS, Finset.sum_eq_single k]
      · intro i _ hik
        rw [coeff_dH, coeff_dilogH, if_neg, mul_zero]
        rintro ⟨_, h2⟩
        apply h2
        rw [hak, Finsupp.single_apply, if_neg (Ne.symm hik)]
      · intro h; exact absurd (Finset.mem_univ k) h
    · have h1 : coeff a T = 0 := by
        by_contra hne
        have := (thetaR_supp AddClosed.sall zero_not_mem_sall hΩ (eb_ne_zero k) hm).1
        by_cases ha0 : a = 0
        · subst ha0
          exact hne (thetaR_supp AddClosed.sall zero_not_mem_sall hΩ (eb_ne_zero k) hm).2
        · exact ha ⟨ha0, (this a ha0 hne).2.2⟩
      have h2 : coeff a (dH d k) = 0 := by
        by_contra hne; exact ha (dH_ray d k a hne)
      rw [h1, h2]
  rw [← key 1 one_ne_zero m]
  exact congrArg (euler m) hT

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The wall element `W_s(z)` of `csdS` at `z`. -/
noncomputable def WzS (z : Fin n → Γ) : (OpFam n)ˣ := zeroPart Ω (Sall n) AddClosed.sall z (csdS d hΩ)

lemma WzS_mem (z : Fin n → Γ) : WzS d hΩ z ∈ G Ω (Szero z (Sall n)) (AddClosed.sall.zero z) :=
  zeroPart_mem AddClosed.sall zero_not_mem_sall hΩ z (csdS_mem d hΩ)

lemma PsiS_mem_ray (k : Fin n) :
    PsiS d hΩ k ∈ G Ω (raySet (Sall n) (eb k)) ((AddClosed.sall (n := n)).ray (eb k)) :=
  isGElt_expG Ω hΩ ((AddClosed.sall (n := n)).ray (eb k)) (dH_coeff_zero d k) (dH_supp_ray d k)

/-- **Constancy on `e_k^⊥`.** -/
theorem WzS_eq_PsiS {z : Fin n → Γ} {k : Fin n} (hz : zval z (eb k) = 0)
    (hgen : ∀ a, a ≠ 0 → zval z a = 0 → Par (eb k) a) : WzS d hΩ z = PsiS d hΩ k := by
  have hr := (AddClosed.sall (n := n)).ray (eb k)
  have hW : WzS d hΩ z ∈ G Ω (raySet (Sall n) (eb k)) hr :=
    G_mono _ hr (fun a ha => ⟨ha.1, ha.1, hgen a ha.1 ha.2⟩) (WzS_mem d hΩ z)
  have hP := PsiS_mem_ray d hΩ k
  have e1 : ∀ m, euler m (logG Ω (WzS d hΩ z).val) = euler m (logG Ω (PsiS d hΩ k).val) := by
    intro m
    rw [← parT_ray hΩ (eb_ne_zero k) hW hr,
      WzS, ← parT_zeroPart_basis hΩ AddClosed.sall zero_not_mem_sall hz (csdS_mem d hΩ), parT_csdS]
    show euler m (dH d k) = euler m (logG Ω (expG Ω (dH d k)))
    rw [logG_expG hΩ hr (dH_coeff_zero d k) (dH_supp_ray d k)]
  have hl1 := log_exists hΩ hr hW
  have hl2 := log_exists hΩ hr hP
  have : logG Ω (WzS d hΩ z).val = logG Ω (PsiS d hΩ k).val :=
    sub_eq_zero.1 (euler_injective_off_const (fun m => by rw [map_sub, e1, sub_self])
      (by rw [map_sub, hl1.1, hl2.1, sub_self]))
  apply Units.ext
  rw [← hl1.2.2, ← hl2.2.2, this]

/-! ### `U`-values of `Ψ_s[e_k]^{±1}` -/

/-- `U_m` of `Ψ_s[e_k]`: `(1 + y_k)^{m_k / d_k}`. -/
lemma U_PsiS (k : Fin n) (m : Wt n) :
    (PsiS d hΩ k).val m 1 = expS (((d k : ℚ)⁻¹ * (m k : ℚ)) • Lk k) := by
  rw [PsiS, expU_val, ray_opExp_mul hΩ (eb_ne_zero k) (dH_coeff_zero d k) (dH_raySupp d k)
    (RaySupp.one _) m, mul_one, euler_dH]

lemma U_PsiS_nat (k : Fin n) (m : Wt n) {c : ℕ} (hc : (d k : ℚ)⁻¹ * (m k : ℚ) = c) :
    (PsiS d hΩ k).val m 1 = (1 + ym (eb k) : PS n) ^ c := by
  rw [U_PsiS, hc]; exact expS_nsmul_Lk k c

lemma neg_dH_supp (k : Fin n) : SuppIn (Sall n) (-dH d k) := fun a ha _ => ha

lemma neg_dH_coeff_zero (k : Fin n) : coeff 0 (-dH d k) = 0 := by
  rw [map_neg, dH_coeff_zero, neg_zero]

/-- `Ψ_s[e_k]⁻¹ = exp {−dH d k, ·}`. -/
theorem PsiS_inv (k : Fin n) :
    (PsiS d hΩ k)⁻¹ = expU hΩ AddClosed.sall (neg_dH_coeff_zero d k) (neg_dH_supp d k) := by
  apply inv_eq_of_mul_eq_one_right
  have hP := (expU_mem hΩ AddClosed.sall (dH_coeff_zero d k) (dH_supp d k))
  have hN := (expU_mem hΩ AddClosed.sall (neg_dH_coeff_zero d k) (neg_dH_supp d k))
  refine units_eq_one (S := Sall n) ((G Ω _ _).mul_mem hP hN) fun m => ?_
  have hr : RaySupp (eb k) (-dH d k) := fun a ha => dH_raySupp d k a (by simpa using ha)
  rw [units_mul_val_apply, expU_val, PsiS, expU_val,
    ray_opExp_mul hΩ (eb_ne_zero k) (neg_dH_coeff_zero d k) hr (RaySupp.one _) m, mul_one,
    ray_opExp_mul hΩ (eb_ne_zero k) (dH_coeff_zero d k) (dH_raySupp d k)
      ((hr.euler m).expS) m, ← expS_add, map_neg, add_neg_cancel, expS_zero]
  · exact (degGe_one_of_coeff_zero (dH_coeff_zero d k)).euler m
  · exact (degGe_one_of_coeff_zero (neg_dH_coeff_zero d k)).euler m

lemma U_PsiS_inv (k : Fin n) (m : Wt n) {c : ℕ} (hc : -((d k : ℚ)⁻¹ * (m k : ℚ)) = c) :
    ((PsiS d hΩ k)⁻¹).val m 1 = (1 + ym (eb k) : PS n) ^ c := by
  have hr : RaySupp (eb k) (-dH d k) := fun a ha => dH_raySupp d k a (by simpa using ha)
  rw [PsiS_inv, expU_val, ray_opExp_mul hΩ (eb_ne_zero k) (neg_dH_coeff_zero d k) hr (RaySupp.one _) m,
    mul_one, map_neg, euler_dH, ← neg_smul, hc]
  exact expS_nsmul_Lk k c

lemma PsiS_mem_sall (k : Fin n) : PsiS d hΩ k ∈ G Ω (Sall n) AddClosed.sall :=
  expU_mem hΩ AddClosed.sall (dH_coeff_zero d k) (dH_supp d k)

end QuiverMutation.SignCohSym
