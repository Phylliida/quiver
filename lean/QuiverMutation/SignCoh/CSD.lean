import QuiverMutation.SignCoh.ThetaBij

/-!
# The cluster scattering diagram element and the constancy on `e_k^⊥` (MI.md §B)

* `dilogH k = Σ_{j ≥ 1} (-1)^{j+1} y_k^j / j²`, `PsiK k = exp {dilogH k, ·}` (the wall element `Ψ[e_k]`).
* `csd hB ∈ G B Sall`: the unique element with diagonal data `Σ_k dilogH k` (GHKK Thm 1.21, Nakanishi III
  Thm 3thm:exist2: the incoming walls are `(e_k^⊥, Ψ[e_k])`, all other `ψ`-data trivial).
* `Wz hB z`: the wall element of `csd` at the functional `z` (middle factor of the decomposition).
* **Constancy** (`Wz_eq_PsiK`): if `z(e_k) = 0` and `z` vanishes only on multiples of `e_k`, then `Wz z = Ψ[e_k]`;
  in particular `Wz z ≠ 1`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ} {B : Mat n}

/-- All nonzero exponents. -/
def Sall (n : ℕ) : Set (Fin n →₀ ℕ) := {a | a ≠ 0}

lemma AddClosed.sall : AddClosed (Sall n) := fun a b ha _ h => ha (by
  ext i; have := congrArg (· i) h; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
    Pi.zero_apply] at this; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega)

lemma zero_not_mem_sall : (0 : Fin n →₀ ℕ) ∉ Sall n := fun h => h rfl

/-- The basis exponent `e_k`. -/
noncomputable abbrev eb (k : Fin n) : Fin n →₀ ℕ := Finsupp.single k 1

lemma par_eb_iff (k : Fin n) (a : Fin n →₀ ℕ) : Par (eb k) a ↔ a = Finsupp.single k (a k) := by
  classical
  constructor
  · intro h
    ext i
    by_cases hi : i = k
    · subst hi; simp
    · have := h i k
      have h1 : (eb k) k = 1 := by simp [eb]
      have h2 : (eb k) i = 0 := by simp [eb, Finsupp.single_apply, Ne.symm hi]
      rw [h1, h2] at this; push_cast at this
      rw [Finsupp.single_apply, if_neg (Ne.symm hi)]
      exact_mod_cast (by linarith : (a i : ℤ) = 0)
  · intro h
    obtain ⟨c, hc⟩ : ∃ c, a = Finsupp.single k c := ⟨a k, h⟩
    subst hc
    intro i j
    simp only [eb, Finsupp.single_apply]
    split_ifs <;> simp_all

/-- The dilogarithm Hamiltonian of `e_k`. -/
noncomputable def dilogH (k : Fin n) : PS n := fun a =>
  if a = Finsupp.single k (a k) ∧ a k ≠ 0 then (-1) ^ (a k + 1) / ((a k : ℚ) ^ 2) else 0

lemma coeff_dilogH (k : Fin n) (a : Fin n →₀ ℕ) : coeff a (dilogH k) =
    if a = Finsupp.single k (a k) ∧ a k ≠ 0 then (-1) ^ (a k + 1) / ((a k : ℚ) ^ 2) else 0 := by
  rw [coeff_apply]; rfl

lemma dilogH_coeff_zero (k : Fin n) : coeff 0 (dilogH k) = 0 := by
  rw [coeff_dilogH]; simp

lemma dilogH_ray (k : Fin n) (a : Fin n →₀ ℕ) (ha : coeff a (dilogH k) ≠ 0) :
    a ≠ 0 ∧ Par (eb k) a := by
  rw [coeff_dilogH] at ha
  split_ifs at ha with h
  · refine ⟨fun h0 => h.2 (by rw [h0]; rfl), (par_eb_iff k a).2 h.1⟩
  · exact absurd rfl ha

lemma dilogH_supp (k : Fin n) : SuppIn (Sall n) (dilogH k) := fun a ha _ => ha

lemma dilogH_supp_ray (k : Fin n) : SuppIn (raySet (Sall n) (eb k)) (dilogH k) := fun a ha hc =>
  ⟨ha, ha, (dilogH_ray k a hc).2⟩

lemma dilogH_ne_zero (k : Fin n) : dilogH k ≠ 0 := by
  intro h
  have := congrArg (coeff (eb k)) h
  rw [coeff_dilogH, map_zero] at this
  simp [eb] at this

/-- The diagonal data of the cluster scattering diagram. -/
noncomputable def csdTheta (n : ℕ) : PS n := ∑ k, dilogH k

lemma csdTheta_supp : SuppIn (Sall n) (csdTheta n) := fun a ha _ => ha

lemma csdTheta_coeff_zero : coeff 0 (csdTheta n) = 0 := by
  simp [csdTheta, map_sum, dilogH_coeff_zero]

variable (hB : IsSkew B)

/-- **The cluster scattering diagram element** `g_s`. -/
noncomputable def csd : (OpFam n)ˣ :=
  (thetaD_surjective AddClosed.sall zero_not_mem_sall hB csdTheta_supp csdTheta_coeff_zero).choose

lemma csd_mem : csd hB ∈ G B (Sall n) AddClosed.sall :=
  (thetaD_surjective AddClosed.sall zero_not_mem_sall hB csdTheta_supp csdTheta_coeff_zero).choose_spec.1

lemma csd_thetaD : ThetaD B (Sall n) AddClosed.sall (csd hB) = csdTheta n :=
  (thetaD_surjective AddClosed.sall zero_not_mem_sall hB csdTheta_supp csdTheta_coeff_zero).choose_spec.2

/-- The wall element `Ψ[e_k]`. -/
noncomputable def PsiK (k : Fin n) : (OpFam n)ˣ :=
  expU hB AddClosed.sall (dilogH_coeff_zero k) (dilogH_supp k)

lemma PsiK_ne_one (k : Fin n) : PsiK hB k ≠ 1 := by
  intro h
  have h1 : expG B (dilogH k) = expG B 0 := by
    rw [expG_zero]; exact congrArg Units.val h
  exact dilogH_ne_zero k (expG_injective hB AddClosed.sall (dilogH_coeff_zero k) (by simp)
    (dilogH_supp k) (fun _ _ h => absurd rfl h) h1)

/-! ### Constancy on `e_k^⊥` -/

lemma eb_ne_zero (k : Fin n) : eb k ≠ 0 := by simp [eb]

lemma par_of_le {k : Fin n} {a c : Fin n →₀ ℕ} (hc : Par (eb k) c) (hac : a ≤ c) : Par (eb k) a := by
  classical
  rw [par_eb_iff] at hc ⊢
  ext i
  by_cases hi : i = k
  · subst hi; simp
  · have h1 := hac i
    rw [hc, Finsupp.single_apply, if_neg (Ne.symm hi)] at h1
    rw [Finsupp.single_apply, if_neg (Ne.symm hi)]; omega

include hB in
/-- `{h, ·}` has no component along the extremal ray of `e_k`. -/
lemma coeff_ham_basis (k : Fin n) (h F : PS n) {c : Fin n →₀ ℕ} (hc : Par (eb k) c) :
    coeff c (ham B h 0 F) = 0 := by
  rw [ham_apply, coeff_wbr]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have h1 : Par (eb k) p.1 := par_of_le hc (by rw [← hp]; exact le_self_add)
  have h2 : Par (eb k) p.2 := par_of_le hc (by rw [← hp]; exact le_add_self)
  have : om B p.1 p.2 = 0 :=
    om_eq_zero_of_par (eb_ne_zero k) h2 (om_self_par hB (eb_ne_zero k) h1)
  simp [this]

include hB in
lemma projR_apply_zero_basis {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) {Φ : OpFam n} (hΦ : IsGElt B S Φ)
    (k : Fin n) (F : PS n) : projR (eb k) (Φ 0 F) = projR (eb k) F := by
  classical
  obtain ⟨_, _, he⟩ := log_exists hB hS hΦ
  rw [← he]
  ext c
  rw [coeff_projR, coeff_projR]
  split_ifs with hc
  · show coeff c (opExp (ham B (logG B Φ) 0) F) = _
    rw [opExp_apply, coeff_dsum, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [coeff_smul, pow_succ', Module.End.mul_apply, coeff_ham_basis hB k _ _ hc.2, mul_zero]
    · intro h0; exact absurd (mem_range.2 (Nat.succ_pos _)) h0
  · rfl

include hB in
/-- Along `e_k`, `parT` is additive on the whole group. -/
lemma parT_mul_basis {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) {Φ Ψ : OpFam n} (hΦ : IsGElt B S Φ)
    (hΨ : IsGElt B S Ψ) (k : Fin n) (m : Wt n) :
    parT (eb k) (Φ * Ψ) m = parT (eb k) Φ m + parT (eb k) Ψ m := by
  have e : (Φ * Ψ) m 1 = Φ m 1 * Φ 0 (Ψ m 1) := by
    show Φ m (Ψ m 1) = _
    have := hΦ.mult m 0 1 (Ψ m 1)
    rw [add_zero, one_mul] at this; exact this
  have hU : DegGe tdeg 1 (Φ m 1 - 1) := by simpa using (hΦ.unip m 0 1 (DegGe.of_zero 1)).neg
  have hV : DegGe tdeg 1 (Ψ m 1 - 1) := by simpa using (hΨ.unip m 0 1 (DegGe.of_zero 1)).neg
  have hV' : DegGe tdeg 1 (Φ 0 (Ψ m 1) - 1) := by
    have e2 : Φ 0 (Ψ m 1) - 1 = Φ 0 (Ψ m 1 - 1) := by rw [map_sub, hΦ.U_zero]
    rw [e2]; exact hΦ.cont 0 _ _ hV
  rw [parT, e, logS_mul hU hV', projR_add,
    logS_map (hΦ.cont 0) (fun F G => by simpa using hΦ.mult 0 0 F G) hΦ.U_zero hV,
    projR_apply_zero_basis hB hS hΦ k]
  rfl

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

lemma zval_of_par {z : Fin n → Γ} {k : Fin n} (hz : zval z (eb k) = 0) {a : Fin n →₀ ℕ}
    (ha : Par (eb k) a) : zval z a = 0 := by
  rw [par_eb_iff] at ha
  rw [ha, show Finsupp.single k (a k) = a k • eb k by simp [eb]]
  simp only [zval, Finsupp.smul_apply, smul_eq_mul, mul_smul] at hz ⊢
  rw [← Finset.smul_sum, hz, smul_zero]

include hB in
/-- Along `e_k`, `parT g = parT g₀` for the middle factor at any `z` with `z(e_k) = 0`. -/
lemma parT_zeroPart_basis {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S)
    {z : Fin n → Γ} {k : Fin n} (hz : zval z (eb k) = 0) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS)
    (m : Wt n) : parT (eb k) g.val m = parT (eb k) (zeroPart B S hS z g).val m := by
  obtain ⟨h0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart hS hS0 hB z hg
  have mp : IsGElt B S gp.val := (show IsGElt _ _ _ from hgp).mono fun a ha => ha.1
  have m0 : IsGElt B S (zeroPart B S hS z g).val := (show IsGElt _ _ _ from h0).mono fun a ha => ha.1
  have mm : IsGElt B S gm.val := (show IsGElt _ _ _ from hgm).mono fun a ha => ha.1
  have hnp : ∀ a ∈ Spos z S, ¬ Par (eb k) a := fun a ha hp => by
    have := ha.2; rw [zval_of_par hz hp] at this; exact lt_irrefl _ this
  have hnm : ∀ a ∈ Sneg z S, ¬ Par (eb k) a := fun a ha hp => by
    have := ha.2; rw [zval_of_par hz hp] at this; exact lt_irrefl _ this
  conv_lhs => rw [e]
  rw [Units.val_mul, Units.val_mul, parT_mul_basis hB hS (mp.mul m0 hS) mm,
    parT_mul_basis hB hS mp m0, parT_eq_zero (hS.pos z) hnp hgp, parT_eq_zero (hS.neg z) hnm hgm,
    zero_add, add_zero]

lemma par_single_iff' {k : Fin n} {j : ℕ} (hj : j ≠ 0) (a : Fin n →₀ ℕ) :
    Par (Finsupp.single k j) a ↔ a = Finsupp.single k (a k) := by
  classical
  constructor
  · intro h
    ext i
    by_cases hi : i = k
    · subst hi; simp
    · have := h i k
      rw [Finsupp.single_apply, if_pos rfl, Finsupp.single_apply, if_neg (Ne.symm hi)] at this
      push_cast at this
      rw [Finsupp.single_apply, if_neg (Ne.symm hi)]
      have hj' : (j : ℤ) ≠ 0 := by exact_mod_cast hj
      exact_mod_cast (mul_eq_zero.1 (by linarith : (a i : ℤ) * j = 0)).resolve_right hj'
  · intro h
    obtain ⟨c, hc⟩ : ∃ c, a = Finsupp.single k c := ⟨a k, h⟩
    subst hc
    intro i i'
    simp only [Finsupp.single_apply]
    split_ifs <;> simp_all

lemma par_single_iff {k : Fin n} {j : ℕ} (hj : j ≠ 0) (a : Fin n →₀ ℕ) :
    Par (Finsupp.single k j) a ↔ Par (eb k) a := by
  rw [par_single_iff' hj, par_eb_iff]

lemma projR_single {k : Fin n} {j : ℕ} (hj : j ≠ 0) (F : PS n) :
    projR (Finsupp.single k j) F = projR (eb k) F := by
  classical
  ext c; rw [coeff_projR, coeff_projR]; simp only [par_single_iff hj]

lemma logG_expG (hB : IsSkew B) {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) {h : PS n} (h0 : coeff 0 h = 0)
    (hh : SuppIn S h) : logG B (expG B h) = h := by
  have hl := log_exists hB hS (isGElt_expG B hB hS h0 hh)
  exact expG_injective hB hS hl.1 h0 hl.2.1 hh hl.2.2

/-- The parallel part of `csd` along `e_k` is that of `Ψ[e_k]`. -/
theorem parT_csd (k : Fin n) (m : Wt n) : parT (eb k) (csd hB).val m = euler m (dilogH k) := by
  classical
  have hm := csd_mem hB
  -- `θ_{j e_k}(csd)` has `E_m`-image `parT_{e_k}(csd)` for every `j ≥ 1`
  have key : ∀ j, j ≠ 0 → ∀ m, euler m (thetaR B (Sall n) AddClosed.sall (Finsupp.single k j) (csd hB)) =
      parT (eb k) (csd hB).val m := by
    intro j hj m
    have hv : Finsupp.single k j ≠ 0 := by simpa using hj
    have hz : zval (zfun B (Finsupp.single k j)) (eb k) = 0 := by
      rw [zval_zfun]
      exact om_eq_zero_of_par (eb_ne_zero k) ((par_eb_iff k _).2 (by simp))
        (om_self B hB (eb k))
    rw [euler_thetaR AddClosed.sall zero_not_mem_sall hB hv hm, parT, projR_single hj,
      ← parT, ← parT_zeroPart_basis hB AddClosed.sall zero_not_mem_sall hz hm]
  set T := thetaR B (Sall n) AddClosed.sall (eb k) (csd hB)
  have hT : T = dilogH k := by
    ext a
    by_cases ha : a ≠ 0 ∧ Par (eb k) a
    · have hak : a = Finsupp.single k (a k) := (par_eb_iff k a).1 ha.2
      have hj : a k ≠ 0 := fun h0 => ha.1 (by rw [hak, h0]; simp)
      have hTj : T = thetaR B (Sall n) AddClosed.sall a (csd hB) := by
        have h1 := thetaR_supp AddClosed.sall zero_not_mem_sall hB (eb_ne_zero k) hm
        have h2 := thetaR_supp AddClosed.sall zero_not_mem_sall hB ha.1 hm
        refine sub_eq_zero.1 (euler_injective_off_const (fun m => ?_) (by rw [map_sub, h1.2, h2.2, sub_self]))
        rw [map_sub, key 1 one_ne_zero m,
          show thetaR B (Sall n) AddClosed.sall a (csd hB) =
            thetaR B (Sall n) AddClosed.sall (Finsupp.single k (a k)) (csd hB) by rw [← hak],
          key (a k) hj m, sub_self]
      have := congrArg (coeff a) (csd_thetaD hB)
      rw [coeff_ThetaD, if_neg ha.1, ← hTj] at this
      rw [this, csdTheta, map_sum, Finset.sum_eq_single k]
      · intro i _ hik
        rw [coeff_dilogH, if_neg]
        rintro ⟨_, h2⟩
        apply h2
        rw [hak, Finsupp.single_apply, if_neg (Ne.symm hik)]
      · intro h; exact absurd (Finset.mem_univ k) h
    · have h1 : coeff a T = 0 := by
        by_contra hne
        have := (thetaR_supp AddClosed.sall zero_not_mem_sall hB (eb_ne_zero k) hm).1
        by_cases ha0 : a = 0
        · subst ha0
          exact hne (thetaR_supp AddClosed.sall zero_not_mem_sall hB (eb_ne_zero k) hm).2
        · exact ha ⟨ha0, (this a ha0 hne).2.2⟩
      have h2 : coeff a (dilogH k) = 0 := by
        by_contra hne; exact ha (dilogH_ray k a hne)
      rw [h1, h2]
  rw [← key 1 one_ne_zero m]
  exact congrArg (euler m) hT

/-- The wall element of `csd` at `z`. -/
noncomputable def Wz (z : Fin n → Γ) : (OpFam n)ˣ := zeroPart B (Sall n) AddClosed.sall z (csd hB)

lemma Wz_mem (z : Fin n → Γ) : Wz hB z ∈ G B (Szero z (Sall n)) (AddClosed.sall.zero z) :=
  zeroPart_mem AddClosed.sall zero_not_mem_sall hB z (csd_mem hB)

/-- **Constancy on `e_k^⊥`.** -/
theorem Wz_eq_PsiK {z : Fin n → Γ} {k : Fin n} (hz : zval z (eb k) = 0)
    (hgen : ∀ a, a ≠ 0 → zval z a = 0 → Par (eb k) a) : Wz hB z = PsiK hB k := by
  have hr := (AddClosed.sall (n := n)).ray (eb k)
  have hW : Wz hB z ∈ G B (raySet (Sall n) (eb k)) hr :=
    G_mono _ hr (fun a ha => ⟨ha.1, ha.1, hgen a ha.1 ha.2⟩) (Wz_mem hB z)
  have hP : PsiK hB k ∈ G B (raySet (Sall n) (eb k)) hr :=
    isGElt_expG B hB hr (dilogH_coeff_zero k) (dilogH_supp_ray k)
  have e1 : ∀ m, euler m (logG B (Wz hB z).val) = euler m (logG B (PsiK hB k).val) := by
    intro m
    rw [← parT_ray hB (eb_ne_zero k) hW hr,
      Wz, ← parT_zeroPart_basis hB AddClosed.sall zero_not_mem_sall hz (csd_mem hB), parT_csd]
    show euler m (dilogH k) = euler m (logG B (expG B (dilogH k)))
    rw [logG_expG hB hr (dilogH_coeff_zero k) (dilogH_supp_ray k)]
  have hl1 := log_exists hB hr hW
  have hl2 := log_exists hB hr hP
  have : logG B (Wz hB z).val = logG B (PsiK hB k).val :=
    sub_eq_zero.1 (euler_injective_off_const (fun m => by rw [map_sub, e1, sub_self])
      (by rw [map_sub, hl1.1, hl2.1, sub_self]))
  apply Units.ext
  rw [← hl1.2.2, ← hl2.2.2, this]

end QuiverMutation.SignCoh
