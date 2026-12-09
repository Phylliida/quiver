import QuiverMutation.Positivity.PushTheta

/-!
# Dilogarithm Hamiltonians, positive data, generalized CSDs, constancy on coordinate hyperplanes

* `liH v = Σ_{t≥1} (-1)^{t+1} y^{tv}/t²` (the Hamiltonian of `Ψ[v]`), `liH (eb k) = dilogH k`,
  `pushPS (liH x) = liH (π x)`.
* `posRay v c N = Σ_{t=1}^N (c_t/t) liH (t v)` (`c_t ∈ ℕ`): logarithm of a *positive* wall element
  `∏_t Ψ[tv]^{c_t/t}` (wall function `∏_t (1+y^{tv})^{c_t}`, GHKK Thm 1.13 normalization).
* `posTheta c N = Σ_a posRay (e_a) (c a) N`, `gcsd hB c N := ThetaD⁻¹(posTheta c N)` (the consistent element with
  positive incoming data on the coordinate rays); `gcsd_one` recovers `csd`.
* **`logG_zeroPart_basis`** (CT, CSDPOS A10): for every `g ∈ G_{ℕⁿ∖0}` and `z` generic on `e_k^⊥`,
  `log(g_0^z) = (ThetaD g)|_{ray e_k}` (generalizes `SignCoh.Wz_eq_PsiK`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-! ### Dilogarithm Hamiltonians -/

/-- The coefficient `(-1)^{t+1}/t²` (`0` for `t = 0`). -/
noncomputable def liC (t : ℕ) : ℚ := if t = 0 then 0 else (-1) ^ (t + 1) / (t : ℚ) ^ 2

/-- `liH v = Σ_{t≥1} (-1)^{t+1} y^{tv}/t²`. -/
noncomputable def liH (v : Fin n →₀ ℕ) : PS n := dsum fun t => liC t • ym (t • v)

lemma degGe_ym_smul {v : Fin n →₀ ℕ} (hv : v ≠ 0) (t : ℕ) : DegGe tdeg t (ym (t • v) : PS n) := by
  intro a ha
  classical
  rw [ym, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h; rw [map_nsmul, smul_eq_mul]; exact Nat.le_mul_of_pos_right _ (one_le_tdeg hv)
  · exact absurd rfl ha

lemma coeff_liH (v : Fin n →₀ ℕ) (a : Fin n →₀ ℕ) :
    coeff a (liH v) = ∑ t ∈ range (tdeg a + 1), if a = t • v then liC t else 0 := by
  classical
  rw [liH, coeff_dsum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_smul, ym, coeff_monomial]
  split_ifs <;> simp

lemma coeff_liH_smul {v : Fin n →₀ ℕ} (hv : v ≠ 0) {t : ℕ} (ht : t ≠ 0) :
    coeff (t • v) (liH v) = liC t := by
  rw [coeff_liH, Finset.sum_eq_single t]
  · rw [if_pos rfl]
  · intro s _ hs
    rw [if_neg]
    intro h
    have := congrArg tdeg h
    simp only [map_nsmul, smul_eq_mul] at this
    exact hs (Nat.eq_of_mul_eq_mul_right (one_le_tdeg hv) this).symm
  · intro h
    exfalso; apply h
    rw [mem_range, map_nsmul, smul_eq_mul]
    have := one_le_tdeg hv
    nlinarith

lemma coeff_liH_of_not {v : Fin n →₀ ℕ} {a : Fin n →₀ ℕ} (ha : ∀ t, t ≠ 0 → a ≠ t • v) :
    coeff a (liH v) = 0 := by
  rw [coeff_liH]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t = 0
  · subst ht; simp [liC]
  · rw [if_neg (ha t ht)]

lemma liH_coeff_zero (v : Fin n →₀ ℕ) : coeff 0 (liH v) = 0 := by
  rw [coeff_liH]; simp [liC]

lemma liH_eb (k : Fin n) : liH (eb k) = dilogH k := by
  ext a
  rw [coeff_dilogH]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    conv_lhs => rw [h1, show Finsupp.single k (a k) = a k • eb k by simp [eb]]
    rw [coeff_liH_smul (eb_ne_zero k) h2, liC, if_neg h2]
  · refine coeff_liH_of_not fun t ht hat => h ⟨?_, ?_⟩
    · rw [hat]; simp [eb]
    · rw [hat]; simpa [eb] using ht

variable {j k : ℕ} {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0)

/-- `π_*(liH x) = liH (π x)`. -/
lemma pushPS_liH {x : Fin j →₀ ℕ} (hx : x ≠ 0) : pushPS hv (liH x) = liH (pushE v x) := by
  rw [liH, pushPS_dsum hv, liH]
  · congr 1; funext t
    rw [map_smul, pushPS_ym, map_nsmul]
  · intro t
    exact DegGe.smul _ (degGe_ym_smul hx t)


/-! ### Positive data -/

/-- `Σ_{t=1}^N (c_t/t) liH (t v)`: the logarithm of the positive wall element `∏_t Ψ[tv]^{c_t/t}`. -/
noncomputable def posRay (v : Fin n →₀ ℕ) (c : ℕ → ℕ) (N : ℕ) : PS n :=
  ∑ t ∈ Icc 1 N, ((c t : ℚ) / t) • liH (t • v)

lemma posRay_coeff_zero (v : Fin n →₀ ℕ) (c : ℕ → ℕ) (N : ℕ) : coeff 0 (posRay v c N) = 0 := by
  simp [posRay, map_sum, liH_coeff_zero]

lemma par_smul (v : Fin n →₀ ℕ) (m : ℕ) : Par v (m • v) := fun i j => by
  simp only [Finsupp.smul_apply, smul_eq_mul]; push_cast; ring

lemma coeff_liH_ne_zero {v a : Fin n →₀ ℕ} (h : coeff a (liH v) ≠ 0) : ∃ t, t ≠ 0 ∧ a = t • v := by
  by_contra hc
  push_neg at hc
  exact h (coeff_liH_of_not hc)

lemma posRay_supp {v : Fin n →₀ ℕ} (c : ℕ → ℕ) (N : ℕ) {a : Fin n →₀ ℕ} (ha : coeff a (posRay v c N) ≠ 0) :
    ∃ s, s ≠ 0 ∧ a = s • v := by
  rw [posRay, map_sum] at ha
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [coeff_smul] at hne
  obtain ⟨s, hs, rfl⟩ := coeff_liH_ne_zero (right_ne_zero_of_mul hne)
  refine ⟨s * t, ?_, by rw [mul_smul]⟩
  have : 1 ≤ t := (Finset.mem_Icc.1 ht).1
  positivity

lemma posRay_supp_ray {v : Fin n →₀ ℕ} (hv : v ≠ 0) (c : ℕ → ℕ) (N : ℕ) :
    SuppIn (raySet (Sall n) v) (posRay v c N) := by
  intro a ha0 ha
  obtain ⟨s, _, rfl⟩ := posRay_supp c N ha
  exact ⟨ha0, ha0, par_smul v s⟩

/-- Positive data on the coordinate rays. -/
noncomputable def posTheta (c : Fin n → ℕ → ℕ) (N : ℕ) : PS n := ∑ a, posRay (eb a) (c a) N

lemma posTheta_coeff_zero (c : Fin n → ℕ → ℕ) (N : ℕ) : coeff 0 (posTheta c N) = 0 := by
  simp [posTheta, map_sum, posRay_coeff_zero]

lemma posTheta_supp (c : Fin n → ℕ → ℕ) (N : ℕ) : SuppIn (Sall n) (posTheta c N) := fun a ha _ => ha

variable {B : Mat n} (hB : IsSkew B)

/-- **The generalized cluster scattering element** with positive incoming data `c` on the coordinate rays. -/
noncomputable def gcsd (c : Fin n → ℕ → ℕ) (N : ℕ) : (OpFam n)ˣ :=
  (thetaD_surjective AddClosed.sall zero_not_mem_sall hB (posTheta_supp c N) (posTheta_coeff_zero c N)).choose

lemma gcsd_mem (c : Fin n → ℕ → ℕ) (N : ℕ) : gcsd hB c N ∈ G B (Sall n) AddClosed.sall :=
  (thetaD_surjective AddClosed.sall zero_not_mem_sall hB (posTheta_supp c N)
    (posTheta_coeff_zero c N)).choose_spec.1

lemma gcsd_thetaD (c : Fin n → ℕ → ℕ) (N : ℕ) :
    ThetaD B (Sall n) AddClosed.sall (gcsd hB c N) = posTheta c N :=
  (thetaD_surjective AddClosed.sall zero_not_mem_sall hB (posTheta_supp c N)
    (posTheta_coeff_zero c N)).choose_spec.2

/-! ### Constancy on coordinate hyperplanes -/

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

include hB in
/-- `parT_{e_k}(g) = E_m((ThetaD g)|_{ray e_k})` (generalizes `SignCoh.parT_csd`). -/
theorem parT_basis {g : (OpFam n)ˣ} (hg : g ∈ G B (Sall n) AddClosed.sall) (k : Fin n) (m : Wt n) :
    parT (eb k) g.val m = euler m (projR (eb k) (ThetaD B (Sall n) AddClosed.sall g)) := by
  classical
  have key : ∀ j, j ≠ 0 → ∀ m, euler m (thetaR B (Sall n) AddClosed.sall (Finsupp.single k j) g) =
      parT (eb k) g.val m := by
    intro j hj m
    have hv : Finsupp.single k j ≠ 0 := by simpa using hj
    have hz : zval (zfun B (Finsupp.single k j)) (eb k) = 0 := by
      rw [zval_zfun]
      exact om_eq_zero_of_par (eb_ne_zero k) ((par_eb_iff k _).2 (by simp))
        (om_self B hB (eb k))
    rw [euler_thetaR AddClosed.sall zero_not_mem_sall hB hv hg, parT, projR_single hj,
      ← parT, ← parT_zeroPart_basis hB AddClosed.sall zero_not_mem_sall hz hg]
  ext a
  rw [coeff_euler, coeff_projR]
  rw [parT, coeff_projR]
  split_ifs with ha
  · have hak : a = Finsupp.single k (a k) := (par_eb_iff k a).1 ha.2
    have hj : a k ≠ 0 := fun h0 => ha.1 (by rw [hak, h0]; simp)
    have h1 := congrArg (coeff a) (key (a k) hj m)
    rw [coeff_euler, ← hak, parT, coeff_projR, if_pos ha] at h1
    rw [coeff_ThetaD, if_neg ha.1]
    exact h1.symm
  · simp

include hB in
/-- **Constancy on `e_k^⊥`** for every `g` (CSDPOS A10): `log g_0^z = (ThetaD g)|_{ray e_k}`. -/
theorem logG_zeroPart_basis {g : (OpFam n)ˣ} (hg : g ∈ G B (Sall n) AddClosed.sall) {z : Fin n → Γ}
    {k : Fin n} (hz : zval z (eb k) = 0) (hgen : ∀ a, a ≠ 0 → zval z a = 0 → Par (eb k) a) :
    logG B (zeroPart B (Sall n) AddClosed.sall z g).val = projR (eb k) (ThetaD B (Sall n) AddClosed.sall g) := by
  have hr := (AddClosed.sall (n := n)).ray (eb k)
  have hW : zeroPart B (Sall n) AddClosed.sall z g ∈ G B (raySet (Sall n) (eb k)) hr :=
    G_mono _ hr (fun a ha => ⟨ha.1, ha.1, hgen a ha.1 ha.2⟩)
      (zeroPart_mem AddClosed.sall zero_not_mem_sall hB z hg)
  have e1 : ∀ m, euler m (logG B (zeroPart B (Sall n) AddClosed.sall z g).val) =
      euler m (projR (eb k) (ThetaD B (Sall n) AddClosed.sall g)) := by
    intro m
    rw [← parT_ray hB (eb_ne_zero k) hW hr, ← parT_zeroPart_basis hB AddClosed.sall zero_not_mem_sall hz hg,
      parT_basis hB hg]
  have hl1 := log_exists hB hr hW
  refine sub_eq_zero.1 (euler_injective_off_const (fun m => by rw [map_sub, e1, sub_self]) ?_)
  rw [map_sub, hl1.1, coeff_projR]
  simp

end QuiverMutation.Positivity
