import QuiverMutation.Positivity.ThetaMut

/-!
# The constant term of the theta series

`thetaF_const`: `coeff 0 (thetaF hB0 μ) = 1` for every `μ` (the leading monomial `x^μ` of the theta function).
Proof: the coefficient at `e_f` of `log thetaX` is its degree-one `κ`; `κ_1` is additive, the lifted factor has no
`e_f` component, and `κ_1(csd B̂)` at `e_f` is the diagonal datum `ThetaD(csd B̂)_{e_f} = 1` (`thetaD_perturb`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

lemma addClosed_empty {m : ℕ} : AddClosed (∅ : Set (Fin m →₀ ℕ)) := fun _ _ h => absurd h (Set.notMem_empty _)

lemma ThetaD_one_eq_zero {m : ℕ} {B : Mat m} (hB : IsSkew B) :
    ThetaD B (Sall m) AddClosed.sall 1 = 0 := by
  rw [← ThetaD_mono AddClosed.sall zero_not_mem_sall hB addClosed_empty (Set.notMem_empty _)
    (Set.empty_subset _) ((G B ∅ addClosed_empty).one_mem)]
  ext a
  rw [map_zero]
  by_cases ha : a = 0
  · subst ha
    exact (ThetaD_supp addClosed_empty (Set.notMem_empty _) hB ((G B ∅ addClosed_empty).one_mem)).2
  · by_contra hc
    exact Set.notMem_empty _ ((ThetaD_supp addClosed_empty (Set.notMem_empty _) hB
      ((G B ∅ addClosed_empty).one_mem)).1 a ha hc)

lemma tdeg_ge_one_sall {m : ℕ} : ∀ a ∈ Sall m, 1 ≤ tdeg a := fun _ h => one_le_tdeg h

lemma coeff_kap_tdeg_one {m : ℕ} {B : Mat m} (hB : IsSkew B) {Φ : (OpFam m)ˣ}
    (hΦ : Φ ∈ G B (Sall m) AddClosed.sall) {a : Fin m →₀ ℕ} (ha : tdeg a = 1) :
    coeff a (kap tdeg 1 Φ.val) = coeff a (logG B Φ.val) := by
  rw [kap_eq_hpart_logG hB AddClosed.sall le_rfl tdeg_ge_one_sall hΦ, coeff_hpart, if_pos ha]

lemma tdeg_eb {m : ℕ} (i : Fin m) : tdeg (eb i) = 1 := by
  simp [eb, Finsupp.degree_single]

/-- The diagonal datum of `csd` at a basis vector is `1`. -/
lemma coeff_csdTheta_eb {m : ℕ} (i : Fin m) : coeff (eb i) (csdTheta m) = 1 := by
  classical
  rw [csdTheta, map_sum, Finset.sum_eq_single i]
  · rw [coeff_dilogH, if_pos ⟨by simp [eb], by simp [eb]⟩]; simp [eb]
  · intro j _ hj
    rw [coeff_dilogH, if_neg]
    rintro ⟨h1, h2⟩
    apply h2
    simp [eb, Finsupp.single_apply, hj]
  · simp

lemma coeff_logG_csd_eb {m : ℕ} {B : Mat m} (hB : IsSkew B) (i : Fin m) :
    coeff (eb i) (logG B (csd hB).val) = 1 := by
  have hg := csd_mem hB
  have hc : csd hB ∈ G B (geS (Sall m) tdeg 1) (AddClosed.sall.geS _ _) :=
    G_mono _ _ (fun a (ha : a ∈ Sall m) => (⟨ha, one_le_tdeg ha⟩ : a ∈ geS (Sall m) tdeg 1)) hg
  have h := thetaD_perturb AddClosed.sall zero_not_mem_sall hB tdeg_ge_one_sall le_rfl
    ((G B _ _).one_mem) hc (eb i) (tdeg_eb i).le
  rw [one_mul, ThetaD_one_eq_zero hB, map_zero, zero_add, csd_thetaD, coeff_csdTheta_eb,
    coeff_kap_tdeg_one hB hg (tdeg_eb i)] at h
  exact h.symm

variable {B0 : Mat n} (hB0 : IsSkew B0) (μ : Fin n → ℤ)

/-- **The constant term of the theta series is `1`.** -/
theorem thetaF_const : coeff 0 (thetaF hB0 μ) = 1 := by
  have hB := isSkew_extB hB0 μ
  have hu := liftU_mem_im hB0 μ (csd_mem hB0)
  have huS : liftU hB0 μ (csd_mem hB0) ∈ G (extB B0 μ) (Sall (n + 1)) AddClosed.sall :=
    G_mono _ _ (fun x hx => (im_sub_face hx).1) hu
  have hg := csd_mem hB
  have hX : thetaX hB0 μ ∈ G (extB B0 μ) (Sall (n + 1)) AddClosed.sall :=
    (G _ _ _).mul_mem ((G _ _ _).inv_mem huS) hg
  rw [thetaF_eq_Fpart, ← coeff_logG_fsh hB0 μ (thetaX_mem hB0 μ), fsh_zero,
    ← coeff_kap_tdeg_one hB hX (tdeg_eb _), thetaX, Units.val_mul,
    IsGElt.kap_mul (show IsGElt _ _ _ from (G _ _ _).inv_mem huS) (show IsGElt _ _ _ from hg)
      tdeg_ge_one_sall le_rfl, map_add,
    coeff_kap_tdeg_one hB ((G _ _ _).inv_mem huS) (tdeg_eb _), coeff_kap_tdeg_one hB hg (tdeg_eb _),
    coeff_logG_csd_eb hB]
  obtain ⟨-, hs, -⟩ := log_exists hB (addClosed_image AddClosed.sall) ((G _ _ _).inv_mem hu)
  have h0 : coeff (eb (Fin.last n)) (logG (extB B0 μ) (liftU hB0 μ (csd_mem hB0))⁻¹.val) = 0 := by
    by_contra hc
    obtain ⟨x, -, hx⟩ := hs _ (eb_ne_zero _) hc
    have := congrArg (fun y => y (Fin.last n)) hx
    simp [pushE_liftV_last, eb] at this
  rw [h0, zero_add]

end QuiverMutation.Positivity
