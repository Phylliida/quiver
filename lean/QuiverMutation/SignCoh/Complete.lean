import QuiverMutation.SignCoh.Log

/-!
# Normality of the filtration, continuity of `log`, completeness

* `conj_mem_geS`: `G B (S ∩ {deg ≥ d})` is normal in `G B S`.
* `mem_geS_iff_eqUpTo`: `u⁻¹ v ∈ G^{≥ d+1}` iff the `U_m` of `u` and `v` agree up to degree `d`.
* `eq_one_of_forall_geS`: an element of every `G^{≥ d}` is `1`.
* `log_eqUpTo`: if the `U_m` of `exp {h,·}` and `exp {h',·}` agree up to degree `e`, so do `h` and `h'`.
* `complete`: a sequence `x_d` with `x_d⁻¹ x_{d+1} ∈ G^{≥ d+1}` has a limit `x` with `x_d⁻¹ x ∈ G^{≥ d+1}`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ} {B : Mat n} {S : Set (Fin n →₀ ℕ)}

/-- Normality of `G^{≥ d}`. -/
lemma conj_mem_geS (hS : AddClosed S) {d : ℕ} {u v : (OpFam n)ˣ} (hu : u ∈ G B S hS)
    (hv : v ∈ G B (geS S tdeg d) (hS.geS _ _)) : u⁻¹ * v * u ∈ G B (geS S tdeg d) (hS.geS _ _) := by
  have hm : u⁻¹ * v * u ∈ G B S hS :=
    (G B S hS).mul_mem ((G B S hS).mul_mem ((G B S hS).inv_mem hu) (mem_G_of_mem_geS hS hv)) hu
  refine IsGElt.geS_of hm fun m => ?_
  simp only [units_mul_val_apply]
  set X := u.val m 1
  have e : (u⁻¹).val m (v.val m X) - 1 = (u⁻¹).val m (v.val m X - X) := by
    rw [map_sub, inv_val_apply]
  rw [e]
  have h1 : DegGe tdeg d (v.val m X - X) := by
    simpa using (show IsGElt _ _ _ from hv).raise_f' geS_ge m (DegGe.of_zero (f := tdeg) X)
  exact ((G B S hS).inv_mem hu).cont m _ _ h1

lemma mem_geS_iff_eqUpTo (hS : AddClosed S) {u v : (OpFam n)ˣ} (hu : u ∈ G B S hS) (hv : v ∈ G B S hS)
    (d : ℕ) : u⁻¹ * v ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) ↔ ∀ m, EqUpTo d (u.val m 1) (v.val m 1) := by
  refine ⟨fun h m => ?_, inv_mul_mem_geS hS hu hv⟩
  have h1 := (show IsGElt _ _ _ from h).degGe_U (f := tdeg) geS_ge m
  rw [units_mul_val_apply] at h1
  -- `v_m 1 = u_m ((u⁻¹ v)_m 1)`
  have e : v.val m 1 - u.val m 1 = u.val m ((u⁻¹).val m (v.val m 1) - 1) := by
    rw [map_sub, val_inv_apply]
  exact EqUpTo.of_degGe (by rw [← neg_sub, e]; exact (hu.cont m _ _ h1).neg)

lemma eq_one_of_forall_geS (hS : AddClosed S) {u : (OpFam n)ˣ}
    (h : ∀ d, u ∈ G B (geS S tdeg d) (hS.geS _ _)) : u = 1 := by
  refine units_eq_one (S := S) (mem_G_of_mem_geS hS (h 0)) fun m => ?_
  ext c
  have := (IsGElt.degGe_U (h (tdeg c + 1)) (f := tdeg) geS_ge m) c
  by_contra hne
  have h' := this (by rw [map_sub, sub_ne_zero]; exact hne)
  omega

variable (hB : IsSkew B) (hS : AddClosed S)

include hB hS in
/-- One step of the continuity of `log`. -/
lemma degGe_succ_of_comp {h δ : PS n} (h0 : coeff 0 h = 0) (hh : SuppIn S h) (hδ0 : coeff 0 δ = 0)
    (hδs : SuppIn S δ) {d : ℕ} (ih : DegGe tdeg (d + 1) δ)
    (hc1 : ∀ m, EqUpTo (d + 1) (expG B h m (expG B δ m 1)) (expG B h m 1)) :
    DegGe tdeg (d + 2) δ := by
  have hmem : (expU hB hS h0 hh * expU hB hS hδ0 hδs)⁻¹ * expU hB hS h0 hh ∈
      G B (geS S tdeg (d + 2)) (hS.geS _ _) :=
    inv_mul_mem_geS hS ((G B S hS).mul_mem (expU_mem hB hS h0 hh) (expU_mem hB hS hδ0 hδs))
      (expU_mem hB hS h0 hh) hc1
  have hD : expU hB hS hδ0 hδs ∈ G B (geS S tdeg (d + 2)) (hS.geS _ _) := by
    have := (G B _ _).inv_mem hmem
    rwa [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul] at this
  have hpz : ∀ m, hpart tdeg (d + 1) (expG B δ m 1) = 0 := by
    intro m
    have h1 := IsGElt.degGe_U hD (f := tdeg) geS_ge m
    rw [expU_val] at h1
    rw [← hpart_eq_zero_of_degGe h1, hpart_sub, hpart_one (Nat.succ_pos d), sub_zero]
  have hhp : hpart tdeg (d + 1) δ = 0 := by
    refine euler_injective_off_const (fun m => ?_) (by simp [coeff_hpart])
    rw [← hpart_expG_one' B (Nat.succ_pos d) ih m]; exact hpz m
  exact degGe_succ_of_hpart ih hhp

include hB hS in
/-- Continuity of `log`. -/
theorem log_eqUpTo {h h' : PS n} (h0 : coeff 0 h = 0) (h0' : coeff 0 h' = 0) (hh : SuppIn S h)
    (hh' : SuppIn S h') {e : ℕ} (he : ∀ m, EqUpTo e (expG B h m 1) (expG B h' m 1)) :
    DegGe tdeg (e + 1) (h' - h) := by
  have hδ0 : coeff 0 (h' - h) = 0 := by rw [map_sub, h0, h0', sub_zero]
  have hδs : SuppIn S (h' - h) := fun a ha hc => by
    rw [map_sub] at hc
    by_cases h1 : coeff a h' = 0
    · rw [h1, zero_sub, neg_ne_zero] at hc; exact hh a ha hc
    · exact hh' a ha h1
  have key : ∀ d, d ≤ e → DegGe tdeg (d + 1) (h' - h) := by
    intro d
    induction d with
    | zero =>
      intro _ a ha
      by_contra hlt
      have : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by simp only [tdeg] at hlt; omega)
      subst this; exact ha hδ0
    | succ d ih =>
      intro hde
      have ih := ih (by omega)
      refine degGe_succ_of_comp hB hS h0 hh hδ0 hδs ih fun m => ?_
      have := expG_add_eqUpTo B (degGe_one_of_coeff_zero h0) (Nat.succ_pos d) ih m
      rw [add_sub_cancel] at this
      exact this.symm.trans ((he m).mono hde).symm
  exact key e le_rfl

/-- The diagonal limit of a sequence of series. -/
noncomputable def diagLim (L : ℕ → PS n) : PS n := fun a => L (tdeg a) a

lemma coeff_diagLim (L : ℕ → PS n) (a : Fin n →₀ ℕ) : coeff a (diagLim L) = coeff a (L (tdeg a)) := by
  rw [coeff_apply, coeff_apply]; rfl

lemma diagLim_degGe {L : ℕ → PS n} (hL : ∀ d d', d ≤ d' → DegGe tdeg (d + 1) (L d' - L d)) (d : ℕ) :
    DegGe tdeg (d + 1) (L d - diagLim L) := by
  intro a ha
  by_contra hlt
  apply ha
  rw [map_sub, coeff_diagLim, sub_eq_zero]
  rcases le_total d (tdeg a) with h1 | h1
  · have := hL d (tdeg a) h1 a
    by_contra hne
    have := this (by rw [map_sub]; exact sub_ne_zero.2 (Ne.symm hne)); omega
  · have := hL (tdeg a) d h1 a
    by_contra hne
    have := this (by rw [map_sub]; exact sub_ne_zero.2 hne); omega

include hB hS in
/-- **Completeness.** -/
theorem complete {x : ℕ → (OpFam n)ˣ} (hx : ∀ d, x d ∈ G B S hS)
    (hstep : ∀ d, (x d)⁻¹ * x (d + 1) ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _)) :
    ∃ y ∈ G B S hS, ∀ d, (x d)⁻¹ * y ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
  have hl : ∀ d, coeff 0 (logG B (x d).val) = 0 ∧ SuppIn S (logG B (x d).val) ∧
      expG B (logG B (x d).val) = (x d).val := fun d => log_exists hB hS (hx d)
  have hU : ∀ d d', d ≤ d' → ∀ m, EqUpTo d ((x d).val m 1) ((x d').val m 1) := by
    intro d d' hdd'
    induction d', hdd' using Nat.le_induction with
    | base => intro m; exact EqUpTo.refl _
    | succ d' hdd' ih =>
      intro m
      exact (ih m).trans (((mem_geS_iff_eqUpTo hS (hx d') (hx (d' + 1)) d').1 (hstep d') m).mono hdd')
  have hL : ∀ d d', d ≤ d' →
      DegGe tdeg (d + 1) (logG B (x d').val - logG B (x d).val) := by
    intro d d' hdd'
    refine log_eqUpTo hB hS (hl d).1 (hl d').1 (hl d).2.1 (hl d').2.1 fun m => ?_
    rw [(hl d).2.2, (hl d').2.2]; exact hU d d' hdd' m
  have hH := diagLim_degGe hL
  have hH0 : coeff 0 (diagLim fun d => logG B (x d).val) = 0 := by
    rw [coeff_diagLim, show tdeg (0 : Fin n →₀ ℕ) = 0 from map_zero _]
    exact (hl 0).1
  have hHs : SuppIn S (diagLim fun d => logG B (x d).val) := fun a ha hc => by
    rw [coeff_diagLim] at hc
    exact (hl (tdeg a)).2.1 a ha hc
  refine ⟨expU hB hS hH0 hHs, expU_mem hB hS hH0 hHs, fun d => ?_⟩
  refine inv_mul_mem_geS hS (hx d) (expU_mem hB hS hH0 hHs) fun m => ?_
  have := expG_eqUpTo_of B (degGe_one_of_coeff_zero hH0) (hH d) m 1
  rw [(hl d).2.2] at this
  rw [expU_val]
  exact this

end QuiverMutation.SignCoh
