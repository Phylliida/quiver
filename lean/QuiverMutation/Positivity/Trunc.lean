import QuiverMutation.Positivity.Perturb

/-!
# Truncation of `ψ`-data (CSDPOS A6)

* `comm_mod`: elements of `G^{≥ d}` are central modulo `G^{≥ d+1}`.
* `zeroPart_trunc`: if `J⁻¹ J' ∈ G^{≥ d}` and the diagonal data of `J, J'` agree in degree `d` on the zero set of `q`,
  then the zero parts of `J, J'` at `q` agree modulo degree `d + 1`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ} {B : Mat n} {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S)

include hS0 in
/-- Degree-`d` elements are central modulo degree `d + 1`. -/
lemma comm_mod {x c : (OpFam n)ˣ} (hx : x ∈ G B S hS) {d : ℕ} (hc : c ∈ G B (geS S tdeg d) (hS.geS _ _)) :
    (x * c)⁻¹ * (c * x) ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
  have hc' := mem_G_of_mem_geS hS hc
  have hS1 : ∀ a ∈ S, 1 ≤ tdeg a := fun a ha => one_le_tdeg_of_mem hS0 ha
  refine inv_mul_mem_geS hS ((G B S hS).mul_mem hx hc') ((G B S hS).mul_mem hc' hx) fun m => ?_
  simp only [units_mul_val_apply]
  have hδ : DegGe tdeg d (c.val m 1 - 1) := (show IsGElt _ _ _ from hc).degGe_U geS_ge m
  have hε : DegGe tdeg 1 (x.val m 1 - 1) := (show IsGElt _ _ _ from hx).degGe_U hS1 m
  have h1 := (show IsGElt _ _ _ from hx).raise_f' hS1 m hδ
  have h2 := (show IsGElt _ _ _ from hc).raise_f' geS_ge m hε
  rw [add_comm] at h2
  apply EqUpTo.of_degGe
  have e : x.val m (c.val m 1) - c.val m (x.val m 1) =
      (x.val m (c.val m 1 - 1) - (c.val m 1 - 1)) - (c.val m (x.val m 1 - 1) - (x.val m 1 - 1)) := by
    simp only [map_sub]; abel
  rw [e]; exact h1.sub h2

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

include hS0 in
/-- **Truncation (A6).** -/
theorem zeroPart_trunc (hB : IsSkew B) {J J' : (OpFam n)ˣ} (hJ : J ∈ G B S hS) (hJ' : J' ∈ G B S hS) {d : ℕ}
    (hd : 1 ≤ d) (hc : J⁻¹ * J' ∈ G B (geS S tdeg d) (hS.geS _ _)) (q : Fin n → Γ)
    (hq : ∀ a ∈ Szero q S, tdeg a = d → coeff a (ThetaD B S hS J) = coeff a (ThetaD B S hS J')) :
    (zeroPart B S hS q J)⁻¹ * zeroPart B S hS q J' ∈
      G B (geS (Szero q S) tdeg (d + 1)) ((hS.zero q).geS _ _) := by
  classical
  set c := J⁻¹ * J' with hcdef
  have hS1 : ∀ a ∈ S, 1 ≤ tdeg a := fun a ha => one_le_tdeg_of_mem hS0 ha
  have hSd : AddClosed (geS S tdeg d) := hS.geS _ _
  have hSd0 : (0 : Fin n →₀ ℕ) ∉ geS S tdeg d := fun h => hS0 h.1
  have hdS : ∀ a ∈ geS S tdeg d, d ≤ tdeg a := geS_ge
  obtain ⟨cp, hcp, c0, hc0, cm, hcm, ec⟩ := decomp_exists hSd hSd0 q hB hc
  -- the leading term of `c` vanishes on the zero set
  have hJc : J * c = J' := by rw [hcdef]; group
  have hk : ∀ a ∈ Szero q S, tdeg a = d → coeff a (kap tdeg d c.val) = 0 := by
    intro a ha had
    have := thetaD_perturb hS hS0 hB hS1 hd hJ hc a had.le
    rw [hJc, hq a ha had] at this
    linarith
  have mp : cp ∈ G B (geS S tdeg d) hSd := G_mono _ _ (fun _ h => h.1) hcp
  have m0 : c0 ∈ G B (geS S tdeg d) hSd := G_mono _ _ (fun _ h => h.1) hc0
  have mm : cm ∈ G B (geS S tdeg d) hSd := G_mono _ _ (fun _ h => h.1) hcm
  have hkap : kap tdeg d c.val = kap tdeg d cp.val + kap tdeg d c0.val + kap tdeg d cm.val := by
    rw [ec, Units.val_mul, IsGElt.kap_mul (show IsGElt _ _ _ from (G B _ hSd).mul_mem mp m0) mm hdS hd,
      Units.val_mul, IsGElt.kap_mul mp m0 hdS hd]
  have hk0 : kap tdeg d c0.val = 0 := by
    ext a
    rw [map_zero]
    by_contra hne
    obtain ⟨had, haS⟩ := (show IsGElt _ _ _ from hc0).coeff_kap_ne_zero hd hne
    have hza : zval q a = 0 := haS.2
    have hp : coeff a (kap tdeg d cp.val) = 0 := by
      by_contra h'
      exact absurd hza ((show IsGElt _ _ _ from hcp).coeff_kap_ne_zero hd h').2.2.ne'
    have hm : coeff a (kap tdeg d cm.val) = 0 := by
      by_contra h'
      exact absurd hza ((show IsGElt _ _ _ from hcm).coeff_kap_ne_zero hd h').2.2.ne
    have := hk a ⟨haS.1.1, hza⟩ had
    rw [hkap, map_add, map_add, hp, hm] at this
    exact hne (by simpa using this)
  have hc0' : c0 ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
    have h1 := (show IsGElt _ _ _ from hc0).isGElt_geS_of_kap_eq_zero (fun a ha => ha.1.2) hd hk0
    exact h1.mono fun a (ha : a ∈ geS (Szero q (geS S tdeg d)) tdeg (d + 1)) =>
      (⟨ha.1.1.1, ha.2⟩ : a ∈ geS S tdeg (d + 1))
  -- decomposition of `J`
  obtain ⟨hx, Jp, hJp, Jm, hJm, eJ⟩ := isZeroPart_zeroPart hS hS0 hB q hJ
  set J0 := zeroPart B S hS q J
  obtain ⟨hx', J'p, hJ'p, J'm, hJ'm, eJ'⟩ := isZeroPart_zeroPart hS hS0 hB q hJ'
  set J'0 := zeroPart B S hS q J'
  have sS : ∀ {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T), T ⊆ S → ∀ {u}, u ∈ G B T hT → u ∈ G B S hS :=
    fun hT h _ hu => G_mono hT hS h hu
  have hy : J0 * Jm ∈ G B S hS := (G B S hS).mul_mem (sS _ (fun _ h => h.1) hx) (sS _ (fun _ h => h.1) hJm)
  have hcm' : cm ∈ G B S hS := mem_G_of_mem_geS hS mm
  have hcomm := comm_mod hS hS0 hy mp
  have hkey : J'⁻¹ * ((Jp * cp) * J0 * (Jm * cm)) ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
    have e : J'⁻¹ * ((Jp * cp) * J0 * (Jm * cm)) =
        cm⁻¹ * (c0⁻¹ * (((J0 * Jm) * cp)⁻¹ * (cp * (J0 * Jm)))) * cm := by
      rw [← hJc, ec, eJ]; group
    rw [e]
    refine conj_mem_geS hS hcm' ((G B _ _).mul_mem ((G B _ _).inv_mem hc0') hcomm)
  have hpp : Jp * cp ∈ G B (Spos q S) (hS.pos q) :=
    (G B _ _).mul_mem hJp (G_mono _ _ (fun a (ha : a ∈ Spos q (geS S tdeg d)) => (⟨ha.1.1, ha.2⟩ : a ∈ Spos q S)) hcp)
  have hmm : Jm * cm ∈ G B (Sneg q S) (hS.neg q) :=
    (G B _ _).mul_mem hJm (G_mono _ _ (fun a (ha : a ∈ Sneg q (geS S tdeg d)) => (⟨ha.1.1, ha.2⟩ : a ∈ Sneg q S)) hcm)
  rw [eJ'] at hkey
  have := (decomp_unique_mod hS hS0 q hJ'p hx' hJ'm hpp hx hmm (d + 1) hkey).2.1
  have e2 : J0⁻¹ * J'0 = (J'0⁻¹ * J0)⁻¹ := by group
  rw [e2]; exact (G B _ _).inv_mem this

end QuiverMutation.Positivity
