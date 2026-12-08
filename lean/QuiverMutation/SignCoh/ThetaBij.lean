import QuiverMutation.SignCoh.PsiBij

/-!
# The `ψ`-coordinates are a bijection (Nakanishi III Thm 3thm:bij2, GHKK Prop 1.20)

The **diagonal `θ`-data** of `g ∈ G B S` is `ThetaD g = Σ_{a ≠ 0} coeff_a(θ_a(g)) y^a`, `θ_a = log ψ_a`. Then
`g ↦ ThetaD g` is a bijection from `G B S` onto the series without constant term supported in `S`
(`thetaD_injective`, `thetaD_surjective`). `thetaD_perturb` describes the change of `ThetaD` under multiplication by
`c ∈ G^{f ≥ d}` (`f ≥ 1` on `S` an additive weight).
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ} {B : Mat n} {S : Set (Fin n →₀ ℕ)}

/-- The diagonal `θ`-data. -/
noncomputable def ThetaD (B : Mat n) (S : Set (Fin n →₀ ℕ)) (hS : AddClosed S) (g : (OpFam n)ˣ) : PS n :=
  fun a => if a = 0 then 0 else coeff a (thetaR B S hS a g)

lemma coeff_ThetaD (B : Mat n) (S : Set (Fin n →₀ ℕ)) (hS : AddClosed S) (g : (OpFam n)ˣ)
    (a : Fin n →₀ ℕ) : coeff a (ThetaD B S hS g) = if a = 0 then 0 else coeff a (thetaR B S hS a g) := by
  rw [coeff_apply]; rfl

variable (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S) (hB : IsSkew B)

include hS0 hB in
lemma thetaR_supp {v : Fin n →₀ ℕ} (hv : v ≠ 0) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) :
    SuppIn (raySet S v) (thetaR B S hS v g) ∧ coeff 0 (thetaR B S hS v g) = 0 := by
  have h := log_exists hB (hS.ray v) (psiR_spec hS hS0 hB hv hg).1
  exact ⟨h.2.1, h.1⟩

include hS0 hB in
lemma ThetaD_supp {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) :
    SuppIn S (ThetaD B S hS g) ∧ coeff 0 (ThetaD B S hS g) = 0 := by
  refine ⟨fun a ha hc => ?_, by rw [coeff_ThetaD, if_pos rfl]⟩
  rw [coeff_ThetaD, if_neg ha] at hc
  exact ((thetaR_supp hS hS0 hB ha hg).1 a ha hc).1

include hS0 hB in
/-- Change of the diagonal data under `c ∈ G^{f ≥ d}`. -/
theorem thetaD_perturb {f : (Fin n →₀ ℕ) →+ ℕ} (hSf : ∀ a ∈ S, 1 ≤ f a) {d : ℕ} (hd : 1 ≤ d)
    {g c : (OpFam n)ˣ} (hg : g ∈ G B S hS) (hc : c ∈ G B (geS S f d) (hS.geS _ _)) (a : Fin n →₀ ℕ)
    (ha : f a ≤ d) :
    coeff a (ThetaD B S hS (g * c)) = coeff a (ThetaD B S hS g) + coeff a (kap f d c.val) := by
  rw [coeff_ThetaD, coeff_ThetaD]
  split_ifs with ha0
  · subst ha0
    rw [zero_add]; symm
    by_contra hne
    have := ((show IsGElt _ _ _ from hc).coeff_kap_ne_zero hd hne).1
    rw [map_zero] at this; omega
  · have hp := thetaR_perturb hS hS0 hB hSf hd ha0 hg hc a
    have hkap : coeff a (projR a (kap f d c.val)) = coeff a (kap f d c.val) := by
      rw [coeff_projR, if_pos ⟨ha0, fun i j => by ring⟩]
    by_contra hne
    have := hp (by rw [map_sub, map_sub, hkap]; intro h; apply hne; linarith)
    omega

include hS0 hB in
/-- Uniqueness modulo degree `d`: equal diagonal data up to degree `d` gives `g⁻¹ g' ∈ G^{≥ d+1}`. -/
theorem thetaD_unique_mod {g g' : (OpFam n)ˣ} (hg : g ∈ G B S hS) (hg' : g' ∈ G B S hS) (d : ℕ)
    (h : EqUpTo d (ThetaD B S hS g) (ThetaD B S hS g')) :
    g⁻¹ * g' ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
  have hS1 : ∀ a ∈ S, 1 ≤ tdeg a := fun a ha => one_le_tdeg_of_mem hS0 ha
  have hc : g⁻¹ * g' ∈ G B S hS := (G B S hS).mul_mem ((G B S hS).inv_mem hg) hg'
  suffices H : ∀ e, e ≤ d + 1 → g⁻¹ * g' ∈ G B (geS S tdeg e) (hS.geS _ _) from H (d + 1) le_rfl
  intro e
  induction e with
  | zero => intro _; exact geS_zero_mem hS hc
  | succ e ih =>
    intro he
    have hce := ih (by omega)
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · exact geS_one_mem hS hS1 hce
    have hk : kap tdeg e (g⁻¹ * g').val = 0 := by
      ext a
      rw [map_zero]
      by_contra hne
      have hka := (show IsGElt _ _ _ from hce).coeff_kap_ne_zero he0 hne
      have := thetaD_perturb hS hS0 hB hS1 he0 hg hce a hka.1.le
      rw [show g * (g⁻¹ * g') = g' by group] at this
      have h2 := h a (by rw [hka.1]; omega)
      rw [h2] at this
      apply hne; linarith
    have := IsGElt.isGElt_geS_of_kap_eq_zero (show IsGElt _ _ _ from hce) geS_ge he0 hk
    exact this.mono (geS_geS_sub S tdeg e (e + 1))

include hS0 hB in
/-- **Injectivity of the diagonal data.** -/
theorem thetaD_injective {g g' : (OpFam n)ˣ} (hg : g ∈ G B S hS) (hg' : g' ∈ G B S hS)
    (h : ThetaD B S hS g = ThetaD B S hS g') : g = g' := by
  have : g⁻¹ * g' = 1 := eq_one_of_forall_geS (B := B) hS fun d => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact geS_zero_mem hS ((G B S hS).mul_mem ((G B S hS).inv_mem hg) hg')
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      exact thetaD_unique_mod hS hS0 hB hg hg' e (by rw [h]; exact EqUpTo.refl _)
  exact inv_mul_eq_one.1 this

include hS0 hB in
/-- Approximations with prescribed diagonal data. -/
theorem thetaD_approx {Θ : PS n} (hΘ : SuppIn S Θ) (hΘ0 : coeff 0 Θ = 0) (d : ℕ) :
    ∃ g ∈ G B S hS, EqUpTo d (ThetaD B S hS g) Θ := by
  have hS1 : ∀ a ∈ S, 1 ≤ tdeg a := fun a ha => one_le_tdeg_of_mem hS0 ha
  induction d with
  | zero =>
    refine ⟨1, (G B S hS).one_mem, fun a ha => ?_⟩
    have : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by simpa [tdeg] using ha)
    subst this
    rw [coeff_ThetaD, if_pos rfl, hΘ0]
  | succ d ih =>
    obtain ⟨g, hg, hgd⟩ := ih
    set k := hpart tdeg (d + 1) (Θ - ThetaD B S hS g)
    have hk0 : coeff 0 k = 0 := by
      show coeff 0 (hpart tdeg (d + 1) _) = 0
      rw [coeff_hpart, map_zero, if_neg (by omega)]
    have hks : SuppIn S k := fun a ha hc => by
      simp only [k, coeff_hpart] at hc
      split_ifs at hc with h1
      · rw [map_sub] at hc
        by_cases h2 : coeff a Θ = 0
        · rw [h2, zero_sub, neg_ne_zero] at hc; exact (ThetaD_supp hS hS0 hB hg).1 a ha hc
        · exact hΘ a ha h2
      · exact absurd rfl hc
    have khom : ∀ a, coeff a k ≠ 0 → tdeg a = d + 1 := fun a ha => by
      simp only [k, coeff_hpart] at ha; split_ifs at ha with h1
      · exact h1
      · exact absurd rfl ha
    have hc := expU_mem_geS hB hS hk0 hks (d := d + 1) fun a ha => (khom a ha).ge
    refine ⟨g * expU hB hS hk0 hks, (G B S hS).mul_mem hg (mem_G_of_mem_geS hS hc), fun a ha => ?_⟩
    have hp := thetaD_perturb hS hS0 hB hS1 (Nat.succ_pos d) hg hc a ha
    rw [hp, expU_val, kap_expG B (Nat.succ_pos d) hk0 khom]
    rcases Nat.lt_or_ge (tdeg a) (d + 1) with h1 | h1
    · have : coeff a k = 0 := by
        simp only [k, coeff_hpart]; rw [if_neg (by omega)]
      rw [this, add_zero]; exact hgd a (by omega)
    · have e1 : tdeg a = d + 1 := le_antisymm ha h1
      simp only [k, coeff_hpart, if_pos e1, map_sub]; ring

include hS0 hB in
/-- **Surjectivity of the diagonal data.** -/
theorem thetaD_surjective {Θ : PS n} (hΘ : SuppIn S Θ) (hΘ0 : coeff 0 Θ = 0) :
    ∃ g ∈ G B S hS, ThetaD B S hS g = Θ := by
  have hS1 : ∀ a ∈ S, 1 ≤ tdeg a := fun a ha => one_le_tdeg_of_mem hS0 ha
  choose x hx hxd using thetaD_approx hS hS0 hB hΘ hΘ0
  have hstep : ∀ d, (x d)⁻¹ * x (d + 1) ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := fun d =>
    thetaD_unique_mod hS hS0 hB (hx d) (hx (d + 1)) d ((hxd d).trans ((hxd (d + 1)).mono
      (Nat.le_succ d)).symm)
  obtain ⟨y, hy, hyl⟩ := complete hB hS hx hstep
  refine ⟨y, hy, eq_of_eqUpTo fun d => ?_⟩
  refine EqUpTo.trans ?_ (hxd d)
  intro a ha
  have hc := hyl d
  have := thetaD_perturb hS hS0 hB hS1 (Nat.succ_pos d) (hx d) hc a (by omega)
  rw [show x d * ((x d)⁻¹ * y) = y by group] at this
  rw [this]
  have : coeff a (kap tdeg (d + 1) ((x d)⁻¹ * y).val) = 0 := by
    by_contra hne
    have := ((show IsGElt _ _ _ from hc).coeff_kap_ne_zero (Nat.succ_pos d) hne).1
    omega
  rw [this, add_zero]

end QuiverMutation.SignCoh
