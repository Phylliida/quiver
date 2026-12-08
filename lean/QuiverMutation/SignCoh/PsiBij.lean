import QuiverMutation.SignCoh.Psi

/-!
# Filtrations by an arbitrary weight, and the perturbation lemma for `ψ` (MI.md §B)

For an additive weight `f ≥ 1` on `S` (the total degree, or the level `Σ_{i≠k} a_i`):
* `conj_mem_geS_f`, `inv_mul_mem_geS_f`, `decomp_unique_mod_f`: the `f`-versions of the normality, comparison and
  uniqueness-modulo-degree lemmas;
* `thetaR_perturb`: for `c ∈ G^{f ≥ d}`, `θ_v(g c) ≡ θ_v(g) + projR_v (κ_d c)` modulo `f`-degree `d + 1`, where
  `θ_v = log ψ_v`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ} {B : Mat n} {S : Set (Fin n →₀ ℕ)}

lemma IsGElt.preserve_f {Φ : OpFam n} (h : IsGElt B S Φ) {f : (Fin n →₀ ℕ) →+ ℕ} (m : Wt n) {e : ℕ}
    {F : PS n} (hF : DegGe f e F) : DegGe f e (Φ m F) := by
  have := h.raise_f' (f := f) (d := 0) (fun _ _ => Nat.zero_le _) m hF
  simpa using this.add hF

variable (hS : AddClosed S)

lemma conj_mem_geS_f {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} {u v : (OpFam n)ˣ} (hu : u ∈ G B S hS)
    (hv : v ∈ G B (geS S f d) (hS.geS _ _)) : u⁻¹ * v * u ∈ G B (geS S f d) (hS.geS _ _) := by
  have hm : u⁻¹ * v * u ∈ G B S hS :=
    (G B S hS).mul_mem ((G B S hS).mul_mem ((G B S hS).inv_mem hu) (mem_G_of_mem_geS hS hv)) hu
  refine IsGElt.geS_of hm fun m => ?_
  simp only [units_mul_val_apply]
  set X := u.val m 1
  have e : (u⁻¹).val m (v.val m X) - 1 = (u⁻¹).val m (v.val m X - X) := by
    rw [map_sub, inv_val_apply]
  rw [e]
  have h1 : DegGe f d (v.val m X - X) := by
    simpa using (show IsGElt _ _ _ from hv).raise_f' geS_ge m (DegGe.of_zero (f := f) X)
  exact (show IsGElt _ _ _ from (G B S hS).inv_mem hu).preserve_f m h1

lemma inv_mul_mem_geS_f {f : (Fin n →₀ ℕ) →+ ℕ} {u v : (OpFam n)ˣ} (hu : u ∈ G B S hS)
    (hv : v ∈ G B S hS) {d : ℕ} (h : ∀ m, DegGe f d (v.val m 1 - u.val m 1)) :
    u⁻¹ * v ∈ G B (geS S f d) (hS.geS _ _) := by
  have hm : u⁻¹ * v ∈ G B S hS := (G B S hS).mul_mem ((G B S hS).inv_mem hu) hv
  refine IsGElt.geS_of hm fun m => ?_
  rw [units_mul_val_apply]
  have e : (u⁻¹).val m (v.val m 1) - 1 = (u⁻¹).val m (v.val m 1 - u.val m 1) := by
    rw [map_sub, inv_val_apply]
  rw [e]
  exact (show IsGElt _ _ _ from (G B S hS).inv_mem hu).preserve_f m (h m)

lemma mem_geS_f_iff (hS' : AddClosed S) {f : (Fin n →₀ ℕ) →+ ℕ} {u v : (OpFam n)ˣ} (hu : u ∈ G B S hS')
    (hv : v ∈ G B S hS') {d : ℕ} :
    u⁻¹ * v ∈ G B (geS S f d) (hS'.geS _ _) ↔ ∀ m, DegGe f d (v.val m 1 - u.val m 1) := by
  refine ⟨fun h m => ?_, inv_mul_mem_geS_f hS' hu hv⟩
  have h1 := (show IsGElt _ _ _ from h).degGe_U (f := f) geS_ge m
  rw [units_mul_val_apply] at h1
  have e : v.val m 1 - u.val m 1 = u.val m ((u⁻¹).val m (v.val m 1) - 1) := by
    rw [map_sub, val_inv_apply]
  rw [e]; exact hu.preserve_f m h1

section UniqueF

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

lemma kap_eq_zero_of_geS_f {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) {u : (OpFam n)ˣ}
    (hu : u ∈ G B (geS S f (d + 1)) (hS.geS _ _)) : kap f d u.val = 0 := by
  rw [kap]
  have : (fun m => hpart f d (u.val m 1)) = fun _ => 0 := by
    funext m
    have h1 := (show IsGElt _ _ _ from hu).degGe_U (f := f) geS_ge m
    rw [← hpart_eq_zero_of_degGe h1, hpart_sub, hpart_one hd, sub_zero]
  rw [this]; ext a; simp [coeff_hamOf]

/-- **Uniqueness of the decomposition modulo `f`-degree `d`.** -/
theorem decomp_unique_mod_f {f : (Fin n →₀ ℕ) →+ ℕ} (hSf : ∀ a ∈ S, 1 ≤ f a) (z : Fin n → Γ)
    {gp g0 gm hp h0 hm : (OpFam n)ˣ}
    (hgp : gp ∈ G B (Spos z S) (hS.pos z)) (hg0 : g0 ∈ G B (Szero z S) (hS.zero z))
    (hgm : gm ∈ G B (Sneg z S) (hS.neg z))
    (hhp : hp ∈ G B (Spos z S) (hS.pos z)) (hh0 : h0 ∈ G B (Szero z S) (hS.zero z))
    (hhm : hm ∈ G B (Sneg z S) (hS.neg z)) (d : ℕ)
    (h : (gp * g0 * gm)⁻¹ * (hp * h0 * hm) ∈ G B (geS S f d) (hS.geS _ _)) :
    gp⁻¹ * hp ∈ G B (geS (Spos z S) f d) ((hS.pos z).geS _ _) ∧
      g0⁻¹ * h0 ∈ G B (geS (Szero z S) f d) ((hS.zero z).geS _ _) ∧
      gm⁻¹ * hm ∈ G B (geS (Sneg z S) f d) ((hS.neg z).geS _ _) := by
  have sp : Spos z S ⊆ S := fun _ ha => ha.1
  have s0 : Szero z S ⊆ S := fun _ ha => ha.1
  have sm : Sneg z S ⊆ S := fun _ ha => ha.1
  have g0' : ∀ {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {u : (OpFam n)ˣ}, u ∈ G B T hT →
      u ∈ G B (geS T f 0) (hT.geS _ _) := fun hT _ hu =>
    G_mono hT (hT.geS _ _) (fun x hx => ⟨hx, Nat.zero_le _⟩) hu
  have g1 : ∀ {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T), T ⊆ S → ∀ {u : (OpFam n)ˣ},
      u ∈ G B (geS T f 0) (hT.geS _ _) → u ∈ G B (geS T f 1) (hT.geS _ _) := fun hT hTS _ hu =>
    G_mono (hT.geS _ _) (hT.geS _ _) (fun x hx => ⟨hx.1, hSf x (hTS hx.1)⟩) hu
  have gsub : ∀ {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T), T ⊆ S → ∀ {e : ℕ} {u : (OpFam n)ˣ},
      u ∈ G B (geS T f e) (hT.geS _ _) → u ∈ G B (geS S f e) (hS.geS _ _) := fun hT hTS _ _ hu =>
    G_mono (hT.geS _ _) (hS.geS _ _) (geS_mono hTS _ _) hu
  suffices H : ∀ e, e ≤ d → gp⁻¹ * hp ∈ G B (geS (Spos z S) f e) ((hS.pos z).geS _ _) ∧
      g0⁻¹ * h0 ∈ G B (geS (Szero z S) f e) ((hS.zero z).geS _ _) ∧
      gm⁻¹ * hm ∈ G B (geS (Sneg z S) f e) ((hS.neg z).geS _ _) from H d le_rfl
  intro e
  induction e with
  | zero =>
    intro _
    exact ⟨g0' (hS.pos z) ((G B _ _).mul_mem ((G B _ _).inv_mem hgp) hhp),
      g0' (hS.zero z) ((G B _ _).mul_mem ((G B _ _).inv_mem hg0) hh0),
      g0' (hS.neg z) ((G B _ _).mul_mem ((G B _ _).inv_mem hgm) hhm)⟩
  | succ e ih =>
    intro hed
    obtain ⟨ha, hb, hc⟩ := ih (by omega)
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact ⟨g1 (hS.pos z) sp ha, g1 (hS.zero z) s0 hb, g1 (hS.neg z) sm hc⟩
    set a := gp⁻¹ * hp
    set b := g0⁻¹ * h0
    set c := gm⁻¹ * hm
    set w := g0 * gm
    have hw : w ∈ G B S hS := (G B S hS).mul_mem (G_mono _ hS s0 hg0) (G_mono _ hS sm hgm)
    have hgmS : gm ∈ G B S hS := G_mono _ hS sm hgm
    have hSe : ∀ x ∈ geS S f e, e ≤ f x := geS_ge
    have ha' := gsub (hS.pos z) sp ha
    have hb' := gsub (hS.zero z) s0 hb
    have hc' := gsub (hS.neg z) sm hc
    have hX := conj_mem_geS_f hS hw ha'
    have hY := conj_mem_geS_f hS hgmS hb'
    have hr : (gp * g0 * gm)⁻¹ * (hp * h0 * hm) = (w⁻¹ * a * w) * (gm⁻¹ * b * gm) * c := by
      simp only [a, b, c, w]; group
    have hr' : (w⁻¹ * a * w) * (gm⁻¹ * b * gm) * c ∈ G B (geS S f (e + 1)) (hS.geS _ _) := by
      rw [← hr]; exact G_mono (hS.geS _ _) (hS.geS _ _) (fun x hx => ⟨hx.1, le_trans hed hx.2⟩) h
    have hk := kap_eq_zero_of_geS_f hS he hr'
    rw [Units.val_mul, IsGElt.kap_mul ((G B _ _).mul_mem hX hY) hc' hSe he, Units.val_mul,
      IsGElt.kap_mul hX hY hSe he] at hk
    have kX : kap f e (w⁻¹ * a * w).val = kap f e a.val := by
      rw [Units.val_mul, Units.val_mul]
      exact IsGElt.kap_conj (show IsGElt _ _ _ from ha') hSe he ((G B S hS).inv_mem hw) hw hSf
        (fun m F => inv_val_apply w m F)
    have kY : kap f e (gm⁻¹ * b * gm).val = kap f e b.val := by
      rw [Units.val_mul, Units.val_mul]
      exact IsGElt.kap_conj (show IsGElt _ _ _ from hb') hSe he ((G B S hS).inv_mem hgmS) hgmS hSf
        (fun m F => inv_val_apply gm m F)
    rw [kX, kY] at hk
    have za : ∀ x, coeff x (kap f e a.val) ≠ 0 → x ∈ Spos z S := fun x hx =>
      ((show IsGElt _ _ _ from ha).coeff_kap_ne_zero he hx).2.1
    have zb : ∀ x, coeff x (kap f e b.val) ≠ 0 → x ∈ Szero z S := fun x hx =>
      ((show IsGElt _ _ _ from hb).coeff_kap_ne_zero he hx).2.1
    have zc : ∀ x, coeff x (kap f e c.val) ≠ 0 → x ∈ Sneg z S := fun x hx =>
      ((show IsGElt _ _ _ from hc).coeff_kap_ne_zero he hx).2.1
    have kz : ∀ x, coeff x (kap f e a.val) = 0 ∧ coeff x (kap f e b.val) = 0 ∧
        coeff x (kap f e c.val) = 0 := by
      intro x
      have hsum := congrArg (coeff x) hk
      simp only [map_add, map_zero] at hsum
      by_cases h1 : coeff x (kap f e a.val) = 0
      · by_cases h2 : coeff x (kap f e b.val) = 0
        · exact ⟨h1, h2, by rw [h1, h2] at hsum; simpa using hsum⟩
        · have hx := (zb x h2).2
          have h3 : coeff x (kap f e c.val) = 0 := by
            by_contra h3; have := (zc x h3).2; rw [hx] at this; exact lt_irrefl _ this
          exfalso; apply h2; rw [h1, h3] at hsum; simpa using hsum
      · have hx := (za x h1).2
        have h2 : coeff x (kap f e b.val) = 0 := by
          by_contra h2; have := (zb x h2).2; rw [this] at hx; exact lt_irrefl _ hx
        have h3 : coeff x (kap f e c.val) = 0 := by
          by_contra h3; have := (zc x h3).2; exact lt_irrefl _ (hx.trans this)
        exfalso; apply h1; rw [h2, h3] at hsum; simpa using hsum
    have k0 : ∀ {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {u : (OpFam n)ˣ},
        u ∈ G B (geS T f e) (hT.geS _ _) → (∀ x, coeff x (kap f e u.val) = 0) →
        u ∈ G B (geS T f (e + 1)) (hT.geS _ _) := by
      intro T hT u hu hz
      have := IsGElt.isGElt_geS_of_kap_eq_zero (show IsGElt _ _ _ from hu) geS_ge he
        (by ext x; simpa using hz x)
      exact this.mono (geS_geS_sub T f e (e + 1))
    exact ⟨k0 (hS.pos z) ha (fun x => (kz x).1), k0 (hS.zero z) hb (fun x => (kz x).2.1),
      k0 (hS.neg z) hc (fun x => (kz x).2.2)⟩

end UniqueF

/-! ### The perturbation lemma -/

lemma DegGe.projR {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} {F : PS n} (h : DegGe f d F) (v : Fin n →₀ ℕ) :
    DegGe f d (projR v F) := fun a ha => by
  rw [coeff_projR] at ha; split_ifs at ha with h1
  · exact h a ha
  · exact absurd rfl ha

lemma projR_sub (v : Fin n →₀ ℕ) (F G : PS n) : projR v (F - G) = projR v F - projR v G := by
  rw [sub_eq_add_neg, projR_add, sub_eq_add_neg]; congr 1
  classical
  ext c; simp only [coeff_projR, map_neg]; split_ifs <;> simp

lemma projR_euler (v : Fin n →₀ ℕ) (m : Wt n) (F : PS n) : projR v (euler m F) = euler m (projR v F) := by
  classical
  ext c; simp only [coeff_projR, coeff_euler]; split_ifs <;> simp

lemma sub_hpart_degGe {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} {X : PS n} (h : DegGe f d X) :
    DegGe f (d + 1) (X - hpart f d X) := fun a ha => by
  rw [map_sub, coeff_hpart] at ha
  split_ifs at ha with h1
  · simp at ha
  · have := h a (by simpa using ha); omega

lemma degGe_of_euler {f : (Fin n →₀ ℕ) →+ ℕ} {e : ℕ} {X : PS n} (h : ∀ m, DegGe f e (euler m X))
    (h0 : coeff 0 X = 0) : DegGe f e X := fun a ha => by
  by_cases ha0 : a = 0
  · subst ha0; exact absurd h0 ha
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hall; push_neg at hall; exact ha0 (Finsupp.ext hall)
  refine h (Pi.single i 1) a ?_
  rw [coeff_euler, pair_single]
  exact mul_ne_zero (by exact_mod_cast hi) ha

lemma logS_degGe_f {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) {U : PS n} (hU1 : DegGe tdeg 1 (U - 1))
    (hU : DegGe f d (U - 1)) : DegGe f d (logS U) := by
  have := (logS_sub_degGe hd hU1 hU).mono (Nat.le_succ d)
  simpa using this.add hU

/-- `θ_v = log ψ_v`. -/
noncomputable def thetaR (B : Mat n) (S : Set (Fin n →₀ ℕ)) (hS : AddClosed S) (v : Fin n →₀ ℕ)
    (g : (OpFam n)ˣ) : PS n := logG B (psiR B S hS v g).val

variable (hS0 : (0 : Fin n →₀ ℕ) ∉ S) (hB : IsSkew B)

include hS0 hB in
lemma euler_thetaR {v : Fin n →₀ ℕ} (hv : v ≠ 0) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) (m : Wt n) :
    euler m (thetaR B S hS v g) = parT v (zeroPart B S hS (zfun B v) g).val m := by
  obtain ⟨h1, h2⟩ := psiR_spec hS hS0 hB hv hg
  rw [thetaR, ← parT_ray hB hv h1 (hS.ray v), h2]

include hS0 hB in
/-- **Perturbation lemma.** -/
theorem thetaR_perturb {f : (Fin n →₀ ℕ) →+ ℕ} (hSf : ∀ a ∈ S, 1 ≤ f a) {d : ℕ} (hd : 1 ≤ d)
    {v : Fin n →₀ ℕ} (hv : v ≠ 0) {g c : (OpFam n)ˣ} (hg : g ∈ G B S hS)
    (hc : c ∈ G B (geS S f d) (hS.geS _ _)) :
    DegGe f (d + 1) (thetaR B S hS v (g * c) - thetaR B S hS v g - projR v (kap f d c.val)) := by
  set z := zfun B v
  have hcS : c ∈ G B S hS := mem_G_of_mem_geS hS hc
  have hT := hS.geS f d
  have hT0 : (0 : Fin n →₀ ℕ) ∉ geS S f d := fun h => hS0 h.1
  -- decompositions
  obtain ⟨hg0, gp, hgp, gm, hgm, eg⟩ := isZeroPart_zeroPart hS hS0 hB z hg
  obtain ⟨hc0, cp, hcp, cm, hcm, ec⟩ := isZeroPart_zeroPart hT hT0 hB z hc
  obtain ⟨hgc0, gcp, hgcp, gcm, hgcm, egc⟩ :=
    isZeroPart_zeroPart hS hS0 hB z ((G B S hS).mul_mem hg hcS)
  set g0 := zeroPart B S hS z g
  set c0 := zeroPart B (geS S f d) hT z c
  set gc0 := zeroPart B S hS z (g * c)
  -- membership bookkeeping
  have iP : Spos z (geS S f d) ⊆ geS S f d := fun _ ha => ha.1
  have iZ : Szero z (geS S f d) ⊆ geS S f d := fun _ ha => ha.1
  have iM : Sneg z (geS S f d) ⊆ geS S f d := fun _ ha => ha.1
  have cpd : cp ∈ G B (geS S f d) hT := G_mono _ _ iP hcp
  have c0d : c0 ∈ G B (geS S f d) hT := G_mono _ _ iZ hc0
  have cmd : cm ∈ G B (geS S f d) hT := G_mono _ _ iM hcm
  have cpP : cp ∈ G B (Spos z S) (hS.pos z) := G_mono ((hS.geS f d).pos z) (hS.pos z) (fun a ha => ⟨ha.1.1, ha.2⟩) hcp
  have c0Z : c0 ∈ G B (Szero z S) (hS.zero z) :=
    G_mono ((hS.geS f d).zero z) (hS.zero z) (fun a ha => ⟨ha.1.1, ha.2⟩) hc0
  have cmM : cm ∈ G B (Sneg z S) (hS.neg z) := G_mono ((hS.geS f d).neg z) (hS.neg z) (fun a ha => ⟨ha.1.1, ha.2⟩) hcm
  have hSd : ∀ a ∈ geS S f d, d ≤ f a := geS_ge
  have hgmS : gm ∈ G B S hS := G_mono _ hS (fun _ ha => ha.1) hgm
  have hwS : g0 * gm ∈ G B S hS := (G B S hS).mul_mem (G_mono _ hS (fun _ ha => ha.1) hg0) hgmS
  -- step 2: the product is a decomposition modulo degree `d + 1`
  have hTdef : (gp * cp * (g0 * c0) * (gm * cm))⁻¹ * (gcp * gc0 * gcm) =
      cm⁻¹ * (gm⁻¹ * c0⁻¹ * gm) * ((g0 * gm)⁻¹ * cp⁻¹ * (g0 * gm)) * c := by
    rw [← egc, eg, ec]; group
  have m1 := (G B _ _).inv_mem cmd
  have m2 := conj_mem_geS_f hS hgmS ((G B _ _).inv_mem c0d)
  have m3 := conj_mem_geS_f hS hwS ((G B _ _).inv_mem cpd)
  have hall := (G B _ _).mul_mem ((G B _ _).mul_mem ((G B _ _).mul_mem m1 m2) m3) hc
  have hk0 : kap f d (cm⁻¹ * (gm⁻¹ * c0⁻¹ * gm) * ((g0 * gm)⁻¹ * cp⁻¹ * (g0 * gm)) * c).val = 0 := by
    rw [Units.val_mul, IsGElt.kap_mul ((G B _ _).mul_mem ((G B _ _).mul_mem m1 m2) m3) hc hSd hd,
      Units.val_mul, IsGElt.kap_mul ((G B _ _).mul_mem m1 m2) m3 hSd hd,
      Units.val_mul, IsGElt.kap_mul m1 m2 hSd hd, kap_inv hSd hd cmd]
    have c2 : kap f d (gm⁻¹ * c0⁻¹ * gm).val = -kap f d c0.val := by
      rw [Units.val_mul, Units.val_mul,
        IsGElt.kap_conj (show IsGElt _ _ _ from (G B _ _).inv_mem c0d) hSd hd
          ((G B S hS).inv_mem hgmS) hgmS hSf (fun m F => inv_val_apply gm m F), kap_inv hSd hd c0d]
    have c3 : kap f d ((g0 * gm)⁻¹ * cp⁻¹ * (g0 * gm)).val = -kap f d cp.val := by
      rw [Units.val_mul, Units.val_mul,
        IsGElt.kap_conj (show IsGElt _ _ _ from (G B _ _).inv_mem cpd) hSd hd
          ((G B S hS).inv_mem hwS) hwS hSf (fun m F => inv_val_apply (g0 * gm) m F), kap_inv hSd hd cpd]
    have cc : kap f d c.val = kap f d cp.val + kap f d c0.val + kap f d cm.val := by
      rw [ec, Units.val_mul, IsGElt.kap_mul ((G B _ _).mul_mem cpd c0d) cmd hSd hd, Units.val_mul,
        IsGElt.kap_mul cpd c0d hSd hd]
    rw [c2, c3, cc]; ring
  have hTmem : (gp * cp * (g0 * c0) * (gm * cm))⁻¹ * (gcp * gc0 * gcm) ∈
      G B (geS S f (d + 1)) (hS.geS _ _) := by
    rw [hTdef]
    have := IsGElt.isGElt_geS_of_kap_eq_zero (show IsGElt _ _ _ from hall) hSd hd hk0
    exact this.mono (geS_geS_sub S f d (d + 1))
  -- step 3
  have hu := (decomp_unique_mod_f hS hSf z ((G B _ _).mul_mem hgp cpP) ((G B _ _).mul_mem hg0 c0Z)
    ((G B _ _).mul_mem hgm cmM) hgcp hgc0 hgcm (d + 1) hTmem).2.1
  set r := (g0 * c0)⁻¹ * gc0
  have egc0 : gc0 = g0 * c0 * r := by simp only [r]; group
  have hrZ : r ∈ G B (Szero z S) (hS.zero z) := G_mono _ _ (fun a ha => ha.1) hu
  -- step 4–6
  have hpar : ∀ m, parT v gc0.val m = parT v g0.val m + parT v c0.val m + parT v r.val m := by
    intro m
    rw [egc0, Units.val_mul, Units.val_mul,
      parT_mul hB hS hv ((show IsGElt _ _ _ from hg0).mul c0Z (hS.zero z)) hrZ,
      parT_mul hB hS hv hg0 c0Z]
  have hr5 : ∀ m, DegGe f (d + 1) (parT v r.val m) := by
    intro m
    have hU := (show IsGElt _ _ _ from hu).degGe_U (f := f) geS_ge m
    have hU1 : DegGe tdeg 1 (r.val m 1 - 1) := by
      simpa using ((show IsGElt _ _ _ from hrZ).unip m 0 1 (DegGe.of_zero 1)).neg
    exact (logS_degGe_f (Nat.succ_pos d) hU1 hU).projR v
  have c0d' : c0 ∈ G B (geS (Szero z S) f d) ((hS.zero z).geS _ _) :=
    G_mono ((hS.geS f d).zero z) ((hS.zero z).geS f d) (fun a ha => ⟨⟨ha.1.1, ha.2⟩, ha.1.2⟩) hc0
  have hc6 : ∀ m, DegGe f (d + 1) (parT v c0.val m - euler m (projR v (kap f d c0.val))) := by
    intro m
    have hU := (show IsGElt _ _ _ from c0d').degGe_U (f := f) geS_ge m
    have hU1 : DegGe tdeg 1 (c0.val m 1 - 1) := by
      simpa using ((show IsGElt _ _ _ from c0Z).unip m 0 1 (DegGe.of_zero 1)).neg
    have h1 := logS_sub_degGe hd hU1 hU
    have h2 := sub_hpart_degGe hU
    have h3 : hpart f d (c0.val m 1 - 1) = euler m (kap f d c0.val) := by
      rw [hpart_sub, hpart_one hd, sub_zero]
      exact (show IsGElt _ _ _ from c0d').hpart_eq_euler_kap geS_ge hd m
    rw [h3] at h2
    have := (h1.add h2).projR v
    have e : logS (c0.val m 1) - euler m (kap f d c0.val) = (logS (c0.val m 1) - (c0.val m 1 - 1)) +
        ((c0.val m 1 - 1) - euler m (kap f d c0.val)) := by abel
    rw [parT, ← projR_euler, ← projR_sub, e]; exact this
  -- step 7
  have h7 : projR v (kap f d c0.val) = projR v (kap f d c.val) := by
    have cc : kap f d c.val = kap f d cp.val + kap f d c0.val + kap f d cm.val := by
      rw [ec, Units.val_mul, IsGElt.kap_mul ((G B _ _).mul_mem cpd c0d) cmd hSd hd, Units.val_mul,
        IsGElt.kap_mul cpd c0d hSd hd]
    have hz : ∀ {u : (OpFam n)ˣ} {T : Set (Fin n →₀ ℕ)} (hT' : AddClosed T), (∀ a ∈ T, zval z a ≠ 0) →
        u ∈ G B (geS T f d) (hT'.geS _ _) → projR v (kap f d u.val) = 0 := by
      intro u T hT' hTz hu'
      ext a
      rw [coeff_projR, map_zero]
      split_ifs with ha
      · by_contra hne
        have := ((show IsGElt _ _ _ from hu').coeff_kap_ne_zero hd hne).2.1
        exact hTz a this (by rw [zval_zfun]; exact om_self_par hB hv ha.2)
      · rfl
    have hp0 := hz ((hS.pos z)) (fun a ha => ne_of_gt ha.2)
      (G_mono ((hS.geS f d).pos z) ((hS.pos z).geS f d) (fun a ha => ⟨⟨ha.1.1, ha.2⟩, ha.1.2⟩) hcp)
    have hm0 := hz ((hS.neg z)) (fun a ha => ne_of_lt ha.2)
      (G_mono ((hS.geS f d).neg z) ((hS.neg z).geS f d) (fun a ha => ⟨⟨ha.1.1, ha.2⟩, ha.1.2⟩) hcm)
    rw [cc, projR_add, projR_add, hp0, hm0, zero_add, add_zero]
  -- step 8–9
  refine degGe_of_euler (fun m => ?_) ?_
  · rw [map_sub, map_sub, euler_thetaR hS hS0 hB hv ((G B S hS).mul_mem hg hcS),
      euler_thetaR hS hS0 hB hv hg, hpar, ← h7]
    have e : parT v g0.val m + parT v c0.val m + parT v r.val m - parT v g0.val m -
        euler m (projR v (kap f d c0.val)) =
        (parT v c0.val m - euler m (projR v (kap f d c0.val))) + parT v r.val m := by abel
    rw [e]; exact (hc6 m).add (hr5 m)
  · rw [map_sub, map_sub, thetaR, thetaR,
      (log_exists hB (hS.ray v) (psiR_spec hS hS0 hB hv ((G B S hS).mul_mem hg hcS)).1).1,
      (log_exists hB (hS.ray v) (psiR_spec hS hS0 hB hv hg).1).1, coeff_projR]
    simp

end QuiverMutation.SignCoh
