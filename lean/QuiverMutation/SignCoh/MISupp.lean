import QuiverMutation.SignCoh.CSD

/-!
# Support bookkeeping for mutation invariance (MI-LEAN.md §1)

* `units_eq_one_of_empty`: `G B ∅ = {1}`; `mem_inter`: `G B T₁ ∩ G B T₂ ⊆ G B (T₁ ∩ T₂)`;
* `conj_mem_pos`, `conj_mem_neg`: `G B S⁰` normalizes `G B S^±`;
* `zeroPart_mono`, `psiR_mono`, `thetaR_mono`, `ThetaD_mono`: the decomposition and `ψ`-data of `x ∈ G B T` are the
  same computed in `G B T` or in `G B S ⊇ G B T`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ} {B : Mat n}

lemma IsGElt.with_supp {S T : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B S Φ)
    (hs : ∀ m, SuppIn T (Φ m 1)) : IsGElt B T Φ := ⟨h.unip, h.mult, h.tfix, h.poisson, hs⟩

/-- Coefficients of `Φ_m F` come from coefficients of `F` shifted by the support of `Φ`. -/
lemma IsGElt.exists_of_coeff {T : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B T Φ) (m : Wt n) (F : PS n)
    {c : Fin n →₀ ℕ} (hc : coeff c (Φ m F) ≠ 0) :
    ∃ b e, b + e = c ∧ coeff b F ≠ 0 ∧ (e = 0 ∨ e ∈ T) := by
  rw [h.coeff_apply] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [mem_antidiagonal] at hp
  refine ⟨p.1, p.2, hp, left_ne_zero_of_mul hne, ?_⟩
  by_cases h0 : p.2 = 0
  · exact Or.inl h0
  · exact Or.inr (h.supp _ _ h0 (right_ne_zero_of_mul hne))

lemma units_eq_one_of_empty {u : (OpFam n)ˣ} (hu : u ∈ G B (∅ : Set (Fin n →₀ ℕ)) (fun _ _ h => h.elim)) :
    u = 1 := by
  refine units_eq_one (S := ∅) hu fun m => ?_
  ext c
  classical
  by_cases hc : c = 0
  · subst hc; rw [(show IsGElt _ _ _ from hu).coeff_one_zero]; simp
  · by_contra hne
    have := (show IsGElt _ _ _ from hu).supp m c hc (by
      intro h0; apply hne; rw [h0]; simp [coeff_one, hc])
    exact this

lemma mem_inter {T₁ T₂ : Set (Fin n →₀ ℕ)} {h₁ : AddClosed T₁} {h₂ : AddClosed T₂} (h₁₂ : AddClosed (T₁ ∩ T₂))
    {u : (OpFam n)ˣ} (hu₁ : u ∈ G B T₁ h₁) (hu₂ : u ∈ G B T₂ h₂) : u ∈ G B (T₁ ∩ T₂) h₁₂ :=
  IsGElt.with_supp (show IsGElt _ _ _ from hu₁) fun m a ha hc =>
    ⟨(show IsGElt _ _ _ from hu₁).supp m a ha hc, (show IsGElt _ _ _ from hu₂).supp m a ha hc⟩

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S)

lemma conj_mem_pos (z : Fin n → Γ) {x y : (OpFam n)ˣ} (hx : x ∈ G B (Spos z S) (hS.pos z))
    (hy : y ∈ G B (Szero z S) (hS.zero z)) : y⁻¹ * x * y ∈ G B (Spos z S) (hS.pos z) := by
  have hxS : IsGElt B S x.val := (show IsGElt _ _ _ from hx).mono fun a ha => ha.1
  have hyS : y ∈ G B S hS := G_mono _ hS (fun a ha => ha.1) hy
  have hm : IsGElt B S (y⁻¹ * x * y).val :=
    (G B S hS).mul_mem ((G B S hS).mul_mem ((G B S hS).inv_mem hyS) (G_mono _ hS (fun a ha => ha.1) hx)) hyS
  refine hm.with_supp fun m c hc0 hc => ?_
  simp only [units_mul_val_apply] at hc
  set Y := y.val m 1
  have hY : ∀ b, coeff b Y ≠ 0 → b = 0 ∨ b ∈ Szero z S := fun b hb => by
    by_cases h0 : b = 0
    · exact Or.inl h0
    · exact Or.inr ((show IsGElt _ _ _ from hy).supp m b h0 hb)
  -- `δ = x_m Y − Y` is supported in `S⁺`
  have hδ : ∀ c, coeff c (x.val m Y - Y) ≠ 0 → c ∈ Spos z S := by
    intro c hc
    have hc' : coeff c ((1 - x.val m) Y) ≠ 0 := by
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub]
      rw [map_sub] at hc; intro h; apply hc; linarith
    obtain ⟨p, hp, hp2, hp2S, hp1⟩ := (show IsGElt _ _ _ from hx).exists_of_coeff_one_sub m Y c hc'
    rw [mem_antidiagonal] at hp
    rw [← hp]
    rcases hY p.1 hp1 with h1 | h1
    · rw [h1, zero_add]; exact hp2S
    · exact ⟨hS _ _ h1.1 hp2S.1, by rw [zval_add, h1.2, zero_add]; exact hp2S.2⟩
  have e : (y⁻¹).val m (x.val m Y) = 1 + (y⁻¹).val m (x.val m Y - Y) := by
    rw [map_sub, inv_val_apply]; abel
  rw [e, map_add] at hc
  have hc1 : coeff c ((y⁻¹).val m (x.val m Y - Y)) ≠ 0 := by
    classical
    intro h; apply hc; rw [h, add_zero]; simp [coeff_one, hc0]
  obtain ⟨b, f, hbf, hb, hf⟩ :=
    (show IsGElt _ _ _ from (G B _ _).inv_mem hy).exists_of_coeff m _ hc1
  rw [← hbf]
  have hbP := hδ b hb
  rcases hf with hf | hf
  · rw [hf, add_zero]; exact hbP
  · exact ⟨hS _ _ hbP.1 hf.1, by rw [zval_add, hf.2, add_zero]; exact hbP.2⟩

lemma conj_mem_neg (z : Fin n → Γ) {x y : (OpFam n)ˣ} (hx : x ∈ G B (Sneg z S) (hS.neg z))
    (hy : y ∈ G B (Szero z S) (hS.zero z)) : y⁻¹ * x * y ∈ G B (Sneg z S) (hS.neg z) := by
  have hxS : IsGElt B S x.val := (show IsGElt _ _ _ from hx).mono fun a ha => ha.1
  have hyS : y ∈ G B S hS := G_mono _ hS (fun a ha => ha.1) hy
  have hm : IsGElt B S (y⁻¹ * x * y).val :=
    (G B S hS).mul_mem ((G B S hS).mul_mem ((G B S hS).inv_mem hyS) (G_mono _ hS (fun a ha => ha.1) hx)) hyS
  refine hm.with_supp fun m c hc0 hc => ?_
  simp only [units_mul_val_apply] at hc
  set Y := y.val m 1
  have hY : ∀ b, coeff b Y ≠ 0 → b = 0 ∨ b ∈ Szero z S := fun b hb => by
    by_cases h0 : b = 0
    · exact Or.inl h0
    · exact Or.inr ((show IsGElt _ _ _ from hy).supp m b h0 hb)
  -- `δ = x_m Y − Y` is supported in `S⁻`
  have hδ : ∀ c, coeff c (x.val m Y - Y) ≠ 0 → c ∈ Sneg z S := by
    intro c hc
    have hc' : coeff c ((1 - x.val m) Y) ≠ 0 := by
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub]
      rw [map_sub] at hc; intro h; apply hc; linarith
    obtain ⟨p, hp, hp2, hp2S, hp1⟩ := (show IsGElt _ _ _ from hx).exists_of_coeff_one_sub m Y c hc'
    rw [mem_antidiagonal] at hp
    rw [← hp]
    rcases hY p.1 hp1 with h1 | h1
    · rw [h1, zero_add]; exact hp2S
    · exact ⟨hS _ _ h1.1 hp2S.1, by rw [zval_add, h1.2, zero_add]; exact hp2S.2⟩
  have e : (y⁻¹).val m (x.val m Y) = 1 + (y⁻¹).val m (x.val m Y - Y) := by
    rw [map_sub, inv_val_apply]; abel
  rw [e, map_add] at hc
  have hc1 : coeff c ((y⁻¹).val m (x.val m Y - Y)) ≠ 0 := by
    classical
    intro h; apply hc; rw [h, add_zero]; simp [coeff_one, hc0]
  obtain ⟨b, f, hbf, hb, hf⟩ :=
    (show IsGElt _ _ _ from (G B _ _).inv_mem hy).exists_of_coeff m _ hc1
  rw [← hbf]
  have hbP := hδ b hb
  rcases hf with hf | hf
  · rw [hf, add_zero]; exact hbP
  · exact ⟨hS _ _ hbP.1 hf.1, by rw [zval_add, hf.2, add_zero]; exact hbP.2⟩

/-! ### Monotonicity in the support set -/

variable (hS0 : (0 : Fin n →₀ ℕ) ∉ S) (hB : IsSkew B)

include hS0 hB in
lemma zeroPart_mono {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT0 : (0 : Fin n →₀ ℕ) ∉ T) (hTS : T ⊆ S)
    (z : Fin n → Γ) {x : (OpFam n)ˣ} (hx : x ∈ G B T hT) : zeroPart B T hT z x = zeroPart B S hS z x := by
  obtain ⟨h0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart hT hT0 hB z hx
  symm
  exact zeroPart_eq hS hS0 z ⟨G_mono (hT.zero z) (hS.zero z) (fun a ha => ⟨hTS ha.1, ha.2⟩) h0, gp,
    G_mono (hT.pos z) (hS.pos z) (fun a ha => ⟨hTS ha.1, ha.2⟩) hgp, gm,
    G_mono (hT.neg z) (hS.neg z) (fun a ha => ⟨hTS ha.1, ha.2⟩) hgm, e⟩

include hS0 hB in
lemma psiR_mono {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT0 : (0 : Fin n →₀ ℕ) ∉ T) (hTS : T ⊆ S)
    {v : Fin n →₀ ℕ} (hv : v ≠ 0) {x : (OpFam n)ˣ} (hx : x ∈ G B T hT) :
    psiR B T hT v x = psiR B S hS v x := by
  obtain ⟨h1, h2⟩ := psiR_spec hT hT0 hB hv hx
  refine psiR_eq_of hS hS0 hB hv (G_mono _ hS hTS hx)
    (G_mono (hT.ray v) (hS.ray v) (fun a ha => ⟨hTS ha.1, ha.2⟩) h1) fun m => ?_
  rw [h2, zeroPart_mono hS hS0 hB hT hT0 hTS _ hx]

include hS0 hB in
lemma thetaR_mono {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT0 : (0 : Fin n →₀ ℕ) ∉ T) (hTS : T ⊆ S)
    {v : Fin n →₀ ℕ} (hv : v ≠ 0) {x : (OpFam n)ˣ} (hx : x ∈ G B T hT) :
    thetaR B T hT v x = thetaR B S hS v x := by
  rw [thetaR, thetaR, psiR_mono hS hS0 hB hT hT0 hTS hv hx]

include hS0 hB in
lemma ThetaD_mono {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT0 : (0 : Fin n →₀ ℕ) ∉ T) (hTS : T ⊆ S)
    {x : (OpFam n)ˣ} (hx : x ∈ G B T hT) : ThetaD B T hT x = ThetaD B S hS x := by
  ext a
  rw [coeff_ThetaD, coeff_ThetaD]
  split_ifs with ha
  · rfl
  · rw [thetaR_mono hS hS0 hB hT hT0 hTS ha hx]

end QuiverMutation.SignCoh
