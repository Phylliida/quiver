import QuiverMutation.Positivity.QStep

/-!
# Faces: walls in a face only see the face (CSDPOS A11)

Let `z_I ≥ 0` on `S` (so `g = g₊ g₀` at `z_I`). For every functional `ζ` whose zero set lies in the zero set of
`z_I`, the zero part of `g` at `ζ` equals that of `g₀ = g_0^{z_I}` (`zeroPart_face`); in particular the `ψ`-data of
`g` and `g₀` agree on the face (`psiR_face`, `thetaD_face`). No restriction homomorphism is needed: the proof only
uses uniqueness of decompositions and the conjugation lemma `conj_mem_pos`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ} {B : Mat n} {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S)
  (hB : IsSkew B)
variable {Γ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']

include hS0 hB in
/-- **Face lemma.** -/
theorem zeroPart_face (zI : Fin n → Γ) (hI : ∀ a ∈ S, 0 ≤ zval zI a) (ζ : Fin n → Γ')
    (hζ : ∀ a ∈ S, zval ζ a = 0 → zval zI a = 0) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) :
    zeroPart B S hS ζ g = zeroPart B S hS ζ (zeroPart B S hS zI g) := by
  obtain ⟨hb, a, ha, c, hc, e⟩ := isZeroPart_zeroPart hS hS0 hB ζ hg
  set b := zeroPart B S hS ζ g
  have hP0 : (0 : Fin n →₀ ℕ) ∉ Spos ζ S := fun h => hS0 h.1
  have hN0 : (0 : Fin n →₀ ℕ) ∉ Sneg ζ S := fun h => hS0 h.1
  obtain ⟨ap, hap, a0, ha0, am, ham, ea⟩ := decomp_exists (hS.pos ζ) hP0 zI hB ha
  obtain ⟨cp, hcp, c0, hc0, cm, hcm, ec⟩ := decomp_exists (hS.neg ζ) hN0 zI hB hc
  have hempty : ∀ {T : Set (Fin n →₀ ℕ)}, T ⊆ S → Sneg zI T ⊆ ∅ := fun hT x hx =>
    absurd hx.2 (not_lt.2 (hI x (hT hx.1)))
  have ham1 : am = 1 := units_eq_one_of_empty (G_mono _ _ (hempty fun _ h => h.1) ham)
  have hcm1 : cm = 1 := units_eq_one_of_empty (G_mono _ _ (hempty fun _ h => h.1) hcm)
  rw [ham1, mul_one] at ea
  rw [hcm1, mul_one] at ec
  have s1 : ∀ {T : Set (Fin n →₀ ℕ)}, T ⊆ S → Szero zI T ⊆ Szero zI S := fun hT x hx => ⟨hT hx.1, hx.2⟩
  have s2 : ∀ {T : Set (Fin n →₀ ℕ)}, T ⊆ S → Spos zI T ⊆ Spos zI S := fun hT x hx => ⟨hT hx.1, hx.2⟩
  have sP : Spos ζ S ⊆ S := fun x hx => hx.1
  have sN : Sneg ζ S ⊆ S := fun x hx => hx.1
  have sZ : Szero ζ S ⊆ Szero zI S := fun x hx => ⟨hx.1, hζ x hx.1 hx.2⟩
  -- the middle factor at `zI`
  have hy : a0 * b ∈ G B (Szero zI S) (hS.zero zI) :=
    (G B _ _).mul_mem (G_mono _ _ (s1 sP) ha0) (G_mono _ _ sZ hb)
  have hcp' : cp ∈ G B (Spos zI S) (hS.pos zI) := G_mono _ _ (s2 sN) hcp
  have hconj := conj_mem_pos hS zI hcp' ((G B _ _).inv_mem hy)
  rw [inv_inv] at hconj
  have hap' : ap ∈ G B (Spos zI S) (hS.pos zI) := G_mono _ _ (s2 sP) hap
  have hc0' : c0 ∈ G B (Szero zI S) (hS.zero zI) := G_mono _ _ (s1 sN) hc0
  have hz : zeroPart B S hS zI g = a0 * b * c0 := by
    refine zeroPart_eq hS hS0 zI ⟨(G B _ _).mul_mem hy hc0', ap * ((a0 * b) * cp * (a0 * b)⁻¹),
      (G B _ _).mul_mem hap' hconj, 1, (G B _ _).one_mem, ?_⟩
    rw [e, ea, ec]; group
  rw [hz]
  symm
  exact zeroPart_eq hS hS0 ζ ⟨hb, a0, G_mono _ _ (fun x hx => hx.1) ha0, c0,
    G_mono _ _ (fun x hx => hx.1) hc0, rfl⟩

include hS0 hB in
/-- `ψ`-data on the face agree. -/
theorem psiR_face (zI : Fin n → Γ) (hI : ∀ a ∈ S, 0 ≤ zval zI a) {v : Fin n →₀ ℕ} (hv : v ≠ 0)
    (hzv : zval zI v = 0) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) :
    psiR B S hS v g = psiR B S hS v (zeroPart B S hS zI g) := by
  have hy' := genZ_genFun hv
  have hy'0 := zval_genFun_self v
  have key : ∀ h ∈ G B S hS, psiR B S hS v h = zeroPart B S hS (lexZ (zfun B v) (genFun v)) h := by
    intro h hh
    rw [zeroPart_lexZ hS hS0 hB (zfun B v) (genFun v) hh]
    exact (zeroPart_ray_eq_psiR hB hS hS0 hv hh hy'0 (fun a _ ha => hy'.par ha)).symm
  have hg0 : zeroPart B S hS zI g ∈ G B S hS :=
    G_mono _ _ (fun _ h => h.1) (zeroPart_mem hS hS0 hB zI hg)
  rw [key g hg, key _ hg0]
  refine zeroPart_face hS hS0 hB zI hI _ (fun a _ ha => ?_) hg
  rw [zval_lexZ] at ha
  have := (lex_zero_iff _ _).1 ha
  exact zval_eq_zero_of_par hv hzv (hy'.par this.2)

include hS0 hB in
theorem thetaD_face (zI : Fin n → Γ) (hI : ∀ a ∈ S, 0 ≤ zval zI a) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS)
    {x : Fin n →₀ ℕ} (hx : zval zI x = 0) :
    coeff x (ThetaD B S hS g) = coeff x (ThetaD B S hS (zeroPart B S hS zI g)) := by
  rw [coeff_ThetaD, coeff_ThetaD]
  split_ifs with h0
  · rfl
  · rw [thetaR, thetaR, psiR_face hS hS0 hB zI hI h0 hx hg]

end QuiverMutation.Positivity
