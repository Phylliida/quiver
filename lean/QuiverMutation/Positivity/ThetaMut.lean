import QuiverMutation.Positivity.ExtMut
import QuiverMutation.SignCoh.MIU

/-!
# Initial-seed mutation of the theta series (theta side)

For `B1 = μ_k B0` and `μ' = muMut B0 k μ`:
`thetaF B1 μ' = relC B0 k c (Ψ_μ (thetaF B0 μ))` with `c = [μ_k]₊`, `Ψ = PsiK B0 k`, and `relC` the relabelling
`y^a ↦ y^{τ_c a}` (`τ_c` changes the `k`-coordinate to `pp(a) + c - a_k`).
Proof: `Z := liftU(A_s B0)⁻¹ A_s(B̂)` satisfies `thetaX B0 μ = liftU Ψ⁻¹ · Z · liftU Ψ` and `ρ̂(Z) = thetaX B1 μ'`
(`rho_As` for `B̂` and `B0`, `ρ̂ ∘ liftU = liftU' ∘ ρ`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-! ### Congruence in the matrix -/

lemma csd_congr {B B' : Mat n} (h : B = B') (hB : IsSkew B) (hB' : IsSkew B') : csd hB = csd hB' := by
  subst h; rfl

lemma PsiK_congr {B B' : Mat n} (h : B = B') (hB : IsSkew B) (hB' : IsSkew B') (k : Fin n) :
    PsiK hB k = PsiK hB' k := by
  subst h; rfl

lemma Ab_congr {B B' : Mat n} (h : B = B') (hB : IsSkew B) (hB' : IsSkew B') (k : Fin n) :
    Ab hB k = Ab hB' k := by
  subst h; rfl

lemma logG_congr {B B' : Mat n} (h : B = B') (Φ : OpFam n) : logG B Φ = logG B' Φ := by
  subst h; rfl

lemma PsiK_mem {B : Mat n} (hB : IsSkew B) (k : Fin n) : PsiK hB k ∈ G B (Sall n) AddClosed.sall :=
  G_mono _ _ (fun _ h => h.1) (PsiK_mem_ray hB k)

/-! ### `liftU` is a homomorphism -/

section Lift

variable {B0 : Mat n} (hB0 : IsSkew B0) (μ : Fin n → ℤ)

lemma liftU_congr {φ ψ : (OpFam n)ˣ} (hφ : φ ∈ G B0 (Sall n) AddClosed.sall)
    (hψ : ψ ∈ G B0 (Sall n) AddClosed.sall) (h : φ = ψ) : liftU hB0 μ hφ = liftU hB0 μ hψ := by
  subst h; rfl

lemma liftU_mul {φ ψ : (OpFam n)ˣ} (hφ : φ ∈ G B0 (Sall n) AddClosed.sall)
    (hψ : ψ ∈ G B0 (Sall n) AddClosed.sall) :
    liftU hB0 μ ((G _ _ _).mul_mem hφ hψ) = liftU hB0 μ hφ * liftU hB0 μ hψ := by
  have := (pushHom liftV_ne (isSkew_extB hB0 μ) AddClosed.sall).map_mul
    ⟨φ, by rw [pullB_liftV]; exact hφ⟩ ⟨ψ, by rw [pullB_liftV]; exact hψ⟩
  exact congrArg Subtype.val this

lemma liftU_inv {φ : (OpFam n)ˣ} (hφ : φ ∈ G B0 (Sall n) AddClosed.sall) :
    liftU hB0 μ ((G _ _ _).inv_mem hφ) = (liftU hB0 μ hφ)⁻¹ := by
  have := (pushHom liftV_ne (isSkew_extB hB0 μ) AddClosed.sall).map_inv
    ⟨φ, by rw [pullB_liftV]; exact hφ⟩
  exact congrArg Subtype.val this

lemma liftU_val {φ : (OpFam n)ˣ} (hφ : φ ∈ G B0 (Sall n) AddClosed.sall) :
    (liftU hB0 μ hφ).val = expG (extB B0 μ) (pushPS liftV_ne (logG B0 φ.val)) := by
  rw [liftU, pushU_val, pushLog, logG_congr (pullB_liftV B0 μ)]

lemma logG_liftU {φ : (OpFam n)ˣ} (hφ : φ ∈ G B0 (Sall n) AddClosed.sall) :
    logG (extB B0 μ) (liftU hB0 μ hφ).val = pushPS liftV_ne (logG B0 φ.val) := by
  obtain ⟨h0, hs, -⟩ := log_exists hB0 AddClosed.sall hφ
  rw [liftU_val]
  exact logG_expG (isSkew_extB hB0 μ) (addClosed_image AddClosed.sall) (by rw [coeff_zero_pushPS]; exact h0)
    (suppIn_pushPS liftV_ne hs)

lemma pushPS_dilogH (k : Fin n) : pushPS liftV_ne (dilogH k) = dilogH k.castSucc := by
  rw [← liH_eb, pushPS_liH liftV_ne (eb_ne_zero k), pushE_eb]
  exact liH_eb _

/-- `Ψ̂[e_k] = liftU Ψ[e_k]`. -/
theorem PsiK_ext (k : Fin n) : PsiK (isSkew_extB hB0 μ) k.castSucc = liftU hB0 μ (PsiK_mem hB0 k) := by
  apply Units.ext
  rw [liftU_val, PsiK, expU_val, PsiK, expU_val,
    logG_expG hB0 AddClosed.sall (dilogH_coeff_zero k) (dilogH_supp k), pushPS_dilogH]

end Lift

/-! ### Lifting the cone `coneP` and the relabelling -/

section Rel

variable {B0 : Mat n} (hB0 : IsSkew B0) (μ : Fin n → ℤ) (k : Fin n)

lemma pp_extB (x : Fin (n + 1) →₀ ℕ) : pp (extB B0 μ) k.castSucc x =
    ∑ i : Fin n, (if i = k then 0 else pos (B0 k i)) * (x i.castSucc : ℤ) + pos (μ k) * x (Fin.last n) := by
  have hl : Fin.last n ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
  rw [pp, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_inj, hl]

lemma pp_lift (a : Fin n →₀ ℕ) : pp (extB B0 μ) k.castSucc (pushE liftV a) = pp B0 k a := by
  rw [pp_extB, pushE_liftV_last]
  simp [pp, pushE_liftV_cast]

lemma pp_fsh (a : Fin n →₀ ℕ) : pp (extB B0 μ) k.castSucc (fsh a) = pp B0 k a + pos (μ k) := by
  rw [pp_extB, fsh_last]
  simp [pp, fsh_cast]

lemma par_of_lift {a : Fin n →₀ ℕ} (h : Par (eb k.castSucc) (pushE liftV a)) : Par (eb k) a := by
  intro i j
  have := h i.castSucc j.castSucc
  simpa [pushE_liftV_cast, eb, Finsupp.single_apply, Fin.castSucc_inj] using this

lemma lift_coneP : pushE liftV '' coneP B0 k ⊆ coneP (extB B0 μ) k.castSucc := by
  rintro _ ⟨a, ⟨⟨ha0, hap⟩, hak⟩, rfl⟩
  refine ⟨⟨fun h => ha0 ((pushE_eq_zero_iff liftV_ne a).1 h), fun h => hap (par_of_lift k h)⟩, ?_⟩
  rw [pp_lift, pushE_liftV_cast]; exact hak

lemma liftU_mem_coneP {φ : (OpFam n)ˣ} (hφ : φ ∈ G B0 (coneP B0 k) (AddClosed.coneP B0 k)) :
    liftU hB0 μ (G_mono _ _ (fun _ h => h.1.1) hφ) ∈
      G (extB B0 μ) (coneP (extB B0 μ) k.castSucc) (AddClosed.coneP _ _) :=
  G_mono _ _ (lift_coneP μ k) (pushU_mem_of liftV_ne (isSkew_extB hB0 μ) AddClosed.sall
    (AddClosed.coneP B0 k) _ (by show φ ∈ _; rw [pullB_liftV]; exact hφ))

lemma Rp_tau_ne {B : Mat n} (hB : IsSkew B) {a : Fin n →₀ ℕ} (ha : a ∈ cMut B k) {i : Fin n} (hi : i ≠ k) :
    (Rp hB k).tau a i = a i := relMut_tau_ne hB k _ rfl ha hi

lemma Rp_tau_k {B : Mat n} (hB : IsSkew B) {a : Fin n →₀ ℕ} (ha : a ∈ cMut B k) :
    ((Rp hB k).tau a k : ℤ) = pp B k a - a k := relMut_tau_k hB k _ rfl ha

lemma lift_faceP {x : Fin (n + 1) →₀ ℕ} (hx : x (Fin.last n) = 0) : pushE liftV (faceP x) = x := by
  ext i
  induction i using Fin.lastCases with
  | last => rw [pushE_liftV_last, hx]
  | cast i => rw [pushE_liftV_cast]; simp [faceP]

lemma Rp_tau_lift {a : Fin n →₀ ℕ} (ha : a ∈ cMut B0 k) :
    (Rp (isSkew_extB hB0 μ) k.castSucc).tau (pushE liftV a) = pushE liftV ((Rp hB0 k).tau a) := by
  have hl : (pushE liftV a) ∈ cMut (extB B0 μ) k.castSucc := by
    show ((pushE liftV a) k.castSucc : ℤ) ≤ _
    rw [pp_lift, pushE_liftV_cast]; exact ha
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [Rp_tau_ne _ _ hl (Fin.castSucc_ne_last k).symm, pushE_liftV_last, pushE_liftV_last]
  | cast i =>
    rw [pushE_liftV_cast]
    by_cases hi : i = k
    · subst hi
      have h1 := Rp_tau_k i.castSucc (isSkew_extB hB0 μ) hl
      have h2 := Rp_tau_k i hB0 ha
      rw [pp_lift, pushE_liftV_cast] at h1
      have : (((Rp (isSkew_extB hB0 μ) i.castSucc).tau (pushE liftV a)) i.castSucc : ℤ) =
          ((Rp hB0 i).tau a i : ℤ) := by rw [h1, h2]
      exact_mod_cast this
    · rw [Rp_tau_ne _ _ hl (fun h => hi (Fin.castSucc_injective _ h)), pushE_liftV_cast,
        Rp_tau_ne _ _ ha hi]

/-- The relabelling commutes with the lift. -/
lemma rel_pushPS (F : PS n) : (Rp (isSkew_extB hB0 μ) k.castSucc).rel (pushPS liftV_ne F) =
    pushPS liftV_ne ((Rp hB0 k).rel F) := by
  classical
  ext x
  by_cases hx : x (Fin.last n) = 0
  · rw [← lift_faceP hx, coeff_pushPS_liftV, RelData.coeff_rel, RelData.coeff_rel]
    have hiff : pushE liftV (faceP x) ∈ (Rp (isSkew_extB hB0 μ) k.castSucc).C ↔
        faceP x ∈ (Rp hB0 k).C := by
      show ((pushE liftV (faceP x)) k.castSucc : ℤ) ≤ _ ↔ ((faceP x) k : ℤ) ≤ _
      rw [pp_lift, pushE_liftV_cast]
    by_cases hC : faceP x ∈ (Rp hB0 k).C
    · rw [if_pos (hiff.2 hC), if_pos hC, Rp_tau_lift hB0 μ k hC, coeff_pushPS_liftV]
    · rw [if_neg (fun h => hC (hiff.1 h)), if_neg hC]
  · rw [coeff_pushPS_liftV_of_last hx, RelData.coeff_rel]
    split_ifs with hC
    · apply coeff_pushPS_liftV_of_last
      rw [Rp_tau_ne _ _ hC (Fin.castSucc_ne_last k).symm]; exact hx
    · rfl

end Rel

/-! ### `ρ` of the identity and of inverses -/

lemma rho_one' (R : RelData n) (hB : IsSkew R.B) (hB' : IsSkew R.B') {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T)
    (h1 : (1 : (OpFam n)ˣ) ∈ G R.B T hT) : R.rho hB hB' hT h1 = 1 := by
  apply Units.ext
  rw [RelData.rho_val, logG_one' hB, R.rel_zero, expG_zero]; rfl

lemma rho_inv' (R : RelData n) (hB : IsSkew R.B) (hB' : IsSkew R.B') {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T)
    (hTC : T ⊆ R.C) {x : (OpFam n)ˣ} (hx : x ∈ G R.B T hT) :
    R.rho hB hB' hT ((G _ _ _).inv_mem hx) = (R.rho hB hB' hT hx)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← R.rho_mul hB hB' hT hTC, R.rho_congr hB hB' hT _ (G _ _ _).one_mem (inv_mul_cancel x)]
  exact rho_one' R hB hB' hT _

/-! ### The relabelling with shift `c` -/

/-- `τ_c a`: the `k`-coordinate becomes `pp(a) + c - a_k`. -/
noncomputable def tauC (B0 : Mat n) (k : Fin n) (c : ℤ) (a : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.update a k (pp B0 k a + c - a k).toNat

/-- The relabelling `y^a ↦ y^{τ_c a}` on series supported in `{a_k ≤ pp(a) + c}`. -/
noncomputable def relC (B0 : Mat n) (k : Fin n) (c : ℤ) (F : PS n) : PS n := fun a =>
  if (a k : ℤ) ≤ pp B0 k a + c then coeff (tauC B0 k c a) F else 0

lemma coeff_relC (B0 : Mat n) (k : Fin n) (c : ℤ) (F : PS n) (a : Fin n →₀ ℕ) :
    coeff a (relC B0 k c F) = if (a k : ℤ) ≤ pp B0 k a + c then coeff (tauC B0 k c a) F else 0 := by
  rw [coeff_apply]; rfl

/-- Support condition for `relC`. -/
def CSuppC (B0 : Mat n) (k : Fin n) (c : ℤ) (F : PS n) : Prop :=
  ∀ a, coeff a F ≠ 0 → (a k : ℤ) ≤ pp B0 k a + c

lemma tauC_apply_ne (B0 : Mat n) {k : Fin n} (c : ℤ) (a : Fin n →₀ ℕ) {i : Fin n} (hi : i ≠ k) :
    tauC B0 k c a i = a i := by
  simp [tauC, Finsupp.update_apply, hi]

lemma tauC_apply_k (B0 : Mat n) (k : Fin n) (c : ℤ) (a : Fin n →₀ ℕ) :
    tauC B0 k c a k = (pp B0 k a + c - a k).toNat := by
  simp [tauC]

lemma pp_tauC (B0 : Mat n) (k : Fin n) (c : ℤ) (a : Fin n →₀ ℕ) : pp B0 k (tauC B0 k c a) = pp B0 k a := by
  unfold pp
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = k
  · simp [hi]
  · rw [tauC_apply_ne B0 c a hi]

lemma tauC_tauC (B0 : Mat n) (k : Fin n) (c : ℤ) {a : Fin n →₀ ℕ} (ha : (a k : ℤ) ≤ pp B0 k a + c) :
    tauC B0 k c (tauC B0 k c a) = a := by
  ext i
  by_cases hi : i = k
  · subst hi
    rw [tauC_apply_k, pp_tauC, tauC_apply_k]
    omega
  · rw [tauC_apply_ne B0 c _ hi, tauC_apply_ne B0 c _ hi]

lemma tauC_mem (B0 : Mat n) (k : Fin n) (c : ℤ) {a : Fin n →₀ ℕ} (ha : (a k : ℤ) ≤ pp B0 k a + c) :
    ((tauC B0 k c a) k : ℤ) ≤ pp B0 k (tauC B0 k c a) + c := by
  rw [tauC_apply_k, pp_tauC]
  have h0 : 0 ≤ pp B0 k a := pp_nonneg B0 k a
  omega

lemma relC_csupp (B0 : Mat n) (k : Fin n) (c : ℤ) (F : PS n) : CSuppC B0 k c (relC B0 k c F) := by
  intro a ha
  rw [coeff_relC] at ha
  split_ifs at ha with h
  · exact h
  · exact absurd rfl ha

lemma relC_relC (B0 : Mat n) (k : Fin n) (c : ℤ) {F : PS n} (hF : CSuppC B0 k c F) :
    relC B0 k c (relC B0 k c F) = F := by
  ext a
  rw [coeff_relC]
  split_ifs with ha
  · rw [coeff_relC, if_pos (tauC_mem B0 k c ha), tauC_tauC B0 k c ha]
  · by_contra h
    exact ha (hF a (Ne.symm h))

/-! ### The global identity -/

section Main

variable {B0 : Mat n} (hB0 : IsSkew B0) (μ : Fin n → ℤ) (k : Fin n)

lemma rho_mem_sall {φ : (OpFam n)ˣ} (hφ : φ ∈ G B0 (coneP B0 k) (AddClosed.coneP B0 k)) :
    (Rp hB0 k).rho hB0 (mutate_isSkew hB0) (AddClosed.coneP B0 k) hφ ∈
      G (mutate k B0) (Sall n) AddClosed.sall :=
  G_mono _ _ (fun _ h => h.2.1) ((Rp hB0 k).rho_mem hB0 (mutate_isSkew hB0) (AddClosed.coneP B0 k) hφ)

/-- **`ρ̂ ∘ liftU = liftU' ∘ ρ`** on `G(coneP)`. -/
theorem rho_liftU {φ : (OpFam n)ˣ} (hφ : φ ∈ G B0 (coneP B0 k) (AddClosed.coneP B0 k)) :
    (Rp (isSkew_extB hB0 μ) k.castSucc).rho (isSkew_extB hB0 μ) (mutate_isSkew (isSkew_extB hB0 μ))
        (AddClosed.coneP _ _) (liftU_mem_coneP hB0 μ k hφ) =
      liftU (mutate_isSkew (k := k) hB0) (muMut B0 k μ) (rho_mem_sall hB0 k hφ) := by
  apply Units.ext
  rw [RelData.rho_val, liftU_val (mutate_isSkew hB0) (muMut B0 k μ)]
  have e := (Rp hB0 k).logG_rho hB0 (mutate_isSkew hB0) (AddClosed.coneP B0 k) hφ
  have eB' : (Rp (isSkew_extB hB0 μ) k.castSucc).B' = extB (mutate k B0) (muMut B0 k μ) := mutate_extB hB0 k μ
  have eB : (Rp (isSkew_extB hB0 μ) k.castSucc).B = extB B0 μ := rfl
  rw [eB', eB, logG_liftU, rel_pushPS]
  congr 2
  exact e.symm

lemma As_mem_sall : As hB0 k ∈ G B0 (Sall n) AddClosed.sall :=
  G_mono _ _ (fun _ h => h.1.1) (As_mem_coneP hB0 k)

/-- `Z = liftU(A_s B0)⁻¹ · A_s(B̂)`. -/
noncomputable def Zm : (OpFam (n + 1))ˣ :=
  (liftU hB0 μ (As_mem_sall hB0 k))⁻¹ * As (isSkew_extB hB0 μ) k.castSucc

lemma Zm_mem_coneP : Zm hB0 μ k ∈ G (extB B0 μ) (coneP (extB B0 μ) k.castSucc) (AddClosed.coneP _ _) :=
  (G _ _ _).mul_mem ((G _ _ _).inv_mem (liftU_mem_coneP hB0 μ k (As_mem_coneP hB0 k)))
    (As_mem_coneP (isSkew_extB hB0 μ) k.castSucc)

lemma csd_eq_As_mul {B : Mat n} (hB : IsSkew B) (k : Fin n) : csd hB = As hB k * PsiK hB k := by
  rw [As, inv_mul_cancel_right]

theorem thetaX_eq_conj : thetaX hB0 μ =
    (liftU hB0 μ (PsiK_mem hB0 k))⁻¹ * Zm hB0 μ k * liftU hB0 μ (PsiK_mem hB0 k) := by
  have h1 : liftU hB0 μ (csd_mem hB0) =
      liftU hB0 μ (As_mem_sall hB0 k) * liftU hB0 μ (PsiK_mem hB0 k) := by
    rw [← liftU_mul]; exact liftU_congr hB0 μ _ _ (csd_eq_As_mul hB0 k)
  rw [thetaX, Zm, h1, csd_eq_As_mul (isSkew_extB hB0 μ) k.castSucc, PsiK_ext hB0 μ k]
  group

lemma Zm_eq : Zm hB0 μ k = liftU hB0 μ (PsiK_mem hB0 k) * thetaX hB0 μ * (liftU hB0 μ (PsiK_mem hB0 k))⁻¹ := by
  rw [thetaX_eq_conj hB0 μ k]; group

lemma Zm_mem_pos : Zm hB0 μ k ∈ G (extB B0 μ) (Spos (zf (n := n)) (Sall (n + 1))) (AddClosed.sall.pos _) := by
  have huZ : (liftU hB0 μ (PsiK_mem hB0 k))⁻¹ ∈
      G (extB B0 μ) (Szero (zf (n := n)) (Sall (n + 1))) (AddClosed.sall.zero _) :=
    (G _ _ _).inv_mem (G_mono _ _ im_sub_face (liftU_mem_im hB0 μ (PsiK_mem hB0 k)))
  have := conj_mem_pos AddClosed.sall zf (thetaX_mem hB0 μ) huZ
  rw [inv_inv] at this
  rw [Zm_eq]; exact this

lemma Fpart_Zm : Fpart (Zm hB0 μ k) = (PsiK hB0 k).val μ (thetaF hB0 μ) := by
  have h := Fpart_conj hB0 μ ((G _ _ _).inv_mem (PsiK_mem hB0 k)) (Zm_mem_pos hB0 μ k)
  rw [liftU_inv hB0 μ (PsiK_mem hB0 k), inv_inv, ← thetaX_eq_conj, ← thetaF_eq_Fpart] at h
  rw [h]
  show _ = ((PsiK hB0 k) * (PsiK hB0 k)⁻¹).val μ _
  rw [mul_inv_cancel]; rfl

/-- **`ρ̂(Z) = thetaX B1 μ'`.** -/
theorem rho_Zm : (Rp (isSkew_extB hB0 μ) k.castSucc).rho (isSkew_extB hB0 μ) (mutate_isSkew (isSkew_extB hB0 μ))
      (AddClosed.coneP _ _) (Zm_mem_coneP hB0 μ k) = thetaX (mutate_isSkew (k := k) hB0) (muMut B0 k μ) := by
  have hB1 : IsSkew (mutate k B0) := mutate_isSkew hB0
  have hTC : coneP (extB B0 μ) k.castSucc ⊆ (Rp (isSkew_extB hB0 μ) k.castSucc).C := fun _ h => h.2
  have e0 : (Rp (isSkew_extB hB0 μ) k.castSucc).rho (isSkew_extB hB0 μ) (mutate_isSkew (isSkew_extB hB0 μ))
      (AddClosed.coneP _ _) (Zm_mem_coneP hB0 μ k) =
      (Rp (isSkew_extB hB0 μ) k.castSucc).rho (isSkew_extB hB0 μ) (mutate_isSkew (isSkew_extB hB0 μ))
      (AddClosed.coneP _ _) ((G _ _ _).mul_mem ((G _ _ _).inv_mem (liftU_mem_coneP hB0 μ k (As_mem_coneP hB0 k)))
        (As_mem_coneP (isSkew_extB hB0 μ) k.castSucc)) := rfl
  rw [e0, RelData.rho_mul _ _ _ _ hTC ((G _ _ _).inv_mem (liftU_mem_coneP hB0 μ k (As_mem_coneP hB0 k)))
      (As_mem_coneP (isSkew_extB hB0 μ) k.castSucc),
    rho_inv' _ _ _ _ hTC (liftU_mem_coneP hB0 μ k (As_mem_coneP hB0 k)), rho_liftU hB0 μ k (As_mem_coneP hB0 k),
    rho_As (isSkew_extB hB0 μ) k.castSucc,
    liftU_congr hB1 (muMut B0 k μ) (rho_mem_sall hB0 k (As_mem_coneP hB0 k))
      (G_mono _ _ (fun _ h => h.1) (Ab_mem hB1 k)) (rho_As hB0 k),
    Ab_congr (mutate_extB hB0 k μ) _ (isSkew_extB hB1 (muMut B0 k μ))]
  have e1 : liftU hB1 (muMut B0 k μ) (G_mono _ _ (fun _ h => h.1) (Ab_mem hB1 k)) =
      (liftU hB1 (muMut B0 k μ) (PsiK_mem hB1 k))⁻¹ * liftU hB1 (muMut B0 k μ) (csd_mem hB1) := by
    rw [← liftU_inv, ← liftU_mul]; rfl
  rw [e1, SignCoh.Ab, PsiK_ext hB1 (muMut B0 k μ) k, thetaX]
  group

end Main

/-! ### The theta series under initial-seed mutation -/

section Final

variable {B0 : Mat n} (hB0 : IsSkew B0) (μ : Fin n → ℤ) (k : Fin n)

lemma fdeg_fsh (a : Fin n →₀ ℕ) : fdeg (fsh a) = 1 := fsh_last a

include hB0 in
lemma coeff_logG_fsh {Y : (OpFam (n + 1))ˣ}
    (hY : Y ∈ G (extB B0 μ) (Spos (zf (n := n)) (Sall (n + 1))) (AddClosed.sall.pos _)) (a : Fin n →₀ ℕ) :
    coeff (fsh a) (logG (extB B0 μ) Y.val) = coeff a (Fpart Y) := by
  rw [coeff_Fpart, kap_eq_hpart_logG (isSkew_extB hB0 μ) _ le_rfl (fun _ h => fdeg_pos_of_mem h) hY, coeff_hpart,
    if_pos (fdeg_fsh a)]

lemma fsh_mem_cMut_iff (a : Fin n →₀ ℕ) :
    fsh a ∈ cMut (extB B0 μ) k.castSucc ↔ (a k : ℤ) ≤ pp B0 k a + pos (μ k) := by
  show ((fsh a) k.castSucc : ℤ) ≤ _ ↔ _
  rw [pp_fsh, fsh_cast]

lemma Rp_tau_fsh {a : Fin n →₀ ℕ} (ha : (a k : ℤ) ≤ pp B0 k a + pos (μ k)) :
    (Rp (isSkew_extB hB0 μ) k.castSucc).tau (fsh a) = fsh (tauC B0 k (pos (μ k)) a) := by
  have hl := (fsh_mem_cMut_iff μ k a).2 ha
  ext i
  induction i using Fin.lastCases with
  | last => rw [Rp_tau_ne _ _ hl (Fin.castSucc_ne_last k).symm, fsh_last, fsh_last]
  | cast i =>
    rw [fsh_cast]
    by_cases hi : i = k
    · subst hi
      have h1 := Rp_tau_k i.castSucc (isSkew_extB hB0 μ) hl
      rw [pp_fsh, fsh_cast] at h1
      rw [tauC_apply_k]
      omega
    · rw [Rp_tau_ne _ _ hl (fun h => hi (Fin.castSucc_injective _ h)), fsh_cast, tauC_apply_ne B0 _ a hi]

/-- **Initial-seed mutation of the theta series**: `thetaF(μ_k B0, μ') = relC_c (Ψ_μ (thetaF B0 μ))`. -/
theorem theta_mut : thetaF (mutate_isSkew (k := k) hB0) (muMut B0 k μ) =
    relC B0 k (pos (μ k)) ((PsiK hB0 k).val μ (thetaF hB0 μ)) := by
  classical
  have hB1 : IsSkew (mutate k B0) := mutate_isSkew hB0
  have e := (Rp (isSkew_extB hB0 μ) k.castSucc).logG_rho (isSkew_extB hB0 μ) (mutate_isSkew (isSkew_extB hB0 μ))
    (AddClosed.coneP _ _) (Zm_mem_coneP hB0 μ k)
  ext a
  rw [thetaF_eq_Fpart, ← coeff_logG_fsh hB1 (muMut B0 k μ) (thetaX_mem hB1 (muMut B0 k μ)), ← rho_Zm hB0 μ k,
    ← logG_congr (mutate_extB hB0 k μ), show logG (mutate k.castSucc (extB B0 μ)) _ = _ from e,
    RelData.coeff_rel, coeff_relC, ← Fpart_Zm]
  by_cases ha : (a k : ℤ) ≤ pp B0 k a + pos (μ k)
  · have hC : fsh a ∈ (Rp (isSkew_extB hB0 μ) k.castSucc).C := (fsh_mem_cMut_iff μ k a).2 ha
    rw [if_pos hC, if_pos ha, Rp_tau_fsh hB0 μ k ha]
    exact coeff_logG_fsh hB0 μ (Zm_mem_pos hB0 μ k) _
  · have hC : fsh a ∉ (Rp (isSkew_extB hB0 μ) k.castSucc).C := fun h => ha ((fsh_mem_cMut_iff μ k a).1 h)
    rw [if_neg hC, if_neg ha]

/-- The relabelled series is supported in `{a_k ≤ pp(a) + [μ_k]₊}`. -/
theorem theta_mut_csupp : CSuppC B0 k (pos (μ k)) ((PsiK hB0 k).val μ (thetaF hB0 μ)) := by
  intro a ha
  rw [← Fpart_Zm, ← coeff_logG_fsh hB0 μ (Zm_mem_pos hB0 μ k)] at ha
  obtain ⟨-, hs, -⟩ := log_exists (isSkew_extB hB0 μ) (AddClosed.coneP _ _) (Zm_mem_coneP hB0 μ k)
  have hmem := hs (fsh a) (fun h => by have := congrArg (fun x => x (Fin.last n)) h; simp [fsh_last] at this) ha
  exact (fsh_mem_cMut_iff μ k a).1 hmem.2

end Final

end QuiverMutation.Positivity
