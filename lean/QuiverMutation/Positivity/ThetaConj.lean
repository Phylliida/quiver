import QuiverMutation.Positivity.ThetaBase

/-!
# Conjugating the `f`-linear part

`Fpart Y` (coefficients of `y^{(a,1)}` in the leading `f`-degree-1 Hamiltonian of `Y ∈ G(fdeg ≥ 1)`).
**`Fpart_conj`**: `Fpart (liftU ψ · Y · liftU ψ⁻¹) = ψ_μ (Fpart Y)` — the weight-`μ` action of `ψ ∈ G(B0)` on `ℚ[[y]]`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-- `F ↦ y^f F` on the face. -/
noncomputable def shF (F : PS n) : PS (n + 1) := ym (eb (Fin.last n)) * pushPS liftV_ne F

/-- The face part of an exponent. -/
noncomputable def faceP (x : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => x i.castSucc)

lemma fsh_faceP {x : Fin (n + 1) →₀ ℕ} (hx : x (Fin.last n) = 1) : fsh (faceP x) = x := by
  ext i
  induction i using Fin.lastCases with
  | last => rw [fsh_last, hx]
  | cast i => rw [fsh_cast]; simp [faceP]

lemma pushE_liftV_injective : Function.Injective (pushE (liftV (n := n))) := fun a b h => by
  ext i; have := congrArg (fun x => x i.castSucc) h; simpa [pushE_liftV_cast] using this

lemma coeff_pushPS_liftV (F : PS n) (a : Fin n →₀ ℕ) : coeff (pushE liftV a) (pushPS liftV_ne F) = coeff a F := by
  classical
  rw [coeff_pushPS, Finset.sum_eq_single a]
  · intro b hb hba; exact absurd (pushE_liftV_injective ((mem_fib liftV_ne).1 hb)) hba
  · intro h; exact absurd ((mem_fib liftV_ne).2 rfl) h

lemma coeff_pushPS_liftV_of_last {F : PS n} {x : Fin (n + 1) →₀ ℕ} (hx : x (Fin.last n) ≠ 0) :
    coeff x (pushPS liftV_ne F) = 0 := by
  classical
  rw [coeff_pushPS]
  refine Finset.sum_eq_zero fun b hb => ?_
  exact absurd (by rw [← (mem_fib liftV_ne).1 hb, pushE_liftV_last]) hx

lemma coeff_shF_fsh (F : PS n) (a : Fin n →₀ ℕ) : coeff (fsh a) (shF F) = coeff a F := by
  rw [shF, ym, coeff_monomial_mul, if_pos (by simp [fsh]), one_mul, fsh, add_tsub_cancel_right,
    coeff_pushPS_liftV]

lemma coeff_shF_of_ne (F : PS n) {x : Fin (n + 1) →₀ ℕ} (hx : x (Fin.last n) ≠ 1) : coeff x (shF F) = 0 := by
  rw [shF, ym, coeff_monomial_mul]
  split_ifs with h
  · rw [coeff_pushPS_liftV_of_last, mul_zero]
    have : 1 ≤ x (Fin.last n) := by
      have := h (Fin.last n); simpa [eb] using this
    simp [eb]; omega
  · rfl

lemma hpart_fdeg_one (L : PS (n + 1)) : hpart fdeg 1 L = shF (fun a => coeff (fsh a) L) := by
  ext x
  rw [coeff_hpart]
  split_ifs with hx
  · have hx' : x (Fin.last n) = 1 := hx
    rw [← fsh_faceP hx', coeff_shF_fsh]; rfl
  · rw [coeff_shF_of_ne _ hx]

lemma hpart_shF (F : PS n) : hpart fdeg 1 (shF F) = shF F := by
  ext x
  rw [coeff_hpart]
  split_ifs with hx
  · rfl
  · exact (coeff_shF_of_ne F hx).symm

/-- The `f`-linear part of `Y`. -/
noncomputable def Fpart (Y : (OpFam (n + 1))ˣ) : PS n := fun a => coeff (fsh a) (kap fdeg 1 Y.val)

lemma coeff_Fpart (Y : (OpFam (n + 1))ˣ) (a : Fin n →₀ ℕ) : coeff a (Fpart Y) = coeff (fsh a) (kap fdeg 1 Y.val) :=
  rfl

variable {B0 : Mat n} (hB0 : IsSkew B0) (μ : Fin n → ℤ)

lemma thetaF_eq_Fpart : thetaF hB0 μ = Fpart (thetaX hB0 μ) := rfl

lemma fdeg_nonneg_set : ∀ a ∈ Sall (n + 1), 0 ≤ fdeg a := fun _ _ => Nat.zero_le _

lemma fdeg_pos_of_mem {x : Fin (n + 1) →₀ ℕ} (hx : x ∈ Spos (zf (n := n)) (Sall (n + 1))) : 1 ≤ fdeg x := by
  have := hx.2; rw [zval_zf] at this
  show 1 ≤ x (Fin.last n); exact_mod_cast this

lemma pullW_bsh_last : pullW liftV (bsh (extB B0 μ) (eb (Fin.last n))) = μ := by
  funext i; simp [pullW, pair_bsh, liftV, om_eb]

/-- **Conjugation of the `f`-linear part.** -/
theorem Fpart_conj {ψ : (OpFam n)ˣ} (hψ : ψ ∈ G B0 (Sall n) AddClosed.sall) {Y : (OpFam (n + 1))ˣ}
    (hY : Y ∈ G (extB B0 μ) (Spos (zf (n := n)) (Sall (n + 1))) (AddClosed.sall.pos _)) :
    Fpart (liftU hB0 μ hψ * Y * (liftU hB0 μ hψ)⁻¹) = ψ.val μ (Fpart Y) := by
  classical
  have hB := isSkew_extB hB0 μ
  set u := liftU hB0 μ hψ
  have huT := liftU_mem_im hB0 μ hψ
  have huZ : u ∈ G (extB B0 μ) (Szero (zf (n := n)) (Sall (n + 1))) (AddClosed.sall.zero _) :=
    G_mono _ _ im_sub_face huT
  have hu : u ∈ G (extB B0 μ) (Sall (n + 1)) AddClosed.sall := G_mono _ _ (fun _ h => h.1) huZ
  have hYS : Y ∈ G (extB B0 μ) (Sall (n + 1)) AddClosed.sall := G_mono _ _ (fun _ h => h.1) hY
  have hconj : u * Y * u⁻¹ ∈ G (extB B0 μ) (Spos (zf (n := n)) (Sall (n + 1))) (AddClosed.sall.pos _) := by
    have := conj_mem_pos AddClosed.sall zf hY ((G _ _ _).inv_mem huZ)
    rwa [inv_inv] at this
  have hf : ∀ a ∈ Spos (zf (n := n)) (Sall (n + 1)), 1 ≤ fdeg a := fun a ha => fdeg_pos_of_mem ha
  ext a
  rw [coeff_Fpart, kap_eq_hpart_logG hB _ le_rfl hf hconj, logG_conj AddClosed.sall hB hu hYS]
  obtain ⟨h0, hs, -⟩ := log_exists hB (AddClosed.sall.pos _) hY
  set L := logG (extB B0 μ) Y.val
  have hL1 : DegGe fdeg 1 L := fun x hx => hf x (hs x (fun h => by rw [h] at hx; exact hx h0) hx)
  set R := L - hpart fdeg 1 L
  have hR : DegGe fdeg 2 R := by
    intro x hx
    simp only [R, map_sub, coeff_hpart] at hx
    split_ifs at hx with h1
    · simp at hx
    · have := hL1 x (by intro h; apply hx; rw [h, sub_zero]); omega
  have hLR : L = shF (Fpart Y) + R := by
    simp only [R]
    rw [hpart_fdeg_one]
    have : (fun a => coeff (fsh a) L) = Fpart Y := by
      funext a
      show coeff (fsh a) L = coeff (fsh a) (kap fdeg 1 Y.val)
      rw [kap_eq_hpart_logG hB _ le_rfl hf hY, hpart_fdeg_one, coeff_shF_fsh]; rfl
    rw [this]; abel
  have huR : DegGe fdeg 2 (u.val 0 R) := by
    have h1 := (show IsGElt _ _ _ from hu).raise_f' fdeg_nonneg_set 0 hR
    rw [add_zero] at h1
    have : u.val 0 R = R + (u.val 0 R - R) := by abel
    rw [this]; exact hR.add h1
  have huS : u.val 0 (shF (Fpart Y)) = shF (ψ.val μ (Fpart Y)) := by
    rw [shF, (show IsGElt _ _ _ from hu).tfix, zero_add]
    congr 1
    show (pushU liftV_ne hB AddClosed.sall _).val _ (pushPS liftV_ne _) = _
    rw [pushU_apply, pullW_bsh_last]
  rw [hLR, map_add, hpart_add, hpart_eq_zero_of_degGe (d := 1) huR, add_zero, huS, hpart_shF, coeff_shF_fsh]

end QuiverMutation.Positivity
