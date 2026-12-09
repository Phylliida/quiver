import QuiverMutation.Positivity.Pos

/-!
# The extended seed and the theta series

For `B0 ∈ Mat n` and `μ ∈ ℤⁿ`, `extB B0 μ = [[B0, μ], [-μᵀ, 0]] ∈ Mat (n+1)` (frozen direction `f = last`).
* `liftU`: `G(B0) → G(extB B0 μ)` (change of monoid along the first `n` basis vectors).
* `face_ext`: the `f`-degree-0 part of `csd (extB B0 μ)` is `liftU (csd B0)`.
* `thetaX`: `X = liftU(csd B0)⁻¹ · csd(extB B0 μ)` lies in `G(fdeg ≥ 1)`; `thetaF B0 μ ∈ ℚ[[y]]` is its `f`-linear part
  (the theta series of `μ`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-- `B̂ = [[B0, μ], [-μᵀ, 0]]`. -/
def extB (B0 : Mat n) (μ : Fin n → ℤ) : Mat (n + 1) :=
  Fin.lastCases (Fin.lastCases 0 (fun j => -μ j)) (fun i => Fin.lastCases (μ i) (fun j => B0 i j))

@[simp] lemma extB_cc (B0 : Mat n) (μ : Fin n → ℤ) (i j : Fin n) :
    extB B0 μ i.castSucc j.castSucc = B0 i j := by simp [extB]
@[simp] lemma extB_cl (B0 : Mat n) (μ : Fin n → ℤ) (i : Fin n) :
    extB B0 μ i.castSucc (Fin.last n) = μ i := by simp [extB]
@[simp] lemma extB_lc (B0 : Mat n) (μ : Fin n → ℤ) (j : Fin n) :
    extB B0 μ (Fin.last n) j.castSucc = -μ j := by simp [extB]
@[simp] lemma extB_ll (B0 : Mat n) (μ : Fin n → ℤ) : extB B0 μ (Fin.last n) (Fin.last n) = 0 := by
  simp [extB]

lemma isSkew_extB {B0 : Mat n} (hB0 : IsSkew B0) (μ : Fin n → ℤ) : IsSkew (extB B0 μ) := by
  intro i j
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i => induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [hB0 i j]

/-- The first `n` basis vectors of `ℕ^{n+1}`. -/
noncomputable def liftV : Fin n → (Fin (n + 1) →₀ ℕ) := fun i => eb i.castSucc

lemma liftV_ne : ∀ i : Fin n, liftV i ≠ 0 := fun i => eb_ne_zero _

lemma pullB_liftV (B0 : Mat n) (μ : Fin n → ℤ) : pullB (extB B0 μ) liftV = B0 := by
  ext i j; simp [pullB, liftV, om_eb]

/-- The `f`-degree. -/
noncomputable def fdeg : (Fin (n + 1) →₀ ℕ) →+ ℕ := Finsupp.applyAddHom (Fin.last n)

/-- The `f`-coordinate functional. -/
def zf : Fin (n + 1) → ℤ := fun i => if i = Fin.last n then 1 else 0

lemma zval_zf (x : Fin (n + 1) →₀ ℕ) : zval (zf (n := n)) x = (x (Fin.last n) : ℤ) := by
  classical
  simp only [zval, zf, smul_ite, smul_zero, nsmul_eq_mul, mul_one]
  rw [Finset.sum_ite_eq']; simp

lemma pushE_liftV_last (x : Fin n →₀ ℕ) : pushE liftV x (Fin.last n) = 0 := by
  rw [pushE_apply]; simp [liftV, eb, Finsupp.single_apply, Fin.castSucc_ne_last]

lemma pushE_liftV_cast (x : Fin n →₀ ℕ) (i : Fin n) : pushE liftV x i.castSucc = x i := by
  classical
  rw [pushE_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
  · simp [liftV, eb]
  · intro j _ hj; simp [liftV, eb, Finsupp.single_apply, Fin.castSucc_inj, hj]
  · simp

lemma ThetaD_congr_B {B B' : Mat n} (h : B = B') (S : Set (Fin n →₀ ℕ)) (hS : AddClosed S)
    (g : (OpFam n)ˣ) : ThetaD B S hS g = ThetaD B' S hS g := by subst h; rfl

variable {B0 : Mat n} (hB0 : IsSkew B0) (μ : Fin n → ℤ)

/-- The lift `G(B0) → G(B̂)`. -/
noncomputable def liftU {φ : (OpFam n)ˣ} (hφ : φ ∈ G B0 (Sall n) AddClosed.sall) : (OpFam (n + 1))ˣ :=
  pushU liftV_ne (isSkew_extB hB0 μ) AddClosed.sall ⟨φ, by rw [pullB_liftV]; exact hφ⟩

lemma liftU_mem_im {φ : (OpFam n)ˣ} (hφ : φ ∈ G B0 (Sall n) AddClosed.sall) :
    liftU hB0 μ hφ ∈ G (extB B0 μ) (pushE liftV '' Sall n) (addClosed_image AddClosed.sall) :=
  pushU_mem _ _ _ _

lemma im_sub_face : pushE liftV '' Sall n ⊆ Szero (zf (n := n)) (Sall (n + 1)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨fun h => hx ((pushE_eq_zero_iff liftV_ne x).1 h), by rw [zval_zf, pushE_liftV_last]; simp⟩

lemma zf_nonneg (x : Fin (n + 1) →₀ ℕ) : 0 ≤ zval (zf (n := n)) x := by rw [zval_zf]; positivity

/-- **Face**: the `f`-degree-0 part of the extended CSD is the lifted CSD. -/
theorem face_ext : zeroPart (extB B0 μ) (Sall (n + 1)) AddClosed.sall zf (csd (isSkew_extB hB0 μ)) =
    liftU hB0 μ (csd_mem hB0) := by
  classical
  have hB := isSkew_extB hB0 μ
  have hg := csd_mem hB
  have hg0 := zeroPart_mem AddClosed.sall zero_not_mem_sall hB zf hg
  have him0 := zero_not_mem_image liftV_ne (zero_not_mem_sall (n := n))
  have himS : pushE liftV '' Sall n ⊆ Sall (n + 1) := fun x hx => (im_sub_face hx).1
  have hpm := liftU_mem_im hB0 μ (csd_mem hB0)
  refine thetaD_injective AddClosed.sall zero_not_mem_sall hB (G_mono _ _ (fun _ h => h.1) hg0)
    (G_mono _ _ himS hpm) ?_
  rw [← ThetaD_mono AddClosed.sall zero_not_mem_sall hB (addClosed_image AddClosed.sall) him0 himS hpm]
  rw [liftU, ThetaD_pushU liftV_ne hB AddClosed.sall zero_not_mem_sall]
  erw [ThetaD_congr_B (pullB_liftV B0 μ)]
  rw [csd_thetaD, csdTheta, map_sum]
  ext x
  have hdl : ∀ (m : ℕ) (k : Fin m) (y : Fin m →₀ ℕ), coeff y (dilogH k) ≠ 0 → y = y k • eb k := by
    intro m k y hy
    rw [← liH_eb] at hy
    obtain ⟨s, _, hs⟩ := coeff_liH_ne_zero hy
    rw [hs]; simp [eb]
  by_cases hxF : x (Fin.last n) = 0
  · rw [← thetaD_face AddClosed.sall zero_not_mem_sall hB zf (fun x _ => zf_nonneg x) hg
      (by rw [zval_zf, hxF]; rfl), csd_thetaD, csdTheta, map_sum, Fin.sum_univ_castSucc, map_sum]
    have hl : coeff x (dilogH (Fin.last n)) = 0 := by
      by_contra hc
      have := hdl _ _ x hc
      rw [hxF, zero_smul] at this
      rw [this] at hc; exact hc (dilogH_coeff_zero _)
    rw [hl, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← liH_eb, ← liH_eb, pushPS_liH liftV_ne (eb_ne_zero i), pushE_eb]
    rfl
  · have h1 : coeff x (ThetaD (extB B0 μ) (Sall (n + 1)) AddClosed.sall
        (zeroPart (extB B0 μ) (Sall (n + 1)) AddClosed.sall zf (csd hB))) = 0 := by
      rw [← ThetaD_mono AddClosed.sall zero_not_mem_sall hB (AddClosed.sall.zero _)
        (fun h => h.1 rfl) (fun _ h => h.1) hg0]
      by_contra hc
      by_cases hx0 : x = 0
      · subst hx0; exact hc (ThetaD_supp _ (fun h => h.1 rfl) hB hg0).2
      · have := ((ThetaD_supp _ (fun h => h.1 rfl) hB hg0).1 x hx0 hc).2
        rw [zval_zf] at this; exact hxF (by exact_mod_cast this)
    rw [h1, map_sum]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [← liH_eb, pushPS_liH liftV_ne (eb_ne_zero i), pushE_eb]
    by_contra hc
    obtain ⟨s, _, hs⟩ := coeff_liH_ne_zero hc
    apply hxF
    rw [hs]; simp [liftV, eb, Finsupp.single_apply, Fin.castSucc_ne_last]

end QuiverMutation.Positivity
