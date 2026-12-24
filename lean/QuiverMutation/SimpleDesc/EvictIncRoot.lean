import QuiverMutation.SimpleDesc.PhaseLinRoot

/-!
# LEVICT §7, Lemma 7.3: positivity and the imaginary direction for a null vector

`LEVICT-PROOF.md` Lemma 7.3. For pairwise obtuse positive real roots `σ_i` (`i ∈ K`) and an **antidominant**
coefficient vector `v` (`v ≥ 0`, `v ≠ 0` on `K`, `Σ_{i∈K} v_i (σ_i, σ_j) ≤ 0` for `j ∈ K`; e.g. the null vector
`d` of an affine block, `G_J d = 0`), put `δ = Σ_K v_i σ_i`. `Lin28.pe_core` only needs antidominance (the witness
condition `≤ −1` of `Lin28.pe_bound` is not used), so:
* `pe_anti_std`, `valid_pe_anti` (Lemma 7.3(a)): `(ρ, δ) h(ρ) < h(δ)` for every real root `ρ`;
* `valid_imag_anti` (Lemma 7.3(b)): for distinct positive real roots `x, y` with `a = (y, x) ≥ 2`,
  `h(x) < h(y)`: `(y, δ) ≤ μ_a (x, δ)`; integer consequences `valid_imag_int_anti`.
Both on valid frames (transport as in `PhaseLinRoot.lean`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix

variable {n : ℕ} {κ : Type*}

/-- Antidominant coefficients on `K`. -/
structure Anti (G : Matrix κ κ ℤ) (K : Finset κ) (v : κ → ℤ) : Prop where
  nonneg : ∀ i ∈ K, 0 ≤ v i
  ne : ∃ i ∈ K, 0 < v i
  col : ∀ j ∈ K, ∑ i ∈ K, v i * G i j ≤ 0

section Std

variable {B0 : Mat n} (hB : IsSkew B0) {φ : Vec n} (hφ : ∀ a, 0 < φ a)
include hB hφ

/-- **The PE bound for antidominant coefficients** (`W` form, standard coordinates). -/
lemma pe_anti_W {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (cartan B0) (σ i) ∧ 0 < φ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (cartan B0) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hv : Anti G K v)
    {g : Mat n} (hg : IsW (cartan B0) g) :
    0 < QuiverMutation.ev (fun a => (φ a : ℝ)) (g *ᵥ Lin28.zK K v σ) := by
  have hS := isCartanLike_cartan hB
  have hP := posSys_std hB hφ
  let e : Fin K.card ≃ K := K.equivFin.symm
  have hz : Lin28.zK K v σ = Lin28.comb (fun j => σ (e j)) (fun j => v (e j)) := by
    unfold Lin28.zK Lin28.comb
    rw [← Finset.sum_coe_sort K]
    exact (Equiv.sum_comp e (fun i : K => v i • σ i)).symm
  rw [hz]
  refine Lin28.pe_core hB IsW.one hP (fun j => σ (e j))
    (fun j => ⟨(hσ _ (e j).2).1, by rw [ev_std]; exact_mod_cast (hσ _ (e j).2).2⟩) (fun i j hij => ?_)
    (fun j => v (e j)) (fun j => ?_) ?_ (fun i => ?_) hg
  · rw [← hG _ (e i).2 _ (e j).2]
    exact hoff _ (e i).2 _ (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
  · show 0 ≤ v (e j); exact hv.nonneg _ (e j).2
  · obtain ⟨i0, hi0, hpos⟩ := hv.ne
    intro h0
    have h1 := congrFun h0 (e.symm ⟨i0, hi0⟩)
    simp only [Equiv.apply_symm_apply, Pi.zero_apply] at h1
    omega
  · have hcol := hv.col (e i) (e i).2
    have h : ∑ j, bil (cartan B0) (σ (e i)) (σ (e j)) * v (e j) = ∑ k ∈ K, v k * G k (e i) := by
      rw [← Finset.sum_coe_sort K, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG _ (e j).2 _ (e i).2, bil_comm hS (σ (e j)) (σ (e i))]
      ring
    rw [h]; exact hcol

/-- `(ρ, δ) h(ρ) < h(δ)` (standard coordinates). -/
lemma pe_anti_std {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (cartan B0) (σ i) ∧ 0 < φ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (cartan B0) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hv : Anti G K v)
    {ρ : Vec n} (hρ : IsRealRoot (cartan B0) ρ) :
    bil (cartan B0) ρ (Lin28.zK K v σ) * (φ ⬝ᵥ ρ) < φ ⬝ᵥ Lin28.zK K v σ := by
  have h := pe_anti_W hB hφ hσ hG hoff hv (hρ.reflMat_isW (isCartanLike_cartan hB))
  rw [reflMat_mulVec, sub_eq_add_neg, QuiverMutation.ev_add, QuiverMutation.ev_neg, QuiverMutation.ev_smul,
    ev_std, ev_std] at h
  have : ((bil (cartan B0) ρ (Lin28.zK K v σ) * (φ ⬝ᵥ ρ) : ℤ) : ℝ) < ((φ ⬝ᵥ Lin28.zK K v σ : ℤ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

lemma imag_anti_std {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (cartan B0) (σ i) ∧ 0 < φ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (cartan B0) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hv : Anti G K v)
    {x y : Vec n} (hx : IsRealRoot (cartan B0) x) (hpx : 0 < φ ⬝ᵥ x) (hy : IsRealRoot (cartan B0) y)
    (hpy : 0 < φ ⬝ᵥ y) (hne : x ≠ y) (hα : 2 ≤ bil (cartan B0) y x) (hxy : φ ⬝ᵥ x < φ ⬝ᵥ y) :
    (bil (cartan B0) y (Lin28.zK K v σ) : ℝ) ≤
      Lin28.muP (bil (cartan B0) y x) * bil (cartan B0) x (Lin28.zK K v σ) := by
  have hP := posSys_std hB hφ
  have h := Lin28.imaginary_direction hB IsW.one hP (Lin28.generic_of_chamber hB IsW.one hP)
    ⟨hx, by rw [ev_std]; exact_mod_cast hpx⟩ ⟨hy, by rw [ev_std]; exact_mod_cast hpy⟩ hne
    (by exact_mod_cast hα) (by rw [ev_std, ev_std]; exact_mod_cast hxy)
    (z := Lin28.zK K v σ) (H := QuiverMutation.ev (fun a => (φ a : ℝ)) (Lin28.zK K v σ)) fun ρ hρ => by
      have := pe_anti_std hB hφ hσ hG hoff hv hρ.1
      rw [ev_std, ev_std]; exact_mod_cast this
  linarith

end Std

section Transport

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P)
include hU hV

/-- **Lemma 7.3(a) on a valid frame**: `(ρ, δ) h(ρ) < h(δ)` for every real root `ρ`. -/
theorem valid_pe_anti {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (U + Uᵀ) (σ i) ∧ 0 < h₀ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (U + Uᵀ) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hv : Anti G K v)
    {ρ : Vec n} (hρ : IsRealRoot (U + Uᵀ) ρ) :
    bil (U + Uᵀ) ρ (Lin28.zK K v σ) * (h₀ ⬝ᵥ ρ) < h₀ ⬝ᵥ Lin28.zK K v σ := by
  have hB := gcmQuiver_skew (hV.C_cartanLike hU)
  have h := pe_anti_std hB (hV.phi_pos hU) (σ := fun i => P⁻¹ *ᵥ σ i) (G := G) (K := K) (v := v)
    (fun i hi => ⟨vroot hU hV (hσ i hi).1, by rw [← hV.height_eq hU]; exact (hσ i hi).2⟩)
    (fun i hi j hj => by rw [vbil hU hV]; exact hG i hi j hj) hoff hv (vroot hU hV hρ)
  rwa [← zK_mulVec, vbil hU hV, ← hV.height_eq hU, ← hV.height_eq hU] at h

/-- **Lemma 7.3(b) on a valid frame.** -/
theorem valid_imag_anti {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (U + Uᵀ) (σ i) ∧ 0 < h₀ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (U + Uᵀ) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hv : Anti G K v)
    {x y : Vec n} (hx : IsRealRoot (U + Uᵀ) x) (hpx : 0 < h₀ ⬝ᵥ x) (hy : IsRealRoot (U + Uᵀ) y)
    (hpy : 0 < h₀ ⬝ᵥ y) (hne : x ≠ y) (hα : 2 ≤ bil (U + Uᵀ) y x) (hxy : h₀ ⬝ᵥ x < h₀ ⬝ᵥ y) :
    (bil (U + Uᵀ) y (Lin28.zK K v σ) : ℝ) ≤
      Lin28.muP (bil (U + Uᵀ) y x) * bil (U + Uᵀ) x (Lin28.zK K v σ) := by
  have hB := gcmQuiver_skew (hV.C_cartanLike hU)
  have hne' : P⁻¹ *ᵥ x ≠ P⁻¹ *ᵥ y := fun h => hne (by rw [← vback hU hV x, ← vback hU hV y, h])
  have h := imag_anti_std hB (hV.phi_pos hU) (σ := fun i => P⁻¹ *ᵥ σ i) (G := G) (K := K) (v := v)
    (fun i hi => ⟨vroot hU hV (hσ i hi).1, by rw [← hV.height_eq hU]; exact (hσ i hi).2⟩)
    (fun i hi j hj => by rw [vbil hU hV]; exact hG i hi j hj) hoff hv
    (vroot hU hV hx) (by rw [← hV.height_eq hU]; exact hpx) (vroot hU hV hy) (by rw [← hV.height_eq hU]; exact hpy)
    hne' (by rw [vbil hU hV]; exact hα) (by rw [← hV.height_eq hU, ← hV.height_eq hU]; exact hxy)
  rwa [← zK_mulVec, vbil hU hV, vbil hU hV, vbil hU hV] at h

/-- **Lemma 7.3(b), integer consequences**: with `P(u) = (u, δ)`: if `P(y) ≤ 0` then `P(y) ≤ P(x)`; if `P(y) > 0`
then `P(x) > 0`; if `(y, x) = 2` then `P(y) ≤ P(x)`. -/
theorem valid_imag_int_anti {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (U + Uᵀ) (σ i) ∧ 0 < h₀ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (U + Uᵀ) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hv : Anti G K v)
    {x y : Vec n} (hx : IsRealRoot (U + Uᵀ) x) (hpx : 0 < h₀ ⬝ᵥ x) (hy : IsRealRoot (U + Uᵀ) y)
    (hpy : 0 < h₀ ⬝ᵥ y) (hne : x ≠ y) (hα : 2 ≤ bil (U + Uᵀ) y x) (hxy : h₀ ⬝ᵥ x < h₀ ⬝ᵥ y) :
    (bil (U + Uᵀ) y (Lin28.zK K v σ) ≤ 0 →
        bil (U + Uᵀ) y (Lin28.zK K v σ) ≤ bil (U + Uᵀ) x (Lin28.zK K v σ)) ∧
      (0 < bil (U + Uᵀ) y (Lin28.zK K v σ) → 0 < bil (U + Uᵀ) x (Lin28.zK K v σ)) ∧
      (bil (U + Uᵀ) y x = 2 → bil (U + Uᵀ) y (Lin28.zK K v σ) ≤ bil (U + Uᵀ) x (Lin28.zK K v σ)) := by
  have h := valid_imag_anti hU hV hσ hG hoff hv hx hpx hy hpy hne hα hxy
  have hμ : 1 ≤ Lin28.muP (bil (U + Uᵀ) y x) := Lin28.one_le_muP (by exact_mod_cast hα)
  set Y := bil (U + Uᵀ) y (Lin28.zK K v σ)
  set X := bil (U + Uᵀ) x (Lin28.zK K v σ)
  refine ⟨fun hY => ?_, fun hY => ?_, fun h2 => ?_⟩
  · by_contra hc
    push Not at hc
    have hX : (X : ℝ) < 0 := by exact_mod_cast (lt_of_lt_of_le hc hY)
    have hc' : (X : ℝ) < Y := by exact_mod_cast hc
    nlinarith
  · by_contra hc
    push Not at hc
    have hX : (X : ℝ) ≤ 0 := by exact_mod_cast hc
    have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
    nlinarith
  · rw [h2, show ((2 : ℤ) : ℝ) = 2 by norm_num, muP_two, one_mul] at h
    exact_mod_cast h

end Transport

end QuiverMutation.SimpleDesc.Phase
