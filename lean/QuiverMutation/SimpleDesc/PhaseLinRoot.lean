import QuiverMutation.SimpleDesc.Valid
import QuiverMutation.Lin28.LocalWired

/-!
# LPB: positivity and the imaginary direction on valid frames (`LPB-PROOF.md` §1 (R3), (R4))

`Lin28.pe_bound` and `Lin28.imaginary_direction_wired` are stated for `cartan B` (`B` skew) with a functional
whose positive system is `WPos B 1`. On a valid frame they transfer to the ghost root system of `U + Uᵀ` exactly
as `Valid.pair_pos` transfers `pair_pos_std` (change of basis by `P`).

For a witness `(K, v)` (`UGCharge.Witness`) of pairwise obtuse positive real roots `σ_i` put `b = Σ_K v_i σ_i`:
* `valid_pe` (R3): `(ρ, b) h(ρ) < h(b)` for every real root `ρ`;
* `valid_imag` (R4): for distinct positive real roots `x, y` with `a = (y, x) ≥ 2`, `h(x) < h(y)`:
  `(y, b) ≤ μ_a (x, b)`; integer consequences `valid_imag_int`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix

variable {n : ℕ} {κ : Type*}

/-! ### Standard coordinates -/

section Std

variable {B0 : Mat n} (hB : IsSkew B0) {φ : Vec n} (hφ : ∀ a, 0 < φ a)
include hB hφ

lemma posSys_std : PosSys B0 (fun a => (φ a : ℝ)) = WPos B0 1 := by
  have hφR : ∀ a, 0 < (fun a => (φ a : ℝ)) a := fun a => by simp only; exact_mod_cast hφ a
  ext v
  constructor
  · rintro ⟨hv, hφv⟩
    refine ⟨v, ⟨hv, ?_⟩, by rw [one_mulVec]⟩
    rcases realRoot_nonneg_or_nonpos B0 hB hv with h | h
    · exact h
    · exfalso
      have : QuiverMutation.ev (fun a => (φ a : ℝ)) v ≤ 0 := by
        simp only [QuiverMutation.ev]
        exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hφR i).le
          (by exact_mod_cast h i)
      linarith
  · rintro ⟨u, ⟨hu, hun⟩, rfl⟩
    rw [one_mulVec]
    exact ⟨hu, ev_pos_of_nonneg hφR hun (realRoot_ne_zero hB hu)⟩

omit hB hφ in
lemma ev_std (w : Vec n) : QuiverMutation.ev (fun a => (φ a : ℝ)) w = ((φ ⬝ᵥ w : ℤ) : ℝ) := by
  simp [QuiverMutation.ev, dotProduct]

lemma pe_std {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} {M : ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (cartan B0) (σ i) ∧ 0 < φ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (cartan B0) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hW : UGCharge.Witness G K v M) (hK : K.Nonempty)
    {ρ : Vec n} (hρ : IsRealRoot (cartan B0) ρ) :
    bil (cartan B0) ρ (Lin28.zK K v σ) * (φ ⬝ᵥ ρ) < φ ⬝ᵥ Lin28.zK K v σ := by
  have h := Lin28.pe_bound hB IsW.one (posSys_std hB hφ)
    (fun i hi => ⟨(hσ i hi).1, by rw [ev_std]; exact_mod_cast (hσ i hi).2⟩) hG hoff hW hK hρ
  rw [ev_std, ev_std] at h
  exact_mod_cast h

lemma imag_std {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} {M : ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (cartan B0) (σ i) ∧ 0 < φ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (cartan B0) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hW : UGCharge.Witness G K v M) (hK : K.Nonempty)
    {x y : Vec n} (hx : IsRealRoot (cartan B0) x) (hpx : 0 < φ ⬝ᵥ x) (hy : IsRealRoot (cartan B0) y)
    (hpy : 0 < φ ⬝ᵥ y) (hne : x ≠ y) (hα : 2 ≤ bil (cartan B0) y x) (hxy : φ ⬝ᵥ x < φ ⬝ᵥ y) :
    (bil (cartan B0) y (Lin28.zK K v σ) : ℝ) ≤
      Lin28.muP (bil (cartan B0) y x) * bil (cartan B0) x (Lin28.zK K v σ) := by
  have h := Lin28.imaginary_direction_wired hB IsW.one (posSys_std hB hφ)
    ⟨fun i hi => ⟨(hσ i hi).1, by rw [ev_std]; exact_mod_cast (hσ i hi).2⟩, hG⟩ hoff hW hK
    ⟨hx, by rw [ev_std]; exact_mod_cast hpx⟩ ⟨hy, by rw [ev_std]; exact_mod_cast hpy⟩ hne hα
    (by rw [ev_std, ev_std]; exact_mod_cast hxy)
  rwa [Lin28.PK_pairs, Lin28.PK_pairs] at h

end Std

/-! ### Transport to valid frames -/

section Transport

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P)
include hU hV

lemma vback (w : Vec n) : P *ᵥ (P⁻¹ *ᵥ w) = w := by
  rw [mulVec_mulVec, mul_nonsing_inv P (isUnit_det_of_moveInv hV.mv), one_mulVec]

lemma vroot {w : Vec n} (hw : IsRealRoot (U + Uᵀ) w) :
    IsRealRoot (cartan (gcmQuiver (Pᵀ * (U + Uᵀ) * P))) (P⁻¹ *ᵥ w) := by
  rw [hV.cartan_eq hU]; exact hV.trRoot hU hw

lemma vbil (u w : Vec n) :
    bil (cartan (gcmQuiver (Pᵀ * (U + Uᵀ) * P))) (P⁻¹ *ᵥ u) (P⁻¹ *ᵥ w) = bil (U + Uᵀ) u w := by
  rw [hV.cartan_eq hU, ← bil_transport, vback hU hV, vback hU hV]

omit hU hV in
lemma zK_mulVec (Q : Mat n) (K : Finset κ) (v : κ → ℤ) (σ : κ → Vec n) :
    Q *ᵥ Lin28.zK K v σ = Lin28.zK K v (fun i => Q *ᵥ σ i) := by
  simp only [Lin28.zK, mulVec_sum, mulVec_smul]

/-- **(R3) on a valid frame** (`Lin28.pe_bound`): `(ρ, b) h(ρ) < h(b)` for every real root `ρ`. -/
theorem valid_pe {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} {M : ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (U + Uᵀ) (σ i) ∧ 0 < h₀ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (U + Uᵀ) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hW : UGCharge.Witness G K v M) (hK : K.Nonempty)
    {ρ : Vec n} (hρ : IsRealRoot (U + Uᵀ) ρ) :
    bil (U + Uᵀ) ρ (Lin28.zK K v σ) * (h₀ ⬝ᵥ ρ) < h₀ ⬝ᵥ Lin28.zK K v σ := by
  have hB := gcmQuiver_skew (hV.C_cartanLike hU)
  have h := pe_std hB (hV.phi_pos hU) (σ := fun i => P⁻¹ *ᵥ σ i) (G := G) (K := K) (v := v) (M := M)
    (fun i hi => ⟨vroot hU hV (hσ i hi).1, by rw [← hV.height_eq hU]; exact (hσ i hi).2⟩)
    (fun i hi j hj => by rw [vbil hU hV]; exact hG i hi j hj) hoff hW hK (vroot hU hV hρ)
  rwa [← zK_mulVec, vbil hU hV, ← hV.height_eq hU, ← hV.height_eq hU] at h

/-- **(R4) on a valid frame** (`Lin28.imaginary_direction_wired`). -/
theorem valid_imag {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} {M : ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (U + Uᵀ) (σ i) ∧ 0 < h₀ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (U + Uᵀ) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hW : UGCharge.Witness G K v M) (hK : K.Nonempty)
    {x y : Vec n} (hx : IsRealRoot (U + Uᵀ) x) (hpx : 0 < h₀ ⬝ᵥ x) (hy : IsRealRoot (U + Uᵀ) y)
    (hpy : 0 < h₀ ⬝ᵥ y) (hne : x ≠ y) (hα : 2 ≤ bil (U + Uᵀ) y x) (hxy : h₀ ⬝ᵥ x < h₀ ⬝ᵥ y) :
    (bil (U + Uᵀ) y (Lin28.zK K v σ) : ℝ) ≤
      Lin28.muP (bil (U + Uᵀ) y x) * bil (U + Uᵀ) x (Lin28.zK K v σ) := by
  have hB := gcmQuiver_skew (hV.C_cartanLike hU)
  have hne' : P⁻¹ *ᵥ x ≠ P⁻¹ *ᵥ y := fun h => hne (by rw [← vback hU hV x, ← vback hU hV y, h])
  have h := imag_std hB (hV.phi_pos hU) (σ := fun i => P⁻¹ *ᵥ σ i) (G := G) (K := K) (v := v) (M := M)
    (fun i hi => ⟨vroot hU hV (hσ i hi).1, by rw [← hV.height_eq hU]; exact (hσ i hi).2⟩)
    (fun i hi j hj => by rw [vbil hU hV]; exact hG i hi j hj) hoff hW hK
    (vroot hU hV hx) (by rw [← hV.height_eq hU]; exact hpx) (vroot hU hV hy) (by rw [← hV.height_eq hU]; exact hpy)
    hne' (by rw [vbil hU hV]; exact hα) (by rw [← hV.height_eq hU, ← hV.height_eq hU]; exact hxy)
  rwa [← zK_mulVec, vbil hU hV, vbil hU hV, vbil hU hV] at h

omit hU hV in
lemma muP_two : Lin28.muP 2 = 1 := by
  unfold Lin28.muP; norm_num

/-- **(R4), integer consequences**: with `P(u) = (u, b)`: if `P(y) ≤ 0` then `P(y) ≤ P(x)`; if `P(y) > 0` then
`P(x) > 0`; if `(y, x) = 2` then `P(y) ≤ P(x)`. -/
theorem valid_imag_int {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} {M : ℤ}
    (hσ : ∀ i ∈ K, IsRealRoot (U + Uᵀ) (σ i) ∧ 0 < h₀ ⬝ᵥ σ i)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (U + Uᵀ) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hW : UGCharge.Witness G K v M) (hK : K.Nonempty)
    {x y : Vec n} (hx : IsRealRoot (U + Uᵀ) x) (hpx : 0 < h₀ ⬝ᵥ x) (hy : IsRealRoot (U + Uᵀ) y)
    (hpy : 0 < h₀ ⬝ᵥ y) (hne : x ≠ y) (hα : 2 ≤ bil (U + Uᵀ) y x) (hxy : h₀ ⬝ᵥ x < h₀ ⬝ᵥ y) :
    (bil (U + Uᵀ) y (Lin28.zK K v σ) ≤ 0 →
        bil (U + Uᵀ) y (Lin28.zK K v σ) ≤ bil (U + Uᵀ) x (Lin28.zK K v σ)) ∧
      (0 < bil (U + Uᵀ) y (Lin28.zK K v σ) → 0 < bil (U + Uᵀ) x (Lin28.zK K v σ)) ∧
      (bil (U + Uᵀ) y x = 2 → bil (U + Uᵀ) y (Lin28.zK K v σ) ≤ bil (U + Uᵀ) x (Lin28.zK K v σ)) := by
  have h := valid_imag hU hV hσ hG hoff hW hK hx hpx hy hpy hne hα hxy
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
