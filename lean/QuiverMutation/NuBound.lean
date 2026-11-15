import QuiverMutation.SpectralAdj
import QuiverMutation.AdjBounds
import QuiverMutation.Sizes
import QuiverMutation.SignStable

/-!
# Lemma `lower`(d): a lower bound for `ν(Q, v)`

For an upper labelled connected wild quiver `Q` with weights `≤ β`,
`ν(Q, v) = |ℓ⁺_v ℓ⁻_v| / |ℓ⁺·y⁺| = |(Uᵀ adj(ρI - Φ))_{vv}| / |χ'(ρ)| ≥ νlow n β`: the numerator is a
nonzero weighted adjugate sum (Liouville), the denominator `χ'(ρ) = tr adj(ρI - Φ)` is bounded
above.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ} {B : Mat n}

/-- The constant `c = n(1+β)ⁿ + (1+β)ⁿ + 1` bounding `|λ| + max|Φ_ij| + 1`. -/
noncomputable def cBound (n β : ℕ) : ℝ := n * (1 + β) ^ n + (1 + β) ^ n + 1

/-- The explicit lower bound for `ν`. -/
noncomputable def nuLow (n β : ℕ) : ℝ :=
  1 / ((max 1 (n * (1 + β) * (n.factorial * cBound n β ^ n))) ^ (n - 1) *
    (n * (n.factorial * cBound n β ^ n)))

/-- **Lemma `lower`(d)**, given that `ℓ⁺` and `ℓ⁻` do not vanish at `e_v`:
`ν(Q, v) ≥ νlow n β`. -/
theorem nu_lower_of (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {β : ℕ}
    (hβ : ∀ i j, |B i j| ≤ β) (v : Fin n) (hPv : ellP sd v ≠ 0) (hMv : ellM sd v ≠ 0) :
    nuLow n β ≤ |ellP sd v * ellM sd v| / |ellP sd ⬝ᵥ sd.yp| := by
  have hΦeq : (coxeter B) = reflProd (companion B + (companion B)ᵀ) simple := by
    show reflProd (cartan B) simple = _; rw [cartan_eq_companion_add hskew hup]
  set adjR := adjugate (scalar (Fin n) sd.ρ - toReal (coxeter B))
  have htoR : (coxeter B).map (algebraMap ℤ ℝ) = toReal (coxeter B) := by rw [algebraMap_int_eq]; rfl
  -- the weights
  set W : Matrix (Fin n) (Fin n) ℤ := fun i j => if j = v then (companion B) i v else 0
  have hNv : (∑ i, ∑ j, (W i j : ℝ) * adjugate (scalar (Fin n) sd.ρ - (coxeter B).map (algebraMap ℤ ℝ)) i j) =
      ((toReal (companion B))ᵀ * adjR) v v := by
    rw [htoR]
    simp only [W, mul_apply, transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [if_pos rfl]; rfl
    · intro j _ hj; simp [hj]
    · simp
  have hDv : (∑ i, ∑ j, ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) *
      adjugate (scalar (Fin n) sd.ρ - (coxeter B).map (algebraMap ℤ ℝ)) i j) =
      eval sd.ρ (derivative (toReal (coxeter B)).charpoly) := by
    rw [htoR]
    have h1 : ∀ i, ∑ j, ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) * adjR i j = adjR i i := by
      intro i; rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [one_apply_ne (Ne.symm hj)]
      · simp
    show (∑ i, ∑ j, ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) * adjR i j) = _
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp only [adjR, adj_coxeter hskew hup hconn hwild sd]
    have hy := ellP_yp_ne_zero hskew hup hconn hwild sd
    have e : ∑ i, eval sd.ρ (derivative (toReal (coxeter B)).charpoly) / (ellP sd ⬝ᵥ sd.yp) *
        sd.yp i * ellP sd i = eval sd.ρ (derivative (toReal (coxeter B)).charpoly) /
          (ellP sd ⬝ᵥ sd.yp) * (ellP sd ⬝ᵥ sd.yp) := by
      simp only [mul_assoc, ← Finset.mul_sum, dotProduct]
      congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]; field_simp
  -- nonvanishing of the numerator
  have hd : eval sd.ρ (derivative (toReal (coxeter B)).charpoly) ≠ 0 :=
    eval_derivative_ne_zero_of_simple (by rw [charpoly_toReal_coxeter]; exact sd.simple)
  have hy := ellP_yp_ne_zero hskew hup hconn hwild sd
  have hnu := nu_eq hskew hup hconn hwild sd v
  have hN0 : ((toReal (companion B))ᵀ * adjR) v v ≠ 0 := by
    intro h0; rw [h0, zero_div] at hnu
    have := div_ne_zero (mul_ne_zero hPv hMv) hy
    exact this hnu
  -- the eigenvalue and entry bounds
  have hρroot : ((coxeter B).charpoly.map (algebraMap ℤ ℂ)).IsRoot (sd.ρ : ℂ) := by
    have h1 := sd.isRoot
    rw [IsRoot, coxPoly, eval_map] at h1
    rw [IsRoot, eval_map, algebraMap_int_eq]
    have := congrArg Complex.ofRealHom h1
    rw [map_zero, hom_eval₂] at this
    simpa using this
  have hΛ : ∀ l : ℂ, ((coxeter B).charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ n * (1 + β) ^ n := by
    intro l hl
    have hne : (coxeter B).charpoly.map (algebraMap ℤ ℂ) ≠ 0 := ((Matrix.charpoly_monic (coxeter B)).map _).ne_zero
    have := cox_eigenvalue_le hβ (z := l) (by rw [← hΦeq]; exact (mem_roots hne).2 hl)
    exact_mod_cast this
  have hA : ∀ i j, (|(coxeter B) i j| : ℝ) ≤ (1 + β) ^ n := by
    intro i j; have := cox_abs_le hβ i j; rw [← hΦeq] at this; exact_mod_cast this
  -- Liouville for the numerator
  have hlow := adjVal_lower (coxeter B) W hρroot (by rw [adjVal_ofReal, hNv]; exact_mod_cast hN0) hΛ
    (by positivity) hA
  rw [adjVal_ofReal, hNv, Complex.norm_real, Real.norm_eq_abs] at hlow
  -- upper bound for the denominator
  have hup' := norm_adjVal_le (coxeter B) 1 (z := (sd.ρ : ℂ)) (c := cBound n β) (by
      unfold cBound; have : (0 : ℝ) ≤ n * (1 + β) ^ n + (1 + β) ^ n := by positivity
      linarith) hA (by
      unfold cBound
      have := hΛ _ hρroot
      linarith)
  rw [adjVal_ofReal, hDv, Complex.norm_real, Real.norm_eq_abs] at hup'
  have hW1 : (∑ i, ∑ j, (|((1 : Matrix (Fin n) (Fin n) ℤ) i j)| : ℝ)) = n := by
    simp [one_apply, apply_ite]
  have hWv : (∑ i, ∑ j, (|W i j| : ℝ)) ≤ n * (1 + β) := by
    simp only [W, apply_ite, abs_zero, Int.cast_zero]
    calc (∑ i, ∑ j, (if j = v then (|((companion B) i v : ℝ)|) else 0 : ℝ))
        = ∑ i, (|((companion B) i v : ℝ)|) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_eq']; simp
      _ ≤ ∑ _i : Fin n, ((1 + β : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := companion_abs_le hβ i v
          push_cast at this ⊢; exact_mod_cast this
      _ = n * (1 + β) := by simp; ring
  rw [hW1] at hup'
  -- combine: ν = |N|/|χ'| ≥ X^{-(n-1)} / (n n! cⁿ)
  have hcB : cBound n β = (n * (1 + β) ^ n : ℝ) + (1 + β) ^ n + 1 := rfl
  rw [show |ellP sd v * ellM sd v| / |ellP sd ⬝ᵥ sd.yp| =
      |((toReal (companion B))ᵀ * adjR) v v| / |eval sd.ρ (derivative (toReal (coxeter B)).charpoly)| by
    rw [← abs_div, ← abs_div, hnu]]
  unfold nuLow
  set X := max 1 ((∑ i, ∑ j, (|W i j| : ℝ)) * (n.factorial * (n * (1 + β) ^ n + (1 + β) ^ n + 1) ^ n))
  set X' := max 1 (n * (1 + β) * (n.factorial * cBound n β ^ n))
  have hXX : X ≤ X' := by
    apply max_le_max le_rfl
    rw [hcB]
    exact mul_le_mul_of_nonneg_right hWv (by positivity)
  have hX1 : 1 ≤ X := le_max_left _ _
  have hden : 0 < |eval sd.ρ (derivative (toReal (coxeter B)).charpoly)| := abs_pos.2 hd
  have hD0 : (0 : ℝ) < n * (n.factorial * cBound n β ^ n) := by
    have : 0 < n := pos_of_spectralData sd
    unfold cBound; positivity
  rw [div_le_div_iff₀ (by positivity) hden, one_mul]
  calc |eval sd.ρ (derivative (toReal (coxeter B)).charpoly)|
      ≤ n * (n.factorial * cBound n β ^ n) := hup'
    _ ≤ |((toReal (companion B))ᵀ * adjR) v v| * X ^ (n - 1) * (n * (n.factorial * cBound n β ^ n)) := by
        nlinarith [hlow]
    _ ≤ |((toReal (companion B))ᵀ * adjR) v v| * X' ^ (n - 1) * (n * (n.factorial * cBound n β ^ n)) := by
        gcongr
    _ = |((toReal (companion B))ᵀ * adjR) v v| * (X' ^ (n - 1) * (n * (n.factorial * cBound n β ^ n))) := by
        ring


namespace DerivedModel

variable (D : DerivedModel B)

include D in
lemma ev_pF_ne_zero [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : Vec n}
    (hβ : IsRealRoot (cartan B) β) : ev (pF sd) β ≠ 0 := by
  rcases D.realRoot_cases hskew hup hβ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
  · exact (D.pv_tobj_pos sd hskew hup x).ne'
  · rw [ev_neg, neg_ne_zero]; exact (D.pv_tobj_pos sd hskew hup x).ne'
  · exact (D.perron_regular hskew hup hconn hwild sd i0 hR).1.ne
  · rw [ev_neg, neg_ne_zero]; exact (D.perron_regular hskew hup hconn hwild sd i0 hR).1.ne

include D in
/-- **Lemma `lower`(d)**: `ν(Q, v) ≥ νlow n β`. -/
theorem nu_lower [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ}
    (hβ : ∀ i j, |B i j| ≤ β) (v : Fin n) :
    nuLow n β ≤ |ellP sd v * ellM sd v| / |ellP sd ⬝ᵥ sd.yp| := by
  refine nu_lower_of hskew hup hconn hwild sd hβ v ?_ ?_
  · have := D.ev_pF_ne_zero hskew hup hconn hwild sd i0 (IsRealRoot.simple v)
    rw [ev_simple] at this; simpa [pF] using this
  · have := D.ev_qF_ne_zero hskew hup hconn hwild sd i0 (IsRealRoot.simple v)
    rw [ev_simple] at this; simpa [qF] using this

end DerivedModel

end QuiverMutation
