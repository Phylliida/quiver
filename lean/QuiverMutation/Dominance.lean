import QuiverMutation.Spectral
import QuiverMutation.DominantLimit

/-!
# Strict dominance of the spectral radius

**Literature.** For a connected wild hereditary algebra `A = kQ₀` with Coxeter transformation `Φ`,
spectral radius `ρ` and positive eigenvector `y⁺`, every preinjective (or regular) indecomposable
`X` satisfies `lim_n ρ^{-n} [τⁿ X] = λ_X y⁺` with `λ_X > 0`. This is stated in Lenzing–de la Peña,
*Spectral analysis of finite dimensional algebras and singularities* (arXiv:0805.1018, §1 (ii)(e)),
who attribute it to Dlab–Ringel (*Eigenvalues of Coxeter transformations and the Gelfand–Kirillov
dimension of the preprojective algebras*, Proc. AMS 83 (1981)) and de la Peña–Takane (*Spectral
properties of Coxeter transformations and applications*, Arch. Math. 55 (1990)). The zbMATH review of
the latter states the theorem for a bipartite `Δ`; for non-bipartite underlying graphs we rely on the
survey's general statement (Dlab–Ringel not checked). We use it for the indecomposable injectives
`I_i`, whose classes `U₀⁻¹ e_i` form a basis.

Since the classes of the injectives form a basis, `ρ^{-k} Φ^k x` converges for every `x`. An
eigenvalue `μ ≠ ρ` with `|μ| = ρ` would make `(μ/ρ)^k` converge, which forces `μ = ρ`. So the
former claim `spectral_dominant` (writeup §2.3, (H5)) is now a theorem.
-/

namespace QuiverMutation

open Matrix Filter Topology Polynomial

variable {n : ℕ}

/-- **Limits of preinjective classes** (Dlab–Ringel, de la Peña–Takane; as stated by
Lenzing–de la Peña): `ρ^{-k} Φ^k [I_i] → c y⁺` with `c > 0`, where `[I_i] = U₀⁻¹ e_i`. -/
axiom preinj_limit {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i : Fin n) :
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun k : ℕ => (sd.ρ ^ k)⁻¹ • ((toReal (coxeter B)) ^ k *ᵥ vR (companionInv B *ᵥ simple i)))
      atTop (𝓝 (c • sd.yp))

/-- **(H5), strict dominance**: every other root of the Coxeter polynomial has modulus `< ρ`. -/
theorem spectral_dominant {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) (μ : ℂ)
    (hμ : (coxPoly ℂ B).IsRoot μ) (hne : μ ≠ (sd.ρ : ℂ)) : ‖μ‖ < sd.ρ := by
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  refine lt_of_le_of_ne (sd.maximal μ hμ) fun hnorm => hne ?_
  set Φ := toReal (coxeter B)
  set W := toReal (companionInv B)
  set U := toReal (companion B)
  -- a complex eigenvector
  have hroot : (toC Φ).charpoly.IsRoot μ := by
    rw [toC_charpoly, show Φ = (coxeter B).map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map,
      Polynomial.map_map]
    have : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := RingHom.ext_int _ _
    rw [this]; exact hμ
  obtain ⟨v, hv0, hv⟩ := exists_eigvec_of_isRoot hroot
  have hpow : ∀ k : ℕ, (toC Φ) ^ k *ᵥ v = μ ^ k • v := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul]
      ring_nf
  -- `v` in the basis of injective classes
  have hWU : toC W * toC U = 1 := by
    rw [toC, toC, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul]
    rw [show W * U = toReal (companionInv B * companion B) by rw [toReal_mul], companionInv_mul,
      toReal_one, map_one]
  set a := toC U *ᵥ v
  have hva : v = toC W *ᵥ a := by rw [mulVec_mulVec, hWU, one_mulVec]
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  -- the limits of the entries
  choose c hc hlim using fun i => preinj_limit hskew hup hconn hwild sd i
  have hent : ∀ i, Tendsto (fun k : ℕ => (sd.ρ ^ k)⁻¹ * (Φ ^ k * W) j i) atTop
      (𝓝 (c i * sd.yp j)) := by
    intro i
    have hcol : vR (companionInv B *ᵥ simple i) = fun r => W r i := by
      ext r; simp [vR, W, toReal, mulVec, dotProduct, simple, Pi.single_apply]
    have := ((continuous_apply j).tendsto _).comp (hlim i)
    rw [hcol] at this
    have e : ∀ k : ℕ, (Φ ^ k * W) j i = (Φ ^ k *ᵥ fun r => W r i) j := by
      intro k; simp [mulVec, dotProduct, mul_apply]
    simp only [e]
    simpa using this
  have hseq : ∀ k : ℕ, (μ / sd.ρ) ^ k * v j =
      ∑ i, (((sd.ρ ^ k)⁻¹ * (Φ ^ k * W) j i : ℝ) : ℂ) * a i := by
    intro k
    have h1 : ((toC Φ) ^ k *ᵥ v) j = μ ^ k * v j := by rw [hpow]; simp
    have hmul : (toC Φ) ^ k * toC W = toC (Φ ^ k * W) := by
      rw [← toC_pow]; simp only [toC]; rw [Matrix.map_mul]
    have h2 : ((toC Φ) ^ k *ᵥ v) j = ∑ i, (((Φ ^ k * W) j i : ℝ) : ℂ) * a i := by
      rw [hva, mulVec_mulVec, hmul]
      simp [toC, mulVec, dotProduct]
    rw [div_pow, div_mul_eq_mul_div, ← h1, h2, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
  have hconv : Tendsto (fun k : ℕ => (μ / sd.ρ) ^ k * v j) atTop
      (𝓝 (∑ i, (((c i * sd.yp j) : ℝ) : ℂ) * a i)) := by
    simp_rw [hseq]
    exact tendsto_finset_sum _ fun i _ =>
      ((Complex.continuous_ofReal.tendsto _).comp (hent i)).mul_const _
  -- so `(μ/ρ)^k` converges, which forces `μ = ρ`
  set z := μ / (sd.ρ : ℂ)
  set L := (∑ i, (((c i * sd.yp j) : ℝ) : ℂ) * a i) / v j
  have hz : Tendsto (fun k : ℕ => z ^ k) atTop (𝓝 L) := by
    have := hconv.mul_const (v j)⁻¹
    simp only [mul_assoc, mul_inv_cancel₀ hj, mul_one] at this
    exact this
  have hzn : ‖z‖ = 1 := by
    rw [norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0, div_self hρ0.ne']
  have hLn : ‖L‖ = 1 := by
    have h1 := (continuous_norm.tendsto L).comp hz
    have h2 : (fun k : ℕ => ‖z ^ k‖) = fun _ => (1 : ℝ) := funext fun k => by
      rw [norm_pow, hzn, one_pow]
    simp only [Function.comp_def, h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have h1 : Tendsto (fun k : ℕ => z ^ (k + 1)) atTop (𝓝 L) := hz.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k : ℕ => z ^ (k + 1)) atTop (𝓝 (z * L)) := by
    simp_rw [pow_succ']; exact hz.const_mul z
  have hL : L = z * L := tendsto_nhds_unique h1 h2
  have hL0 : L ≠ 0 := fun h => by rw [h, norm_zero] at hLn; exact zero_ne_one hLn
  have hz1 : z = 1 := by
    have : (1 - z) * L = 0 := by rw [sub_mul, one_mul, ← hL, sub_self]
    have := (mul_eq_zero.1 this).resolve_right hL0
    exact (sub_eq_zero.1 this).symm
  have hρC : (sd.ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have : μ = z * sd.ρ := by simp only [z]; rw [div_mul_cancel₀ _ hρC]
  rw [this, hz1, one_mul]

end QuiverMutation
