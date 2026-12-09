import QuiverMutation.McMullen.Orient
import QuiverMutation.McMullen.T126

/-!
# McMullen's Lehmer bound for Coxeter transformations of quivers

**Theorem (`rho_ge_lehmer`).** Let `B` be skew-symmetric with indefinite Cartan form (`vᵀ C v < 0` for some
integer `v`, `C = cartan B`, `C_ij = -|b_ij|`). Then the Coxeter polynomial `coxPoly ℝ B` (of
`Φ = coxeter B = s_0 s_1 ⋯ s_{n-1}`) has a real root `r ≥ λ_L ≈ 1.17628`, Lehmer's number.

This is the quiver case of McMullen, *Coxeter groups, Salem numbers and the Hilbert metric*, Publ. Math. IHÉS 95
(2002), Thm 1.1 (via Thm 1.3 = Thm 5.1, monotonicity of `β`, Thm 1.5), extended to multiple arrows
(Cartan entries `≤ -3`, outside the Coxeter-group setting). No orientation, connectivity, or bipartiteness is
assumed: `coxeter B` depends only on `|B|` and the vertex order, and is the Coxeter transformation of the acyclic
orientation `i → j` (`i < j`); for an acyclic quiver `Q` the library's Coxeter polynomial is
`coxPoly (relabel σ Q)` with `relabel σ Q` upper labelled (`rho_ge_lehmer_acyclic`). The bound is attained by
`E₁₀ = T(1,2,6)`, whose Coxeter polynomial is Lehmer's polynomial.

Proof: the sweep (`WildPSD.exists_singular`) reduces to `¬ Pos (λ_L U + Uᵀ)` for the companion `U` of the
upper-ization `B⁺` (same Cartan matrix); this is `not_pos_of_adj` (McMullen's Thm 5.1, M-matrix form) with
`a = α_L` (`α_L² λ_L = (λ_L + 1)²`) and the witness `y` of `pattern_lemma_lehmer` extended by `0`.
-/

namespace QuiverMutation

namespace McMullen

open Matrix Filter

variable {n : ℕ}

/-- The upper-ization of `B`: arrows `i → j` for `i < j` with the same multiplicities. -/
def upperize (B : Mat n) : Mat n := fun i j => if i < j then |B i j| else if j < i then -|B i j| else 0

lemma upperize_skew {B : Mat n} (hskew : IsSkew B) : IsSkew (upperize B) := by
  intro i j
  simp only [upperize]
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), if_pos h, hskew i j, abs_neg]
  · subst h; simp
  · have h1 : ¬ i < j := not_lt.2 h.le
    simp only [if_neg h1, if_pos h]
    rw [hskew i j, abs_neg, neg_neg]

lemma upperize_upper (B : Mat n) : UpperLabelled (upperize B) := by
  intro i j h
  simp only [upperize, if_pos h]
  exact abs_nonneg _

lemma cartan_upperize (B : Mat n) : cartan (upperize B) = cartan B := by
  funext i j
  simp only [cartan, upperize]
  by_cases hij : i = j
  · simp [hij]
  · rw [if_neg hij, if_neg hij]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_pos h, abs_abs]
    · rw [if_neg (not_lt.2 h.le), if_pos h, abs_neg, abs_abs]

lemma coxPoly_upperize (R : Type*) [CommRing R] (B : Mat n) : coxPoly R (upperize B) = coxPoly R B := by
  simp only [coxPoly, coxeter, cartan_upperize]

/-- The Cartan matrix of a skew `B` is a symmetric GCM. -/
lemma gcm_cartan {B : Mat n} (hskew : IsSkew B) : UGFinite.GCM (cartan B) :=
  ⟨fun i => by simp [cartan], fun i j hij => by simp only [cartan, if_neg hij]; exact neg_nonpos.2 (abs_nonneg _),
    fun i j => WildGap.cartan_symm' hskew i j⟩

lemma not_psdon_of_bil {B : Mat n} (hnot : ∃ v : Vec n, bil (cartan B) v v < 0) :
    ¬ UGStrategy.PSDon (cartan B) Finset.univ := by
  intro h
  obtain ⟨v, hv⟩ := hnot
  have h1 := h v (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [WildGap.bil_eq_sum'] at hv
  unfold UGFinite.Q at h1
  linarith

/-- A witness on a set `S`, extended by `0`: `y ≥ 0`, `y ≠ 0`, `C y ≤ -c y` everywhere. -/
theorem vec_of_lwit {B : Mat n} (hskew : IsSkew B) {S : Finset (Fin n)} {w : Fin n → ℝ} {c : ℝ}
    (hw : LPattern.LWit (cartan B) S w c) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∃ k, 0 < y k) ∧ ∀ j, (toReal (cartan B) *ᵥ y) j ≤ -c * y j := by
  classical
  have hGCM := gcm_cartan hskew
  set y : Fin n → ℝ := fun i => if i ∈ S then w i else 0 with hydef
  have hrow : ∀ j, (toReal (cartan B) *ᵥ y) j = ∑ i ∈ S, w i * ((cartan B i j : ℤ) : ℝ) := fun j => by
    simp only [mulVec, dotProduct, hydef, mul_ite, mul_zero, toReal, map_apply, Int.coe_castRingHom]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun i _ => by rw [WildGap.cartan_symm' hskew j i]; ring
  refine ⟨y, fun i => ?_, ?_, fun j => ?_⟩
  · simp only [hydef]; split_ifs with h
    · exact hw.nonneg i h
    · exact le_rfl
  · obtain ⟨k, hk, hk0⟩ := hw.ne
    exact ⟨k, by simp only [hydef, if_pos hk]; exact hk0⟩
  · rw [hrow]
    by_cases hj : j ∈ S
    · have := hw.col j hj
      simp only [hydef, if_pos hj]
      linarith
    · simp only [hydef, if_neg hj, mul_zero]
      refine Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw.nonneg i hi) ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      exact_mod_cast hGCM.off i j hij

/-- **The Lehmer witness, globally**: an indefinite Cartan form has `y ≥ 0`, `y ≠ 0` with `C y ≤ (2 - α_L) y`. -/
theorem exists_lehmer_vec {B : Mat n} (hskew : IsSkew B) (hnot : ∃ v : Vec n, bil (cartan B) v v < 0) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∃ k, 0 < y k) ∧
      ∀ j, (toReal (cartan B) *ᵥ y) j ≤ (2 - lehmerAlpha) * y j := by
  obtain ⟨S, -, w, hw⟩ := LPattern.pattern_lemma_lehmer (gcm_cartan hskew) Finset.univ (not_psdon_of_bil hnot)
  obtain ⟨y, hy, hk, hCy⟩ := vec_of_lwit hskew hw
  exact ⟨y, hy, hk, fun j => by have := hCy j; linarith⟩

/-- **Root from a test vector** (Thm 5.1 + sweep): if `C y ≤ (2 - a) y` for some `y ≥ 0`, `y ≠ 0`, and
`(t + 1)² ≤ a² t`, `t > 0`, then the Coxeter polynomial has a real root `r ≥ t`. -/
theorem root_ge_of_vec {B : Mat n} (hskew : IsSkew B) {a t : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hat : (t + 1) ^ 2 ≤ a ^ 2 * t) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) {k : Fin n} (hk : 0 < y k)
    (hCy : ∀ j, (toReal (cartan B) *ᵥ y) j ≤ (2 - a) * y j) : ∃ r : ℝ, t ≤ r ∧ (coxPoly ℝ B).IsRoot r := by
  set Q := upperize B with hQ
  have hskQ : IsSkew Q := upperize_skew hskew
  have hup : UpperLabelled Q := upperize_upper B
  set U := toReal (companion Q) with hUdef
  have hZ : WildPSD.IsZ U := WildGap.isZ_companion hup
  have hdiag : ∀ i, U i i = 1 := fun i => by simp [hUdef, toReal, companion]
  have htri : ∀ i j, j < i → U i j = 0 := fun i j hji => by
    simp only [hUdef, toReal, map_apply, companion, Int.coe_castRingHom]
    rw [if_neg (ne_of_gt hji), if_neg (not_lt.2 hji.le)]; simp
  have hCU : U + Uᵀ = toReal (cartan Q) := WildGap.companion_add_transpose hskQ hup
  have hn0 : ¬ WildPSD.Pos (WildPSD.Amat U t) :=
    not_pos_of_adj hdiag hZ htri ht ha hat hy hk (by rw [hCU, hQ, cartan_upperize]; exact hCy)
  obtain ⟨u, hu, hUu⟩ := WildGap.exists_pos_companion hup
  obtain ⟨T, hT, hTt⟩ := ((WildPSD.pos_large U hu hUu).and (eventually_gt_atTop t)).exists
  obtain ⟨r, hr, hdet⟩ := WildPSD.exists_singular hZ ht.le hTt hn0 hT
  refine ⟨r, hr, ?_⟩
  rw [← coxPoly_upperize, ← hQ, Polynomial.IsRoot, eval_coxPoly_eq_det hskQ hup, hdet]

/-- **McMullen's Lehmer bound (quiver case), real root form.** For every skew-symmetric `B` whose Cartan form is
indefinite, the Coxeter polynomial has a real root `r ≥ λ_L`. -/
theorem rho_ge_lehmer {B : Mat n} (hskew : IsSkew B) (hnot : ∃ v : Vec n, bil (cartan B) v v < 0) :
    ∃ r : ℝ, lehmer ≤ r ∧ (coxPoly ℝ B).IsRoot r := by
  obtain ⟨y, hy, ⟨k, hk⟩, hCy⟩ := exists_lehmer_vec hskew hnot
  exact root_ge_of_vec hskew lehmer_pos (by linarith [two_lt_lehmerAlpha]) (le_of_eq lehmerAlpha_sq_mul.symm)
    hy hk hCy

/-- **McMullen's Lehmer bound, modulus form**: a complex root of modulus at least `λ_L`. -/
theorem rho_ge_lehmer_complex {B : Mat n} (hskew : IsSkew B) (hnot : ∃ v : Vec n, bil (cartan B) v v < 0) :
    ∃ μ : ℂ, (coxPoly ℂ B).IsRoot μ ∧ lehmer ≤ ‖μ‖ := by
  obtain ⟨r, hr, hroot⟩ := rho_ge_lehmer hskew hnot
  refine ⟨r, isRoot_complex_of_real hroot, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [one_lt_lehmer])]; exact hr

/-- **The spectral radius is at least Lehmer's number** (improves `SpectralData.rho_ge_gap`, `1 + 1/231`). -/
theorem SpectralData.rho_ge_lehmer {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) :
    lehmer ≤ sd.ρ := by
  obtain ⟨μ, hμ, hle⟩ := rho_ge_lehmer_complex hskew (not_psd_of_spectralData hskew hup sd)
  exact hle.trans (sd.maximal μ hμ)

/-- **Connected wild quivers**: a root of modulus at least `λ_L`. -/
theorem wild_lehmer {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) : ∃ μ : ℂ, (coxPoly ℂ B).IsRoot μ ∧ lehmer ≤ ‖μ‖ := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  exact rho_ge_lehmer_complex hskew (not_psd_of_spectralData hskew hup sd)

lemma bil_cartan_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) (v : Vec n) :
    bil (cartan (relabel σ B)) (v ∘ σ) (v ∘ σ) = bil (cartan B) v v := by
  have hc : cartan (relabel σ B) = (cartan B).submatrix σ σ := by
    funext i j
    simp only [cartan, relabel, submatrix_apply, (Equiv.injective σ).eq_iff]
  rw [hc, WildGap.bil_eq_sum', WildGap.bil_eq_sum']
  simp only [submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp σ (fun i => ∑ j, v i * cartan B i j * v j)]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => v (σ i) * cartan B (σ i) j * v j)

/-- **Every acyclic orientation**: for an acyclic skew `Q` with indefinite Cartan form and any upper-labelling
relabelling `σ`, the Coxeter polynomial of the quiver (`coxPoly (relabel σ Q)`) has a real root `≥ λ_L`. -/
theorem rho_ge_lehmer_acyclic {Q : Mat n} (hskew : IsSkew Q) {σ : Equiv.Perm (Fin n)}
    (_hσ : UpperLabelled (relabel σ Q)) (hnot : ∃ v : Vec n, bil (cartan Q) v v < 0) :
    ∃ r : ℝ, lehmer ≤ r ∧ (coxPoly ℝ (relabel σ Q)).IsRoot r := by
  obtain ⟨v, hv⟩ := hnot
  refine rho_ge_lehmer (fun i j => hskew (σ i) (σ j)) ⟨v ∘ σ, ?_⟩
  rw [bil_cartan_relabel]; exact hv

end McMullen

end QuiverMutation
