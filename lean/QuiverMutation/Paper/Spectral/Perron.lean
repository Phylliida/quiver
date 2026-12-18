import QuiverMutation.Paper.Spectral.Basic

/-!
# Paper §3.1: the Perron root (Proposition 3.1) and the arrow inequality (Lemma 3.2)

Standing hypotheses of Paper §3 (`Paper.Standing Q`): `E = companion Q` is the Euler matrix of a
connected acyclic quiver (`Q` skew, upper labelled, connected) whose symmetric matrix
`G_E = E + Eᵀ` is indefinite.

`Paper.PerronData Q ρ η ξ`: `ρ` is the largest real root of `f_E`, `η > 0` a right and `ξ > 0` a left
nullvector of `E + ρEᵀ` (the objects named in Proposition 3.1). From such data we build the
library's `SpectralData` (`PerronData.toSD`), with `yp = ξ`, `ym = η`.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-- The standing hypotheses of Paper §3: `E = companion Q` is the Euler matrix of a connected acyclic
quiver (`Q` skew-symmetric, upper labelled, connected) and `G_E = E + Eᵀ` is indefinite. -/
structure Standing (Q : Mat n) : Prop where
  skew : IsSkew Q
  up : UpperLabelled Q
  conn : IsConnected Q
  indef : Indefinite (companion Q + (companion Q)ᵀ)

/-- The data named in Proposition 3.1: `ρ` is the largest real root of `f_E`, and `η`, `ξ` are
entrywise positive right and left nullvectors of `E + ρEᵀ`. -/
structure PerronData (Q : Mat n) (ρ : ℝ) (η ξ : Fin n → ℝ) : Prop where
  largest : IsLargestRealRoot (fU (companion Q)) ρ
  η_pos : ∀ i, 0 < η i
  η_null : pen (companion Q) ρ *ᵥ η = 0
  ξ_pos : ∀ i, 0 < ξ i
  ξ_null : ξ ᵥ* pen (companion Q) ρ = 0

/-! ### Integer witnesses of indefiniteness -/

lemma bil_cast (A : Mat n) (v : Vec n) :
    ((bil A v v : ℤ) : ℝ) = vR v ⬝ᵥ (toReal A *ᵥ vR v) := by
  rw [toReal_mulVec]; simp [bil, vR, dotProduct]

/-- A real vector with `xᵀAx < 0` gives an integer one. -/
lemma exists_int_of_real_neg {A : Mat n} {x : Fin n → ℝ} (hx : x ⬝ᵥ (toReal A *ᵥ x) < 0) :
    ∃ v : Vec n, bil A v v < 0 := by
  have hd : DenseRange (Pi.map fun (_ : Fin n) (q : ℚ) => (q : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have ho : IsOpen {y : Fin n → ℝ | y ⬝ᵥ (toReal A *ᵥ y) < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨q, hq⟩ := hd.exists_mem_open ho ⟨x, hx⟩
  simp only [Set.mem_setOf_eq] at hq
  set D : ℕ := ∏ i, (q i).den with hD
  have hDpos : (0 : ℝ) < D := by
    have : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
    exact_mod_cast this
  have hdvd : ∀ i, (q i).den ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  set v : Vec n := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ) with hvdef
  refine ⟨v, ?_⟩
  have hv : vR v =
      (D : ℝ) • Pi.map (fun (_ : Fin n) (q : ℚ) => (q : ℝ)) q := by
    ext i
    simp only [vR, Pi.smul_apply, Pi.map_apply, smul_eq_mul]
    have h1 : ((q i).den : ℝ) * ((D / (q i).den : ℕ) : ℝ) = D := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdvd i)]
    have h2 : ((q i : ℚ) : ℝ) * (q i).den = (q i).num := by
      exact_mod_cast Rat.mul_den_eq_num (q i)
    simp only [hvdef, Int.cast_mul, Int.cast_natCast]
    rw [← h2, ← h1]; ring
  have : ((bil A v v : ℤ) : ℝ) < 0 := by
    rw [bil_cast, hv, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hDpos (mul_neg_of_pos_of_neg hDpos hq)
  exact_mod_cast this

lemma Standing.cartan_eq {Q : Mat n} (h : Standing Q) : cartan Q = companion Q + (companion Q)ᵀ :=
  cartan_eq_companion_add h.skew h.up

/-- Under the standing hypotheses the Coxeter matrix has an eigenvalue of modulus `> 1`. -/
lemma Standing.wild {Q : Mat n} (h : Standing Q) : IsWild Q := by
  obtain ⟨x, hx⟩ := h.indef.1
  obtain ⟨v, hv⟩ := exists_int_of_real_neg hx
  exact isWild_of_bil_neg h.skew h.up ⟨v, by rw [h.cartan_eq]; exact hv⟩

/-! ### `f_E` is the Coxeter polynomial -/

lemma realP_fU_companion {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) :
    realP (fU (companion Q)) = coxPoly ℝ Q := by
  rw [realP, eq_3_1_charpoly (companion_isUnitri Q), cU_companion hskew hup]; rfl

/-- Nullvectors of the pencil `U + tUᵀ` versus eigenvectors of `c_U` (real form, for any `U` with
`U Φ = -Uᵀ` and `V U = 1`). -/
lemma pen_mulVec_eq_zero_iff {U Φ V : Matrix (Fin n) (Fin n) ℝ} (hΦ : U * Φ = -Uᵀ) (hV : V * U = 1)
    {t : ℝ} (ht : t ≠ 0) (x : Fin n → ℝ) :
    (U + t • Uᵀ) *ᵥ x = 0 ↔ Φ *ᵥ x = t⁻¹ • x := by
  have hUt : Uᵀ = -(U * Φ) := by rw [hΦ, neg_neg]
  have e : (U + t • Uᵀ) *ᵥ x = U *ᵥ (x - t • (Φ *ᵥ x)) := by
    rw [hUt, add_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul]
    simp [sub_eq_add_neg]
  rw [e]
  constructor
  · intro h
    have h2 : x - t • (Φ *ᵥ x) = 0 := by
      have := congrArg (V *ᵥ ·) h
      simp only [mulVec_mulVec, hV, one_mulVec, mulVec_zero] at this
      exact this
    have h3 : t • (Φ *ᵥ x) = x := by rw [sub_eq_zero] at h2; exact h2.symm
    calc Φ *ᵥ x = t⁻¹ • (t • Φ *ᵥ x) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = t⁻¹ • x := by rw [h3]
  · intro h
    rw [h, smul_smul, mul_inv_cancel₀ ht, one_smul, sub_self, mulVec_zero]

lemma vecMul_pen_eq_zero_iff {U Φ V : Matrix (Fin n) (Fin n) ℝ} (hΦ : U * Φ = -Uᵀ) (hV : V * U = 1)
    (t : ℝ) (x : Fin n → ℝ) :
    x ᵥ* (U + t • Uᵀ) = 0 ↔ Φ *ᵥ x = t • x := by
  have hUt : Uᵀ = -(U * Φ) := by rw [hΦ, neg_neg]
  have e : x ᵥ* (U + t • Uᵀ) = U *ᵥ (t • x - Φ *ᵥ x) := by
    rw [← mulVec_transpose, transpose_add, transpose_smul, transpose_transpose, hUt, add_mulVec,
      neg_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul]
    abel
  rw [e]
  constructor
  · intro h
    have h2 : t • x - Φ *ᵥ x = 0 := by
      have := congrArg (V *ᵥ ·) h
      simp only [mulVec_mulVec, hV, one_mulVec, mulVec_zero] at this
      exact this
    rw [sub_eq_zero] at h2; exact h2.symm
  · intro h; rw [h, sub_self, mulVec_zero]

lemma companion_real_relations {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) :
    toReal (companion Q) * toReal (coxeter Q) = -(toReal (companion Q))ᵀ ∧
      toReal (companion Q)⁻¹ * toReal (companion Q) = 1 := by
  refine ⟨by rw [← toReal_mul, companion_mul_coxeter hskew hup, toReal_neg, toReal_transpose], ?_⟩
  rw [← toReal_mul, inv_mul_unitri (companion_isUnitri Q), toReal_one]

lemma pen_null_iff {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) {t : ℝ} (ht : t ≠ 0)
    (x : Fin n → ℝ) : pen (companion Q) t *ᵥ x = 0 ↔ toReal (coxeter Q) *ᵥ x = t⁻¹ • x := by
  obtain ⟨h1, h2⟩ := companion_real_relations hskew hup
  exact pen_mulVec_eq_zero_iff h1 h2 ht x

lemma pen_left_null_iff {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (t : ℝ)
    (x : Fin n → ℝ) : x ᵥ* pen (companion Q) t = 0 ↔ toReal (coxeter Q) *ᵥ x = t • x := by
  obtain ⟨h1, h2⟩ := companion_real_relations hskew hup
  exact vecMul_pen_eq_zero_iff h1 h2 t x

/-- The spectral radius of any `SpectralData` is the largest real root of `f_E`. -/
lemma isLargest_of_sd {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (sd : SpectralData Q) :
    IsLargestRealRoot (fU (companion Q)) sd.ρ := by
  rw [IsLargestRealRoot, realP_fU_companion hskew hup]
  refine ⟨sd.isRoot, fun t ht => ?_⟩
  have := sd.maximal t (isRoot_complex_of_real ht)
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  exact (le_abs_self t).trans this

/-- The largest real root of `f_E` is the spectral radius of every `SpectralData`. -/
lemma eq_sd_of_largest {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (sd : SpectralData Q)
    {ρ : ℝ} (h : IsLargestRealRoot (fU (companion Q)) ρ) : ρ = sd.ρ := by
  have h1 := (isLargest_of_sd hskew hup sd).2 ρ h.1
  have h2 := h.2 sd.ρ (isLargest_of_sd hskew hup sd).1
  exact le_antisymm h1 h2

/-- Paper data give the library's spectral data, with `ρ`, `yp = ξ`, `ym = η`. -/
noncomputable def PerronData.toSD {Q : Mat n} {ρ : ℝ} {η ξ : Fin n → ℝ} (hS : Standing Q)
    (hP : PerronData Q ρ η ξ) : SpectralData Q :=
  let sd0 : SpectralData Q := (spectralData_nonempty hS.skew hS.up hS.conn hS.wild).some
  have hρ : ρ = sd0.ρ := eq_sd_of_largest hS.skew hS.up sd0 hP.largest
  { ρ := ρ
    one_lt := hρ ▸ sd0.one_lt
    isRoot := hρ ▸ sd0.isRoot
    simple := hρ ▸ sd0.simple
    maximal := hρ ▸ sd0.maximal
    yp := ξ
    ym := η
    yp_pos := hP.ξ_pos
    ym_pos := hP.η_pos
    yp_eig := (pen_left_null_iff hS.skew hS.up ρ ξ).1 hP.ξ_null
    ym_eig := (pen_null_iff hS.skew hS.up (by have := sd0.one_lt; rw [hρ]; linarith) η).1
      hP.η_null }

@[simp] lemma PerronData.toSD_ρ {Q : Mat n} {ρ : ℝ} {η ξ : Fin n → ℝ} (hS : Standing Q)
    (hP : PerronData Q ρ η ξ) : (hP.toSD hS).ρ = ρ := rfl
@[simp] lemma PerronData.toSD_yp {Q : Mat n} {ρ : ℝ} {η ξ : Fin n → ℝ} (hS : Standing Q)
    (hP : PerronData Q ρ η ξ) : (hP.toSD hS).yp = ξ := rfl
@[simp] lemma PerronData.toSD_ym {Q : Mat n} {ρ : ℝ} {η ξ : Fin n → ℝ} (hS : Standing Q)
    (hP : PerronData Q ρ η ξ) : (hP.toSD hS).ym = η := rfl

/-- Library spectral data give Paper data. -/
lemma perronData_of_sd {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (sd : SpectralData Q) :
    PerronData Q sd.ρ sd.ym sd.yp where
  largest := isLargest_of_sd hskew hup sd
  η_pos := sd.ym_pos
  η_null := (pen_null_iff hskew hup (by linarith [sd.one_lt]) _).2 sd.ym_eig
  ξ_pos := sd.yp_pos
  ξ_null := (pen_left_null_iff hskew hup _ _).2 sd.yp_eig

lemma PerronData.one_lt {Q : Mat n} {ρ : ℝ} {η ξ : Fin n → ℝ} (hS : Standing Q)
    (hP : PerronData Q ρ η ξ) : 1 < ρ := (hP.toSD hS).one_lt

/-- **Proposition 3.1 (prop:perron).** Under the standing hypotheses of §3 (`E` the Euler matrix of a
connected acyclic quiver with `G_E` indefinite): the largest real root `ρ` of `f_E` is simple and
greater than `1`, and `E + ρEᵀ` has a right nullvector `η` and a left nullvector `ξᵀ` with all
entries strictly positive. -/
theorem prop_3_1 {Q : Mat n} (hS : Standing Q) :
    ∃ ρ : ℝ, IsLargestRealRoot (fU (companion Q)) ρ ∧ 1 < ρ ∧
      (realP (fU (companion Q))).rootMultiplicity ρ = 1 ∧
      (∃ η : Fin n → ℝ, (∀ i, 0 < η i) ∧ pen (companion Q) ρ *ᵥ η = 0) ∧
      (∃ ξ : Fin n → ℝ, (∀ i, 0 < ξ i) ∧ ξ ᵥ* pen (companion Q) ρ = 0) := by
  obtain ⟨sd⟩ := spectralData_nonempty hS.skew hS.up hS.conn hS.wild
  have hP := perronData_of_sd hS.skew hS.up sd
  refine ⟨sd.ρ, hP.largest, sd.one_lt, ?_, ⟨_, hP.η_pos, hP.η_null⟩, ⟨_, hP.ξ_pos, hP.ξ_null⟩⟩
  rw [realP_fU_companion hS.skew hS.up]; exact sd.simple

/-- The Perron data exist (Proposition 3.1 in the form of the structure `PerronData`). -/
lemma exists_perronData {Q : Mat n} (hS : Standing Q) : ∃ ρ η ξ, PerronData Q ρ η ξ := by
  obtain ⟨sd⟩ := spectralData_nonempty hS.skew hS.up hS.conn hS.wild
  exact ⟨_, _, _, perronData_of_sd hS.skew hS.up sd⟩

/-- **Lemma 3.2 (lem:arrows), the arrow inequality.** With `θ_i = η_i/ξ_i`, every arrow `i → j`
satisfies `θ_i < θ_j < ρ²θ_i` (both inequalities strict). -/
theorem lemma_3_2 {Q : Mat n} (hS : Standing Q) {ρ : ℝ} {η ξ : Fin n → ℝ}
    (hP : PerronData Q ρ η ξ) {i j : Fin n} (hij : 0 < Q i j) :
    η i / ξ i < η j / ξ j ∧ η j / ξ j < ρ ^ 2 * (η i / ξ i) :=
  arrow_ineq hS.skew hS.up hS.conn hS.wild (hP.toSD hS) hij

end QuiverMutation.Paper
