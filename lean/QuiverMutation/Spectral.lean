import QuiverMutation.Trace
import QuiverMutation.CoxeterPow
import QuiverMutation.Functional

/-!
# Spectral data and the Perron functionals (writeup §2.3)

For an upper labelled acyclic quiver `B⁰` with Euler matrix `U₀ = U(B⁰, id)` and Coxeter matrix
`Φ = s_1 ⋯ s_n` (`= -U₀⁻¹U₀ᵀ`, `companion_mul_coxeter`):
* `projClass i`, the class of the indecomposable projective `P_i`: `χ₀([P_i], x) = x_i`;
* `tclass m i = Φ^m [P_i]`, the class of `τ^m P_i`;
* (H5) as axioms: for connected wild `B⁰`, `Φ` has a simple real eigenvalue `ρ > 1` of maximal
  modulus with positive eigenvectors `y^±` for `ρ^{±1}` (de la Peña–Takane, Ringel), and `ρ` is
  strictly dominant (A'Campo for trees; **no reference found for quivers with cycles**);
* the Perron functionals `ℓ⁺ = χ₀(y⁻, -)`, `ℓ⁻ = χ₀(y⁺, -)`, `p = -ℓ⁺`, `q = -ℓ⁻`, and Lemma
  `perron` (a), (b).
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

/-! ### Real matrices and forms -/

/-- An integer matrix as a real matrix. -/
def toReal (M : Mat n) : Matrix (Fin n) (Fin n) ℝ := M.map (Int.castRingHom ℝ)

/-- An integer vector as a real vector. -/
def vR (v : Vec n) : Fin n → ℝ := fun i => (v i : ℝ)

lemma toReal_mul (M N : Mat n) : toReal (M * N) = toReal M * toReal N :=
  (RingHom.mapMatrix (Int.castRingHom ℝ)).map_mul M N

lemma toReal_transpose (M : Mat n) : toReal Mᵀ = (toReal M)ᵀ := rfl

lemma toReal_neg (M : Mat n) : toReal (-M) = -toReal M := by ext; simp [toReal]

lemma toReal_one : toReal (1 : Mat n) = 1 := (RingHom.mapMatrix (Int.castRingHom ℝ)).map_one

lemma toReal_mulVec (M : Mat n) (v : Vec n) : toReal M *ᵥ vR v = vR (M *ᵥ v) := by
  ext i; simp [toReal, vR, mulVec, dotProduct]

lemma ev_eq_dotProduct (φ : Fin n → ℝ) (v : Vec n) : ev φ v = φ ⬝ᵥ vR v := by
  simp [ev, vR, dotProduct]

/-- The real Euler form `χ(x, y) = xᵀ U y`. -/
def chiR (U : Mat n) (x y : Fin n → ℝ) : ℝ := x ⬝ᵥ (toReal U *ᵥ y)

lemma chiR_mulVec_coxeter {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (x y : Fin n → ℝ) : chiR (companion B) x y = -chiR (companion B) y (toReal (coxeter B) *ᵥ x) := by
  have h : toReal (companion B) * toReal (coxeter B) = -(toReal (companion B))ᵀ := by
    rw [← toReal_mul, companion_mul_coxeter hskew hup, toReal_neg, toReal_transpose]
  simp only [chiR]
  conv_rhs => rw [mulVec_mulVec, h, neg_mulVec, dotProduct_neg, neg_neg, dotProduct_mulVec,
    vecMul_transpose, dotProduct_comm]

/-- `Φ` preserves `χ₀`. -/
lemma chiR_coxeter_coxeter {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (x y : Fin n → ℝ) :
    chiR (companion B) (toReal (coxeter B) *ᵥ x) (toReal (coxeter B) *ᵥ y) =
      chiR (companion B) x y := by
  have h : (toReal (coxeter B))ᵀ * toReal (companion B) * toReal (coxeter B) =
      toReal (companion B) := by
    rw [← toReal_transpose, ← toReal_mul, ← toReal_mul,
      coxeter_preserves (companion_mul_coxeter hskew hup)]
  simp only [chiR]
  rw [← vecMul_transpose (toReal (coxeter B)) x, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, h]

/-! ### Connectedness and wildness -/

/-- Vertices `i, j` are joined by an arrow. -/
def Adj (B : Mat n) (i j : Fin n) : Prop := B i j ≠ 0

/-- The underlying graph is connected. -/
def IsConnected (B : Mat n) : Prop := ∀ i j, Relation.ReflTransGen (Adj B) i j

/-- The Coxeter polynomial over a ring. -/
noncomputable def coxPoly (R : Type*) [CommRing R] (B : Mat n) : R[X] :=
  (coxeter B).charpoly.map (Int.castRingHom R)

/-- Wild: the Coxeter matrix has an eigenvalue of modulus `> 1`. -/
def IsWild (B : Mat n) : Prop := ∃ μ : ℂ, (coxPoly ℂ B).IsRoot μ ∧ 1 < ‖μ‖

/-- Spectral data of a connected wild acyclic quiver (H5). -/
structure SpectralData (B : Mat n) where
  /-- The spectral radius. -/
  ρ : ℝ
  one_lt : 1 < ρ
  isRoot : (coxPoly ℝ B).IsRoot ρ
  simple : (coxPoly ℝ B).rootMultiplicity ρ = 1
  /-- `ρ` is the spectral radius. -/
  maximal : ∀ μ : ℂ, (coxPoly ℂ B).IsRoot μ → ‖μ‖ ≤ ρ
  /-- `y⁺`: `Φ y⁺ = ρ y⁺`. -/
  yp : Fin n → ℝ
  /-- `y⁻`: `Φ y⁻ = ρ⁻¹ y⁻`. -/
  ym : Fin n → ℝ
  yp_pos : ∀ i, 0 < yp i
  ym_pos : ∀ i, 0 < ym i
  yp_eig : toReal (coxeter B) *ᵥ yp = ρ • yp
  ym_eig : toReal (coxeter B) *ᵥ ym = ρ⁻¹ • ym

/-- **(H5), literature part** (de la Peña–Takane, *Spectral properties of Coxeter transformations
and applications*, Arch. Math. 55 (1990); Ringel, *The spectral radius of the Coxeter
transformations for a generalized Cartan matrix*, Math. Ann. 300 (1994)). For a connected wild
acyclic quiver, the spectral radius `ρ > 1` of `Φ` is a simple root of the Coxeter polynomial, and
there are eigenvectors `y^±` with positive coordinates for `ρ^{±1}`. -/
axiom spectralData_nonempty {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) : Nonempty (SpectralData B)

/-- **(H5), strict dominance** (writeup §2.3: A'Campo, Invent. Math. 33 (1976), for bipartite
orientations of trees, hence for all trees; **for quivers with cycles we found no reference** —
this is a claim, checked numerically on all test quivers). -/
axiom spectral_dominant {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) (μ : ℂ)
    (hμ : (coxPoly ℂ B).IsRoot μ) (hne : μ ≠ (sd.ρ : ℂ)) : ‖μ‖ < sd.ρ

/-! ### Classes of projectives and of the transjective component -/

/-- `[P_i]`: the vector with `χ₀([P_i], x) = x_i`, i.e. `U₀ᵀ [P_i] = e_i`. -/
def projClass (B : Mat n) (i : Fin n) : Vec n := (companionInv B)ᵀ *ᵥ simple i

lemma companion_transpose_mulVec_projClass (B : Mat n) (i : Fin n) :
    (companion B)ᵀ *ᵥ projClass B i = simple i := by
  rw [projClass, mulVec_mulVec, ← transpose_mul, companionInv_mul, transpose_one, one_mulVec]

/-- `χ₀([P_i], x) = x_i`. -/
lemma bil_projClass (B : Mat n) (i : Fin n) (x : Vec n) :
    bil (companion B) (projClass B i) x = x i := by
  simp only [bil]
  rw [dotProduct_mulVec, ← mulVec_transpose, companion_transpose_mulVec_projClass]
  simp [simple, dotProduct, Pi.single_apply]

/-- `[τ^m P_i] = Φ^m [P_i]`. -/
def tclass (B : Mat n) (m : ℤ) (i : Fin n) : Vec n :=
  coxPow (companion_isUnitri B) m *ᵥ projClass B i

/-! ### Perron functionals -/

variable {B : Mat n}

/-- `ℓ⁺ = χ₀(y⁻, -)` as a row vector. -/
def ellP (sd : SpectralData B) : Fin n → ℝ := sd.ym ᵥ* toReal (companion B)

/-- `ℓ⁻ = χ₀(y⁺, -)`. -/
def ellM (sd : SpectralData B) : Fin n → ℝ := sd.yp ᵥ* toReal (companion B)

/-- `p = -ℓ⁺`. -/
def pF (sd : SpectralData B) : Fin n → ℝ := -ellP sd

/-- `q = -ℓ⁻`. -/
def qF (sd : SpectralData B) : Fin n → ℝ := -ellM sd

lemma ellP_dot (sd : SpectralData B) (x : Fin n → ℝ) :
    ellP sd ⬝ᵥ x = chiR (companion B) sd.ym x := by
  simp [ellP, chiR, dotProduct_mulVec]

lemma ellM_dot (sd : SpectralData B) (x : Fin n → ℝ) :
    ellM sd ⬝ᵥ x = chiR (companion B) sd.yp x := by
  simp [ellM, chiR, dotProduct_mulVec]

/-- **Lemma `perron`(a)**: `ℓ⁺ ∘ Φ = ρ ℓ⁺`, `ℓ⁻ ∘ Φ = ρ⁻¹ ℓ⁻`. -/
lemma ellP_coxeter (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    (x : Fin n → ℝ) : ellP sd ⬝ᵥ (toReal (coxeter B) *ᵥ x) = sd.ρ * (ellP sd ⬝ᵥ x) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hy : toReal (coxeter B) *ᵥ (sd.ρ • sd.ym) = sd.ym := by
    rw [mulVec_smul, sd.ym_eig, smul_smul, mul_inv_cancel₀ hρ, one_smul]
  rw [ellP_dot, ellP_dot]
  conv_lhs => rw [← hy]
  rw [chiR_coxeter_coxeter hskew hup]
  simp [chiR, smul_dotProduct]

lemma ellM_coxeter (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    (x : Fin n → ℝ) : ellM sd ⬝ᵥ (toReal (coxeter B) *ᵥ x) = sd.ρ⁻¹ * (ellM sd ⬝ᵥ x) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hy : toReal (coxeter B) *ᵥ (sd.ρ⁻¹ • sd.yp) = sd.yp := by
    rw [mulVec_smul, sd.yp_eig, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  rw [ellM_dot, ellM_dot]
  conv_lhs => rw [← hy]
  rw [chiR_coxeter_coxeter hskew hup]
  simp [chiR, smul_dotProduct]

/-- **Lemma `perron`(b)**: `p([P_i]) = ρ⁻¹ y⁻_i > 0`. -/
lemma pF_projClass (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (i : Fin n) :
    ev (pF sd) (projClass B i) = sd.ρ⁻¹ * sd.ym i := by
  rw [ev_eq_dotProduct, pF, neg_dotProduct, ellP_dot, chiR_mulVec_coxeter hskew hup, sd.ym_eig,
    neg_neg]
  have : chiR (companion B) (vR (projClass B i)) (sd.ρ⁻¹ • sd.ym) =
      sd.ρ⁻¹ * chiR (companion B) (vR (projClass B i)) sd.ym := by
    simp [chiR, mulVec_smul, dotProduct_smul]
  rw [this]
  congr 1
  have h := companion_transpose_mulVec_projClass B i
  simp only [chiR]
  rw [dotProduct_mulVec, ← mulVec_transpose, ← toReal_transpose, toReal_mulVec, h]
  simp [vR, simple, dotProduct, Pi.single_apply]

/-- **Lemma `perron`(b)**: `q([P_i]) = ρ y⁺_i > 0`. -/
lemma qF_projClass (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (i : Fin n) :
    ev (qF sd) (projClass B i) = sd.ρ * sd.yp i := by
  rw [ev_eq_dotProduct, qF, neg_dotProduct, ellM_dot, chiR_mulVec_coxeter hskew hup, sd.yp_eig,
    neg_neg]
  have : chiR (companion B) (vR (projClass B i)) (sd.ρ • sd.yp) =
      sd.ρ * chiR (companion B) (vR (projClass B i)) sd.yp := by
    simp [chiR, mulVec_smul, dotProduct_smul]
  rw [this]
  congr 1
  have h := companion_transpose_mulVec_projClass B i
  simp only [chiR]
  rw [dotProduct_mulVec, ← mulVec_transpose, ← toReal_transpose, toReal_mulVec, h]
  simp [vR, simple, dotProduct, Pi.single_apply]

end QuiverMutation
