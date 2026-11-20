import QuiverMutation.DualRoots
import QuiverMutation.Comb.Weyl

/-!
# Lemma D in sign form (axiom-removal milestone M-A2, Theorem F1)

Blueprint `docs/axiom-removal/BLUEPRINT.md`, §3.1. Let `B⁰` be skew-symmetric and upper labelled,
`U = companion B⁰`, `χ₀(x, y) = bil U x y = xᵀ U y`, `Φ = coxeter B⁰`. For a seed `t = seedOf B⁰ ks`
write `c_a = t.cvec a` for its `c`-vectors and `d_a = dvec B⁰ ks a` for the right `χ₀`-dual basis
(`χ₀(d_a, c_b) = δ_ab`, `bil_dvec_cvec`). Then `e_a = -Φ d_a` is the left dual basis
(`χ₀(c_b, e_a) = δ_ab`, `leftDual_neg_coxeter`).

**Theorem F1.**
* (α) `dvec_nonpos_of_cvec_nonpos`: `c_a ≤ 0 → d_a ≤ 0` (refined: `d_a ≤ c_a`,
  `dvec_le_cvec_of_cvec_nonpos`);
* (β) `neg_coxeter_dvec_nonneg`: `c_a ≥ 0 → e_a ≥ 0` (refined: `c_a ≤ e_a`,
  `cvec_le_neg_coxeter_dvec`);
* (∗) `dvec_sign`: `d_a ≤ 0`, or `d_a = [P_i] = projClass B⁰ i` for some `i`;
* (∗∗) `cvec_eq_simple_of_dvec_eq_projClass`: at a source `k`, `d_a = [P_k]` forces `c_a = e_k`;
* row `k` of `gmat B⁰ ks` at a source `k`: `gmat_row_signCoherent_source`,
  `gmat_row_pos_iff_source` (and `gmat_row_source_eq`: the row is `e_aᵀ` if `d_a = [P_k]`).

**Proof.** List the `c`-vectors in the order `τ` of `seedGram` (`IsGramOrder`): the Gram matrix
`G = (χ₀(c_{τa}, c_{τb}))_{a,b}` (`cgram`) is upper unitriangular, the positive `c`-vectors come
first, and by Speyer–Thomas condition (2) `G_ab ≤ 0` for `a < b` when `c_{τa}`, `c_{τb}` have the
same sign. With `X = G⁻¹`, `D_τ = C_τ Xᵀ` and `E_τ = C_τ X` (`dvec_eq_cmat_gram`, by uniqueness of
the dual bases). The inverse `X` of an upper unitriangular `G` is upper unitriangular, and
`X_ab ≥ 0` as soon as `G_cd ≤ 0` for all `a ≤ c < d ≤ b` (`unitri_block_inv_nonneg`; downward
induction with the row expansion `X_ab = δ_ab - Σ_{c>a} G_ac X_cb`, which replaces the Neumann
series of the blueprint). Since the negative `c`-vectors form a final segment and the positive ones
an initial segment, `d_{τa} = Σ_{b ≥ a} X_ab c_{τb}` gives (α′) and `e_{τa} = Σ_{b ≤ a} X_ba c_{τb}`
gives (β′). (∗) is (α), or (β) followed by the inversion set of `Φ⁻¹` (M-A1,
`coxeter_inv_nonneg_or_eq_injClass`): `d_a = -Φ⁻¹ e_a`, and `Φ⁻¹ e_a ≤ 0` only for
`e_a = [I_i]`, where `-Φ⁻¹[I_i] = [P_i]`. (∗∗) is (β′) with `e_a = -Φ[P_k] = [I_k] = e_k` at a
source. At a source, column `k` of `U` is `e_k`, so
`gmat B⁰ ks k b = d_b(k)` (`gmat_apply_source`), and `[P_j](k) = δ_jk`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Inverses of upper unitriangular matrices -/

section Unitri

variable {G X : Mat n} (hG : IsUnitri G) (hX : G * X = 1)
include hG hX

/-- Row expansion of `G X = 1` for upper unitriangular `G`: `X_ab = δ_ab - Σ_{c>a} G_ac X_cb`. -/
lemma unitri_inv_expand (a b : Fin n) :
    X a b = (if a = b then 1 else 0) - ∑ c, if a < c then G a c * X c b else 0 := by
  have h := congrFun (congrFun hX a) b
  rw [mul_apply, one_apply] at h
  have hsplit : ∑ c, G a c * X c b =
      ∑ c, ((if a = c then X c b else 0) + if a < c then G a c * X c b else 0) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy c a with hca | rfl | hca
    · rw [hG.lower a c hca, if_neg (ne_of_gt hca), if_neg (not_lt_of_gt hca)]; ring
    · rw [hG.diag, if_pos rfl, if_neg (lt_irrefl _)]; ring
    · rw [if_neg (ne_of_lt hca), if_pos hca]; ring
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq] at h
  simp only [Finset.mem_univ, if_true] at h
  linarith

/-- The inverse of an upper unitriangular matrix is upper triangular. -/
lemma unitri_inv_lower : ∀ a b : Fin n, b < a → X a b = 0 := by
  intro a
  induction a using WellFoundedGT.induction with
  | _ a ih =>
    intro b hba
    rw [unitri_inv_expand hG hX, if_neg (ne_of_gt hba)]
    rw [Finset.sum_eq_zero fun c _ => ?_]
    · simp
    · split_ifs with hac
      · rw [ih c hac b (lt_trans hba hac), mul_zero]
      · rfl

/-- ... with unit diagonal. -/
lemma unitri_inv_diag (a : Fin n) : X a a = 1 := by
  rw [unitri_inv_expand hG hX, if_pos rfl, Finset.sum_eq_zero fun c _ => ?_]
  · simp
  · split_ifs with hac
    · rw [unitri_inv_lower hG hX c a hac, mul_zero]
    · rfl

/-- **Block sign lemma** (the blueprint's Neumann-series step, in interval form): if `G` is upper
unitriangular, `G X = 1`, and `G_cd ≤ 0` for all `a ≤ c < d ≤ b`, then `X_ab ≥ 0`. For a final
(resp. initial) segment `N` of indices on which the off-diagonal entries of `G` are `≤ 0`, this
gives `X_ab ≥ 0` for all `a, b ∈ N`, i.e. `(G_N)⁻¹ = Σ_k M^k ≥ 0`. -/
theorem unitri_block_inv_nonneg :
    ∀ a b : Fin n, (∀ c d, a ≤ c → c < d → d ≤ b → G c d ≤ 0) → 0 ≤ X a b := by
  intro a
  induction a using WellFoundedGT.induction with
  | _ a ih =>
    intro b hneg
    rw [unitri_inv_expand hG hX]
    have hsum : ∑ c, (if a < c then G a c * X c b else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun c _ => ?_
      split_ifs with hac
      · rcases lt_or_ge b c with hbc | hcb
        · rw [unitri_inv_lower hG hX c b hbc, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (hneg a c le_rfl hac hcb)
            (ih c hac b fun c' d' h1 h2 h3 => hneg c' d' (le_trans hac.le h1) h2 h3)
      · exact le_rfl
    split_ifs <;> linarith

end Unitri

/-! ### The right and left dual bases of the `c`-vectors -/

section Duals

/-- The Gram matrix of two families of vectors. -/
lemma transpose_colMat_mul_mul_colMat_apply (U : Mat n) (v w : Fin n → Vec n) (a b : Fin n) :
    ((colMat v)ᵀ * U * colMat w) a b = bil U (v a) (w b) := by
  simp only [mul_apply, transpose_apply, colMat, of_apply, bil, mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `Aᵀ M = 1` and `Bᵀ M = 1` force `A = B`. -/
lemma eq_of_transpose_mul_eq_one {A B M : Mat n} (hA : Aᵀ * M = 1) (hB : Bᵀ * M = 1) : A = B := by
  have hMB : M * Bᵀ = 1 := mul_eq_one_comm.1 hB
  have : Aᵀ = Bᵀ := by
    calc Aᵀ = Aᵀ * (M * Bᵀ) := by rw [hMB, Matrix.mul_one]
      _ = Bᵀ := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  exact transpose_injective this

/-- `M A = 1` and `M B = 1` force `A = B`. -/
lemma eq_of_mul_eq_one {A B M : Mat n} (hA : M * A = 1) (hB : M * B = 1) : A = B := by
  have hAM : A * M = 1 := mul_eq_one_comm.1 hA
  calc A = A * (M * B) := by rw [hB, Matrix.mul_one]
    _ = B := by rw [← Matrix.mul_assoc, hAM, Matrix.one_mul]

/-- The `χ₀`-Gram matrix `C_τᵀ U₀ C_τ` of the `c`-vectors of `seedOf B0 ks` listed in the order
`τ`: its entries are `χ₀(c_{τa}, c_{τb})` (`cgram_apply`). -/
def cgram (B0 : Mat n) (ks : List (Fin n)) (τ : Equiv.Perm (Fin n)) : Mat n :=
  (colMat fun a => (seedOf B0 ks).cvec (τ a))ᵀ * companion B0 *
    colMat fun a => (seedOf B0 ks).cvec (τ a)

lemma cgram_apply (B0 : Mat n) (ks : List (Fin n)) (τ : Equiv.Perm (Fin n)) (a b : Fin n) :
    cgram B0 ks τ a b =
      bil (companion B0) ((seedOf B0 ks).cvec (τ a)) ((seedOf B0 ks).cvec (τ b)) :=
  transpose_colMat_mul_mul_colMat_apply _ _ _ a b

/-- An order `τ` of the `c`-vectors as produced by `seedGram`: `χ₀(c_{τb}, c_{τa}) = 0` for `a < b`,
and no negative `c`-vector precedes a positive one. -/
structure IsGramOrder (B0 : Mat n) (ks : List (Fin n)) (τ : Equiv.Perm (Fin n)) : Prop where
  lower : ∀ a b, a < b →
    bil (companion B0) ((seedOf B0 ks).cvec (τ b)) ((seedOf B0 ks).cvec (τ a)) = 0
  posFirst : ∀ a b, a < b →
    ¬ (Nonpos ((seedOf B0 ks).cvec (τ a)) ∧ Nonneg ((seedOf B0 ks).cvec (τ b)))

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n))
include hskew hup

theorem exists_isGramOrder : ∃ τ, IsGramOrder B0 ks τ :=
  let ⟨τ, h1, h2⟩ := seedGram hskew hup ks
  ⟨τ, ⟨h1, h2⟩⟩

/-- `χ₀(d_a, c_b) = δ_ab`: the `d`-vectors are the right `χ₀`-dual basis of the `c`-vectors. -/
theorem bil_dvec_cvec (a b : Fin n) :
    bil (companion B0) (dvec B0 ks a) ((seedOf B0 ks).cvec b) = if a = b then 1 else 0 := by
  have := congrFun (congrFun (dualBasis_spec hskew hup ks) a) b
  simp only [mul_apply, transpose_apply, one_apply] at this
  rw [← this]
  simp only [bil, dvec, Seed.cvec, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The left dual basis.** `e_a = -Φ d_a` satisfies `χ₀(c_b, e_a) = δ_ab`: since `U₀Φ = -U₀ᵀ`,
`c_bᵀ U₀ (-Φ d_a) = c_bᵀ U₀ᵀ d_a = χ₀(d_a, c_b)`. -/
theorem leftDual_neg_coxeter (a b : Fin n) :
    bil (companion B0) ((seedOf B0 ks).cvec b) (-(coxeter B0 *ᵥ dvec B0 ks a)) =
      if a = b then 1 else 0 := by
  rw [← bil_dvec_cvec hskew hup ks a b]
  simp only [bil]
  rw [mulVec_neg, mulVec_mulVec, companion_mul_coxeter hskew hup, neg_mulVec, neg_neg,
    dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- **Uniqueness of the right dual basis**: if `χ₀(x, c_b) = δ_ab` for all `b`, then `x = d_a`. -/
theorem eq_dvec_of_bil {a : Fin n} {x : Vec n}
    (hx : ∀ b, bil (companion B0) x ((seedOf B0 ks).cvec b) = if a = b then 1 else 0) :
    x = dvec B0 ks a := by
  have key : colMat (Function.update (dvec B0 ks) a x) = colMat (dvec B0 ks) := by
    apply eq_of_transpose_mul_eq_one (M := companion B0 * colMat (seedOf B0 ks).cvec)
    · ext b c
      rw [← Matrix.mul_assoc, transpose_colMat_mul_mul_colMat_apply, one_apply]
      rcases eq_or_ne b a with rfl | hb
      · rw [Function.update_self, hx]
      · rw [Function.update_of_ne hb, bil_dvec_cvec hskew hup]
    · ext b c
      rw [← Matrix.mul_assoc, transpose_colMat_mul_mul_colMat_apply, one_apply,
        bil_dvec_cvec hskew hup]
  funext i
  have := congrFun (congrFun key i) a
  simpa [colMat] using this

/-- The Gram matrix in a `seedGram` order is upper unitriangular: `χ₀(c, c) = 1` for a real root. -/
theorem IsGramOrder.cgram_isUnitri {τ : Equiv.Perm (Fin n)} (hτ : IsGramOrder B0 ks τ) :
    IsUnitri (cgram B0 ks τ) where
  diag a := by
    have hr := ((speyerThomas' B0 hskew hup (seedOf B0 ks).cvec).1 ⟨ks, 1, fun _ => rfl⟩).1 (τ a)
    have h2 := hr.bil_self (isCartanLike_cartan hskew)
    rw [bil_cartan_eq (fun h1 h2 => cartan_eq_companion_add h1 h2) hskew hup] at h2
    rw [cgram_apply]; omega
  lower a b hba := by rw [cgram_apply]; exact hτ.lower b a hba

/-- Same-sign entries above the diagonal are `≤ 0` (Speyer–Thomas condition (2)). -/
theorem IsGramOrder.cgram_nonpos {τ : Equiv.Perm (Fin n)} (hτ : IsGramOrder B0 ks τ) {a b : Fin n}
    (hab : a < b) (hs : SameSign ((seedOf B0 ks).cvec (τ a)) ((seedOf B0 ks).cvec (τ b))) :
    cgram B0 ks τ a b ≤ 0 := by
  have hob := ((speyerThomas' B0 hskew hup (seedOf B0 ks).cvec).1 ⟨ks, 1, fun _ => rfl⟩).2.1
  have h := hob (τ a) (τ b) (τ.injective.ne (ne_of_lt hab)) hs
  rw [bil_cartan_eq (fun h1 h2 => cartan_eq_companion_add h1 h2) hskew hup, hτ.lower a b hab,
    add_zero] at h
  rwa [cgram_apply]

/-- **`D_τ = C_τ G^{-T}` and `E_τ = C_τ G⁻¹`** (permuted form): with `C_τ`, `D_τ`, `E_τ` the
matrices with columns `c_{τa}`, `d_{τa}`, `e_{τa} = -Φ d_{τa}`, and `G = cgram B0 ks τ`. -/
theorem dvec_eq_cmat_gram {τ : Equiv.Perm (Fin n)} (hG : IsUnitri (cgram B0 ks τ)) :
    colMat (fun a => dvec B0 ks (τ a)) =
        colMat (fun a => (seedOf B0 ks).cvec (τ a)) * ((cgram B0 ks τ)⁻¹)ᵀ ∧
      colMat (fun a => -(coxeter B0 *ᵥ dvec B0 ks (τ a))) =
        colMat (fun a => (seedOf B0 ks).cvec (τ a)) * (cgram B0 ks τ)⁻¹ := by
  have hdet : IsUnit (cgram B0 ks τ).det := by rw [det_eq_one_of_unitri hG]; exact isUnit_one
  constructor
  · apply eq_of_transpose_mul_eq_one
      (M := companion B0 * colMat fun a => (seedOf B0 ks).cvec (τ a))
    · ext a b
      rw [← Matrix.mul_assoc, transpose_colMat_mul_mul_colMat_apply, bil_dvec_cvec hskew hup,
        one_apply]
      simp only [EmbeddingLike.apply_eq_iff_eq]
    · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (companion B0)]
      exact nonsing_inv_mul _ hdet
  · apply eq_of_mul_eq_one
      (M := (colMat fun a => (seedOf B0 ks).cvec (τ a))ᵀ * companion B0)
    · ext a b
      rw [transpose_colMat_mul_mul_colMat_apply, leftDual_neg_coxeter hskew hup, one_apply]
      rcases eq_or_ne a b with rfl | hab
      · simp
      · simp [hab, Ne.symm hab]
    · rw [← Matrix.mul_assoc]
      exact mul_nonsing_inv _ hdet

/-- Column form of `D_τ = C_τ Xᵀ` (`X = G⁻¹`): `d_{τa} = Σ_b X_ab c_{τb}`. -/
lemma dvec_perm_apply {τ : Equiv.Perm (Fin n)} (hG : IsUnitri (cgram B0 ks τ)) (a i : Fin n) :
    dvec B0 ks (τ a) i = ∑ b, (seedOf B0 ks).cvec (τ b) i * (cgram B0 ks τ)⁻¹ a b := by
  have := congrFun (congrFun (dvec_eq_cmat_gram hskew hup ks hG).1 i) a
  simpa [colMat, mul_apply] using this

/-- Column form of `E_τ = C_τ X` (`X = G⁻¹`): `e_{τa} = Σ_b X_ba c_{τb}`. -/
lemma leftDual_perm_apply {τ : Equiv.Perm (Fin n)} (hG : IsUnitri (cgram B0 ks τ)) (a i : Fin n) :
    (-(coxeter B0 *ᵥ dvec B0 ks (τ a))) i =
      ∑ b, (seedOf B0 ks).cvec (τ b) i * (cgram B0 ks τ)⁻¹ b a := by
  have := congrFun (congrFun (dvec_eq_cmat_gram hskew hup ks hG).2 i) a
  simpa [colMat, mul_apply] using this

/-- In a `seedGram` order, everything after a negative `c`-vector is negative. -/
lemma IsGramOrder.nonpos_of_le {τ : Equiv.Perm (Fin n)} (hτ : IsGramOrder B0 ks τ) {a b : Fin n}
    (hab : a ≤ b) (ha : Nonpos ((seedOf B0 ks).cvec (τ a))) :
    Nonpos ((seedOf B0 ks).cvec (τ b)) := by
  rcases hab.lt_or_eq with h | rfl
  · rcases cvec_signCoherent hskew hup ks (τ b) with hb | hb
    · exact absurd ⟨ha, hb⟩ (hτ.posFirst a b h)
    · exact hb
  · exact ha

/-- In a `seedGram` order, everything before a positive `c`-vector is positive. -/
lemma IsGramOrder.nonneg_of_le {τ : Equiv.Perm (Fin n)} (hτ : IsGramOrder B0 ks τ) {a b : Fin n}
    (hab : a ≤ b) (hb : Nonneg ((seedOf B0 ks).cvec (τ b))) :
    Nonneg ((seedOf B0 ks).cvec (τ a)) := by
  rcases hab.lt_or_eq with h | rfl
  · rcases cvec_signCoherent hskew hup ks (τ a) with ha | ha
    · exact ha
    · exact absurd ⟨ha, hb⟩ (hτ.posFirst a b h)
  · exact hb

end Duals

/-! ### Theorem F1 -/

section Signs

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n))
include hskew hup

/-- **(α′)** If `c_a ≤ 0` then `d_a ≤ c_a`. -/
theorem dvec_le_cvec_of_cvec_nonpos {a : Fin n} (h : Nonpos ((seedOf B0 ks).cvec a)) (i : Fin n) :
    dvec B0 ks a i ≤ (seedOf B0 ks).cvec a i := by
  obtain ⟨τ, hτ⟩ := exists_isGramOrder hskew hup ks
  have hG := hτ.cgram_isUnitri hskew hup ks
  have hGX : cgram B0 ks τ * (cgram B0 ks τ)⁻¹ = 1 :=
    mul_nonsing_inv _ (by rw [det_eq_one_of_unitri hG]; exact isUnit_one)
  obtain ⟨a, rfl⟩ := τ.surjective a
  rw [dvec_perm_apply hskew hup ks hG]
  calc ∑ b, (seedOf B0 ks).cvec (τ b) i * (cgram B0 ks τ)⁻¹ a b
      ≤ ∑ b, (seedOf B0 ks).cvec (τ b) i * (if a = b then 1 else 0) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rcases lt_trichotomy b a with hb | rfl | hb
        · rw [unitri_inv_lower hG hGX a b hb, if_neg (ne_of_gt hb)]
        · rw [unitri_inv_diag hG hGX, if_pos rfl]
        · rw [if_neg (ne_of_lt hb), mul_zero]
          refine mul_nonpos_of_nonpos_of_nonneg (hτ.nonpos_of_le hskew hup ks hb.le h i) ?_
          refine unitri_block_inv_nonneg hG hGX a b fun c d h1 h2 _ => ?_
          exact hτ.cgram_nonpos hskew hup ks h2 (Or.inr ⟨hτ.nonpos_of_le hskew hup ks h1 h,
            hτ.nonpos_of_le hskew hup ks (h1.trans h2.le) h⟩)
    _ = (seedOf B0 ks).cvec (τ a) i := by simp

/-- **(α)** If `c_a ≤ 0` then `d_a ≤ 0`. -/
theorem dvec_nonpos_of_cvec_nonpos {a : Fin n} (h : Nonpos ((seedOf B0 ks).cvec a)) :
    Nonpos (dvec B0 ks a) :=
  fun i => (dvec_le_cvec_of_cvec_nonpos hskew hup ks h i).trans (h i)

/-- **(β′)** If `c_a ≥ 0` then `c_a ≤ e_a = -Φ d_a`. -/
theorem cvec_le_neg_coxeter_dvec {a : Fin n} (h : Nonneg ((seedOf B0 ks).cvec a)) (i : Fin n) :
    (seedOf B0 ks).cvec a i ≤ (-(coxeter B0 *ᵥ dvec B0 ks a)) i := by
  obtain ⟨τ, hτ⟩ := exists_isGramOrder hskew hup ks
  have hG := hτ.cgram_isUnitri hskew hup ks
  have hGX : cgram B0 ks τ * (cgram B0 ks τ)⁻¹ = 1 :=
    mul_nonsing_inv _ (by rw [det_eq_one_of_unitri hG]; exact isUnit_one)
  obtain ⟨a, rfl⟩ := τ.surjective a
  rw [leftDual_perm_apply hskew hup ks hG]
  calc (seedOf B0 ks).cvec (τ a) i
      = ∑ b, (seedOf B0 ks).cvec (τ b) i * (if b = a then 1 else 0) := by simp
    _ ≤ ∑ b, (seedOf B0 ks).cvec (τ b) i * (cgram B0 ks τ)⁻¹ b a := by
        refine Finset.sum_le_sum fun b _ => ?_
        rcases lt_trichotomy b a with hb | rfl | hb
        · rw [if_neg (ne_of_lt hb), mul_zero]
          refine mul_nonneg (hτ.nonneg_of_le hskew hup ks hb.le h i) ?_
          refine unitri_block_inv_nonneg hG hGX b a fun c d _ h2 h3 => ?_
          exact hτ.cgram_nonpos hskew hup ks h2 (Or.inl ⟨hτ.nonneg_of_le hskew hup ks
            (h2.le.trans h3) h, hτ.nonneg_of_le hskew hup ks h3 h⟩)
        · rw [unitri_inv_diag hG hGX, if_pos rfl]
        · rw [unitri_inv_lower hG hGX b a hb, if_neg (ne_of_gt hb)]

/-- **(β)** If `c_a ≥ 0` then `e_a = -Φ d_a ≥ 0`. -/
theorem neg_coxeter_dvec_nonneg {a : Fin n} (h : Nonneg ((seedOf B0 ks).cvec a)) :
    Nonneg (-(coxeter B0 *ᵥ dvec B0 ks a)) :=
  fun i => (h i).trans (cvec_le_neg_coxeter_dvec hskew hup ks h i)

/-- `Φ⁻¹ e_a = -d_a`. -/
lemma coxPow_neg_one_mulVec_leftDual (a : Fin n) :
    coxPow (companion_isUnitri B0) (-1) *ᵥ -(coxeter B0 *ᵥ dvec B0 ks a) = -dvec B0 ks a := by
  rw [mulVec_neg, mulVec_mulVec, coxPow_neg_one_mul_coxeter hskew hup, one_mulVec]

/-- **(∗) Lemma D, sign form.** Every `d`-vector is `≤ 0` or a projective class `[P_i]`. -/
theorem dvec_sign (a : Fin n) : Nonpos (dvec B0 ks a) ∨ ∃ i, dvec B0 ks a = projClass B0 i := by
  rcases cvec_signCoherent hskew hup ks a with h | h
  · have hr : IsRealRoot (cartan B0) (-(coxeter B0 *ᵥ dvec B0 ks a)) :=
      (isRealRoot_wordProd (List.finRange n) (dvec_isRealRoot hskew hup ks a)).neg
        (isCartanLike_cartan hskew)
    rcases coxeter_inv_nonneg_or_eq_injClass hskew hup hr (neg_coxeter_dvec_nonneg hskew hup ks h)
      with h' | ⟨i, hi⟩
    · left
      intro j
      have := h' j
      rw [coxPow_neg_one_mulVec_leftDual hskew hup ks, Pi.neg_apply] at this
      linarith
    · right
      refine ⟨i, ?_⟩
      rw [← neg_neg (dvec B0 ks a), ← coxPow_neg_one_mulVec_leftDual hskew hup ks, hi,
        coxPow_neg_one_mulVec_injClass hskew hup, neg_neg]
  · exact Or.inl (dvec_nonpos_of_cvec_nonpos hskew hup ks h)

/-- **(∗∗)** At a source `k` (no arrow ends at `k`), `d_a = [P_k]` forces `c_a = e_k`. -/
theorem cvec_eq_simple_of_dvec_eq_projClass {k a : Fin n} (hk : ∀ i, B0 i k ≤ 0)
    (h : dvec B0 ks a = projClass B0 k) : (seedOf B0 ks).cvec a = simple k := by
  have hdk : dvec B0 ks a k = 1 := by rw [h, projClass_self]
  -- `c_a ≥ 0`, since `c_a ≤ 0` would give `d_a ≤ 0` by (α)
  have hc : Nonneg ((seedOf B0 ks).cvec a) := by
    rcases cvec_signCoherent hskew hup ks a with hc | hc
    · exact hc
    · have := dvec_nonpos_of_cvec_nonpos hskew hup ks hc k
      rw [hdk] at this; norm_num at this
  -- `e_a = -Φ[P_k] = [I_k] = e_k`
  have he : -(coxeter B0 *ᵥ dvec B0 ks a) = simple k := by
    rw [h, coxeter_mulVec_projClass hskew hup, neg_neg, injClass_eq_simple_of_source hup hk]
  have hle := cvec_le_neg_coxeter_dvec hskew hup ks hc
  rw [he] at hle
  have hr := ((speyerThomas' B0 hskew hup (seedOf B0 ks).cvec).1 ⟨ks, 1, fun _ => rfl⟩).1 a
  have hoff : ∀ i, i ≠ k → (seedOf B0 ks).cvec a i = 0 := fun i hi =>
    le_antisymm (by simpa [simple, Pi.single_apply, hi] using hle i) (hc i)
  have hkk : (seedOf B0 ks).cvec a k = 1 := by
    have h1 : (seedOf B0 ks).cvec a k ≤ 1 := by simpa [simple] using hle k
    rcases (show (seedOf B0 ks).cvec a k = 0 ∨ (seedOf B0 ks).cvec a k = 1 by
      have := hc k; omega) with h0 | h0
    · exfalso
      have hzero : (seedOf B0 ks).cvec a = 0 := funext fun i => by
        by_cases hi : i = k
        · rw [hi, h0]; rfl
        · exact hoff i hi
      have := hr.bil_self (isCartanLike_cartan hskew)
      simp [hzero, bil] at this
    · exact h0
  funext i
  by_cases hi : i = k
  · rw [hi, hkk]; simp [simple]
  · rw [hoff i hi]; simp [simple, hi]

end Signs

/-! ### Row `k` of the `G`-matrix at a source `k` -/

section SourceRow

variable {B0 : Mat n} {k : Fin n}

/-- At a source `k`, column `k` of `U₀` is `e_k`. -/
lemma companion_apply_source (hup : UpperLabelled B0) (hk : ∀ i, B0 i k ≤ 0) (i : Fin n) :
    companion B0 i k = if i = k then 1 else 0 := by
  simp only [companion]
  rcases lt_trichotomy i k with h | rfl | h
  · rw [if_neg (ne_of_lt h), if_pos h, if_neg (ne_of_lt h), le_antisymm (hk i) (hup i k h),
      neg_zero]
  · simp
  · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), if_neg (ne_of_gt h)]

/-- At a source `k`, `[P_j](k) = δ_jk`. -/
lemma projClass_apply_source (hup : UpperLabelled B0) (hk : ∀ i, B0 i k ≤ 0) (j : Fin n) :
    projClass B0 j k = if j = k then 1 else 0 := by
  rw [projClass_apply, ← injClass_apply, injClass_eq_simple_of_source hup hk]
  simp [simple, Pi.single_apply]

/-- At a source `k`, row `k` of `G = U₀ᵀ D` is row `k` of `D`: `g_b(k) = d_b(k)`. -/
lemma gmat_apply_source (hup : UpperLabelled B0) (hk : ∀ i, B0 i k ≤ 0) (ks : List (Fin n))
    (b : Fin n) : gmat B0 ks k b = dvec B0 ks b k := by
  have := congrFun (companion_transpose_mulVec_dvec B0 ks b) k
  simp only [gvec, mulVec, dotProduct, transpose_apply, companion_apply_source hup hk] at this
  rw [← this]
  simp

variable (hskew : IsSkew B0) (hup : UpperLabelled B0) (hk : ∀ i, B0 i k ≤ 0) (ks : List (Fin n))
include hskew hup hk

/-- If `d_a = [P_k]` at a source `k`, then row `k` of `gmat B0 ks` is `e_aᵀ` (from (∗∗) and
`GᵀC = 1`). -/
theorem gmat_row_source_eq {a : Fin n} (h : dvec B0 ks a = projClass B0 k) (b : Fin n) :
    gmat B0 ks k b = if b = a then 1 else 0 := by
  have hc := cvec_eq_simple_of_dvec_eq_projClass hskew hup ks hk h
  have := congrFun (congrFun (gmat_transpose_mul_cmat hskew hup ks) b) a
  rw [mul_apply, one_apply] at this
  rw [← this]
  have hC : ∀ i, (seedOf B0 ks).C i a = if i = k then 1 else 0 := fun i => by
    have := congrFun hc i
    simp only [Seed.cvec] at this
    rw [this]; simp [simple, Pi.single_apply]
  simp [transpose_apply, hC]

/-- **Row `k` of `G` at a source `k` is sign-coherent.** -/
theorem gmat_row_signCoherent_source :
    (∀ b, 0 ≤ gmat B0 ks k b) ∨ (∀ b, gmat B0 ks k b ≤ 0) := by
  by_cases hex : ∃ a, dvec B0 ks a = projClass B0 k
  · obtain ⟨a, ha⟩ := hex
    left
    intro b
    rw [gmat_row_source_eq hskew hup hk ks ha]
    split_ifs <;> norm_num
  · right
    intro b
    rw [gmat_apply_source hup hk]
    rcases dvec_sign hskew hup ks b with hb | ⟨j, hj⟩
    · exact hb k
    · have hjk : j ≠ k := fun e => hex ⟨b, e ▸ hj⟩
      rw [hj, projClass_apply_source hup hk, if_neg hjk]

/-- **Row `k` of `G` at a source `k` has a positive entry iff `[P_k]` is a `d`-vector.** -/
theorem gmat_row_pos_iff_source :
    (∃ b, 0 < gmat B0 ks k b) ↔ ∃ a, dvec B0 ks a = projClass B0 k := by
  constructor
  · rintro ⟨b, hb⟩
    rw [gmat_apply_source hup hk] at hb
    rcases dvec_sign hskew hup ks b with hb' | ⟨j, hj⟩
    · exact absurd (hb' k) (not_le.2 hb)
    · refine ⟨b, ?_⟩
      rw [hj] at hb ⊢
      rw [projClass_apply_source hup hk] at hb
      by_cases hjk : j = k
      · rw [hjk]
      · rw [if_neg hjk] at hb; exact absurd hb (lt_irrefl 0)
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [gmat_apply_source hup hk, ha, projClass_self]
    norm_num

end SourceRow

end QuiverMutation
