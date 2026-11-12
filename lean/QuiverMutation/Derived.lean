import QuiverMutation.Spectral
import QuiverMutation.TheoremA

/-!
# A model of `D^b(mod kQ₀)` (writeup §2.3, facts (H1)–(H4))

The representation theory used by the writeup is packaged as a structure `DerivedModel B`: a type of
indecomposable objects up to isomorphism, with classes in `K₀ = ℤⁿ`, the shift `[1]`, the
Auslander–Reiten translation `τ`, and `hom X Y = dim Hom(X, Y)`. Each field is a standard fact about
the bounded derived category of a connected wild path algebra, with the source given in its
docstring. The axiom `derivedModel_nonempty` asserts that such a model exists. It is true because
`D^b(mod kQ₀)` itself is one.

The transjective component is indexed concretely by `ℤ × Fin n`: `tobj (m, i) = τ^m P_i`, with class
`Φ^m [P_i]`. Its Auslander–Reiten quiver `ℤQ₀ᵒᵖ` is the concrete relation `TArrow`: for each arrow
`i → j` of `Q₀`, arrows `(m, j) → (m, i)` and `(m, i) → (m - 1, j)`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The arrows of the Auslander–Reiten quiver `ℤQ₀ᵒᵖ` of the transjective component, in the
indexing `(m, i) ↦ τ^m P_i`. -/
inductive TArrow (B : Mat n) : ℤ × Fin n → ℤ × Fin n → Prop
  | down (m : ℤ) {i j : Fin n} (h : 0 < B i j) : TArrow B (m, j) (m, i)
  | up (m : ℤ) {i j : Fin n} (h : 0 < B i j) : TArrow B (m, i) (m - 1, j)

/-- Paths in `ℤQ₀ᵒᵖ`. -/
def TPath (B : Mat n) : ℤ × Fin n → ℤ × Fin n → Prop := Relation.ReflTransGen (TArrow B)

/-- Sections of `ℤQ₀ᵒᵖ` (writeup §5.4), as functions `k` with `x_i = τ^{k_i} P_i`: for every arrow
`i → j` of `Q₀`, `k_i - k_j ∈ {0, 1}`. -/
def IsSection (B : Mat n) (k : Fin n → ℤ) : Prop :=
  ∀ i j, 0 < B i j → k i - k j = 0 ∨ k i - k j = 1

/-- A model of the indecomposable objects of `D^b(mod kQ₀)` for the upper labelled acyclic quiver
`B` (`b_ij` arrows `i → j`). Fields are standard facts; sources: [Ha88] D. Happel, *Triangulated
categories in the representation theory of finite-dimensional algebras*, LMS LN 119; [Ri84] C. M.
Ringel, *Tame algebras and integral quadratic forms*, LNM 1099; [Bo89] A. Bondal,
*Representations of associative algebras and coherent sheaves*; [CB93] W. Crawley-Boevey,
*Exceptional sequences of representations of quivers*; [dlPT90] (for `dlPT_plus`/`dlPT_minus`: the
zbMATH review of [dlPT90] states the theorem for bipartite `Δ`; the general statement is in
Lenzing–de la Peña, arXiv:0805.1018, §1 (ii)(d),(e)); [Ka80] V. Kac, *Infinite root systems,
representations of graphs and invariant theory*. -/
structure DerivedModel (B : Mat n) where
  /-- Isomorphism classes of indecomposable objects. -/
  Obj : Type
  /-- Class in `K₀(D) = ℤⁿ` (basis: simple modules). -/
  cls : Obj → Vec n
  /-- The shift `X ↦ X[1]`. -/
  sh : Equiv.Perm Obj
  /-- The Auslander–Reiten translation, an autoequivalence. -/
  tau : Equiv.Perm Obj
  /-- `dim_k Hom(X, Y)`. -/
  hom : Obj → Obj → ℕ
  /-- The indecomposable projective modules. -/
  P : Fin n → Obj
  /-- Modules (objects of the standard heart). -/
  IsMod : Obj → Prop
  -- classes
  cls_sh : ∀ X, cls (sh X) = -cls X
  /-- `[τX] = Φ[X]` [Ha88, I.5]. -/
  cls_tau : ∀ X, cls (tau X) = coxeter B *ᵥ cls X
  /-- `dim Hom(P_i, M) = (dim M)_i`. -/
  cls_P : ∀ i, cls (P i) = projClass B i
  -- autoequivalences and Serre duality
  sh_tau : ∀ X, sh (tau X) = tau (sh X)
  hom_sh : ∀ X Y, hom (sh X) (sh Y) = hom X Y
  hom_tau : ∀ X Y, hom (tau X) (tau Y) = hom X Y
  /-- Serre duality `Hom(X, Y[1]) ≅ D Hom(Y, τX)` [Ha88, I.4.6]. -/
  serre : ∀ X Y, hom X (sh Y) = hom Y (tau X)
  /-- Indecomposable objects are nonzero. -/
  hom_self : ∀ X, 1 ≤ hom X X
  -- (H1): hereditary heart
  /-- Every indecomposable object is `M[r]` for an indecomposable module `M` [Ha88, I.5.2]. -/
  mod_decomp : ∀ X, ∃ M, ∃ r : ℤ, IsMod M ∧ X = (sh ^ r) M
  mod_unique : ∀ M N (r s : ℤ), IsMod M → IsMod N → (sh ^ r) M = (sh ^ s) N → r = s
  /-- Hereditary: `Hom(M, N[r]) = Ext^r(M, N) = 0` unless `r ∈ {0, 1}`. -/
  hom_mod_vanish : ∀ M N (r : ℤ), IsMod M → IsMod N → r ≠ 0 → r ≠ 1 → hom M ((sh ^ r) N) = 0
  /-- Euler form: `χ₀(dim M, dim N) = dim Hom(M, N) - dim Ext¹(M, N)`. -/
  euler : ∀ M N, IsMod M → IsMod N →
    bil (companion B) (cls M) (cls N) = (hom M N : ℤ) - hom M (sh N)
  P_mod : ∀ i, IsMod (P i)
  /-- Classes of modules are dimension vectors. -/
  cls_mod_nonneg : ∀ M, IsMod M → Nonneg (cls M)
  -- (H2): the transjective component
  /-- `τ^m P_i` is a preprojective module for `m ≤ 0` [Ri84, 2.4]. -/
  T_mod : ∀ (m : ℤ) i, m ≤ 0 → IsMod ((tau ^ m) (P i))
  /-- `τ^m P_i = (τ^{m-1} I_i)[-1]` for `m ≥ 1`: a shifted preinjective module. -/
  T_shmod : ∀ (m : ℤ) i, 1 ≤ m → IsMod (sh ((tau ^ m) (P i)))
  /-- Distinct objects of `ℤ × Fin n` have distinct classes (preprojective and preinjective modules
  are determined by their dimension vectors; `Q₀` is not Dynkin, so `τ` has no periodic orbits in
  the transjective component) [Ri84, 2.4]. -/
  T_cls_inj : ∀ x y : ℤ × Fin n, cls ((tau ^ x.1) (P x.2)) = cls ((tau ^ y.1) (P y.2)) → x = y
  /-- No module is both preprojective and preinjective (`Q₀` is not Dynkin) [Ri84, 2.4]. -/
  T_ne_sh : ∀ x y : ℤ × Fin n, (tau ^ x.1) (P x.2) ≠ sh ((tau ^ y.1) (P y.2))
  -- (H3): directedness
  /-- Irreducible maps are nonzero: an arrow `x → y` of `ℤQ₀ᵒᵖ` gives `Hom(x, y) ≠ 0`. -/
  arrow_hom : ∀ x y, TArrow B x y → hom ((tau ^ x.1) (P x.2)) ((tau ^ y.1) (P y.2)) ≠ 0
  /-- The transjective component is directed and standard, with Auslander–Reiten quiver `ℤQ₀ᵒᵖ`:
  a nonzero map is a sum of composites of irreducible maps along paths [Ha88, I.5.5], [Ri84, 2.4]. -/
  hom_path : ∀ x y, hom ((tau ^ x.1) (P x.2)) ((tau ^ y.1) (P y.2)) ≠ 0 → TPath B x y
  /-- No nonzero maps from preinjective to preprojective modules [Ri84, 2.4]. -/
  hom_preinj_preproj : ∀ (x y : ℤ × Fin n), 1 ≤ x.1 → y.1 ≤ 0 →
    hom (sh ((tau ^ x.1) (P x.2))) ((tau ^ y.1) (P y.2)) = 0
  /-- No nonzero maps from regular to preprojective modules [Ri84, 3.1]. -/
  hom_reg_preproj : ∀ R (y : ℤ × Fin n), IsMod R → (∀ x : ℤ × Fin n, R ≠ (tau ^ x.1) (P x.2)) →
    (∀ x : ℤ × Fin n, R ≠ sh ((tau ^ x.1) (P x.2))) → y.1 ≤ 0 → hom R ((tau ^ y.1) (P y.2)) = 0
  /-- No nonzero maps from preinjective to regular modules [Ri84, 3.1]. -/
  hom_preinj_reg : ∀ R (x : ℤ × Fin n), IsMod R → (∀ y : ℤ × Fin n, R ≠ (tau ^ y.1) (P y.2)) →
    (∀ y : ℤ × Fin n, R ≠ sh ((tau ^ y.1) (P y.2))) → 1 ≤ x.1 →
    hom (sh ((tau ^ x.1) (P x.2))) R = 0
  -- exceptional pairs
  /-- **Kronecker subcategories** [Bo89]: an exceptional pair `(E, F)` in the transjective
  component with `Hom^•(E, F) = Hom(E, F)` of dimension `m ≥ 2` generates a thick subcategory
  equivalent to `D^b(mod K_m)`, with `E ↦ P'` (simple projective) and `F ↦ P`. The images `E_j` of
  the preprojective `K_m`-modules are pairwise non-isomorphic, satisfy
  `[E_{j+1}] = m[E_j] - [E_{j-1}]`, and `Hom(E, E_j) ≠ 0`. -/
  kronecker : ∀ (x y : ℤ × Fin n),
    (∀ r : ℤ, hom ((tau ^ y.1) (P y.2)) ((sh ^ r) ((tau ^ x.1) (P x.2))) = 0) →
    (∀ r : ℤ, r ≠ 0 → hom ((tau ^ x.1) (P x.2)) ((sh ^ r) ((tau ^ y.1) (P y.2))) = 0) →
    2 ≤ hom ((tau ^ x.1) (P x.2)) ((tau ^ y.1) (P y.2)) →
    ∃ E : ℕ → Obj, Function.Injective E ∧ E 0 = (tau ^ x.1) (P x.2) ∧
      E 1 = (tau ^ y.1) (P y.2) ∧
      (∀ j, cls (E (j + 2)) = (hom ((tau ^ x.1) (P x.2)) ((tau ^ y.1) (P y.2)) : ℤ) •
        cls (E (j + 1)) - cls (E j)) ∧
      ∀ j, hom ((tau ^ x.1) (P x.2)) (E j) ≠ 0
  /-- **Cones** [Ha88, I.1], [CB93]: for an exceptional pair `(A, B)` in the transjective
  component with `Hom^•(A, B) = Hom(A, B)` one-dimensional, the cone `Z` of a nonzero `A → B` is
  indecomposable (a shift of the left mutation), `[Z] = [B] - [A]`, and in the triangle
  `A → B → Z → A[1]` both `B → Z` and `Z → A[1]` are nonzero (otherwise the triangle splits). -/
  cone : ∀ (x y : ℤ × Fin n),
    (∀ r : ℤ, hom ((tau ^ y.1) (P y.2)) ((sh ^ r) ((tau ^ x.1) (P x.2))) = 0) →
    (∀ r : ℤ, r ≠ 0 → hom ((tau ^ x.1) (P x.2)) ((sh ^ r) ((tau ^ y.1) (P y.2))) = 0) →
    hom ((tau ^ x.1) (P x.2)) ((tau ^ y.1) (P y.2)) = 1 →
    ∃ Z, cls Z = cls ((tau ^ y.1) (P y.2)) - cls ((tau ^ x.1) (P x.2)) ∧
      hom ((tau ^ y.1) (P y.2)) Z ≠ 0 ∧ hom Z (sh ((tau ^ x.1) (P x.2))) ≠ 0
  -- (H4) and the regular modules
  /-- **Kac's theorem** [Ka80]: every positive real root is the class of an indecomposable
  module. -/
  kac : ∀ β, IsRealRoot (cartan B) β → Nonneg β → ∃ M, IsMod M ∧ cls M = β
  /-- **de la Peña–Takane** [dlPT90, main theorem]: for a regular module `R`,
  `ρ^{-k} Φ^k [R] → λ y⁺` with `λ > 0`. -/
  dlPT_plus : ∀ (sd : SpectralData B) R, IsMod R → (∀ x : ℤ × Fin n, R ≠ (tau ^ x.1) (P x.2)) →
    (∀ x : ℤ × Fin n, R ≠ sh ((tau ^ x.1) (P x.2))) →
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto
      (fun k : ℕ => (sd.ρ ^ k)⁻¹ • ((toReal (coxeter B)) ^ k *ᵥ vR (cls R)))
      Filter.atTop (nhds (c • sd.yp))
  /-- [dlPT90] for `kQ₀ᵒᵖ`, through the duality `D = Hom_k(-, k)` (writeup, proof of Lemma
  `perron`(e)): `ρ^{-k} Φ^{-k} [R] → λ y⁻` with `λ > 0`. -/
  dlPT_minus : ∀ (sd : SpectralData B) R, IsMod R → (∀ x : ℤ × Fin n, R ≠ (tau ^ x.1) (P x.2)) →
    (∀ x : ℤ × Fin n, R ≠ sh ((tau ^ x.1) (P x.2))) →
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto
      (fun k : ℕ => (sd.ρ ^ k)⁻¹ • ((toReal (coxPow (companion_isUnitri B) (-1))) ^ k *ᵥ
        vR (cls R)))
      Filter.atTop (nhds (c • sd.ym))
  -- slices (writeup Proposition `slice`)
  /-- **Slices** [Ha88, I.5], [Ri84, 4.2]: for a section `k` of `ℤQ₀ᵒᵖ`, `T_k = ⊕ τ^{k_i} P_i` is a
  tilting object whose heart is `mod kQ_k`, where `Q_k` is obtained from `Q₀` by reflections at
  sinks and sources. Its simple objects have classes `w e_1, …, w e_n` (`w ∈ W`), whose Euler Gram
  matrix is, in a suitable order `σ`, the Euler matrix of `Q_k` (upper unitriangular with
  nonpositive entries above the diagonal; `Q_k` is mutation equivalent to `Q₀`). The positive roots
  of the heart are the classes of `τ^m P_i` with `m ≤ k_i`, of the regular modules with real-root
  classes, and the negatives of the classes of `τ^m P_i` with `m > k_i`. -/
  slice : ∀ k : Fin n → ℤ, IsSection B k →
    ∃ (w : Mat n) (σ : Equiv.Perm (Fin n)), IsW (cartan B) w ∧
      IsUnitri ((colMat fun a => w *ᵥ simple (σ a))ᵀ * companion B *
        colMat fun a => w *ᵥ simple (σ a)) ∧
      (∀ a b, a < b → ((colMat fun a => w *ᵥ simple (σ a))ᵀ * companion B *
        colMat fun a => w *ᵥ simple (σ a)) a b ≤ 0) ∧
      (∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
        mutateSeq ks B = relabel π (quiverOfGram ((colMat fun a => w *ᵥ simple (σ a))ᵀ *
          companion B * colMat fun a => w *ᵥ simple (σ a)))) ∧
      ∀ β, (∃ u, IsRealRoot (cartan B) u ∧ Nonneg u ∧ β = w *ᵥ u) ↔
        ((∃ x : ℤ × Fin n, x.1 ≤ k x.2 ∧ β = cls ((tau ^ x.1) (P x.2))) ∨
         (IsRealRoot (cartan B) β ∧ ∃ R, IsMod R ∧ cls R = β ∧
            (∀ x : ℤ × Fin n, R ≠ (tau ^ x.1) (P x.2)) ∧
            (∀ x : ℤ × Fin n, R ≠ sh ((tau ^ x.1) (P x.2)))) ∨
         (∃ x : ℤ × Fin n, k x.2 < x.1 ∧ β = -cls ((tau ^ x.1) (P x.2))))

/-- **The derived category exists** (it is `D^b(mod kQ₀)` for any algebraically closed field `k`).
Every field of `DerivedModel` is a published theorem about it, see the field docstrings. -/
axiom derivedModel_nonempty {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) : Nonempty (DerivedModel B)

end QuiverMutation
