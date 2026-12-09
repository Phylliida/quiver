import QuiverMutation.Skew.CompanionS
import QuiverMutation.Skew.UnfoldS
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Representations of a K-species, Ringel's complex and the Euler form (SKEW, milestone M1 spike)

`docs/formalization-survey/skew/BLUEPRINT.md` §4.1. The skew-symmetrizable analogue of `ST/Rep.lean`.

A **k-species** `S : SpeciesS k n` (Dlab–Ringel; [ST, §3]) consists of finite field extensions `F i ⊇ k` (the
vertex skew fields; here commutative) and a finite set of arrows `p : src p → tgt p`, each with a finite field
extension `E p ⊇ k` containing (via `k`-algebra maps) `F (src p)` and `F (tgt p)`; the bimodule of the arrow is
`E p` (an `F (src p)`-`F (tgt p)`-bimodule).

A **representation** `X : RepS S` is a family of finite-dimensional `F i`-spaces `X.V i` with `F (tgt p)`-linear
maps `X.arr p : E p ⊗[F (src p)] X.V (src p) → X.V (tgt p)`. **Ringel's map**
`δ : ⊕ᵢ Hom_{F i}(Xᵢ, Yᵢ) → ⊕_p Hom_{F (tgt p)}(E p ⊗ X_{src p}, Y_{tgt p})`,
`δ(f)_p = Y_p ∘ (1 ⊗ f_{src p}) - f_{tgt p} ∘ X_p`, is `k`-linear; `Hom = ker δ` and `Ext¹ = coker δ`
(the standard projective resolution of a representation of a tensor algebra), and rank–nullity gives

* **`euler_generalS`**: `dim_k Hom(X, Y) - dim_k Ext¹(X, Y) = Σᵢ [F i : k] xᵢ yᵢ - Σ_p [E p : k] x_{src p} y_{tgt p}`,
  where `xᵢ = dim_{F i} Xᵢ`;
* **`eulerS`**: for a species *realizing* an upper labelled skew-symmetrizable `B⁰` with symmetrizer `d`
  (`[F i : k] = d i` and `Σ_{p : i → j} [E p : k] = d_i (b⁰_ij)₊`), this is `bil (companionS d B⁰) x y`;
* **`exists_realizing`**: every upper labelled skew-symmetrizable `B⁰` (with integer symmetrizer `d`) is realized by
  a species over `k = ZMod 2`: `F i = GaloisField 2 dᵢ`, and `c_ij = d_i b_ij / lcm(d_i, d_j)` arrows `i → j`
  with `E = GaloisField 2 (lcm(d_i, d_j))`.
-/

namespace QuiverMutation.Skew

open Module TensorProduct

universe u

variable {n : ℕ}

/-- A `k`-species on `n` vertices with commutative skew fields. -/
structure SpeciesS (k : Type) [Field k] (n : ℕ) where
  /-- The vertex fields. -/
  F : Fin n → Type
  [fF : ∀ i, Field (F i)]
  [aF : ∀ i, Algebra k (F i)]
  [dF : ∀ i, FiniteDimensional k (F i)]
  /-- The arrows. -/
  Arr : Type
  [fArr : Fintype Arr]
  [deArr : DecidableEq Arr]
  src : Arr → Fin n
  tgt : Arr → Fin n
  /-- The field of an arrow, containing both end fields. -/
  E : Arr → Type
  [fE : ∀ p, Field (E p)]
  [aE : ∀ p, Algebra k (E p)]
  [dE : ∀ p, FiniteDimensional k (E p)]
  [aS : ∀ p, Algebra (F (src p)) (E p)]
  [aT : ∀ p, Algebra (F (tgt p)) (E p)]
  [tS : ∀ p, IsScalarTower k (F (src p)) (E p)]
  [tT : ∀ p, IsScalarTower k (F (tgt p)) (E p)]

attribute [instance] SpeciesS.fF SpeciesS.aF SpeciesS.dF SpeciesS.fArr SpeciesS.deArr SpeciesS.fE
  SpeciesS.aE SpeciesS.dE SpeciesS.aS SpeciesS.aT SpeciesS.tS SpeciesS.tT

variable {k : Type} [Field k] (S : SpeciesS k n)

instance SpeciesS.smulComm (p : S.Arr) : SMulCommClass (S.F (S.tgt p)) (S.F (S.src p)) (S.E p) := by
  constructor; intro a b e; simp only [Algebra.smul_def]; ring

instance SpeciesS.smulComm' (p : S.Arr) : SMulCommClass (S.F (S.src p)) (S.F (S.tgt p)) (S.E p) := by
  constructor; intro a b e; simp only [Algebra.smul_def]; ring

/-- A finite-dimensional representation of the species `S`. -/
structure RepS where
  /-- The space at vertex `i`. -/
  V : Fin n → Type
  [acg : ∀ i, AddCommGroup (V i)]
  [modF : ∀ i, Module (S.F i) (V i)]
  [modk : ∀ i, Module k (V i)]
  [tow : ∀ i, IsScalarTower k (S.F i) (V i)]
  [fd : ∀ i, FiniteDimensional (S.F i) (V i)]
  /-- The structure map of the arrow `p`. -/
  arr : ∀ p : S.Arr, (S.E p ⊗[S.F (S.src p)] V (S.src p)) →ₗ[S.F (S.tgt p)] V (S.tgt p)

attribute [instance] RepS.acg RepS.modF RepS.modk RepS.tow RepS.fd

variable {S}

/-- The dimension vector: `xᵢ = dim_{F i} Xᵢ`. -/
noncomputable def RepS.dimv (X : RepS S) : Vec n := fun i => (finrank (S.F i) (X.V i) : ℤ)

/-! ### Finiteness over `k` -/

instance RepS.fdk (X : RepS S) (i : Fin n) : FiniteDimensional k (X.V i) :=
  Module.Finite.trans (S.F i) (X.V i)

/-- `E p ⊗ Xᵢ` is finite-dimensional over the target field. -/
instance RepS.fdT (X : RepS S) (p : S.Arr) :
    FiniteDimensional (S.F (S.tgt p)) (S.E p ⊗[S.F (S.src p)] X.V (S.src p)) := by
  haveI : FiniteDimensional (S.F (S.tgt p)) (S.E p) := FiniteDimensional.right k (S.F (S.tgt p)) (S.E p)
  exact Module.Finite.trans (S.E p) _

/-! ### Ringel's complex -/

/-- Degree `0`: `⊕ᵢ Hom_{F i}(Xᵢ, Yᵢ)`. -/
abbrev C0S (X Y : RepS S) := (i : Fin n) → X.V i →ₗ[S.F i] Y.V i

/-- Degree `1`: `⊕_p Hom_{F (tgt p)}(E p ⊗ X_{src p}, Y_{tgt p})`. -/
abbrev C1S (X Y : RepS S) :=
  (p : S.Arr) → (S.E p ⊗[S.F (S.src p)] X.V (S.src p)) →ₗ[S.F (S.tgt p)] Y.V (S.tgt p)

/-- `1 ⊗ f`, as an `F (tgt p)`-linear map. -/
noncomputable def tens1 (p : S.Arr) {M N : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
    [AddCommGroup N] [Module (S.F (S.src p)) N] (f : M →ₗ[S.F (S.src p)] N) :
    (S.E p ⊗[S.F (S.src p)] M) →ₗ[S.F (S.tgt p)] (S.E p ⊗[S.F (S.src p)] N) :=
  (AlgebraTensorModule.lTensor (S.E p) (S.E p) f).restrictScalars (S.F (S.tgt p))

@[simp] lemma tens1_tmul (p : S.Arr) {M N : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
    [AddCommGroup N] [Module (S.F (S.src p)) N] (f : M →ₗ[S.F (S.src p)] N) (e : S.E p) (m : M) :
    tens1 p f (e ⊗ₜ m) = e ⊗ₜ f m := rfl

lemma tens1_add (p : S.Arr) {M N : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
    [AddCommGroup N] [Module (S.F (S.src p)) N] (f g : M →ₗ[S.F (S.src p)] N) :
    tens1 p (f + g) = tens1 p f + tens1 p g := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e m => simp [tmul_add]
  | add x y hx hy => simp only [map_add, hx, hy, LinearMap.add_apply]

lemma tens1_smul (p : S.Arr) {M N : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
    [Module k M] [IsScalarTower k (S.F (S.src p)) M]
    [AddCommGroup N] [Module (S.F (S.src p)) N] [Module k N] [IsScalarTower k (S.F (S.src p)) N]
    (c : k) (f : M →ₗ[S.F (S.src p)] N) : tens1 p (c • f) = c • tens1 p f := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e m =>
    simp only [tens1_tmul, LinearMap.smul_apply]
    rw [← algebraMap_smul (S.F (S.src p)) c (f m), tmul_smul, algebraMap_smul]
  | add x y hx hy => simp only [map_add, hx, hy, LinearMap.smul_apply]

/-- Ringel's map `δ(f)_p = Y_p ∘ (1 ⊗ f_{src p}) - f_{tgt p} ∘ X_p`. -/
noncomputable def deltaS (X Y : RepS S) : C0S X Y →ₗ[k] C1S X Y where
  toFun f p := Y.arr p ∘ₗ tens1 p (f (S.src p)) - f (S.tgt p) ∘ₗ X.arr p
  map_add' f g := by
    funext p
    simp only [Pi.add_apply, tens1_add, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' c f := by
    funext p
    simp only [Pi.smul_apply, tens1_smul, RingHom.id_apply, smul_sub]
    ext x
    simp [LinearMap.smul_apply, LinearMap.comp_apply]

/-- `Hom(X, Y) = ker δ`. -/
noncomputable abbrev HomSpS (X Y : RepS S) := LinearMap.ker (deltaS X Y)

/-- `Ext¹(X, Y) = coker δ`. -/
noncomputable abbrev ExtSpS (X Y : RepS S) := C1S X Y ⧸ LinearMap.range (deltaS X Y)

/-- `dim_k Hom(X, Y)`. -/
noncomputable def homDimS (X Y : RepS S) : ℕ := finrank k (HomSpS X Y)

/-- `dim_k Ext¹(X, Y)`. -/
noncomputable def extDimS (X Y : RepS S) : ℕ := finrank k (ExtSpS X Y)

/-! ### Dimensions -/

lemma finrank_hom_k {F : Type} [Field F] [Algebra k F] [FiniteDimensional k F]
    {M N : Type} [AddCommGroup M] [Module F M] [Module k M] [IsScalarTower k F M] [FiniteDimensional F M]
    [AddCommGroup N] [Module F N] [Module k N] [IsScalarTower k F N] [FiniteDimensional F N] :
    finrank k (M →ₗ[F] N) = finrank k F * (finrank F M * finrank F N) := by
  rw [← Module.finrank_mul_finrank k F (M →ₗ[F] N), Module.finrank_linearMap]

instance C0S.fd (X Y : RepS S) : FiniteDimensional k (C0S X Y) := by
  haveI : ∀ i, FiniteDimensional k (X.V i →ₗ[S.F i] Y.V i) := fun i =>
    Module.Finite.trans (S.F i) _
  infer_instance

instance C1S.fd (X Y : RepS S) : FiniteDimensional k (C1S X Y) := by
  haveI : ∀ p : S.Arr, FiniteDimensional k
      ((S.E p ⊗[S.F (S.src p)] X.V (S.src p)) →ₗ[S.F (S.tgt p)] Y.V (S.tgt p)) := fun p =>
    Module.Finite.trans (S.F (S.tgt p)) _
  infer_instance

lemma finrank_C0S (X Y : RepS S) :
    finrank k (C0S X Y) = ∑ i, finrank k (S.F i) * (finrank (S.F i) (X.V i) * finrank (S.F i) (Y.V i)) := by
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => finrank_hom_k

lemma finrank_tens (X : RepS S) (p : S.Arr) :
    finrank k (S.E p ⊗[S.F (S.src p)] X.V (S.src p)) = finrank k (S.E p) * finrank (S.F (S.src p)) (X.V (S.src p)) := by
  rw [← Module.finrank_mul_finrank k (S.E p) (S.E p ⊗[S.F (S.src p)] X.V (S.src p)), Module.finrank_baseChange]

lemma finrank_C1S (X Y : RepS S) :
    finrank k (C1S X Y) = ∑ p : S.Arr, finrank k (S.E p) *
      (finrank (S.F (S.src p)) (X.V (S.src p)) * finrank (S.F (S.tgt p)) (Y.V (S.tgt p))) := by
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [finrank_hom_k, ← mul_assoc, Module.finrank_mul_finrank k (S.F (S.tgt p)), finrank_tens, mul_assoc]

/-- **Euler formula for species**: `dim Hom(X, Y) - dim Ext¹(X, Y) = Σᵢ [Fᵢ:k] xᵢ yᵢ - Σ_p [E_p:k] x_{src p} y_{tgt p}`. -/
theorem euler_generalS (X Y : RepS S) :
    (homDimS X Y : ℤ) - extDimS X Y =
      ∑ i, (finrank k (S.F i) : ℤ) * (X.dimv i * Y.dimv i) -
        ∑ p : S.Arr, (finrank k (S.E p) : ℤ) * (X.dimv (S.src p) * Y.dimv (S.tgt p)) := by
  have h1 : homDimS X Y + finrank k (LinearMap.range (deltaS X Y)) = finrank k (C0S X Y) := by
    rw [homDimS, add_comm]; exact LinearMap.finrank_range_add_finrank_ker _
  have h2 : extDimS X Y + finrank k (LinearMap.range (deltaS X Y)) = finrank k (C1S X Y) :=
    Submodule.finrank_quotient_add_finrank _
  have e3 : (finrank k (C0S X Y) : ℤ) = ∑ i, (finrank k (S.F i) : ℤ) * (X.dimv i * Y.dimv i) := by
    rw [finrank_C0S]; push_cast; rfl
  have e4 : (finrank k (C1S X Y) : ℤ) =
      ∑ p : S.Arr, (finrank k (S.E p) : ℤ) * (X.dimv (S.src p) * Y.dimv (S.tgt p)) := by
    rw [finrank_C1S]; push_cast; rfl
  rw [← e3, ← e4]
  omega

/-! ### Species realizing a skew-symmetrizable matrix -/

/-- `S` realizes the upper labelled `B⁰` with symmetrizer `d`: `[F i : k] = d i`, and the arrows `i → j` have total
`k`-dimension `d_i (b⁰_ij)₊`. -/
def Realizes (S : SpeciesS k n) (d : Fin n → ℤ) (B0 : Mat n) : Prop :=
  (∀ i, (finrank k (S.F i) : ℤ) = d i) ∧
  ∀ i j, (∑ p ∈ Finset.univ.filter (fun p => S.src p = i ∧ S.tgt p = j), (finrank k (S.E p) : ℤ)) =
    d i * ((B0 i j).toNat : ℤ)

/-- For upper labelled skew-symmetrizable `B⁰`: `companionS d B⁰ = d_a δ_ab - d_a (b_ab)₊`. -/
lemma companionS_eq_sub_toNat {d : Fin n → ℤ} {B0 : Mat n} (h : SignCohSym.IsSymz d B0) (hup : UpperLabelled B0)
    (a b : Fin n) :
    companionS d B0 a b = (if a = b then d a else 0) - d a * ((B0 a b).toNat : ℤ) := by
  unfold companionS
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_neg (ne_of_lt hab), if_pos hab, if_neg (ne_of_lt hab), Int.toNat_of_nonneg (hup a b hab)]; ring
  · simp [h.diag]
  · have hba : 0 ≤ B0 b a := hup b a hab
    have h0 : B0 a b ≤ 0 := by
      have := h.2 b a; have := h.pos b; have := h.pos a
      nlinarith [mul_nonneg (h.pos b).le hba]
    rw [if_neg (ne_of_gt hab), if_neg (not_lt_of_gt hab), if_neg (ne_of_gt hab), Int.toNat_of_nonpos h0]
    simp

/-- **Euler formula for a realizing species**: `dim Hom(X, Y) - dim Ext¹(X, Y) = xᵀ U y` with `U = companionS d B⁰`
(Neville–Thomas's companion, the Euler form of the species). -/
theorem eulerS {d : Fin n → ℤ} {B0 : Mat n} (h : SignCohSym.IsSymz d B0) (hup : UpperLabelled B0)
    (hS : Realizes S d B0) (X Y : RepS S) :
    (homDimS X Y : ℤ) - extDimS X Y = bil (companionS d B0) X.dimv Y.dimv := by
  rw [euler_generalS]
  -- regroup the arrow sum by endpoints
  have harr : ∑ p : S.Arr, (finrank k (S.E p) : ℤ) * (X.dimv (S.src p) * Y.dimv (S.tgt p)) =
      ∑ i, ∑ j, d i * ((B0 i j).toNat : ℤ) * (X.dimv i * Y.dimv j) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun p => (S.src p, S.tgt p))
      (fun p => (finrank k (S.E p) : ℤ) * (X.dimv (S.src p) * Y.dimv (S.tgt p))), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hS.2 i j, Finset.sum_mul]
    refine Finset.sum_congr (by ext p; simp [Prod.ext_iff]) fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hp
    rw [hp.1, hp.2]
  rw [harr]
  simp only [bil, dotProduct, Matrix.mulVec, companionS_eq_sub_toNat h hup, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, mul_sub, ← hS.1]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_; ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring

section Exists

variable {d : Fin n → ℤ} {B0 : Mat n}

/-- The number of arrows `i → j` of the realizing species: `d_i (b_ij)₊ / lcm(d_i, d_j)`. -/
def cntA (d : Fin n → ℤ) (B0 : Mat n) (ij : Fin n × Fin n) : ℕ :=
  (dn d ij.1 * (B0 ij.1 ij.2).toNat) / Nat.lcm (dn d ij.1) (dn d ij.2)

lemma lcm_dvd_cntA (h : SignCohSym.IsSymz d B0) (i j : Fin n) :
    Nat.lcm (dn d i) (dn d j) ∣ dn d i * (B0 i j).toNat := by
  refine Nat.lcm_dvd (Dvd.intro _ rfl) ?_
  by_cases hb : 0 ≤ B0 i j
  · -- `d_i b_ij = d_j |b_ji|`
    have hji : B0 j i ≤ 0 := by
      have := h.2 i j; have := h.pos i; have := h.pos j
      nlinarith [mul_nonneg (h.pos i).le hb]
    have key : ((dn d i * (B0 i j).toNat : ℕ) : ℤ) = (dn d j : ℤ) * (-(B0 j i)) := by
      push_cast
      rw [dn_cast h, dn_cast h, Int.toNat_of_nonneg hb, h.2 i j]; ring
    have : ((dn d j : ℕ) : ℤ) ∣ ((dn d i * (B0 i j).toNat : ℕ) : ℤ) := by
      rw [key]; exact Dvd.intro _ rfl
    exact_mod_cast this
  · rw [Int.toNat_of_nonpos (by omega)]; simp

/-- **Every upper labelled skew-symmetrizable matrix is realized by a species** over `ZMod 2`, with
`F i = GaloisField 2 dᵢ` and `cntA` arrows `i → j` with field `GaloisField 2 (lcm(dᵢ, dⱼ))`. -/
theorem exists_realizing (h : SignCohSym.IsSymz d B0) :
    ∃ S : SpeciesS (ZMod 2) n, Realizes S d B0 := by
  classical
  let Arr := Σ ij : Fin n × Fin n, Fin (cntA d B0 ij)
  let F : Fin n → Type := fun i => GaloisField 2 (dn d i)
  let E : Arr → Type := fun p => GaloisField 2 (Nat.lcm (dn d p.1.1) (dn d p.1.2))
  have hne : ∀ i, dn d i ≠ 0 := fun i => (dn_pos h i).ne'
  have hlne : ∀ p : Arr, Nat.lcm (dn d p.1.1) (dn d p.1.2) ≠ 0 := fun p =>
    (Nat.lcm_pos (dn_pos h _) (dn_pos h _)).ne'
  have embS : ∀ p : Arr, F p.1.1 →ₐ[ZMod 2] E p := fun p => Classical.choice
    (FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GaloisField.finrank 2 (hne _), GaloisField.finrank 2 (hlne p)]; exact Nat.dvd_lcm_left _ _))
  have embT : ∀ p : Arr, F p.1.2 →ₐ[ZMod 2] E p := fun p => Classical.choice
    (FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GaloisField.finrank 2 (hne _), GaloisField.finrank 2 (hlne p)]; exact Nat.dvd_lcm_right _ _))
  letI aS : ∀ p : Arr, Algebra (F p.1.1) (E p) := fun p => (embS p).toRingHom.toAlgebra
  letI aT : ∀ p : Arr, Algebra (F p.1.2) (E p) := fun p => (embT p).toRingHom.toAlgebra
  have tS : ∀ p : Arr, IsScalarTower (ZMod 2) (F p.1.1) (E p) := fun p =>
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have tT : ∀ p : Arr, IsScalarTower (ZMod 2) (F p.1.2) (E p) := fun p =>
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let S : SpeciesS (ZMod 2) n :=
    { F := F, Arr := Arr, src := fun p => p.1.1, tgt := fun p => p.1.2, E := E,
      aS := aS, aT := aT, tS := tS, tT := tT }
  refine ⟨S, fun i => ?_, fun i j => ?_⟩
  · show ((finrank (ZMod 2) (GaloisField 2 (dn d i)) : ℕ) : ℤ) = d i
    rw [GaloisField.finrank 2 (hne i), dn_cast h]
  · show (∑ p ∈ Finset.univ.filter (fun p : Arr => p.1.1 = i ∧ p.1.2 = j),
        ((finrank (ZMod 2) (GaloisField 2 (Nat.lcm (dn d p.1.1) (dn d p.1.2))) : ℕ) : ℤ)) = _
    have hfib : Finset.univ.filter (fun p : Arr => p.1.1 = i ∧ p.1.2 = j) =
        (Finset.univ : Finset (Fin (cntA d B0 (i, j)))).map ⟨fun a => (⟨(i, j), a⟩ : Arr),
          fun a b hab => by simpa using hab⟩ := by
      ext ⟨⟨i', j'⟩, a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨a, rfl⟩
      · rintro ⟨b, hb⟩; cases hb; exact ⟨rfl, rfl⟩
    rw [hfib, Finset.sum_map]
    have hfr : finrank (ZMod 2) (GaloisField 2 (Nat.lcm (dn d i) (dn d j))) = Nat.lcm (dn d i) (dn d j) :=
      GaloisField.finrank 2 (Nat.lcm_pos (dn_pos h i) (dn_pos h j)).ne'
    simp only [Function.Embedding.coeFn_mk, hfr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hdvd := lcm_dvd_cntA h i j
    have : (cntA d B0 (i, j) : ℤ) * (Nat.lcm (dn d i) (dn d j) : ℤ) = (dn d i : ℤ) * ((B0 i j).toNat : ℤ) := by
      unfold cntA; exact_mod_cast Nat.div_mul_cancel hdvd
    rw [this, dn_cast h]

end Exists

end QuiverMutation.Skew
