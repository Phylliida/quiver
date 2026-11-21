import QuiverMutation.FuKeller
import QuiverMutation.Transjective

/-!
# The cluster category and Lemma D (writeup Lemma `dual`, strong form)

Objects of the cluster category `C = D^b(mod kQ)/τ⁻¹[1]` are represented by their lifts to the
fundamental domain `mod H ∨ H[1]` (`IsFD`). For such lifts
`Ext¹_C(X, Y) ≅ Ext¹_D(X, Y) ⊕ D Ext¹_D(Y, X)` ([BMRRT, Prop 1.7(c)] for modules; for the `P_i[1]`
from the definition of `Ext¹_C` and [BMRRT, Prop 1.5]), whose dimension is `extC`.
A cluster-tilting object is a family of `n` distinct lifts with `Ext¹_C = 0` between all of them
(`IsCT`; [BMRRT, Thm 3.3] maximal rigid objects have `n` summands). The initial one is
`H[1] = ⊕ P_i[1]` (`initCT_isCT`, proved).

**`ClusterModel`** collects literature facts about `C`, asserted (together with the derived
category itself) by the axiom `clusterModel_exists`:
* `complement` — an almost complete cluster-tilting object has exactly two complements
  [BMRRT, Thm 5.1]; this defines mutation `mutCT` and the cluster-tilting object `ctOf ks` reached
  from `H[1]` along `ks`;
* `tauC_fd`, `tauC_ext` — `τ` is an autoequivalence of `C` [BMRRT, Prop 1.3]; on lifts it is
  `tauC` (`P_i ↦ P_i[1]`, since `τP_i = I_i[-1] ≅ P_i[1]` in `C`, otherwise `τ`);
* `idx` — indices with respect to cluster-tilting objects (`IndexData`): Palu's index, the quiver
  of a cluster-tilting object, the index transformation under mutation of Dehy–Keller [DK, Thm 3.1],
  and the index with respect to `kQ` on the fundamental domain. Each field is a published statement;
  see `IndexData` and `ClusterIndex.lean`.

Rigid lifts are determined by their classes (`ClusterModel.cls_inj`, a theorem from the field
`mod_rigid_inj` of `DerivedModel`, [CB92, §3, Consequence (3)]).

**Lemma D** (the right `χ₀`-dual basis of the `c`-vectors of `seedOf B⁰ ks` is minus the classes of
`ctOf ks`) is not an axiom: it is proved in `ClusterIndex.lean` (`ClusterModel.lemmaD`) from `idx`
and Fu–Keller's own theorem [FK, Thm 6.3(e)] (`Axioms/FuKeller.lean`), about the concrete cluster
algebra with principal coefficients of `ClusterAlg.lean`.

[BMRRT] A. Buan, R. Marsh, M. Reineke, I. Reiten, G. Todorov, *Tilting theory and cluster
combinatorics*, Adv. Math. 204 (2006) (`docs/papers/bmrrt-math0402054`).
[DK] R. Dehy, B. Keller, *On the combinatorics of rigid objects in 2-Calabi-Yau categories*,
IMRN 2008 (`docs/papers/dehy-keller-0709.0882`).
[FK] C. Fu, B. Keller, *On cluster algebras with coefficients and 2-Calabi-Yau categories*,
Trans. AMS 362 (2010) (`docs/papers/fu-keller-0710.3152`).
[Palu] Y. Palu, *Cluster characters for 2-Calabi-Yau triangulated categories*, Ann. Inst. Fourier
58 (2008) (`docs/papers/palu-math0703540`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma coxPow_natCast_eq {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (m : ℕ) :
    coxPow (companion_isUnitri B0) (m : ℤ) = coxeter B0 ^ m := by
  have hcox : coxeter B0 = (coxUnit (companion_isUnitri B0)).val := by
    simp [coxUnit, coxeter, cartan_eq_companion_add hskew hup]
  unfold coxPow; rw [zpow_natCast, Units.val_pow_eq_pow_val, ← hcox]

lemma coxPow_mul_coxPow (B0 : Mat n) (a b : ℤ) :
    coxPow (companion_isUnitri B0) a * coxPow (companion_isUnitri B0) b =
      coxPow (companion_isUnitri B0) (a + b) := by
  unfold coxPow; rw [← Units.val_mul, ← _root_.zpow_add]

lemma coxPow_mulVec_tclass (B0 : Mat n) (a b : ℤ) (i : Fin n) :
    coxPow (companion_isUnitri B0) a *ᵥ tclass B0 b i = tclass B0 (a + b) i := by
  unfold tclass; rw [mulVec_mulVec, coxPow_mul_coxPow]

namespace DerivedModel

variable {B0 : Mat n} (D : DerivedModel B0)

/-- The fundamental domain `mod H ∨ H[1]`. -/
def IsFD (X : D.Obj) : Prop := D.IsMod X ∨ ∃ i, X = D.sh (D.P i)

/-- `dim Ext¹_C(X, Y) = dim Ext¹_D(X, Y) + dim Ext¹_D(Y, X)` for lifts [BMRRT, Prop 1.7(b)]. -/
def extC (X Y : D.Obj) : ℕ := D.hom X (D.sh Y) + D.hom Y (D.sh X)

/-- A (labelled, basic) cluster-tilting object of `C`, by its lifts. -/
structure IsCT (T : Fin n → D.Obj) : Prop where
  fd : ∀ i, D.IsFD (T i)
  inj : Function.Injective T
  rigid : ∀ i j, D.extC (T i) (T j) = 0

/-- The initial cluster-tilting object `H[1]`. -/
def initCT : Fin n → D.Obj := fun i => D.sh (D.P i)

/-- `τ` of `C` on lifts: `P_i ↦ P_i[1]`, otherwise `τ`. -/
noncomputable def tauC (X : D.Obj) : D.Obj := by
  classical exact if ∃ i, X = D.P i then D.sh X else D.tau X

/-- An almost complete cluster-tilting object has exactly two complements [BMRRT, Thm 5.1]. -/
def ComplementUnique : Prop :=
  ∀ (T : Fin n → D.Obj) (k : Fin n), D.IsCT T →
    ∃! X, D.IsFD X ∧ X ≠ T k ∧ D.IsCT (Function.update T k X)

lemma P_injective : Function.Injective D.P := by
  intro i j h
  have := congrArg D.cls h
  rw [D.cls_P, D.cls_P] at this
  have h2 := congrArg (fun v => (companion B0)ᵀ *ᵥ v) this
  simp only [companion_transpose_mulVec_projClass] at h2
  by_contra hij
  have := congrFun h2 i
  simp [simple, hij] at this

/-- `H[1]` is cluster-tilting. -/
theorem initCT_isCT : D.IsCT D.initCT where
  fd i := Or.inr ⟨i, rfl⟩
  inj i j h := D.P_injective (D.sh.injective h)
  rigid i j := by
    have hvan : ∀ a b, D.hom (D.P a) (D.sh (D.P b)) = 0 := by
      intro a b
      rw [D.serre]
      have hI := D.T_shmod 1 a le_rfl
      simp only [zpow_one] at hI
      have e : D.tau (D.P a) = (D.sh ^ (-1 : ℤ)) (D.sh (D.tau (D.P a))) := by
        simp [_root_.zpow_neg, zpow_one]
      rw [e]
      exact D.hom_mod_vanish _ _ (-1) (D.P_mod b) hI (by norm_num) (by norm_num)
    simp only [extC, initCT, D.hom_sh, hvan, add_zero]

variable {D}

/-- Mutation of a cluster-tilting object at `k`: replace `T k` by the other complement. -/
noncomputable def mutCT (hc : D.ComplementUnique) (T : {T : Fin n → D.Obj // D.IsCT T})
    (k : Fin n) : {T : Fin n → D.Obj // D.IsCT T} :=
  ⟨Function.update T.1 k (Classical.choose (hc T.1 k T.2).exists),
    (Classical.choose_spec (hc T.1 k T.2).exists).2.2⟩

/-- The cluster-tilting object reached from `H[1]` along `ks`. -/
noncomputable def ctOf (hc : D.ComplementUnique) (ks : List (Fin n)) :
    {T : Fin n → D.Obj // D.IsCT T} :=
  ks.foldl (mutCT hc) ⟨D.initCT, D.initCT_isCT⟩

end DerivedModel

/-- The piecewise-linear map of [DK, §3]: `g'_k = -g_k`, and for `j ≠ k`,
`g'_j = g_j + [b_jk]_+ g_k` if `g_k ≥ 0`, `g'_j = g_j + [b_kj]_+ g_k` if `g_k ≤ 0`. -/
def dkPhi (b : Mat n) (k : Fin n) (g : Vec n) : Vec n := fun j =>
  if j = k then -g k else if 0 ≤ g k then g j + pos (b j k) * g k else g j + pos (b k j) * g k

namespace DerivedModel

variable {B0 : Mat n}

/-- **Indices in the cluster category** (literature facts; the sources are discussed in
`ClusterIndex.lean`):
* `ind T X` is the index of `X` with respect to the cluster-tilting object `T` [Palu, §2.1],
  [DK, §1] (`[T_0] - [T_1]` for a triangle `T_1 → T_0 → X → ΣT_1`, `T_0, T_1 ∈ add T`), in
  coordinates with respect to the summands `T_1, …, T_n`;
* `ind_self`: `ind_T T_i = [T_i]` [Palu, Lemma 2.1(3)];
* `quiv T` is the antisymmetric matrix of the quiver of `add T` [FK, §2.3]; `quiv_proj`:
  `B(kQ) = -B⁰`; `quiv_mut`: `Q(μ_k T) = μ_k Q(T)` [BIRS, cluster structure (4)];
* `ind_mut` is [DK, Thm 3.1], the multiplicities in the exchange triangles being given by the quiver
  [DK, §4 (3)];
* `ind_proj`: the index with respect to `kQ` on the fundamental domain is `U₀ᵀ [X]` (projective
  resolutions; `ind ΣP_i = -[P_i]` [Palu, Lemma 2.1(3)]). -/
structure IndexData (D : DerivedModel B0) (hc : D.ComplementUnique) where
  ind : (Fin n → D.Obj) → D.Obj → Vec n
  ind_self : ∀ T, D.IsCT T → ∀ l, ind T (T l) = simple l
  quiv : (Fin n → D.Obj) → Mat n
  quiv_proj : quiv D.P = -B0
  quiv_mut : ∀ (T : {T : Fin n → D.Obj // D.IsCT T}) (k : Fin n),
    quiv (mutCT hc T k).1 = mutate k (quiv T.1)
  ind_mut : ∀ (T : {T : Fin n → D.Obj // D.IsCT T}) (k : Fin n) (X : D.Obj), D.IsFD X →
    D.extC X X = 0 → ind (mutCT hc T k).1 X = dkPhi (quiv T.1) k (ind T.1 X)
  ind_proj : ∀ X, D.IsFD X → ind D.P X = (companion B0)ᵀ *ᵥ D.cls X

variable (D : DerivedModel B0)

/-- Literature facts about the cluster category (see the module docstring). -/
structure ClusterModel where
  complement : D.ComplementUnique
  tauC_fd : ∀ X, D.IsFD X → D.IsFD (D.tauC X)
  tauC_ext : ∀ X Y, D.IsFD X → D.IsFD Y → D.extC (D.tauC X) (D.tauC Y) = D.extC X Y
  idx : D.IndexData complement

end DerivedModel

/-- **The cluster category exists** (for the derived category of `kQ₀`): see `ClusterModel`. -/
axiom clusterModel_exists {n : ℕ} {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) :
    ∃ D : DerivedModel B0, Nonempty D.ClusterModel

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

/-- **Rigid lifts are determined by their classes**: for modules this is the field
`mod_rigid_inj` [CB92, §3, Consequence (3)]; the classes `-[P_i]` of the `P_i[1]` are distinct and
nonpositive with `i`-th entry `-1`, while classes of modules are nonnegative. -/
theorem ClusterModel.cls_inj (_C : D.ClusterModel) (X Y : D.Obj) (hX : D.IsFD X) (hY : D.IsFD Y)
    (hXr : D.hom X (D.sh X) = 0) (hYr : D.hom Y (D.sh Y) = 0) (h : D.cls X = D.cls Y) : X = Y := by
  have hPi : ∀ i, projClass B0 i i = 1 := fun i => by
    simp only [projClass, mulVec, dotProduct, transpose_apply, simple, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact companionInv_diag B0 i
  have hmix : ∀ M i, D.IsMod M → D.cls M ≠ D.cls (D.sh (D.P i)) := fun M i hM hc => by
    have h1 := congrFun hc i
    rw [D.cls_sh, D.cls_P, Pi.neg_apply, hPi] at h1
    have := D.cls_mod_nonneg M hM i
    omega
  rcases hX with hXm | ⟨i, rfl⟩ <;> rcases hY with hYm | ⟨j, rfl⟩
  · exact D.mod_rigid_inj X Y hXm hYm hXr hYr h
  · exact absurd h (hmix X j hXm)
  · exact absurd h.symm (hmix Y i hYm)
  · rw [D.cls_sh, D.cls_sh, D.cls_P, D.cls_P, neg_inj] at h
    have h2 := congrArg (fun v => (companion B0)ᵀ *ᵥ v) h
    simp only [companion_transpose_mulVec_projClass] at h2
    by_contra hij
    have hij' : i ≠ j := fun e => hij (by rw [e])
    have := congrFun h2 i
    simp [simple, hij'] at this

lemma ctOf_fd (C : D.ClusterModel) (ks : List (Fin n)) (k : Fin n) :
    D.IsFD ((ctOf C.complement ks).1 k) := (ctOf C.complement ks).2.fd k

lemma ctOf_rigid (C : D.ClusterModel) (ks : List (Fin n)) (k : Fin n) :
    D.hom ((ctOf C.complement ks).1 k) (D.sh ((ctOf C.complement ks).1 k)) = 0 := by
  have := (ctOf C.complement ks).2.rigid k k
  simp only [extC] at this; omega

end DerivedModel

end QuiverMutation
