import QuiverMutation.FuKeller
import QuiverMutation.Transjective

/-!
# The cluster category and Lemma D (writeup Lemma `dual`, strong form)

Objects of the cluster category `C = D^b(mod kQ)/τ⁻¹[1]` are represented by their lifts to the
fundamental domain `mod H ∨ H[1]` (`IsFD`). For such lifts
`Ext¹_C(X, Y) ≅ Ext¹_D(X, Y) ⊕ D Ext¹_D(Y, X)` [BMRRT, Prop 1.7(b)], whose dimension is `extC`.
A cluster-tilting object is a family of `n` distinct lifts with `Ext¹_C = 0` between all of them
(`IsCT`; [BMRRT, Thm 3.3] maximal rigid objects have `n` summands). The initial one is
`H[1] = ⊕ P_i[1]` (`initCT_isCT`, proved).

**`ClusterModel`** collects literature facts about `C`, asserted (together with the derived
category itself) by the axiom `clusterModel_exists`:
* `complement` — an almost complete cluster-tilting object has exactly two complements
  [BMRRT, Thm 5.1]; this defines mutation `mutCT` and the cluster-tilting object `ctOf ks` reached
  from `H[1]` along `ks`;
* `tauC_*` — `τ` is an autoequivalence of `C` [BMRRT, Prop 1.3]; on lifts it is `tauC`
  (`P_i ↦ P_i[1]`, otherwise `τ`);
* `cls_inj` — rigid objects of the fundamental domain are determined by their classes (an
  exceptional module is determined by its dimension vector [Ri, Happel–Ringel]; the `P_i[1]` have
  nonpositive classes);
* `lemmaD` — **Lemma D, strong form**: the right `χ₀`-dual basis of the `c`-vectors of the seed
  `seedOf B⁰ ks` is minus the classes of `ctOf ks`. This is Fu–Keller [FK, Thm 6.3(a),(b),
  Prop 6.2, §6.6] for `H' = kQ^op` with `T = H'` (the bijection between seeds and reachable
  cluster-tilting objects is compatible with mutation and `g^t_k = ind_T M_{t,k}`), with
  `ind = U₀[−]` on the fundamental domain, [NZ, Thm 1.2] (`G_tᵀC_t = I`, proved in `GMat.lean`), and
  the anti-equivalence `Ψ = τ⁻¹D : C_{H'} → C_H`, which maps `mod H' ∨ H'[1]` onto `mod H ∨ H[1]`,
  `H'` to `H[1]`, and preserves cluster-tilting objects and their mutation (writeup, proof of
  Lemma `dual`). The sign was checked numerically (`docs/moonshots/audit2`, and the form
  `g = -e_i` or `U₀[N]` on 9546 `g`-vectors).

[BMRRT] A. Buan, R. Marsh, M. Reineke, I. Reiten, G. Todorov, *Tilting theory and cluster
combinatorics*, Adv. Math. 204 (2006).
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

variable (D)

/-- Literature facts about the cluster category (see the module docstring). -/
structure ClusterModel where
  complement : D.ComplementUnique
  tauC_fd : ∀ X, D.IsFD X → D.IsFD (D.tauC X)
  tauC_surj : ∀ Y, D.IsFD Y → ∃ X, D.IsFD X ∧ D.tauC X = Y
  tauC_ext : ∀ X Y, D.IsFD X → D.IsFD Y → D.extC (D.tauC X) (D.tauC Y) = D.extC X Y
  cls_inj : ∀ X Y, D.IsFD X → D.IsFD Y → D.hom X (D.sh X) = 0 → D.hom Y (D.sh Y) = 0 →
    D.cls X = D.cls Y → X = Y
  lemmaD : ∀ (ks : List (Fin n)) (k : Fin n), dvec B0 ks k = -D.cls ((ctOf complement ks).1 k)

end DerivedModel

/-- **The cluster category exists** (for the derived category of `kQ₀`): see `ClusterModel`. -/
axiom clusterModel_exists {n : ℕ} {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) :
    ∃ D : DerivedModel B0, Nonempty D.ClusterModel

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

lemma ctOf_fd (C : D.ClusterModel) (ks : List (Fin n)) (k : Fin n) :
    D.IsFD ((ctOf C.complement ks).1 k) := (ctOf C.complement ks).2.fd k

lemma ctOf_rigid (C : D.ClusterModel) (ks : List (Fin n)) (k : Fin n) :
    D.hom ((ctOf C.complement ks).1 k) (D.sh ((ctOf C.complement ks).1 k)) = 0 := by
  have := (ctOf C.complement ks).2.rigid k k
  simp only [extC] at this; omega

end DerivedModel

end QuiverMutation
