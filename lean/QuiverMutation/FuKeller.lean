import QuiverMutation.GMat
import QuiverMutation.Derived
import QuiverMutation.Coxeter

/-!
# Lemma D (weak form) from Fu–Keller (writeup Lemma `dual`)

**Axiom `fuKeller`** ([FK, Thm 6.3(b) and Prop 6.2], applied in [FK, §6.6] to acyclic quivers with
principal coefficients, together with [NZ, Prop 1.3], which identifies the `g`-vectors of Fomin–
Zelevinsky with the recursion `gmat`). Let `Q` be the acyclic quiver of `B⁰` (upper labelled, `b_ij`
arrows `i → j`) and `H' = kQ^op` (Fu–Keller work with right `kQ`-modules). In the cluster category
`C_{H'}`, with initial cluster-tilting object `T = H'`, every seed `t` corresponds to a cluster-tilting
object `M_t` whose summands lie in the fundamental domain `mod H' ∨ H'[1]`, and
`g^t_k = ind_T(M_{t,k})`. On the fundamental domain the index is explicit: `ind(P'_i[1]) = -e_i`,
and `ind(M) = U₀[M]` for a module (minimal projective resolution; `[P'_i] = U₀⁻¹ e_i` because the
Euler matrix of `Q^op` is `U₀ᵀ`). Finally `k`-duality `D : mod H' → mod H` (`H = kQ`) preserves
dimension vectors, indecomposability and rigidity. So the axiom says: each `g`-vector is `-e_i`, or
`U₀ [N]` for an indecomposable rigid `kQ`-module `N` (namely `N = D M_{t,k}`).

The form of the axiom (and the sign convention, which the audit `docs/moonshots/audit2` found
delicate) was checked numerically on 9546 `g`-vectors of random acyclic quivers of ranks 3–5:
every column is `-e_i` or `U₀ v` with `v ≥ 0`, `χ₀(v, v) = 1`; the transposed convention fails on
40% of them.

**Lemma D, weak form** (`lemmaD_weak`, proved): the right `χ₀`-dual basis `d^t_k = U₀^{-T} g^t_k`
of the `c`-vectors (`dualBasis_spec`) satisfies `d^t_k = -[ℓ_{t,k}]` with `ℓ_{t,k} = P_i` or
`ℓ_{t,k} = τ⁻¹ N` for an indecomposable rigid module `N`: because `U₀^{-T} U₀ = -Φ⁻¹`
(`companion_mul_coxeter`) and `[τ⁻¹ N] = Φ⁻¹ [N]`. These `ℓ_{t,k}` are the lifts
`τ⁻¹ D M_{t,k}` of the writeup (`Ψ = τ⁻¹D`).

[FK] C. Fu, B. Keller, *On cluster algebras with coefficients and 2-Calabi–Yau categories*,
Trans. AMS 362 (2010), arXiv:0710.3152.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The `k`-th `g`-vector of the seed `seedOf B0 ks`. -/
def gvec (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) : Vec n := fun i => gmat B0 ks i k

/-- The `k`-th vector of the right `χ₀`-dual basis of the `c`-vectors. -/
noncomputable def dvec (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) : Vec n :=
  fun i => dualBasis B0 ks i k

/-- **Fu–Keller** (with [NZ, Prop 1.3], the index on the fundamental domain, and `k`-duality; see
the module docstring). -/
axiom fuKeller {n : ℕ} {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (D : DerivedModel B0) (ks : List (Fin n)) (k : Fin n) :
    (∃ i, gvec B0 ks k = -simple i) ∨
    ∃ N : D.Obj, D.IsMod N ∧ D.hom N (D.sh N) = 0 ∧ gvec B0 ks k = companion B0 *ᵥ D.cls N

lemma companion_transpose_mulVec_dvec (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    (companion B0)ᵀ *ᵥ dvec B0 ks k = gvec B0 ks k := by
  ext i
  have := congrFun (congrFun (companion_transpose_mul_dualBasis B0 ks) i) k
  simpa [mulVec, dotProduct, mul_apply, dvec, gvec] using this

lemma companion_transpose_mulVec_injective (B0 : Mat n) {x y : Vec n}
    (h : (companion B0)ᵀ *ᵥ x = (companion B0)ᵀ *ᵥ y) : x = y := by
  have hU : IsUnit ((companion B0)ᵀ).det := by
    rw [det_transpose, det_eq_one_of_unitri (companion_isUnitri B0)]; exact isUnit_one
  have := congrArg (fun v => ((companion B0)ᵀ)⁻¹ *ᵥ v) h
  simpa [mulVec_mulVec, nonsing_inv_mul _ hU] using this

/-- **Lemma D** (weak form): `d^t_k = -[ℓ]` with `ℓ` a projective `P_i` or `τ⁻¹ N` for an
indecomposable rigid module `N`. -/
theorem lemmaD_weak {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (D : DerivedModel B0) (ks : List (Fin n)) (k : Fin n) :
    (∃ i, dvec B0 ks k = -D.cls (D.P i)) ∨
    ∃ N : D.Obj, D.IsMod N ∧ D.hom N (D.sh N) = 0 ∧ dvec B0 ks k = -D.cls (D.tau.symm N) := by
  rcases fuKeller hskew hup D ks k with ⟨i, hi⟩ | ⟨N, hN, hrig, hg⟩
  · left
    refine ⟨i, companion_transpose_mulVec_injective B0 ?_⟩
    rw [companion_transpose_mulVec_dvec, hi, D.cls_P, mulVec_neg,
      companion_transpose_mulVec_projClass]
  · right
    refine ⟨N, hN, hrig, companion_transpose_mulVec_injective B0 ?_⟩
    rw [companion_transpose_mulVec_dvec, hg, mulVec_neg]
    have hcls : D.cls N = coxeter B0 *ᵥ D.cls (D.tau.symm N) := by
      rw [← D.cls_tau, Equiv.apply_symm_apply]
    rw [hcls, mulVec_mulVec, companion_mul_coxeter hskew hup, neg_mulVec]

end QuiverMutation
