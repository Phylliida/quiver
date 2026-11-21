import QuiverMutation.FK.Separation
import QuiverMutation.FK.Transition

/-!
# `g`-vectors at any seed and [FK, Thm 6.3(e)] from sign-coherence (Phase I, M6, part 2)

* `hasGVecAt_clusterVar_iff`: **[FZ IV, Cor 6.3 + Prop 7.8]** at the seed `ks` of the
  `B⁰`-pattern: the `g`-vector of the cluster variable `x_{ℓ;ks'}` with respect to the seed `ks`
  exists, is unique, and is column `ℓ` of `G_{t}^{B_ks;ks}`, the `G`-matrix of the pattern rooted at
  `B_ks` along `ks.reverse ++ ks'`. Proof: `transp B⁰ ks` (separation of additions,
  `transp_clusOf`) moves the question to the initial seed of the pattern rooted at `B_ks`, where
  `hasGVecAt_init_gmat` and `hasGVecAt_init_unique` answer it. This needs sign-coherence at the
  roots `B⁰` (for `C_ks` unimodular) and `B_ks` (for the coherent path).
* `fuKeller_gvec_mutation_of_SC`: **[FK, Thm 6.3(e)] = [FZ IV, Conj 7.12]**, with exactly the
  statement of `fuKeller_gvec_mutation` (former axiom, `lean/old/Axioms/FuKeller.lean`), from `SCBoth B⁰`
  (sign-coherence at every root of the mutation classes of `B⁰` and `-B⁰`) instead of
  `IsAcyclic B⁰`. It combines `hasGVecAt_clusterVar_iff` at the seeds `ks` and `ks ++ [l]` with
  the `G`-matrix form [NZ, Prop 4.2(v)] at the root `B_ks` (`gvec_transition_seq`, M4).

`gMut` is the FK copy (`FK/Defs.lean`), a verbatim copy of the archived `QuiverMutation.gMut`.

[FK] C. Fu, B. Keller, *On cluster algebras with coefficients and 2-Calabi-Yau categories*,
arXiv:0710.3152.
[FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: coefficients*, arXiv:math/0602259.
[NZ] T. Nakanishi, A. Zelevinsky, *On tropical dualities in cluster algebras*, arXiv:1101.3736.
-/

namespace QuiverMutation.FK

open Matrix

variable {n : ℕ}

/-- **[FZ IV, Cor 6.3 + Prop 7.8]** at the seed `ks`: `g_{ks}(x_{ℓ;ks'}) = g^{B_ks;ks}_{ℓ;ks'}`,
column `ℓ` of the `G`-matrix of the pattern rooted at `B_ks` along `ks.reverse ++ ks'`. -/
theorem hasGVecAt_clusterVar_iff {B0 : Mat n} {ks : List (Fin n)} (hskew : IsSkew B0)
    (hsc0 : RootSC B0) (hsct : RootSC (mutateSeq ks B0)) (ks' : List (Fin n)) (ℓ : Fin n)
    (g : Vec n) :
    HasGVecAt (clusOf B0 ks) ((clusOf B0 ks').x ℓ) g ↔
      g = fun i => gmat (mutateSeq ks B0) (ks.reverse ++ ks') i ℓ := by
  have hC : IsUnit (seedOf B0 ks).C.det := cmat_det_isUnit hskew hsc0 ks
  have hR : IsSkew (mutateSeq ks B0) := mutateSeq_isSkew ks hskew
  obtain ⟨h, hh⟩ := (transp_clusOf hskew ks hC (ks.reverse ++ ks')).1 ℓ
  rw [← List.append_assoc, clusOf_append_reverse hskew] at hh
  have hz : (clusOf B0 ks').x ℓ =
      transp B0 ks hC ((clusOf (mutateSeq ks B0) (ks.reverse ++ ks')).x ℓ) * ymon (-h) := by
    rw [hh, mul_assoc, ← ymon_add, add_neg_cancel, ymon_zero, mul_one]
  rw [hz, hasGVecAt_transp_iff hskew ks hC]
  have hinit := hasGVecAt_init_gmat (mutateSeq ks B0) hR (ks.reverse ++ ks')
    (coherentPath' hR hsct _) ℓ
  constructor
  · intro hg
    exact hasGVecAt_init_unique hg hinit
  · rintro rfl
    exact hinit

/-- **[FK, Thm 6.3(e)] = [FZ IV, Conj 7.12]**, with exactly the statement of
`fuKeller_gvec_mutation`, from sign-coherence at every root of the mutation classes of `B⁰` and
`-B⁰` (`SCBoth B0`) instead of `IsAcyclic B0`. -/
theorem fuKeller_gvec_mutation_of_SC {n : ℕ} (B0 : Mat n) (hsc : SCBoth B0) (hskew : IsSkew B0)
    (ks : List (Fin n)) (l : Fin n) (z : Amb n) (hz : IsClusterVar B0 z) (g : Vec n)
    (hg : HasGVecAt (clusOf B0 ks) z g) :
    HasGVecAt (clusOf B0 (ks ++ [l])) z (gMut (clusOf B0 ks).s.B l g) := by
  obtain ⟨ks', ℓ, rfl⟩ := hz
  have h1 := (hasGVecAt_clusterVar_iff hskew hsc.rootSC (hsc.mutSeq ks).rootSC ks' ℓ g).1 hg
  rw [clusOf_s, seedOf_B, h1, ← gvec_transition_seq hskew hsc ks ks' l ℓ]
  exact (hasGVecAt_clusterVar_iff hskew hsc.rootSC (hsc.mutSeq (ks ++ [l])).rootSC ks' ℓ _).2 rfl

end QuiverMutation.FK
