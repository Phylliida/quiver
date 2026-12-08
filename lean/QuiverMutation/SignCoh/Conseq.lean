import QuiverMutation.SignCoh.Facet
import QuiverMutation.FK.Main
import QuiverMutation.Laurent.FPoly

/-!
# Consequences of sign-coherence for every skew-symmetric `B0`

From `rootSC_of_isSkew` (`Facet.lean`):
* `scBoth_of_isSkew`: `FK.SCBoth B0` for every skew `B0`;
* `fuKeller_gvec_mutation`: [FK, Thm 6.3(e)] = [FZ IV, Conj 7.12] for every skew `B0` (the statement of the former
  axiom `fuKeller_gvec_mutation`, now unconditional);
* `hasGVecAt_clusterVar_iff'`: `g`-vectors with respect to an arbitrary seed [FZ IV, Cor 6.3 + Prop 7.8];
* the Nakanishi–Zelevinsky dualities [NZ, Thm 1.2 (1.11)–(1.13), Prop 1.4 (1.16)] and row sign-coherence of `G`
  [FZ IV, Conj 6.13] for every skew `B0`;
* `Fpoly_constantCoeff`: every `F`-polynomial has constant term `1` [FZ IV, Conj 5.4].

[FK] C. Fu, B. Keller, arXiv:0710.3152. [FZ IV] S. Fomin, A. Zelevinsky, arXiv:math/0602259.
[NZ] T. Nakanishi, A. Zelevinsky, arXiv:1101.3736.
-/

namespace QuiverMutation.SignCoh

open Matrix QuiverMutation.FK

variable {n : ℕ}

/-- **Sign-coherence of `c`-vectors** for every skew-symmetric `B0`, in the form of `cvec_signCoherent` (NZ.lean,
the acyclic case) ([DWZ II, Thm 1.7]; [FZ IV, Conj 5.4 ⇔ Prop 5.6]). -/
theorem cvec_signCoherent_of_isSkew {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n)) (a : Fin n) :
    Nonneg ((seedOf B0 ks).cvec a) ∨ Nonpos ((seedOf B0 ks).cvec a) :=
  rootSC_of_isSkew hskew ks a

/-- Sign-coherence at every root of the mutation classes of `B0` and `-B0`. -/
theorem scBoth_of_isSkew {B0 : Mat n} (hB0 : IsSkew B0) : SCBoth B0 := fun ks =>
  ⟨rootSC_of_isSkew (mutateSeq_isSkew ks hB0), rootSC_of_isSkew (mutateSeq_isSkew ks (isSkew_neg hB0))⟩

/-- **[FK, Thm 6.3(e)] = [FZ IV, Conj 7.12]** for every skew-symmetric `B0`: if `z` is a cluster variable with
`g`-vector `g` with respect to the seed `ks`, then its `g`-vector with respect to `ks ++ [l]` is
`gMut (B_ks) l g` (the piecewise-linear mutation of `g`-vectors). -/
theorem fuKeller_gvec_mutation {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n)) (l : Fin n) (z : Amb n)
    (hz : IsClusterVar B0 z) (g : Vec n) (hg : HasGVecAt (clusOf B0 ks) z g) :
    HasGVecAt (clusOf B0 (ks ++ [l])) z (gMut (clusOf B0 ks).s.B l g) :=
  fuKeller_gvec_mutation_of_SC B0 (scBoth_of_isSkew hskew) hskew ks l z hz g hg

/-- **[FZ IV, Cor 6.3 + Prop 7.8]** for every skew `B0`: the `g`-vector of `x_{ℓ;ks'}` with respect to the seed
`ks` exists, is unique, and is column `ℓ` of `G^{B_ks;ks}_{ks.reverse ++ ks'}`. -/
theorem hasGVecAt_clusterVar_iff' {B0 : Mat n} (hskew : IsSkew B0) (ks ks' : List (Fin n)) (ℓ : Fin n)
    (g : Vec n) :
    HasGVecAt (clusOf B0 ks) ((clusOf B0 ks').x ℓ) g ↔
      g = fun i => gmat (mutateSeq ks B0) (ks.reverse ++ ks') i ℓ :=
  hasGVecAt_clusterVar_iff hskew (rootSC_of_isSkew hskew) (rootSC_of_isSkew (mutateSeq_isSkew ks hskew)) ks' ℓ g

/-- **[NZ, Thm 1.2 (1.11)]** `G_tᵀ C_t = I` for every skew `B0`. -/
theorem gmat_transpose_mul_cmat {B0 : Mat n} (hB0 : IsSkew B0) (q : List (Fin n)) :
    (gmat B0 q)ᵀ * (seedOf B0 q).C = 1 :=
  gmat_transpose_mul_cmat' hB0 (rootSC_of_isSkew hB0) q

/-- **[NZ, (1.12)]** `C_t^{B0;t₀} · C_{t₀}^{-B_t;t} = I` for every skew `B0`. -/
theorem cmat_mul_oppC' {B0 : Mat n} (hB0 : IsSkew B0) (q : List (Fin n)) :
    (seedOf B0 q).C * oppC B0 q = 1 :=
  cmat_mul_oppC hB0 (scBoth_of_isSkew hB0) q

/-- **[NZ, (1.13)]** `(G_t^{B0;t₀})ᵀ = C_{t₀}^{-B_t;t}` for every skew `B0`. -/
theorem gmat_transpose_eq_oppC' {B0 : Mat n} (hB0 : IsSkew B0) (q : List (Fin n)) :
    (gmat B0 q)ᵀ = oppC B0 q :=
  gmat_transpose_eq_oppC hB0 (scBoth_of_isSkew hB0) q

/-- **[NZ, Prop 1.4 (1.16)]** the left-end step `C(μ_k B0, k :: q) = E(ε) C(B0, q)` for every skew `B0`. -/
theorem cmat_cons_mutate' {B0 : Mat n} (hB0 : IsSkew B0) (k : Fin n) (q : List (Fin n)) :
    (seedOf (mutate k B0) (k :: q)).C = leftE (sgnCol (oppC B0 q) k) k B0 * (seedOf B0 q).C :=
  cmat_cons_mutate hB0 (scBoth_of_isSkew hB0) k q

/-- **[FZ IV, Conj 6.13] = [NZ, Prop 4.2(iii)]** every row of every `G`-matrix is sign-coherent (skew `B0`). -/
theorem gmat_row_sign' {B0 : Mat n} (hB0 : IsSkew B0) (q : List (Fin n)) (k : Fin n) :
    ∀ j, 0 ≤ sgnCol (oppC B0 q) k * gmat B0 q k j :=
  gmat_row_sign hB0 (scBoth_of_isSkew hB0) q k

/-- **[FZ IV, (6.14)/Prop 6.14]** `G_t B_t = B0 C_t` for every skew `B0`. -/
theorem gmat_mul_B {B0 : Mat n} (hB0 : IsSkew B0) (q : List (Fin n)) :
    gmat B0 q * (seedOf B0 q).B = B0 * (seedOf B0 q).C :=
  gmat_mul_B' hB0 (rootSC_of_isSkew hB0) q

/-- The `G`-matrix initial-seed mutation [NZ, (1.16)/Prop 4.2(v)] for every skew `B0`. -/
theorem gmat_cons_mutate' {B0 : Mat n} (hB0 : IsSkew B0) (k : Fin n) (q : List (Fin n)) :
    gmat (mutate k B0) (k :: q) = (leftE (sgnCol (oppC B0 q) k) k B0)ᵀ * gmat B0 q :=
  gmat_cons_mutate hB0 (scBoth_of_isSkew hB0) k q

/-! ### `F`-polynomials have constant term `1` -/

lemma constantCoeff_prod_X_pow (e : Fin n → ℕ) :
    MvPolynomial.constantCoeff (∏ j, MvPolynomial.X j ^ e j : MvPolynomial (Fin n) ℤ) =
      if ∀ j, e j = 0 then 1 else 0 := by
  rw [map_prod]
  simp only [map_pow, MvPolynomial.constantCoeff_X]
  split_ifs with h
  · simp [h]
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)

/-- **[FZ IV, Conj 5.4]** for every skew-symmetric `B0`: every `F`-polynomial `F_{ℓ;t}` has constant term `1`. -/
theorem Fpoly_constantCoeff {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    MvPolynomial.constantCoeff (Laurent.Fpoly B0 ks l) = 1 := by
  induction ks using List.reverseRecOn generalizing l with
  | nil => rw [Laurent.Fpoly_nil hB0]; simp
  | append_singleton ks k ih =>
    by_cases hlk : l = k
    · subst hlk
      have h := congrArg MvPolynomial.constantCoeff (Laurent.Fpoly_append_self hB0 ks l)
      simp only [map_mul, map_add, constantCoeff_prod_X_pow] at h
      simp only [map_prod, map_pow, ih, one_pow, Finset.prod_const_one, mul_one] at h
      obtain ⟨i0, hi0⟩ := cmat_col_ne_zero' hB0 (rootSC_of_isSkew hB0) ks l
      rcases rootSC_of_isSkew hB0 ks l with hc | hc
      · have h1 : ¬ ∀ j, (pos ((seedOf B0 ks).C j l)).toNat = 0 := fun hall => by
          have := hall i0; have := hc i0; simp only [pos] at *; omega
        have h2 : ∀ j, (pos (-(seedOf B0 ks).C j l)).toNat = 0 := fun j => by
          have := hc j; simp only [pos]; omega
        rw [if_neg h1, if_pos h2, zero_add] at h
        exact h
      · have h1 : ∀ j, (pos ((seedOf B0 ks).C j l)).toNat = 0 := fun j => by
          have := hc j; simp only [pos]; omega
        have h2 : ¬ ∀ j, (pos (-(seedOf B0 ks).C j l)).toNat = 0 := fun hall => by
          have := hall i0; have := hc i0; simp only [pos] at *; omega
        rw [if_pos h1, if_neg h2, add_zero] at h
        exact h
    · rw [Laurent.Fpoly_append_ne hB0 ks hlk]
      exact ih l

end QuiverMutation.SignCoh
