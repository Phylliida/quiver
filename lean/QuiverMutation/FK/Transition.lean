import QuiverMutation.FK.Duality

/-!
# Conj 7.12 for `G`-matrices, (♠), and the consumer (Phase I, M4)

At a skew root `R` with `SCBoth R` (sign-coherence at every root of the mutation classes of `R` and
`-R`), for every path `q` from `R` to a seed `t`, with `t₁ = μ_k t₀`:

* **[NZ, Prop 4.2(v)], matrix form** (`gmat_cons_mutate`): `G_t^{μ_k R;t₁} = Eᵀ G_t^{R;t₀}` with
  `E = J_k + [-εR]_+^{k•} = leftE ε k R` and `ε` the sign of column `k` of `C_{t₀}^{-B_t;t}`. This is
  the transpose of the left-end step (1.16) of `C`, through `Gᵀ C = I` at both roots.
* **[FZ IV, Conj 7.12] for `G`-matrices** = [NZ, Prop 4.2(v)] (`gvec_transition`): column `l` of
  `G_t^{μ_k R;t₁}` is `gMut R k` applied to column `l` of `G_t^{R;t₀}`. The piecewise-linear form
  comes from the row sign-coherence of `G` ([FZ IV, Conj 6.13], `gmat_row_sign`).
* **(♠)** (`backFrom_gMut_simple`): the backward composition of the `gMut` steps along `p`, applied
  to `e_l`, is column `l` of `G_{t_p}^{R;t₀}`.
* **The consumer** (`backFrom_neg_round_of_SC`): the statement of `FKChain.backFrom_neg_round`, for
  the FK copies `FK.backFrom` and `FK.gMut`, from `SCBoth B⁰` instead of
  `fuKeller_gvec_mutation`; `backFrom_neg_round_of_scMutAcyclic` takes `SCMutAcyclic` instead.

`backFrom` and `gMut` below are the FK copies (`FK/Defs.lean`), not `QuiverMutation.backFrom`
(`FKChain.lean`) and `QuiverMutation.gMut` (`Axioms/FuKeller.lean`), both archived in `lean/old/`.

[NZ] T. Nakanishi, A. Zelevinsky, *On tropical dualities in cluster algebras*, arXiv:1101.3736.
[FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: coefficients*, arXiv:math/0602259.
-/

namespace QuiverMutation.FK

open Matrix

variable {n : ℕ} {R : Mat n}

/-- **[NZ, Prop 4.2(v)], matrix form**: `G_t^{μ_k R;t₁} = (J_k + [-εR]_+^{k•})ᵀ G_t^{R;t₀}`, with
`ε` the sign of column `k` of `C_{t₀}^{-B_t;t}`. -/
theorem gmat_cons_mutate (hR : IsSkew R) (hsc : SCBoth R) (k : Fin n) (q : List (Fin n)) :
    gmat (mutate k R) (k :: q) = (leftE (sgnCol (oppC R q) k) k R)ᵀ * gmat R q := by
  refine leftInv_unique
    (gmat_transpose_mul_cmat' (mutate_isSkew hR) (hsc.mutate k).rootSC (k :: q)) ?_
  rw [cmat_cons_mutate hR hsc, transpose_mul, transpose_transpose]
  have hE : leftE (sgnCol (oppC R q) k) k R * leftE (sgnCol (oppC R q) k) k R = 1 :=
    one_add_rowE_sq R _ k
  calc (gmat R q)ᵀ * leftE (sgnCol (oppC R q) k) k R *
        (leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C)
      = (gmat R q)ᵀ * (leftE (sgnCol (oppC R q) k) k R *
          leftE (sgnCol (oppC R q) k) k R) * (seedOf R q).C := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hE, Matrix.mul_one, gmat_transpose_mul_cmat' hR hsc.rootSC q]

/-- Entries of `(leftE ε k R)ᵀ * G`: only row `k` of `leftE ε k R` differs from the identity. -/
lemma transpose_leftE_mul_apply (ε : ℤ) (k : Fin n) (R G : Mat n) (i j : Fin n) :
    ((leftE ε k R)ᵀ * G) i j = G i j + (if i = k then -2 else pos (-ε * R k i)) * G k j := by
  show (((1 + rowE (-ε) k R)ᵀ * G : Mat n)) i j = _
  rw [transpose_add, transpose_one, Matrix.add_mul, Matrix.one_mul, add_apply,
    transpose_rowE_mul_apply]
  simp only [rowE, if_true]

/-- `pos x = pos (-x) + x`. -/
private lemma pos_eq_pos_neg_add (x : ℤ) : pos x = pos (-x) + x := by
  simp only [pos]; omega

/-- **[FZ IV, Conj 7.12] for `G`-matrices** = [NZ, Prop 4.2(v)]: the `g`-vector of `x_{l;t}` in the
pattern rooted at `t₁ = μ_k t₀` is `gMut R k` of its `g`-vector in the pattern rooted at `t₀`. -/
theorem gvec_transition (hR : IsSkew R) (hsc : SCBoth R) (k : Fin n) (q : List (Fin n))
    (l : Fin n) :
    (fun i => gmat (mutate k R) (k :: q) i l) = gMut R k (fun i => gmat R q i l) := by
  funext i
  have hsgn := gmat_row_sign hR hsc q k l
  have hε : sgnCol (oppC R q) k = 1 ∨ sgnCol (oppC R q) k = -1 := by
    unfold sgnCol; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [gmat_cons_mutate hR hsc, transpose_leftE_mul_apply]
  unfold gMut
  by_cases hi : i = k
  · subst hi
    simp only [if_true]
    ring
  · rw [if_neg hi, if_neg hi, hR k i]
    rcases hε with h | h
    · rw [h] at hsgn ⊢
      have hy : 0 ≤ gmat R q k l := by linarith
      rw [min_eq_right hy]
      ring_nf
    · rw [h] at hsgn ⊢
      have hy : gmat R q k l ≤ 0 := by linarith
      rw [min_eq_left hy, neg_neg, one_mul, pos_eq_pos_neg_add (R k i)]
      ring

/-- **(♠)** ([NZ, (1.13)] read row by row): the backward composition of the `gMut` steps along `p`,
applied to `e_l`, is column `l` of the `G`-matrix `G_{t_p}^{R;t₀}`. -/
theorem backFrom_gMut_simple (hR : IsSkew R) (hsc : SCBoth R) (p : List (Fin n)) (l : Fin n) :
    backFrom gMut R p (simple l) = fun i => gmat R p i l := by
  induction p generalizing R with
  | nil =>
    funext i
    simp [simple, Pi.single_apply, one_apply]
  | cons k p ih =>
    rw [backFrom_cons, ih (mutate_isSkew hR) (hsc.mutate k),
      ← gvec_transition (mutate_isSkew hR) (hsc.mutate k) k p l, mutate_mutate]

/-- **The consumer**: the statement of `FKChain.backFrom_neg_round` (for the FK copies of
`backFrom` and `gMut`), from `SCBoth B⁰` instead of `fuKeller_gvec_mutation`. -/
theorem backFrom_neg_round_of_SC {B0 : Mat n} (hsc : SCBoth B0) (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (ks : List (Fin n)) (l : Fin n) :
    backFrom gMut (-B0) (srcRound n ++ ks) (simple l) = fun i => -gmat B0 ks i l := by
  rw [backFrom_gMut_simple (isSkew_neg hskew) hsc.neg, gmat_neg_round hskew hup]
  rfl

/-- An upper-labelled matrix is acyclic (relabel by the identity). -/
lemma isAcyclic_of_upperLabelled {B : Mat n} (h : UpperLabelled B) : IsAcyclic B :=
  ⟨1, by rwa [relabel_one]⟩

/-- The consumer from the Phase II statement `SCMutAcyclic`, with exactly the hypotheses of
`FKChain.backFrom_neg_round` otherwise (the form needed by swaps (B) + (C) of the blueprint). -/
theorem backFrom_neg_round_of_scMutAcyclic (hSC : SCMutAcyclic) {B0 : Mat n} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (ks : List (Fin n)) (l : Fin n) :
    backFrom gMut (-B0) (srcRound n ++ ks) (simple l) = fun i => -gmat B0 ks i l :=
  backFrom_neg_round_of_SC (scBoth_of_scMutAcyclic hSC hskew (isAcyclic_of_upperLabelled hup))
    hskew hup ks l

/-- `gvec_transition` at the root `B_ks = mutateSeq ks B⁰`, in the form used by the final theorem
(M6, S9): the `g`-vector of `x_{ℓ;ks'}` read at the seed `ks ++ [l]` is `gMut B_ks l` of the one read
at the seed `ks`. -/
theorem gvec_transition_seq {B0 : Mat n} (hskew : IsSkew B0) (hsc : SCBoth B0)
    (ks ks' : List (Fin n)) (l ℓ : Fin n) :
    (fun i => gmat (mutateSeq (ks ++ [l]) B0) ((ks ++ [l]).reverse ++ ks') i ℓ) =
      gMut (mutateSeq ks B0) l (fun i => gmat (mutateSeq ks B0) (ks.reverse ++ ks') i ℓ) := by
  rw [mutateSeq_append, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons_append]
  exact gvec_transition (mutateSeq_isSkew ks hskew) (hsc.mutSeq ks) l _ ℓ

end QuiverMutation.FK
