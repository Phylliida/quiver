# Agent QW journal

## Goal
REPORT.md §1.1, §1.2, §1.3, §1.5 in `lean/QuiverMutation/Inv/`:
1. Matrix invariants of `MutEquiv` (skew B): integral congruence `B' = Mᵀ B M`, `IsUnit M.det`; `det` equal;
   ℚ-rank equal; cokernels `ℤⁿ ⧸ range B ≃+ ℤⁿ ⧸ range B'`.
2. Parity graph mod 4 (wiki A4) for all-even B: invariant under mutate / mutateSeq / MutEquiv (with π).
3. GI subdivision half: ReflStep preserves |B|; Q_G construction (skew, acyclic, connected); theorem
   `ReflEquiv (Q_G) (Q_H) ↔ Nonempty (G ≃g H)` for min degree ≥ 3.
4. Lipschitz obstruction for frozen rows; corollary: no fixed word multiplies two frozen-row registers.

## Current state
- ALL FOUR PARTS DONE (2026-12-07). `lake build QuiverMutation.Inv.CheckAxioms` succeeds, no warnings;
  every headline theorem: [propext, Classical.choice, Quot.sound] (frozenRow_gmutateSeq: [propext, Quot.sound]).
- Files: Inv/Congruence.lean (171), Inv/Parity.lean (113), Inv/Subdivision.lean (384), Inv/Lipschitz.lean (371),
  Inv/CheckAxioms.lean (39).
- Formulation notes: Q_G uses `e : Fin m ≃ G.edgeSet` (no Fintype instance needed); parity needs no skew;
  GI core `nonempty_iso_of_support` only needs min degree ≥ 3 for G; Lipschitz corollaries cover single word
  (pairs with min(|x|,|y|) unbounded), literal (x,y,0,…) row form, and finite word sets (pigeonhole);
  `frozenFrozen_mul` shows frozen–frozen entries CAN multiply (scope of the obstruction = frozen rows).
- Upstream edits: none needed. Wiki suggestions: A1, A2, A4 → [Lean]; OBSTRUCTIONS Lipschitz / variable
  multiplication → [Lean] (frozen rows only).

## Plan
1. Congruence: N := product of `Fmat`s along the word (via gmutate = mutate rfl), `mutateSeq ks B = Nᵀ B N`,
   N*N' = 1. relabel σ C = Pᵀ C P with P i a = [i = σ a]. Then det (det M = ±1), rank (map to ℚ,
   `rank_mul_eq_left/right_of_isUnit_det`), cokernel (`Submodule.Quotient.equiv` with linear equiv Mᵀ).
2. Parity: even entries preserved by mutate (no skew needed); corrections = (2a)(2b) ≡ 0 mod 4.
3. Subdivision: work on `Fin p ⊕ Fin m`, then `reindex finSumFinEquiv`. Encoding: `e : Fin m ≃ G.edgeSet`.
   (⇒): |·| invariance gives π; neighbour counts: edge nodes ≤ 2, vertex nodes ≥ 3 (only G needs min deg);
   π maps vertex nodes to vertex nodes, bijective on Fin p; adjacency transfers via the edge nodes.
4. Lipschitz: frozen row q ∈ ℤⁿ, step `q'_j = -q_k (j=k), q_j + corr(q_k, B k j)`. Show equals the
   frozen row of `gmutate (inl k)` on `Fin n ⊕ β`. Homogeneous (corr_mul_mul), per-step constant
   `1 + max_j |B k j|`, product along the word. Corollary: affine encodings D + x•A + y•C of the frozen
   block can't give x*y at a fixed frozen×mutable entry for an unbounded set of x (diagonal y=x).
   NOTE: frozen–frozen entries DO compute products (n=1, B=0, rows x, −y: b_fg' = xy), so the
   obstruction is about frozen×mutable entries only; say so in docstrings.

## Log
- Part 2 DONE: `Inv/Parity.lean` builds (parity_mutate, parity_mutateSeq, parity_mutEquiv(_zmod)).
- Part 3 DONE: `Inv/Subdivision.lean` builds (reflEquiv_abs, quiverOfGraph_isSkew/isAcyclic/isConnected, reflEquiv_quiverOfGraph_iff; core `nonempty_iso_of_support` needs min deg ≥ 3 only for G).
- Part 4 DONE: `Inv/Lipschitz.lean` builds (frozenRow_gmutateSeq, frozenMap_smul, frozenMap_lipschitz(_real/With), frozenMap_no_mul (pairs with min(|x|,|y|) unbounded), frozenMap_no_mul_single, no_frozen_multiplication(_unbounded), frozenFrozen_mul remark).
- Added frozenMap_no_mul_finite / no_frozen_multiplication_finite (finite word sets). CheckAxioms done. Final report sent.
- Part 1 DONE: `Inv/Congruence.lean` builds (mutEquiv_congruence, mutEquiv_det, mutEquiv_rank, mutEquiv_coker).
- 2026-12-07: start; journal created after coordinator resume message.
