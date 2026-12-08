# Helper FZFT2-R2: rank-2 relations of seed mutation

## Goal
In `lean/QuiverMutation/FiniteType/Rank2.lean` prove `seed_square`, `seed_pentagon`, `cseed_square`,
`cseed_pentagon` (statements fixed by the coordinator, see task). Axiom check in
`lean/QuiverMutation/FiniteType/CheckRank2.lean`.

## Current state
DONE. All four theorems build (`lake build QuiverMutation.FiniteType.Rank2`, no warnings), axioms
propext/Classical.choice/Quot.sound only (`CheckRank2.lean`). Rank2.lean 428 lines.
Extra: `cseed_pentagon'` (stronger: only hx, hxk, hxl needed; hxkl/hxlk redundant), `seed_pentagon_one`,
`cseed_pentagon_one` (b_kl = 1, only hx, hxk), `a2_cluster`, `frz`, `colv`, `exch_eq`,
`exch_mutate_of_zero`, `Seed/CSeed.perm_swap_swap`, `CSeed.ext'`, tactics `pent_close/row_close/col_close`.

## Plan
1. Scalar layer: `inc r c := pos r * pos c - pos (-r) * pos (-c)` (the mutation increment). Row data
   `(a,b) = (r_k, r_l)`, column data `(p,q) = (c_k,c_l)`. For `b_kl = 1`: the five sign regions of the
   A2 fan (row: a,b≥0 | a≥0,b≤0,a+b≥0 | a≥0,a+b≤0 | a,b≤0 | a≤0,b≥0; same for columns), in each region
   every `pos` argument has a determined sign, so `simp (disch := omega) [pos_of_nonneg, pos_of_nonpos]`
   then `ring` closes the identity (regions are closed with nonempty interior => symbolic identity).
2. Seed pentagon for `B k l = 1` entrywise (9 index cases for B, 3 for C), then `-1` from `(l,k)` case
   via `Seed.mutate_perm`, `Seed.mutate_mutate`, `perm_perm`.
3. Cluster: frozen monomial `M φ = ymon (φ ∘ inr) * ∏_{i ∉ {k,l}} x_i^{φ (inl i)}`, φ : Fin n ⊕ Fin n → ℤ.
   Abstract A2 lemma over a field with multiplicative `M`: v2 = u2' (3 exponent identities) and
   u3 = v1' (identities c⁺ = b⁺+a⁻, c⁻+d⁺ = b⁺+a⁺, c⁻+d⁻ = b⁻), where d = b + a⁺, c = -a + d⁺,
   a' = a - b⁻.
4. Squares: direct entrywise (b_kl = 0), cluster: exch at k unchanged by μ_l.

## Log
- 2026-12-07: read COMMON.md, Seeds/ClusterAlg/SeedAct/Basic. Math worked out (plan above).
- Seed part done: scalar 5x5-region method works (~15 s for whole file). -1 case via Seed.mutate_perm +
  Seed.mutate_mutate + perm_swap_swap.
- Cluster part: abstract `a2_cluster` over a field with multiplicative M; `frz x k l φ` with
  `Frz k l = {i // i ≠ k ∧ i ≠ l} ⊕ Fin n`; `exch_eq` splits off x_k, x_l. `cseed_pentagon_one` compiles
  (does not need hxl/hxkl/hxlk; those are used by the symmetric -1 case).
- Final: cseed_pentagon, cseed_square, docstrings, lines wrapped to 100; lake build OK; axioms checked.
