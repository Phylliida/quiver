# LEVICT4d (costed descendEv, O(n⁴Z) on every input; started 2026-12-23)

## Goal (coordinator)
Formalize `LEVICT-PROOF.md` §8 (item 5, Corollary 8.2): a computable costed version of local eviction with an
explicit operation count in the `Costed` tick model of `lean/QuiverMutation/DecideCost.lean`.
- Implementation per §8.1 (data: resident flags, resident-neighbour lists, outsider buckets by degree, base vector
  `β` for lazy pairings, `U_call`, `h(Y)`; per-step costs: insertion/eviction O(n), firing O(1), pruning test O(n)
  incl. the radius-9 ball, selection, snapshots, close-pair moves and frame writes O(n²)), and step 5 through the
  oracle `sortBlockC` that LEVICT4c is building in parallel (`EvictSort5*.lean`). Until it exists, write your rule
  against an explicit interface (a structure with the oracle's value equation and cost bound as fields) and
  instantiate at the end; the final headlines must be unconditional.
- Variant `descendEvK`: the counter-limited rule of LEVICT3/LEVICT4b (`descendEvL` + event limit
  `N_ev = 2^25 n³ Z`, admission limit, incidence limit `N_inc = 4096 b² n³ Z` from LEVICT4b's EvictInc* files when
  ready) plus any further cheap local budgets needed for every-input costs. **Lesson from PCOST (PHASE):** on invalid
  inputs fuel-bounded loops can run their whole fuel and degree bounds fail, so every-input O(·) bounds need explicit
  budgets/cutoffs (e.g. per-call or per-phase firing budgets, a degree check where §8.1 uses Lemma 2.6); see
  `docs/formalization-survey/agents/PCOST.md` and `SimpleDesc/PhaseCostK*.lean` for the pattern (`descendPhK_eq`:
  budgets never fire when U has unit diagonal; `descendPhKL_valid`).
- Headlines: value equality of the costed run with `descendEvK` on every input; **every-input cost
  `≤ C·n⁴·Z`** (1 ≤ n, 1 ≤ Z, explicit C) at the standard fuels; and **`descendEvK … = descendEv …` on valid
  inputs** (via `descendEvL_valid`, LEVICT4b's incidence result, and "your extra budgets never fire").
Files: new `lean/QuiverMutation/SimpleDesc/EvictCost*.lean` only. Everything else is read-only (LEVICT4b: EvictInc*,
LEVICT4c: EvictSort5*).

## Current state
(not started)

## Log

- 2026-12-23 (coordinator) Restored from commit 4d3b83e0 after LEVICT.md was overwritten by a concurrent full-file write; the agent's own notes in this section (Analysis, state) were lost and must be re-added.
