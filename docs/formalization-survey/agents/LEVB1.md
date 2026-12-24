# LEVB1 — local eviction with the paper's free replay order (option B, rule layer)

## Goal (coordinator, 2026-12-23; user chose option B)
The only obstacle to an exact O(n⁴Z) for local eviction is the PD replay in `pdEv` (`SimpleDesc/EvictRule.lean`):
after the bulk endpoint fails its height check, `c.pdSort C fuel W` (PHASE's `Ctx.pdSort`, `PhaseRule.lean:144`)
replays the positive play firing the **least** positive label first, and the stop point depends on the order.
LEVICT-PROOF says "any i" there. Make the rule's replay order free and re-prove the results for the new rule.

**Design (recommended; deviate only with a reason written in this journal):**
1. A replay specification `ReplayOK R` for functions `R : Ctx n → Finset (Fin n) → ℕ → Vec n → PO n` (or a stateful
   variant) capturing exactly what the proofs use of `pdSort`: it fires only labels `l ∈ C` with `0 < c.p W l`,
   checks heights after every firing like `chk`, returns `.cont W'` only when `C` is nonpositive at `W'`, `.stop`
   at the first failed check, never `.oof` with enough fuel. The six replay lemmas (`pdSort_e`, `pdSort_of_corrLoop`
   in EvictOps; `pdSort_sort` in EvictTotal; `pdSort_stop` in EvictTrace; `pdSort_play` in EvictIncPlay; `pdSort_ok`
   used in EvictCall) are all inductions over positive firings: prove them once from `ReplayOK`.
2. A **worklist replay** `pdRepW` (new file `EvictRepW.lean`, written FIRST): state `(W, Q : List (Fin n))`, pop
   the head `l`; if `l ∈ C ∧ 0 < c.p W l` fire with the height check and push the `C`-neighbours of `l`
   (`m ∈ C`, `m ≠ l`, `c.G l m ≠ 0`); otherwise drop it; initial `Q` = `C` as a list; explicit fuel. Invariant:
   every positive label of `C` is in `Q` (a firing at `l` changes pairings only at neighbours of `l`, and makes
   `p_l < 0` when `G_ll = 2`). Prove `ReplayOK pdRepW` (under the context facts available at step 5, e.g. `CtxOK`)
   and `ReplayOK (·.pdSort)`.
   **As soon as `pdRepW` builds, send its exact definition (file, name, signature) to the coordinator**: a parallel
   agent (LEVB3) will implement its costed version against it.
3. Parametrize the rule: `pdEvR R`, `sortJR R`, …, `descendEvR R` (or one structure of choices), with
   `descendEv := descendEvR (·.pdSort)` kept as an abbreviation so existing names keep meaning the old rule, and
   `descendEvW := descendEvR pdRepW`. Re-prove for every `R` with `ReplayOK R` (in particular for `descendEvW`):
   LEVICT2 (`descendEv_sound`, `descendEv_valid`, `descendEv_terminates`), LEVICT3 (`descendEv_counts_le`,
   `descendEvL_valid`, `descendEvL_cnt_le`, `descendEv_evFuelP`), LEVICT4b (`descendEv_inc_le`, `descendEvL3_valid`,
   `descendEvL3_cnt_le`). Headlines for the W instance: `descendEvW_sound`, `descendEvW_valid`,
   `descendEvW_counts_le`, `descendEvW_inc_le`, `descendEvWL3_valid` (names may vary; list them in the report).
   If parametrizing in place is impossible, switching `descendEv` to the worklist replay in place is acceptable,
   provided everything below still builds.

**Ownership:** you own all existing `SimpleDesc/Evict*.lean` files except `EvictCoord*` (read-only), plus new files
`EvictRep*.lean`. Do NOT change the definitions or statements of `bulkJ`, `BlkOK`, `sortBlockC`, `sortBlockC_val`,
`sortBlockC_cost(_pd)('),` `idOK_of_block`, the large-fold definition in `EvictIncDefs` (`cnorm`, "large"), or anything
in `EvictCoord*`; a parallel agent (LEVB2) builds on them. You MAY adjust `sortJ_eq_bulk` (it mentions the replay).
PHASE files (`Phase*.lean`) are read-only: don't change `Ctx.pdSort`.
**Build invariant:** at the end (and at every snapshot you report) these all build:
`lake build QuiverMutation.SimpleDesc.EvictCheckAxioms QuiverMutation.SimpleDesc.EvictIncCheckAxioms
QuiverMutation.SimpleDesc.EvictSort5CheckAxioms QuiverMutation.SimpleDesc.EvictCostCheckAxioms
QuiverMutation.SimpleDesc.EvictCoordCheckAxioms`. Add the new headlines to EvictCheckAxioms / EvictIncCheckAxioms.

## Current state
(not started)

## Log
