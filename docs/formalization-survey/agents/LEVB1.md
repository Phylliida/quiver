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
- 2026-12-23 **LEVB1 DONE.** All five CheckAxioms targets build (170 #print axioms, all ⊆ [propext,
  Classical.choice, Quot.sound]). New: EvictRep 168, EvictRepW 147, EvictRepMain 130, EvictRepInc 56, EvictRepEq 124.
  Edited (+337/−70): EvictRule, EvictPrune, EvictOps, EvictCall, EvictTrace, EvictTotal, EvictIncPlay, EvictOuter,
  EvictPoly, EvictSort5Defs (sortJ_eq_bulk only), EvictCost{Adm,Sel,Call,Outer,Bound,Main}, Evict(Inc)CheckAxioms.
- 2026-12-23: read COMMON, brief, LEVICT2/3 sections, LEVICT4b/4d journals, EvictRule, PhaseRule pdSort, the six
  replay lemmas, paper §0.2/§2. Design below (deviation from "explicit R parameter": the replay is a field of EvFuel).

## Design (LEVB1)
**Deviation (reason):** an explicit `R` argument on `sortJ/admitStep/sel/evLoop/evCall/stepEv/loopEv/descendEv` would
touch ~700 lines in ~60 files (every mention of `sel c F`, `stepEv F`, `descendEv F` …). Instead the replay is a field
of the fuel record (the brief allows "one structure of choices"): `EvFuel.rep : Rep := Rep.least` (default), where
`structure Rep where f : RepF; ok : ReplayOK f` carries its own proof of the spec. Then every statement about
`descendEv F` (all LEVICT2/3/4b headlines) holds verbatim for every replay; `descendEv F` with the default replay
(e.g. `evFuel n Z`, `evFuelP n Z`) is exactly the old rule; `descendEvW F := descendEv F.work`
(`F.work = {F with rep := Rep.work}`), `Rep.work.f = pdRepW`.
- `EvictRep.lean` (imports PhaseRule): `toL` (moved from EvictRule, same name), `PPlay c C W ks W'` (positive play on
  C), `PlayLt c C W k` (every positive play on C from W has < k firings), `Settled c C W := (∀ l∈C, G_ll = 2) →
  ∀ l∈C, p_l ≤ 0`, `RP c C W o` (inductive: done (Settled) / step (l∈C, p_l>0, chk cont, RP from fire) / halt (chk
  not cont, o = chk(fire)) / oof), `RepF := (n:ℕ) → Ctx n → Finset (Fin n) → ℕ → Vec n → PO n`,
  `ReplayOK R` = {play : RP c C W (R n c C k W); fuel : PlayLt c C W k → R … ≠ .oof}, `Rep`, `Rep.least`
  (`fun _ c => c.pdSort`).
- `EvictRepW.lean`: `nbL c C l` (= finRange filter m∈C ∧ m≠l ∧ G l m ≠ 0, as BlkOK.nbr), `repLoop c C fuel W Q`
  (fuel = pops; empty queue → cont; pop head l: if l∈C ∧ 0<p_l fire+chk, push nbL in front, else drop),
  `pdRepW c C fuel W := repLoop c C (n*fuel) W (toL C)`, `pdRepW_ok : ReplayOK pdRepW`, `Rep.work`.
  Fuel: pops ≤ |C| + (#firings)(|C|−1) ≤ n·fuel when every play has < fuel firings.
- Rule: `pdEvR (r : Rep) c C fuel W` (bulk, else `r.f n c C fuel W`); `pdEv` kept (old text) with
  `pdEvR Rep.least = pdEv` by rfl; `sortJ c F C b W := … else pdEvR F.rep c C F.pd W`.
- Generic replay lemmas from RP: rep_e (EvictOps), rp_sort (EvictTotal), rp_stop (EvictTrace), rp_play
  (EvictIncPlay), rp_ok (copy of PhaseGen.pdSort_ok), rp_supp (EvictCost). `pdEv_sort` gets `hd : ∀ l∈C, G_ll=2`.
- EvictCost (costed = least-first replay): value/cost lemmas get `hR : F.rep = Rep.least` (rfl at evFuel n Z).
- `sortJ_eq_bulk`: replay written `F.rep.f n c C F.pd W`.

## Log
- EvictRep.lean (146 l: spec, Rep.least) and EvictRepW.lean (defs nbL/repLoop/pdRepW) build; pdRepW definition sent
  to main. Next: pdRepW_ok + Rep.work in EvictRepW; then EvictRule (EvFuel.rep, pdEvR, remove toL).
- pdRepW_ok, Rep.work (EvictRepW 147 l) build. EvictRule edited (rep field, pdEvR, pdEv kept, descendEvR/W,
  EvFuel.withRep/work); toL + mem_toL/toL_nodup/toL_toFinset moved EvictPrune→EvictRep; evFuel/evFuelP as
  structure instances. EvictOps: pplay_len_le, playLt_of_N, rp_e, rep_e, pdEvR_e (sortJ_e uses it). EvictCall:
  rp_ok. EvictTrace: rp_stop. EvictSort5Defs.sortJ_eq_bulk fixed (coordinator: keep EvictSort5* building ALWAYS).
  EvictCheckAxioms + EvictSort5CheckAxioms build. Next: EvictIncCheckAxioms, EvictCostCheckAxioms, Coord.
- SNAPSHOT: **all five CheckAxioms targets build** with the replay field. EvictIncPlay: rp_play, pdEvR_play.
  EvictRep: rp_supp. EvictCostAdm: sortJ_supp via rp_supp; `hrep : F.rep = Rep.least` added to sortC_val, admC_val,
  selC_val, evLoopC_val, callC_val, evLoopC_cost, callC_cost, stepEvLC_val/cost, loopEvLC_val/cost,
  descendEvKRunC_val('), descendEvKRunC_cost, descendEvKC_val, descendEvKC_cost (rfl at evFuel in EvictCostMain).
  EvictTotal: rp_sort, pdEvR_sort (needs hd: G_ll=2 on C), pdEvR_sortedTotal.
  Next: W headlines file EvictRepMain.lean (descendEvW_*), CheckAxioms additions.
- **HEADLINES DONE.** EvictRepMain.lean (130 l): admGood_withRep, evFuelOK_withRep, descendEvWL, descendEvR_{sound,
  valid,terminates,counts_le}, descendEvW_{sound,valid,terminates,evFuel,counts_le,terminates_poly,evFuelP},
  descendEvWL_{valid,cnt_le}. EvictRepInc.lean (56 l): descendEvWL3, descendEvR_inc_le, descendEvW_inc_le(_exact),
  descendEvWL3_{valid,cnt_le}. Added to EvictCheckAxioms / EvictIncCheckAxioms; all five targets build; every new
  headline [propext, Classical.choice, Quot.sound].
  Remaining optional: generic Lemma 2.3 for any replay (pdEvR r = r on PD components) — not required by the brief.
- EvictRepEq.lean (124 l): pd_post_letter, pd_endTot_zero, **rp_of_corrLoop** (generic pdSort_of_corrLoop),
  **pdEvR_eq** (Lemma 2.3 any replay: hh, GCM, PD, CutConn, N < k ⇒ pdEvR r c C k W = r.f n c C k W). In
  EvictCheckAxioms; clean. Next: final check of all five targets, lint of my files, sorry grep, report.
