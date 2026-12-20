# TLP1 journal

## Goal
Formalize the foundations of totally linearly proper (TLP) orders in `lean/QuiverMutation/TLP/` (namespace
`QuiverMutation.TLP`). Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, sections
"The cyclic class", "Simultaneous properness (L2)", "A difference-inequality description …" and
"A bounded table for the set of lifts of a prefix"; definitions in `docs/prover-prompts-2026-12-19/P10-TLP-ORDERS.md`
§1; the original definitions are in Neville–Thomas `docs/papers/spth.tex` (Def 1.9, 1.15, Prop 1.18, Def 1.19, 1.23).
Status of each result (all checked by hand and numerically): `docs/prover-prompts-2026-12-19/P10-RESULTS.md`,
items 3, 5 (difference polytope) and 10.

Milestones (in order; each headline unconditional apart from `IsSkew B` / `MutationAcyclic B`):
- **M1 definitions** (`TLP/Defs.lean`): linear wiggles and wiggle equivalence of linear orders
  (`Equiv.Perm (Fin n)` as in `COQ/`), conditions (+)_i / (−)_i, `LinProper`, the proper mutations μ_i^± on
  linearly ordered matrices (well defined up to wiggles), `TLP` (NT Def 1.23: for every word, signs/wiggles may
  depend on the whole word) and `TLPOnline` (signs chosen step by step). Prove TLP depends only on the wiggle class,
  and `TLPOnline → TLP`. Cut degrees d ∈ {0,1}; wiggle class ↔ degree assignment.
- **M2 cyclic class** (`TLP/Cyclic.lean`): `tlp_cyclic_totallyProper`: the cyclic closure of a TLP order is
  `COQ.TotallyProper` (this is the missing proof of NT Prop 1.27). Reuse `COQ/TotallyProper.lean` (`fn_thm_14_3`,
  `PMStep`, `IsProperAt`, `IsLinProperAt`, `WEquiv`) and FN Thm 2.14 if present in `COQ/`.
- **M3 Theorem L2** (`TLP/L2.lean`): for mutation-acyclic B, every TLP class contains a tearing of a vertex-proper
  cyclic ordering in the totally proper cyclic class (winding inequality 2w(C) + b(C) ≥ 1 for nonempty closed
  walks; acyclic comparison graph). Uses `COQ.neville_thm_1_1`, `COQ.fn_thm_14_3`, chordless windings.
- **M4 difference polytope** (`TLP/Polytope.lean`): the one-move degree rules; for a fixed word, the initial
  height vectors realizing it with an LP endpoint are exactly the integral solutions of the shortest-path
  difference system; TLP classes = {p : p_i − p_j ≤ D_ij}; closure under pointwise min/max (`tlp_inf`, `tlp_sup`).
- **M5 forward update** (`TLP/Projection.lean`): the exact one-letter update of item 10 (stall criterion, update
  formulas, normalization, endpoint test) and `tlp_iff_no_stall`: TLP ⇔ along every word the update never stalls
  and the endpoint test passes.
- `TLP/Index.lean` listing headlines; `TLP/CheckAxioms.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you
and BM, which works in `lean/QuiverMutation/BarotMarsh/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLP.<File>` (background for long builds).
- Never edit `lean/QuiverMutation/Spec/`, never run `scripts/spec_gate.sh`; do not touch the CollatzCycle WIP files
  or `lean/scratch-*`.
- If a milestone statement is false as written, stop and report with evidence (do not weaken silently).

## Current state
M1, M2, M3 done (`TLP/Defs.lean`, `TLP/Cyclic.lean`, `TLP/L2.lean`, axioms clean). M4 next (`TLP/Polytope.lean`).

## Plan
M1 → M5 in order. Report to the coordinator after each milestone.

Design (2026-12-20):
- Orders `o : Equiv.Perm (Fin n)`, `opos`, `eta` (signed cut degree: for an arrow i→j, `eta B o i j = 1` iff cut).
  Linear wiggle = `SwapStep B` (Wiggle.lean); `LWEquiv := ReflTransGen (SwapStep B)`; ↔ `SameOr` (bubble sort
  `swaps_of_sameOr`). Class ↔ cut degrees: `sameOr_of_eta`, `eta_congr_of_sameOr`.
- `PlusAt B o k` / `MinusAt B o k` = (+)_k / (−)_k; `IsProperAt ↔ PlusAt ∨ MinusAt` (NT Prop 1.18).
- `mutPlus B o k := ofKey key` with key v≠k ↦ 2·opos v, k ↦ 2·P+1, P = max opos over Out(k)∪{k};
  `mutMinus`: v≠k ↦ 2·opos v+1, k ↦ 2·M, M = min opos over In(k)∪{k}.
- `LStep`, `LRun` (wiggles before each step and at the end), `TLP` (NT 1.23, lookahead), `TLPOnline` (strategy set).
- M2: rotation `o1` (move initial block S to the end, via `ofKey`); generic lemma: rotating an initial segment S
  gives `IsPot` with indicator of S. Then plus/minus step closes to `PMStep.mutation` up to `WEquiv`; induction
  on `PMClass` with invariant "q is WEquiv to every linear realization of the word" (fn_prop_6_4).
- M3: winding inequality 2w+b ≥ 1 (adapt `closed_walk_zero` induction, Wiggle.lean), extended comparison graph
  acyclic, linear extension (copy of `exists_linExt`, Paper/Main/Alg.lean). L2 needs no mutation-acyclicity
  once M2 is proved (InLambda from fn_cor_14_10).
- M4: heights `IsHeight B o0 o p` (eta_o = eta_o0 + p_j − p_i); realizations of a word ↔ solutions of a
  difference system; tlp_inf/sup by pointwise min/max of height sequences of two realizations.

## Log
- 2026-12-20: read brief, COMMON, P10 sources, COQ infra (Defs, WiggleClass, ProperMut, TotallyProper, Neville,
  Wiggle). spth.tex is at repo root `spth.tex` (not docs/papers).
- M1 done: `TLP/Defs.lean` (LWEquiv, cutDeg, PlusAt/MinusAt, LinProper, mutPlus/mutMinus + well-definedness,
  LStep/LRun/TLP/TLPOnline, `TLPOnline.tlp`, `tlp_congr`, `isProperAt_iff_plusAt_or_minusAt`,
  `lwEquiv_iff_cutDeg`, `exists_order_of_cutDeg`).
- M2 done: `TLP/Cyclic.lean`: `tlp_cyclic_totallyProper` (+ `LStep.closes`, `LRun.pmClass`,
  `pmClass_wEquiv_lRun`, `nt_prop_1_27`, `tlp_inLambda`, `tlp_wEquiv_of_inLambda`). Axioms: propext,
  Classical.choice, Quot.sound. Note: M3 (L2) then needs no mutation-acyclicity (InLambda comes from M2).
- M3 done: `TLP/L2.lean` (429 lines): winding inequality `one_le_wsum_wval` for any antisymmetric cochain with
  `PrescribedWind`; `extRel_acyclic` (orientation + added comparisons through a vertex set P);
  `exists_properOn`, `exists_vertexProper`, `properAt_iff_not_cut_cut`, `linProper_iff_not_cut_cut`,
  `sdeg` + `exists_order_of_prescribed` (realizability of {0,1} degrees with prescribed windings),
  `tlp_L2`, `tlp_L2_mutationAcyclic`. Axioms clean.

M4 plan (heights): fix reference order o0 (TP class). `IsHeight B o0 o p := ∀ i j, 0 < B i j →
cutDeg o i j = cutDeg o0 i j + p j - p i`. Steps: (1) one-move degree rules for mutPlus/mutMinus (s = 0/1);
(2) formal degree propagation g along a word (s = 0 always, shortcut sums); (3) realization of word ↔ integer
solution of the system (heights p^t at each time, 0 ≤ p'_k − p_k ≤ 1, edge bounds, endpoint two-path bounds);
(4) tlp_inf / tlp_sup by pointwise min/max of the two height sequences; (5) projection to initial heights via
elimination (D_ij), TLP set = {p : p_i − p_j ≤ D_ij} (D in WithTop ℤ / Option).
