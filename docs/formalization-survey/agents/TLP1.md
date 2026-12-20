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
M1–M5 DONE (2026-12-20). All files build with no warnings; `TLP/CheckAxioms.lean`: 36 headline/key theorems,
only propext / Classical.choice / Quot.sound. Build: `lake build QuiverMutation.TLP.Index QuiverMutation.TLP.CheckAxioms`.
Files: Defs 676, Cyclic 328, L2 429, Polytope 747, Projection 783, Index 72, CheckAxioms 40 lines.
Not done: |D_ij| ≤ n−1 for the M4 table (M5 normalized tables are bounded, `runAlg_bounds`); shortest-path /
Bellman–Ford form of projection and endpoint feasibility (stated as feasibility; elimination used instead);
operation counts (O(n²) per letter) not formalized; M5 assumes `IsConnected B` (as the source does).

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
- M4 part 1 done (Polytope.lean 509 lines builds): `hasDeg_mutPlus/Minus` (one-move rules in formal plus gauge
  `fstep`), `exists_plusAt/minusAt` (legal sign ⇔ out/in degrees zero), `Sol` (recursive difference system with
  fresh y, p_k ≤ y ≤ p_k+1), `run_iff_sol`, `tlp_iff_sol(_height)`, `exists_order_of_height`, `Sol.inf/sup`,
  `tlp_inf`, `tlp_sup`. Part 2 plan: Fourier–Motzkin `elimK` on lists of constraints (i,j,c): p_i − p_j ≤ c;
  `solCons` computable; with o₀ TLP all bounds ≥ 0 so D_ij = sInf over words (ℤ cond. complete), ⊤ if none.
- M4 done: `elimK_iff` (exact FM elimination of the fresh height), `solCons` (computable constraint list of a word),
  `sol_iff_satAll`, `tlp_diff_bounds` (∃ D : Fin n → Fin n → WithTop ℤ, TLP ↔ p_i − p_j ≤ D_ij; reference o₀ TLP),
  `tlp_iff_test_words` (n(n−1) words). Not done: the bounds |D_ij| ≤ n−1, and shortest-path (Bellman–Ford) form
  of the projection (replaced by elimination, equivalent).

M5 plan: `Reach B o ks g q := ∃ o', LRun B o ks o' ∧ HasDeg (mutateSeq ks B) o' g q` (lifts, no endpoint cond).
 (i) `reach_snoc`: Reach(ks++[k]) (fstep g) q' ↔ ∃ q y, Reach(ks) g q ∧ q' = update q k y ∧ LocalOK (l-values,
 J = closed nbhd); needs GaugeOK (some TP order with heights in gauge g). (ii) closed tables (D_ii = 0, triangle):
 Set(D') = image exactly (no closedness of D' needed for ⊆/⊇ except D closed), D' closed iff no stall,
 stall ⇒ Set(D') = ∅. (iii) stall ⇔ ∃ a→k→b both cut in all lifts. (iv) normalization q_i = D'_{i r}, r = 0.
 (v) endpoint test = feasibility of D ∪ endCons; `tlp_iff_no_stall`.
- M5 design detail (2026-12-20): assume `IsConnected B` (Spectral.lean; P10 works on a connected component;
  `isConnected_mutate` in ConnMut.lean) so heights are unique up to a global constant. `Describes B L st` :=
  Closed st.2 ∧ ∀ q, (∃ o' ∈ L, HasDeg B o' st.1 q) ↔ InSet st.2 q. One-letter lemma `upd_spec`; then
  `runAlg` by induction (head recursion, generalizing L). Table algebra: A_i ≤ D_im + A_m, H_j ≤ H_m + D_mj,
  no stall ⇒ A_m + H_m ≥ 0; exactness: x := min_j (q'_j + D_kj) recovers the old height.
- M5 table algebra done (Projection.lean ~290 lines builds): Jset, lval, LocalOK, InSet, Closed, Aval, Hval,
  Stall, newD (+ newD_kk/k_left/k_right/off), `inSet_newD_iff` (exactness), `closed_newD`, normalization
  (normG, normD, hasDeg_normG, inSet_normD, normD_col_nonneg). Next: semantic part (Describes, upd_spec,
  runAlg spec, tlp_iff_no_stall, stall_iff_cut_cut). NB: `subst i` (not `subst ei`) keeps k's name.
- M5 core done (Projection.lean ~650 lines builds): `liftStep_iff`, `upd`, `upd_spec`, `runAlg`, `runAlg_spec`,
  `describes_init`, `linProper_iff_endOK`, `EndTest`, **`tlp_iff_no_stall`**, `stall_iff_cut_cut`. Next: bounds
  (normalized table in [0, n−1] via 1-Lipschitz image-is-interval + card argument; reference degrees in {0,1}),
  canonicity (`describes_same`), then Index.lean, CheckAxioms, final report.
- M5 done: bounds (`Describes.bounds`, `runAlg_bounds`: reference degrees ∈ {0,1}, table ∈ [0, n−1]),
  canonicity `Describes.same_classes`, `tlp_iff_totallyProper_and_no_stall`. Index.lean restates headlines.
