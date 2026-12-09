# Coverage of the novelty sweep (earlier project, before 2026-12-07)

Checklist of every area of the repo, for the compilation of novel results into `docs/wiki/novel/`. Status: **todo**,
**done** (results listed on the page named), **nothing novel** (checked; only tools, numerics, journals, plans or
known material), **skip** (out of scope). Agent: NOVEL (2026-12-08). Index of the pages: [INDEX-EARLIER.md](INDEX-EARLIER.md).

Target pages: [DECIDABILITY.md](DECIDABILITY.md), [STRUCTURE.md](STRUCTURE.md), [UNDECIDABILITY.md](UNDECIDABILITY.md),
[SIGN-COHERENCE.md](SIGN-COHERENCE.md).

**Depth of the check.** Areas marked done were read through their summaries (RESULTS, wiki pages, READMEs, report
and audit headers, PROVER-INSIGHTS status tags) with every cited Lean name grep-verified; long journals were grepped,
not read in full. A successor could still spot-check: `docs/journal.md` beyond l. 650 (writeup-era, should be covered
by `lean/PROGRESS.md`), the `docs/executable/journal-*.md` and `docs/size-reduction/journal-*.md` files, and the
items of `PROVER-INSIGHTS.md` R21–R24 (checked lemmas, summarized as one row in DECIDABILITY).

## docs/ subfolders
| area | status | page |
|---|---|---|
| `docs/adjacent-descent/` (PROVER-INSIGHTS, TERMINATION, CAP, EVASION, V0, prover prompts) | done (Lean results of the adjacent program; checked prover lemmas R17–R21 as one row; [read]-only items excluded) | DECIDABILITY |
| `docs/axiom-removal/` | done (τ-shift / Lemma D sign form) | STRUCTURE |
| `docs/bitsize/` | done (feeds the cost bounds of the P-time entry) | DECIDABILITY |
| `docs/collatz/` | done (README, CYCLE-134, distance) | UNDECIDABILITY |
| `docs/combinatorial-M/` | done (arrow inequality, Theorem M arrow form) | STRUCTURE |
| `docs/decide-cost-crosscheck/` | nothing novel (Lean vs Python faithfulness checks) | — |
| `docs/executable/` | done (per-program quivers, universal program, ZF-MACHINES caveat) | UNDECIDABILITY |
| `docs/fk-formalization/` | nothing novel (route to remove an axiom that was later removed another way; Phase II scoping only) | — |
| `docs/formalize-candidates/`, `docs/formalize-deps/` | nothing novel (plans) | — |
| `docs/kernel-descent/` | done (KDesc strict sources; weak sources are in SURVEY; restoring-group theorems excluded as unaudited [paper]) | DECIDABILITY / STRUCTURE |
| `docs/klr/` | done (journal of the 244-vertex record) | UNDECIDABILITY |
| `docs/lean-ug/` | done (Lean notes for E2E, Frames, Readable, Search rule; results via Lean names) | DECIDABILITY |
| `docs/moonshots/` accel, audit, audit2, classes, descent, select, thmg, ug, window | done (audited items listed; all later in Lean) | DECIDABILITY / STRUCTURE |
| `docs/moonshots/` geo, mh | done (Theorem K, D1, G3) | STRUCTURE |
| `docs/moonshots/` forks, hisig, polytime, ugr, integration, tools | nothing novel (unaudited sketches superseded by Lean, implementations, validation runs) | — |
| `docs/mutation-equivalence/` | done (GI equivalence in SURVEY; slope references → `decideME_iff`) | DECIDABILITY |
| `docs/related-work/` | done (priority note on Tang's decidability) | DECIDABILITY |
| `docs/sign-coherence/` | done | SIGN-COHERENCE |
| `docs/simple-proof/` | nothing novel (numerical checks for simple-decidability) | — |
| `docs/size-reduction/` | done (records, SC2, stage 3, norm route, gadget minimality; OBSTRUCTIONS.md is [paper], excluded) | UNDECIDABILITY / STRUCTURE |
| `docs/skew-symmetrizable/` | nothing novel (plan only) | — |
| `docs/small-cancellation/` | done (Theorem J, corridors, band) | UNDECIDABILITY |
| `docs/st-formalization/` | done (Speyer–Thomas first formalization) | STRUCTURE |
| `docs/tang-undecidability/` | done (formalization, gaps in Tang's paper) | UNDECIDABILITY |
| `docs/tau-shift/` | done (numerics behind `tauShift`) | STRUCTURE |
| `docs/writeup-review/` | nothing novel (writing scores) | — |
| `docs/prover-prompts-2026-11-28/` (empty), `docs/old/` (pre-Lean STOPPING-CONDITION) | nothing novel | — |
| `docs/papers/` | skip (others' papers) | — |
| `docs/formalization-survey/` | skip (SURVEY-2026-12.md); QUEUE.md DONE items spot-checked: **missed by SURVEY** and now listed: FN congruence problem (`FNPair.congruence_not_complete`, STRUCTURE), Lipschitz obstruction (`Inv/Lipschitz.lean`, STRUCTURE), 134-vertex Collatz-cycle pair (UNDECIDABILITY) | SURVEY |

## Top-level docs/*.md
| file | status | page |
|---|---|---|
| `RESULTS.md` | done | DECIDABILITY / STRUCTURE |
| `journal.md` | done (grepped; found the FN congruence census, E13–E17) | STRUCTURE |
| `OVERNIGHT-2026-11-12.md` | done | DECIDABILITY / STRUCTURE |
| `STOPPING-CONDITION.md` | done (Part A → P-time decider; Part B → adjacent stopping rules) | DECIDABILITY |
| `note-braid-orbit-acyclic.md` | done (in SURVEY: `CK.braidOrbit_iff_mutEquiv`) | SURVEY |
| `conjP-journal.md`, `audit-theorem-M.md` | done (Theorem P, Theorem M audit) | STRUCTURE |
| `decide-cost-journal.md`, `HANDOFF-select-integration.md`, `rust-auto-port-journal.md`, `LEAN-UG-PLAN.md` | nothing novel (cost bookkeeping, implementation, plans) | — |
| `spth-notes.md` | skip (notes on Neville–Thomas's shared preprint, not our result) | — |
| `docs/wiki/*.md` (topic pages) | done | all |

## Writeups
| file | status | page |
|---|---|---|
| `writeup/acyclicity.tex` | done (status table, Theorems A, B, B′, D, M, P, selection, chain) | DECIDABILITY / STRUCTURE |
| `writeup/simple-decidability.tex`, `readable-decidability.tex`, `frames-decidability.tex`, `readable-tau-shift.tex` | done | DECIDABILITY |
| `writeup/CounterexampleToSignCoherence.md` | done | SIGN-COHERENCE |
| `writeups/` | nothing novel (empty directory) | — |

## Other top-level areas
| area | status | page |
|---|---|---|
| `prover-logs/` (36 files) | done by cross-check: verified claims are those formalized (R14 root test, R25 search rule, R26 frames, R28/RN/RN5 descent, RX3 Theorem X, UG via prover-logs-8, Collatz group) or marked checked in `PROVER-INSIGHTS.md`; the rest excluded | DECIDABILITY / UNDECIDABILITY |
| `lean/PROGRESS.md` | done | DECIDABILITY / STRUCTURE |
| `src/`, `mutation_acyclic*.py`, `rust/`, `jsport/`, `user-impl/` (code) | nothing novel as mathematics (implementations; `src/e13–e17` provide the FN census certificates; `user-impl/LEAN-PLAN.md` → user programs in DECIDABILITY) | STRUCTURE / DECIDABILITY |
| `spth.tex` | skip (Neville–Thomas preprint) | — |
| `NOTES.md`, `journal.md` (root) | nothing novel (ALGn/ACCEL experiments; 2026-11-24 scratch log) | — |
| `video/` (README, script.md) | nothing novel (explainer) | — |
| `old/`, `lean/old/` | nothing novel (scratch axiom checks; archived cluster-category layer whose axioms were removed) | — |

## lean/QuiverMutation/ (grouped)
| group | dirs / files | status | page |
|---|---|---|---|
| decidability core (top-level files) | `Decide*`, `SmallSeed`, `RelCert`, `TheoremA`, `Discharged`, `Select*`, `GenSection`, `ArrowIneq`, `ProperOrders`, `SevenCycles`, `Unit*`, `WildGap*`, `RootTest*`, `UG*`, `Accel*`, `Lorentz`, `LowerBound`, `ChainFull`, `SpectralExists`, … | done | DECIDABILITY / STRUCTURE |
| polynomial-time decider | `E2E/`, `DecideFinal.lean`, `Lin28/`, `LinN/`, `LinAlg/`, `RootTest/`, `Affine/` | done | DECIDABILITY |
| alternative deciders | `Frames/`, `Readable/`, `Simple*` | done | DECIDABILITY |
| adjacent and first user programs | `UserImpl/`, `AdjDescent/`, `Wide/` | done | DECIDABILITY |
| axiom removal / cluster theory | `Comb/`, `Axioms/`, `FK/`, `ST/` | done (ST, Dyer, Lemma D; FK nothing novel) | STRUCTURE |
| undecidability | `Tang/`, `WordProblem/`, `Exec/`, `KLR/`, `NormRoute/`, `SmallCancel/` | done | UNDECIDABILITY |
| ported library | `Ren/` (Ren's library; only our bridges `Ren/QuiverN.lean`, `Ren/Collatz38.lean` count) | done | UNDECIDABILITY |
| Collatz | `Collatz/` | done | UNDECIDABILITY |
| kernel descent, gadgets | `KDesc/`, `GadgetMin/` | done | DECIDABILITY / STRUCTURE |
| sign coherence (earlier) | `SignCoherence/` | done | SIGN-COHERENCE |
| survey-era dirs (2026-12-07/08) | `BBH`, `BMR`, `BN72`, `CK*`, `CollatzCycle`, `COQ*`, `FiniteType`, `FNPair`, `FPST*`, `FZCount`, `Gabriel`, `GIUp`, `Inv`, `Kac`, `KacU`, `KDescWeak`, `Laurent`, `PAIndep*`, `PolyArea`, `QP*`, `SignCoh`, `Surfaces`, `TangNP` | skip (SURVEY-2026-12.md), except the three omissions listed above | SURVEY |
