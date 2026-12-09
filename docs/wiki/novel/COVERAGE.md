# Coverage of the novelty sweep (earlier project, before 2026-12-07)

Checklist of every area of the repo, for the compilation of novel results into `docs/wiki/novel/`. Status: **todo**,
**in progress**, **done** (results listed on the page named), **nothing novel** (checked; only tools, numerics,
journals or known material), **skip** (out of scope). Agent: NOVEL (2026-12-08).

Target pages: [DECIDABILITY.md](DECIDABILITY.md) (mutation-acyclicity: deciders, bounds, certificates, descent,
stopping rules), [STRUCTURE.md](STRUCTURE.md) (Theorems M, P, selection, chain, spectral gap, finite/affine
structure, gadgets, invariants and obstructions that are proved), [UNDECIDABILITY.md](UNDECIDABILITY.md) (Tang in
Lean, sizes, per-program quivers, Busy Beaver, strict sources, Collatz), [SIGN-COHERENCE.md](SIGN-COHERENCE.md),
[INDEX-EARLIER.md](INDEX-EARLIER.md).

## docs/ subfolders
| area | status | page |
|---|---|---|
| `docs/adjacent-descent/` (PROVER-INSIGHTS, TERMINATION, CAP, EVASION, V0, prover prompts) | todo | DECIDABILITY |
| `docs/axiom-removal/` | todo | DECIDABILITY / STRUCTURE |
| `docs/bitsize/` | todo | DECIDABILITY |
| `docs/collatz/` | todo | UNDECIDABILITY |
| `docs/combinatorial-M/` | todo | STRUCTURE |
| `docs/decide-cost-crosscheck/` | todo | DECIDABILITY |
| `docs/executable/` | todo | UNDECIDABILITY |
| `docs/fk-formalization/` | todo | STRUCTURE |
| `docs/formalize-candidates/`, `docs/formalize-deps/` | todo | — |
| `docs/kernel-descent/` | todo | DECIDABILITY / STRUCTURE |
| `docs/klr/` | todo | UNDECIDABILITY |
| `docs/lean-ug/` | todo | DECIDABILITY |
| `docs/moonshots/*` (accel, audit, audit2, classes, descent, forks, geo, hisig, integration, mh, polytime, select, thmg, tools, ug, ugr, window) | todo | DECIDABILITY / STRUCTURE |
| `docs/mutation-equivalence/` | todo | DECIDABILITY (GI part already in SURVEY) |
| `docs/related-work/` | todo | — (priority notes) |
| `docs/sign-coherence/` | todo | SIGN-COHERENCE |
| `docs/simple-proof/` | todo | DECIDABILITY |
| `docs/size-reduction/` | todo | UNDECIDABILITY / STRUCTURE |
| `docs/skew-symmetrizable/` | todo | DECIDABILITY |
| `docs/small-cancellation/` | todo | UNDECIDABILITY |
| `docs/st-formalization/` | todo | STRUCTURE (first formalization) |
| `docs/tang-undecidability/` | todo | UNDECIDABILITY |
| `docs/tau-shift/` | todo | STRUCTURE |
| `docs/writeup-review/` | todo | — |
| `docs/prover-prompts-2026-11-28/` (empty), `docs/old/` | todo | — |
| `docs/papers/` | skip (others' papers) | — |
| `docs/formalization-survey/` | skip (SURVEY-2026-12.md); agent reports to be spot-checked for omissions | SURVEY |

## Top-level docs/*.md
| file | status | page |
|---|---|---|
| `RESULTS.md` | todo | DECIDABILITY / STRUCTURE |
| `journal.md` | todo | as needed |
| `OVERNIGHT-2026-11-12.md` | todo | DECIDABILITY / STRUCTURE |
| `STOPPING-CONDITION.md` | todo | DECIDABILITY |
| `note-braid-orbit-acyclic.md` | todo | (SURVEY has the braid-orbit theorem) |
| `conjP-journal.md`, `audit-theorem-M.md`, `decide-cost-journal.md`, `HANDOFF-select-integration.md`, `rust-auto-port-journal.md`, `spth-notes.md`, `LEAN-UG-PLAN.md` | todo | as needed |
| `docs/wiki/*.md` (topic pages) | todo | all |

## Writeups
| file | status | page |
|---|---|---|
| `writeup/acyclicity.tex` | todo | DECIDABILITY / STRUCTURE |
| `writeup/simple-decidability.tex`, `readable-decidability.tex`, `frames-decidability.tex`, `readable-tau-shift.tex` | todo | DECIDABILITY |
| `writeup/CounterexampleToSignCoherence.md` | todo | SIGN-COHERENCE |
| `writeups/` | nothing novel (empty directory) | — |

## Other top-level areas
| area | status | page |
|---|---|---|
| `prover-logs/` (36 files; only claims later verified count) | todo | cross-check via PROVER-INSIGHTS and the wiki |
| `lean/PROGRESS.md` | todo | DECIDABILITY / STRUCTURE |
| `src/`, `mutation_acyclic*.py`, `rust/`, `jsport/`, `user-impl/` (code) | todo | — (implementations; numerics only) |
| `spth.tex`, `NOTES.md`, `journal.md` (root) | todo | as needed |
| `video/` (script.md, README, journal; media skipped) | todo | — |
| `old/` | todo (retired claims only) | — |

## lean/QuiverMutation/ (grouped)
| group | dirs / files | status | page |
|---|---|---|---|
| decidability core (top-level files, 2026-11-11…) | `Decide*`, `SmallSeed`, `RelCert`, `TheoremA`, `Discharged`, `Select*`, `GenSection`, `ArrowIneq`, `ProperOrders`, `SevenCycles`, `Unit*`, `WildGap*`, `RootTest*`, `UG*`, `Accel*`, `Lorentz`, `LowerBound`, `Chain*`, `SpectralExists`, … | todo | DECIDABILITY / STRUCTURE |
| polynomial-time decider | `E2E/`, `DecideFinal.lean`, `Lin28/`, `LinN/`, `LinAlg/`, `RootTest/`, `Affine/` | todo | DECIDABILITY |
| alternative deciders | `Frames/`, `Readable/`, `Simple*` | todo | DECIDABILITY |
| adjacent program | `UserImpl/`, `AdjDescent/`, `Wide/` | todo | DECIDABILITY |
| axiom removal / cluster theory | `Comb/`, `Axioms/`, `FK/`, `ST/` | todo | STRUCTURE (first formalizations) |
| undecidability | `Tang/`, `WordProblem/`, `Exec/`, `KLR/`, `NormRoute/`, `SmallCancel/` | todo | UNDECIDABILITY |
| ported library | `Ren/` (Ren's library, not ours; only our bridges count) | todo | UNDECIDABILITY |
| Collatz | `Collatz/` | todo | UNDECIDABILITY |
| kernel descent, gadgets | `KDesc/`, `GadgetMin/` | todo | DECIDABILITY / STRUCTURE |
| sign coherence (earlier) | `SignCoherence/` | todo | SIGN-COHERENCE |
| survey-era dirs (2026-12-07/08) | `BBH`, `BMR`, `BN72`, `CK*`, `CollatzCycle`, `COQ*`, `FiniteType`, `FNPair`, `FPST*`, `FZCount`, `Gabriel`, `GIUp`, `Inv`, `Kac`, `KacU`, `KDescWeak`, `Laurent`, `PAIndep*`, `PolyArea`, `QP*`, `SignCoh`, `Surfaces`, `TangNP` | skip (SURVEY-2026-12.md) | SURVEY |
