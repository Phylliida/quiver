# BOONEDEG journal

## Goal
Boone's uniform degree theorem (Boone 1966; Clapham 1967; Lyndon–Schupp IV.7): computable e ↦ P_e = (k_e, R_e)
finite presentation with `TuringEquivalent (CEFam.chiP (WordProblem.IsTrivial R_e)) (CEFam.chiP W_e)` for every e.
Then Σ⁰₃ corollary for ICE (via IceComp.theoremA if available, else index set {P : WP(P) decidable} Σ⁰₃-complete
as in CEFam/IndexSet.lean).
Lean dir: lean/QuiverMutation/BooneDeg/. Paper: docs/formalization-survey/boonedeg/.

## Current state
Phase 1 started 2026-12-13: reading library (WordProblem/, Ren/, CEFam/).

## Plan
1. Phase 1: survey library, write boonedeg/BLUEPRINT.md, message main.
2. Phase 2: Lean.

## Log
- 2026-12-13: created journal/dirs.
- 2026-12-13: Phase 1 survey done. Findings: library has (i) AffineReach (rules = pairs of affine
  embeddings Z^r->Z^d, `trivial_iff_connected`: queryWord p trivial <-> Connected p goal, model =
  HNN(stepsTower, marked, id)), (ii) ModMachine/simMachine (TM0 -> modular machine, sim_halts_iff only
  for valid input tapes), (iii) Exec.tableOf c (computable TM0 table for ANY ToPartrec code, tableOf_spec),
  (iv) Ren Higman embedding (no degree info -> Clapham route infeasible). A-C paper (docs/papers/
  aanderaa-cohen-1980) cites Borger/Overbeek for "TM with all-configuration halting set of given degree"
  -> must be built. Chosen route: (B) tame 9-dim affine system with clock links + inert copies
  (decision of Connected(x, goal_e) with ONE W_e query), (A) generic WP(AffineReach pres) <=_tt
  Connected(., goal) via multi-letter Britton + canonical-witness membership in `marked`.
  Blueprint: docs/formalization-survey/boonedeg/BLUEPRINT.md.
- 2026-12-13: Phase 2 start. Writing BooneDeg/Machine.lean (mEnc via (bit true)^[e] (bit false ((bit true)^[n+1] 0)),
  fV via rfind, V := choose ToPartrec exists_code, T := Exec.tableOf V, U := simMachine T, halting_iff, runU).
