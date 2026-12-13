# BOONEDEG journal

## Goal
Boone's uniform degree theorem (Boone 1966; Clapham 1967; Lyndon–Schupp IV.7): computable e ↦ P_e = (k_e, R_e)
finite presentation with `TuringEquivalent (CEFam.chiP (WordProblem.IsTrivial R_e)) (CEFam.chiP W_e)` for every e.
Then Σ⁰₃ corollary for ICE (via IceComp.theoremA if available, else index set {P : WP(P) decidable} Σ⁰₃-complete
as in CEFam/IndexSet.lean).
Lean dir: lean/QuiverMutation/BooneDeg/. Paper: docs/formalization-survey/boonedeg/.

## Current state
Phase 1 DONE. Phase 2: PART (B) DONE (all build, no sorry): Machine, CRule, System, Step, Run, Decide, Prim9.
Headlines of (B): `BooneDeg.W_iff_connected`, `BooneDeg.connected_iff`, `BooneDeg.comp_le_W e :
chiP (Connected rules · (goal e)) ≤ᵀ chiP (W e)`, `BooneDeg.W_le_comp e` (converse).
NOTE: `decode (α := Vec 9)` picks `Encodable.finPi`, NOT the Primcodable instance used by CEFam.chi —
use `dec9`/`enc9` local notations (`@decode (Vec 9) Primcodable.toEncodable`).
NEXT: part (A) generic upper bound `chiP (IsTrivial (rels rs goal)) ≤ᵀ chiP (Connected rs · goal)` for
coordinate rules: PresIso → BaseNF → TowerNF → Marked → KLevel → Prim → Oracle (tt lemma) → Main.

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
- 2026-12-13: harness restart; build re-checked clean (Machine, CRule, System). Next: F + rule correspondence.
- 2026-12-13: Step.lean builds (F, F_rule, exists_rule_of_F, step_iff, step_of_F, step_link). Lesson: never
  give simp an equation `x i = f (x i)` (loops); use ext9 + exact. Rank numerals: `change Vec 6 at v`.
  Next: Run.lean (F', Φ, endP, Inv a b c with 5 disjuncts, term_cases, T3 valid σ ↦ goal e).
- 2026-12-13: Run.lean builds: F', Φ, Φ_lt, endP (terminal, step, connected), gi, gi_eq_un, tv (+tv_ins, tv_ins2),
  Y_eq, Inv (5 disjuncts), Inv_step, Inv_endP, term_cases, endP_valid. Next: Decide.lean (D_e, invariance,
  Connected ↔ D_e, W e n ↔ Connected (σ (un e) (un n) 0) (goal e)).
- 2026-12-13: Decide.lean builds: K, DkE, Dk, Dk_σ, Dk_invariant, connected_iff (Connected x (goal e) ↔ Dk e x),
  W_iff_connected (W e n ↔ Connected (σ (un e) (un n) 0) (goal e)). Logic of part (B) DONE.
  Next: Prim9.lean — primrec of int ediv/emod by const, mk9, U.step (via constant table list), F, endP, unInv;
  then Comp_e ≤_T W e via CEFam.reducible_one_query.
- 2026-12-13: Prim9.lean builds: int ediv/emod primrec, primrec_mk9, stepB (U.step via constant table list),
  primrec_F/F'/Φ/endP/un/unInv, comp_le_W (one query via CEFam.reducible_one_query), W_le_comp. Part (B) done.
