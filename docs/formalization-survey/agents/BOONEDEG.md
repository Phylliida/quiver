# BOONEDEG journal

## Goal
Boone's uniform degree theorem (Boone 1966; Clapham 1967; Lyndon–Schupp IV.7): computable e ↦ P_e = (k_e, R_e)
finite presentation with `TuringEquivalent (CEFam.chiP (WordProblem.IsTrivial R_e)) (CEFam.chiP W_e)` for every e.
Then Σ⁰₃ corollary for ICE (via IceComp.theoremA if available, else index set {P : WP(P) decidable} Σ⁰₃-complete
as in CEFam/IndexSet.lean).
Lean dir: lean/QuiverMutation/BooneDeg/. Paper: docs/formalization-survey/boonedeg/.

## Current state
Phase 1 DONE. Part (B) DONE (Machine, CRule, System, Step, Run, Decide, Prim9). Part (A) in progress; DONE:
PresIso (trivial_iff_model), BaseNF, TowerBritton (britton_multi), TowerNF (reduceT, tower_one_iff),
MarkedSem (junction), MarkedAR (marked_eq, good_labSub), MarkedAlg (markPass_iff). All build, std axioms.
CheckAxioms.lean lists all headlines.

## HANDOFF (remaining work, in order)
1. [DONE 2026-12-13: KStack.lean + KLevel.lean, `wp_iff_decideK`: IsTrivial (rels (cr.map toRule) goal) w ↔
   decideK cr (fun p => @decide (p ∈ compS ..) (Classical.dec _)) w = true. decideK O w := (kRun (blockMem O ∘ blockSyl) signs).2 = []
   && towerTriv (segs.flatten); blockMem O syls := markPass(reduceT syls).1 && labels.all O.]
   OLD PLAN: KLevel.lean (generic cr, goal): parseL : Fin (Gens d n) × Bool → TSyl d ⊕ Bool (trans_i ↦ inl (inl ([], ±basis i)),
   label0 ↦ inl (inl ([(0,b)],0)), rule j ↦ inl (inr (j,b)), goal ↦ inr b); lemma letter model value =
   valK (parseL p) (use PresIso.gens_cases, modelGens/genAssign simp lemmas). splitK at k-letters → segs, signs.
   blockSyl a b = flatten of segs a..b; k-stack: KStk = (ℕ×ℕ) × List (Bool × (ℕ×ℕ)) top-first, kStep with
   memF a b (pinch if ε = !ε' ∧ memF a b: extend previous block/head to (a', i); else push (ε,(i,i))).
   Invariants: contiguity, value (t commutes with marked: HNNExtension.t_mul_of with refl), chain ⇒ Mathlib
   ReducedWord (toSubgroup = marked). Final: evalW modelGens w = 1 ↔ entries = [] ∧ reduceT(all syllables)
   trivial (tower_one_iff) — given memF a b ↔ blockVal a b ∈ marked.
   memF a b := let μ := reduceT cr (blockSyl a b); (markPass cr μ.1 μ.2.reverse).1 && labels.all O
   (markPass_iff + valS_reduceT + RedS_redT give correctness with O = decide (· ∈ compS)).
2. Oracle.lean: tt-lemma generalizing IceComp.turing_of_or: qs, H computable, p a ↔ H a ((qs a).map (decide ∘ r)),
   ⇒ chiP p ≤ᵀ chiP r (oacc accumulating the answer list).
3. PrimA.lean: Primrec of parse/splitK/reduceT/markPass/kRun/blockSyl and of the query list Q(w) and H.
   Primcodable: Vec d = Fin d → ℤ (Primcodable.finArrow; beware Encodable.finPi instance clash, use dec9-style
   explicit instances), BElt = List (Vec d × Bool) × Vec d. Rules cr are a fixed list: per-rule functions via
   finite case analysis on the index (cr.getD i).
4. Main.lean: wp_le_comp (cr goal): chiP (IsTrivial (rels (cr.map toRule) goal)) ≤ᵀ chiP (Connected · goal);
   with Decide/Prim9: R e := rels rules (goal e) = R₀ ++ [queryWord _ (goal e)] (show via rels def: last elt),
   boone_uniform_degree; W ≤ᵀ WP via AffineReach.trivial_iff_connected + W_le_comp (one query).
5. IndexSet.lean: Σ⁰₃-completeness (pattern CEFam/IndexSet.lean; Ren word_problem_enumerable for Σ¹).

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
- 2026-12-13: main committed part (B). Added BooneDeg/CheckAxioms.lean (std axioms only). Keep adding headlines.
  Part (A) design notes: Base data BElt = (List (Vec d × Bool), Vec d) UNREDUCED (reduce only in tests);
  mulB = append with shift; φ data map = labels via dst.point ∘ src.pre, vector via dst.lin ∘ src.preL.
  Mathlib: FreeGroup.reduce (cons eqn `reduce.cons`), IsReduced, isReduced_iff_reduce_eq, toWord_mk,
  reduce_append_reduce_reduce, toWord_mul. Need own lemma: reduce (A ++ B) for reduced A,B = A₁ ++ B₁ with
  A = A₁ ++ C, B = invRev C ++ B₁ (induction on A). Marked-membership canonical split: x = (pre,0)·(suf,v),
  suf = longest suffix with labels in range E.point (E = src if !ε else dst of the letter).
- 2026-12-13: PresIso.lean builds: trivial_iff_model (IsTrivial (rels rules goal) w ↔ evalW (modelGens ..) w = 1),
  for ALL AffineReach rule lists. Next BaseNF.lean (BElt, ev, mulB, invB, memB/phiB for CEmb images, free-group
  lemmas FG1 closure↔labels, FG2 reduce-append split, FG3 canonical split).
- 2026-12-13: BaseNF.lean builds (BElt/ev/mulB/invB/isOneB, memB ↔ hom.range, phiB, mem_closure_iff_labels,
  reduce_append_split, labels_of_mem_mul, labSub, ev_mem_labSub_iff). Next: TowerBritton.lean (semantic
  multi-letter Britton for `tower G ds` by induction on ds via split0 at letter 0), then TowerNF (data stack).
- 2026-12-13: TowerBritton.lean builds: Asub, sgn, valT, NoPinch, RedT, split0, red_split, britton_multi
  (generic towers). Lesson: state ext-lemmas for `Tower.ext (tower G ds) D` (not `tower G (D::ds)`) to avoid
  dependent-rewrite motive errors; use `have h : <tower G (D::ds) form> := lemma` (defeq).
  Next: TowerNF.lean (data stack: pushB/pushL/reduceT for a CRule list, value + reducedness invariants, tower WP).
- 2026-12-13: TowerNF.lean builds: dfltR, crl, TW, dsOf, embA, memA, pinchB, Asub_eq, mem_Asub_iff, letter_rel,
  pinch_val, Stk (top-first), pushB/pushL, valS, RedS, reduceT, valSyl, ValidT, valS_reduceT, RedS_reduceT,
  tower_one_iff. Next: MarkedSem.lean — goodness of B = labSub S (S = Connected · goal), marked = closure B,
  exists_redB (closure_induction_left builds REDUCED B-forms, only front pinch), invMW + concat, junction
  lemma (h ∈ marked, reduced (x,(i,b,g)::rest) ⟹ ∃ c ∈ Asub i (!b), x*c ∈ B). Then MarkedAlg.lean
  (markPass: canonical split pre/suf with suf = longest suffix in range (embA i (!b)).point; x' = pinchB i (!b) (suf,v) * g).
- 2026-12-13: MarkedSem.lean (Good, pinchS, front_letter, exists_redB, invMW, val_invMW, RedT_invMW, junction)
  and MarkedAR.lean (toWord_map_inj, hom_mem_labSub, compS, good_labSub, label_mem_marked, marked_eq) build.
  Next: MarkedAlg.lean: markPass on data (head x, forward list F = μ.2.reverse) → (cond, labels);
  theorem: valT x F ∈ marked ↔ cond ∧ labels ⊆ S (needs canonical split lemmas + junction + tower_good).
- 2026-12-13: MarkedAlg.lean builds: inP, sufOf/preOf (+append, labels, last), ev_split, markPass,
  valT_step, **markPass_iff** (valT x.ev (F.map evE) ∈ marked ↔ (markPass x F).1 ∧ labels ⊆ compS), using
  junction + labels_of_mem_mul + tower_good. Next: KLevel.lean: parseL (letters → TSyl ⊕ k-sign), splitK,
  segments, blocks (a,b) = concat segs a..b, k-stack with ranges + memF : ℕ → ℕ → Bool, invariants
  (contiguity, value, k-reducedness), Mathlib Britton for Model; final: IsTrivial ↔ decideK.
- 2026-12-13: KStack.lean builds (generic outer HNN with A = B = M, φ = refl): blockP, blockP_append/succ/merge,
  kt, KStk, kStep, kRunAux/kRun, Contig, RedK, valKS, valFrom, kt_comm, kStep_spec, kRunAux_spec,
  **kRun_iff** (of (h 0) * valFrom 1 εs = 1 ↔ (kRun memF εs).2 = [] ∧ blockP h 0 |εs| = 1, given memF correct).
  Next: KLevel.lean specialization (parseL, splitK, segments, memF via reduceT + markPass + oracle O).
- 2026-12-13: KLevel.lean builds: parseL, valK, letter_val, evalW_eq, splitK, segVal, segsOf/signsOf/segAt/blockSyl,
  blockMem(_iff), towerTriv, decideK, ValidK, **wp_iff_decideK**. Mathematical core of (A) DONE. Remaining: tt
  oracle lemma + Primrec of decideK pieces (queries Q(w) = all markPass labels of blocks a ≤ b ≤ m), Main, IndexSet.
