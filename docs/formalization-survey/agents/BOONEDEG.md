# BOONEDEG journal

## Goal
Boone's uniform degree theorem (Boone 1966; Clapham 1967; Lyndon–Schupp IV.7): computable e ↦ P_e = (k_e, R_e)
finite presentation with `TuringEquivalent (CEFam.chiP (WordProblem.IsTrivial R_e)) (CEFam.chiP W_e)` for every e.
Then Σ⁰₃ corollary for ICE (via IceComp.theoremA if available, else index set {P : WP(P) decidable} Σ⁰₃-complete
as in CEFam/IndexSet.lean).
Lean dir: lean/QuiverMutation/BooneDeg/. Paper: docs/formalization-survey/boonedeg/.

## Current state (2026-12-13, end of session 1)
Part (B) DONE. Part (A) DONE except the computability obligations: `wp_le_comp_of_primrec cr goal (hq : Primrec
(qsW cr)) (hH : Primrec₂ (HW cr))` gives chiP (IsTrivial (rels (cr.map toRule) goal)) ≤ᵀ chiP (compS ..).
Files (4.1k l, no sorry, std axioms): Machine CRule System Step Run Decide Prim9 PresIso BaseNF TowerBritton
TowerNF MarkedSem MarkedAR MarkedAlg KStack KLevel Oracle TT CheckAxioms. NEXT = HANDOFF item 3 (PrimA), then 4, 5.

## HANDOFF (remaining work, in order) — updated 2026-12-13 late
DONE so far: (B) complete; (A): PresIso, BaseNF, TowerBritton, TowerNF, MarkedSem, MarkedAR, MarkedAlg, KStack,
KLevel (`wp_iff_decideK`), Oracle (`turing_of_tt`: Primrec qs, Primrec₂ H, p a ↔ H a ((qs a).map (decide ∘ r))
⇒ chiP p ≤ᵀ chiP r). ~4.5k lines, all build, no sorry.
REMAINING (1 and 2 DONE 2026-12-13: kStep_contig, kRunAux_congr, kRun_congr in KStack; TT.lean with labelsOf,
qsW, lookupO, HW, decideK_eq_HW, wp_iff_HW, **wp_le_comp_of_primrec** (needs Primrec (qsW cr), Primrec₂ (HW cr))):
1. [DONE] KStack addendum: `kRunAux_congr`: if memF₁ a b = memF₂ a b for all a ≤ b ≤ N, Contig μ (i-1), 1 ≤ i,
   i - 1 + εs.length ≤ N, then kRunAux memF₁ i εs μ = kRunAux memF₂ i εs μ (kStep only queries the top block
   (a, i-1); prove a `kStep_contig` lemma without hF, copying the Contig part of kStep_spec).
2. TT.lean: qs cr w := (range (m+1)).flatMap a (range (m+1)).flatMap b (labelsOf (blockSyl L a b)), m = |signsOf L|,
   labelsOf syls := (markPass cr (reduceT cr syls).1 (reduceT cr syls).2.reverse).2;
   lookup Q ans p := ans.getD (Q.idxOf p) false; H cr w ans := decideK cr (lookup (qs cr w) ans) w.
   Lemma: decideK cr O w = H cr w ((qs cr w).map O) (blockMem depends on O only on labelsOf; kRunAux_congr;
   towerTriv O-free). Then wp_le_comp := turing_of_tt with wp_iff_decideK.
3. PrimA.lean (largest): Primrec of qs cr and H cr for a FIXED list cr (then for our 9-dim rules).
   Pieces: parseL (finite domain: Primrec.dom_finite / dom_fintype), splitK (foldr), segsOf, signsOf, segAt (list_getD),
   blockSyl (range', map, flatten = flatMap), FreeGroup.reduce (= foldr with Mathlib's step; prove equality),
   mulB/invB/shiftL (list_map, Vec ops via Primrec.fin_curry + Tang IntPrimrec), CEmb point/pre/lin/preL for fixed
   E (coordinate-wise; int division by a nonzero constant: primrec_int_div in Prim9 handles m>0, use Int.ediv_neg
   for negative scale), memB/memA/pinchB with letter index i via finite case split over cr (induction on the list:
   f i x = if i = k then f_k x else ...), pushB/pushL/stepT/reduceT (foldl), inP/sufOf/preOf (takeWhile/dropWhile/
   reverse exist in Mathlib Primrec), markPass (list recursion with accumulator: use foldr over the list of entries
   returning a function?? — better: rewrite markPass as foldl over entries with state (x, cond, labels) and prove
   equality), kStep/kRunAux (foldl over (range' 1 m).zip εs), towerTriv, isOneB.
   Beware: Encodable instance clash for Vec d (Encodable.finPi vs Primcodable.finArrow): state chiP over Vec 9 with
   the Primcodable instance (see Prim9 dec9/enc9).
4. Main.lean: boone_uniform_degree: k := Gens 9 rules.length, R₀ := (rels rules (goal 0)).dropLast?? — better show
   rels rules g = relsFix ++ [queryWord _ g] (rels def ends with [queryWord n goal]); q e := queryWord _ (goal e)
   (Primrec via primrec_goal + transWord/labelWord primrec). TuringEquivalent: WP ≤ᵀ Comp_e (wp_le_comp) ≤ᵀ W e
   (comp_le_W, TuringReducible.trans); W e ≤ᵀ Comp_e (W_le_comp) ≤ᵀ WP (queryWord, trivial_iff_connected, one query).
5. IndexSet.lean: Σ⁰₃-completeness (CEFam/IndexSet pattern; Ren `word_problem_enumerable` for Σ¹).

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
- 2026-12-13: Oracle.lean builds (oaccB, recIn_oaccB, oacc_ans, turing_of_tt). HANDOFF section rewritten.
- 2026-12-13: TT.lean builds; CheckAxioms updated (17 headlines, std axioms). Session 1 ends (context); HANDOFF items 3–5 remain.

## BOONEDEG2 (successor, started 2026-12-13)
### Goal
HANDOFF items 3 (PrimA: Primrec (qsW cr), Primrec₂ (HW cr)), 4 (Main: boone_uniform_degree), 5 (IndexSet: Σ⁰₃ + ICE).
### Current state (2026-12-13, BOONEDEG2 done)
ALL GOALS DONE (HANDOFF items 3, 4, 5). New files: PrimBase (177), PrimTower (166), PrimA (173), Main (139),
IndexSet (378). `lake build QuiverMutation.BooneDeg.CheckAxioms` OK, 29 headlines, std axioms only.
Headlines: wp_le_comp (unconditional), boone_uniform_degree, boone_uniform (+ uniform many-one),
boone_every_ce_degree, computablePred_congr, rec_sigma3Complete, wp_sigma3Complete, ice_sigma3Complete
(+ IsSkew of BP), isTrivial_relsOf_iff (free factor), decWP_sigma3Complete.
Possible polish (not required): linter warnings in new files; DecWP could also be stated for
`{P | ComputablePred (WPN P)}` without validity.
### Log
- 2026-12-13: BOONEDEG2 started.
- 2026-12-13: PrimBase.lean (177 l) and PrimTower.lean (166 l) build: Vec/CEmb/BElt ops, primrec_crlB, pushB/pushL/
  stepT/reduceT, markPass_foldl (mpR/mpStep/mpFin), primrec_markPass, labelsOf, blockMem (oracle param), towerTriv.
  Next: PrimA.lean (parseL, splitK foldr, blocks, qsW, lookupO, kStep ctx, kRunAux foldl, HW, wp_le_comp).
- 2026-12-13: PrimA.lean builds: primrec_qsW, primrec_HW, **wp_le_comp** (unconditional, generic cr, goal).
  HANDOFF item 3 DONE. Next: Main.lean (item 4).
- 2026-12-13: Main.lean (138 l) builds: primrec transWord/labelWord/queryWord, R0 := (rels rules 0).dropLast,
  qW e := queryWord _ (goal e), rels_eq, fW, W_iff_fW, wp_le_W, W_le_wp (IceComp.turing_of_or, one query),
  **boone_uniform_degree**, **boone_uniform** (+ many-one), re_eq_W, **boone_every_ce_degree**. CheckAxioms: std.
  HANDOFF item 4 DONE. Next: IndexSet.lean (item 5).
- IndexSet design: (i) chiP_partrec_iff / computablePred_of_turing (TuringReducible = RecursiveIn {g};
  Nat.RecursiveIn.partrec_of_oracle); (ii) sigma3_computablePred (generic Sig1P Q ⟹ Σ⁰₃ of ComputablePred (Q x),
  pattern of CEFam.sigma3_comp_resT); (iii) REC: W e Sig1 via sig1_dom ∘ ofNat; hard: Aset R e uniformly c.e.,
  h e := encode (curry c0 e) (Code.eval_curry); (iv) WP family + ICE by pointwise ↔ (boone + IceComp.theoremA);
  (v) DecWP P := ValidP P ∧ ComputablePred (IsTrivial (relsOf P)), relsOf via boundW (filterMap), free-factor
  lemma (FreeGroup.map Fin.val, retraction retr), certificates from Ren RecursiveWordProblem.normalClosure_certificate
  with RecursivePresentation ⟨{r | r ∈ L}, _⟩; lower bound e ↦ codeP (R0 ++ [qW e]).
- 2026-12-13: IndexSet.lean builds: computablePred_iff_chi/of_turing/congr, sigma3_computablePred, sig1_W,
  rec_hard/rec_sigma3Complete, wp_sigma3Complete, ice_sigma3Complete, PCode/ValidP/forgetW/boundW/relsOf/DecWP/
  codeP, retr/isTrivial_relsOf_iff, certificates (presOf, certOK, trivN_iff via Ren normalClosure_certificate),
  sig1_WPN, sigma3_decWP, decWP_sigma3Complete. CheckAxioms: 29 headlines std. HANDOFF item 5 DONE.
