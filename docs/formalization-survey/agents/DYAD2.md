# DYAD2 journal

## Goal
Computable Lean `decideDyadic : Mat n → Bool` transcribing `decide(B)` of
`docs/dyadic-descent/src-zip/mutation_acyclic_dyadic.py` (writeup pages 3-4), and headline
`decideDyadic_iff : IsSkew B → (decideDyadic B = true ↔ MutationAcyclic B)`, standard axioms only.
Lean dir: `lean/QuiverMutation/DyadicDecide/` (headlines in `CheckAxioms.lean`).
Paper: `docs/dyadic-descent/DECIDE-SPEC.md`. DYAD1 owns `DyadicDescent/` (import Spec.lean only).

## Current state
2026-12-14: Phase 1 audit written: docs/dyadic-descent/DECIDE-SPEC.md (174 lines: map §1, unit ext = decideUnitC §2,
exact layer §3, heights §4, guarantee bridge to CapSetup §5, YES §6, DYAD1 interface §7, gaps/plan §8).
Phase-1 message sent; coordinator approved (oracle primitives; G1 winding order + Kahn must be formalized as printed;
writeup corrections recorded in DECIDE-SPEC). DYAD1 Spec.lean exists (DyadicDescent.Outcome/reduceD/Chamber/
SoundStmt/CompleteStmt/TerminatesStmt) -- stage on the Props.
Lean done (build OK, no sorry): DyadicDecide/Basic.lean (isAcyclicB_iff, isConnectedB_iff, isConnected_congr,
decideCompD_iff), DyadicDecide/Yes.lean (wild_yes: frame+conn+root>1+lamTest(rowSigns) => MA).
Exact.lean done (exactOrder, rootCert, kRho, exactOrder_sound; completeness of rootCert TODO).
LinExt.lean done (kahnK, linExt, linExt_sameOr).
Winding.lean (defs), Select.lean (selectD, selectD_sound), Heights.lean (defs; hFuel placeholder formula, to be
fixed by the completeness proof), Decide.lean (limitD, precLoop, wildD, connectedD, decideDyadic,
decideDyadic_sound_of hS) all build, no sorry.
Sent main: DYAD1 Chamber.rad must be conditional on err ≠ 0 (w integer row doesn't kill the radical).
DONE 2026-12-14: Sound.lean `decideDyadic_sound` UNCONDITIONAL (DYAD1 reduceD_sound), CheckAxioms.lean (standard
axioms only); RootCert.lean `rootCert_complete` (MVT + liouville_t; trick: clear_value + clear defining eqns
before linarith, else whnf timeouts on charL/rowS).
DYAD1 CompleteStmt now: IsUnitri U → Chamber U φ → |w-φ|≤err → (err≠0 → φ kills ker(U+Uᵀ)) → ... (no rad field).
NEXT: completeness. Order: (1) rootCert_complete + exactOrder at transported orders; (2) select completeness
(needs G1 windingOrder complete); (3) heights spec + guarantee + Chamber; (4) precLoop completeness; (5) iff.
G1 proof plan: BFS tree; tree_path; fundamental cycles simple; chord split keeps simple+independent (h2 when
independent(v1) false: v(h1)+v(h2)=v(cyc)); XOR-basis `independent` correct; cycle space -> nontree projection
injective => M mod 2 invertible => det M odd => GJ finds unique sol; eta_o - tree potential solves it => kappa
integral with target periods on all chordless cycles; windingorder_complete gives Y; Python BF (n+1 rounds) finds
feasible Y; windingorder_sound_of (sortBy (Y mod N)) => InLambda.

## Plan
1. Exact.lean defs + rootCert soundness (IVT); completeness later (MVT + liouville_t q=1 for f'(rho), rho-1;
   eval_sub_le Lipschitz for f'; f'(a)>0 for a>rho via dominance_test coeff 1).
2. LinExt.lean: Python linear_extension (min-heap Kahn = repeatedly least source) + SameOr.
3. Winding*.lean: Python winding_order (G1).
4. Select.lean: _select + completeness (adapt select_stage: o0 in Lambda, perronSign_spec, perronNO_cls).
5. Heights.lean (+ Liouville in Z[rho,t]); Guarantee.lean (CapSetup bridge -> Chamber).
6. Decide.lean: precision loop (fuel limit+1), connectedD, decideDyadic = decideCompD connectedD; headline.

## Log
- 2026-12-14 start. Audit done. Key reuse: decideUnitC (=), two_test_iff_U, sgnAt_spec (a posteriori exact at YES),
  coxeter_conj_of_gram, charpoly_eq_of_conj, CapSetup/gvec_le/ratio_le/capEL_le, CapGeneric.sageS_sq_not_mem,
  PerronLimit.ellP_yp_ne_zero, E2E/A_TwoDecide decideConnN2_iff pattern (exists_acyclic_seed, compSys_of,
  isWild_of_not_psd, mutationAcyclic_of_le_two), DecideTop Comp.closure/subM.
