# RESTO journal

## Goal
Phase 1: docs/formalization-survey/resto/PLAN.md (definition of restoring group, wiki structure theorems with
proof sketches, correctness assessment, dependencies); message coordinator.
Phase 2: Lean in lean/QuiverMutation/Restoring/: (1) embedding in GL_r(Z), r = corank; (2) rank 2 => free;
(3) corank 2 => trivial or Z; then torsion-free, abelian rank <= rank/2, F2^t bounds, rank-4 hyperplane stabilizers.

## Current state
2026-12-08: Phase 1 DONE (resto/PLAN.md, coordinator messaged). Phase 2 step (1) T1 in Lean starting:
file lean/QuiverMutation/Restoring/Defs.lean (Ext, Restores, actPerm, restoringGroup, kernelRep, kernel_determination).

## Plan
1. Read wiki page + linked notes.
2. Write PLAN.md.

## HANDOFF
- PLAN.md is the reference for definitions/assessments. Numerics: resto/run_checks.py -> run_checks.log (bg job).
- Next: Restoring/Defs.lean (T1). Then T6 (rank 2 free), then T5(a)+(b).

## Log
- 2026-12-08: created dirs + journal.
- Read COMMON, wiki, NOTE, FLAT-DECIDABILITY (restoring sections), PROVER-PROMPT-DECIDE F9-F12/D6.
  Prover log = prover-logs/improved-gadget-3.txt (27988 lines). Defs: 3724-3890 (kernel det, corank 2 cone),
  rank-2 free ~5314-5600, cube complex 5620-5690, rank law ~5800-6130.
- IDEA (definition): G(P) = restoring words / (act identically on every skew frozen extension). Prover's exact def (log 3792).
  rho: G(P) -> GL(ker P) well-defined via charge conservation q.u invariant (frozen row q, kernel u) + q->q.w bijective.
- IDEA (free action): G(P) acts freely on state set X = states reachable from (P,v): h.(mu_w P, T_w v) = (mu_w P, T_w R_h v);
  well-defined + free by kernel determination. No cube setwise fixed (would need zero row => decrease contradiction).
- IDEA (torsion via averaging): for finite H, ubar(y) = sum_h u(hy) commutes with transport; greedy-descend averaged
  state to a weak source (B*,f*); loop z->hz normalizes to f*-flat word. If (B*,f*) strict => h=1. Gap: flat steps.
- Library: Tang/Normalize.lean St/Good/normalize/normalize_strict work on general ι with active predicate, so frozen
  extensions are covered (state = full extended matrix + v extended by 0). NoFlat.step => all states reachable by
  strict paths are NoFlat (no flat steps anywhere in X).
- DEF CHOICE: G(P) := subgroup of Perm(Ext P), Ext P = Sigma m, {E on Fin n ⊕ Fin m skew, E|inl = P}, generated
  as {act w | w restoring}. rho: G(P) ->* GL(ker P) via choice of word, well-defined by charge conservation.
- (3) analysis: corank 2 linear part via integer recurrences x_{k+1}=t x_k - x_{k-1} (det 1) / + (det -1):
  det1: t<=-2 impossible, t=2 => R=1 (kernel det), |t|<=1 => order 3/4/6 impossible (v+Rv+R^2v=0 or R^2=-1, R^3=-1);
  det -1: t != 0 impossible (infinite descent), t=0 => involution. So only det-1 hyperbolic (t>=3) or involutions.
  G+ cyclic needs boundary rays of orbit cone (real geometry) + discreteness (trace>=3). Involutions need torsion
  argument: CAT(0) fixed point / median-graph interval = downsets of heap poset; poset lemma with order-reversing
  involution tau easy (D = {p<tau p} ∪ {p || tau p, lambda p < lambda tau p}). Hard part: heap/interval structure.
- Read prover: corank law (4896-5125: rep theory + neg-eigenvalue lemma; needs faithful action on span of orbit
  cone - OK by kernel det), rank 2 free (5314-5475, graph of matrices+panels, pi_1), cube complex (5620-5676),
  Coxeter embedding (7790-7873: refined labels (i,[row_i]), RACG; route to torsion via RACG involution structure),
  rank-4 hyperplane (6204-6268). Mathlib: NielsenSchreier has IsFreeGroupoid + endIsFreeOfConnectedFree, but no
  IsFreeGroupoid instance for FreeGroupoid (would build from Groupoid.Free.lift/lift_unique).
- NEXT: numerics script docs/formalization-survey/resto/restoring_bfs.py (BFS states, kernel transports, torsion and
  commutation checks in corank 2), then PLAN.md.
- Library for (1): KDesc/Frozen.lean has XMat, actBlock, actBlock_gmutateSeq, extV, run_extV, good_extV,
  sInc_extV_iff; KDesc/Descent.lean IsStrictSource, StrictPath.sum_add_length_le, St.run_reverse; GMat gmutate_gmutate,
  gmutateSeq_reverse; Normalize run_mulVec (charge conservation).
- IDEA (involutions): reduced length of an element is vector-independent (moves depend only on matrices). Family of
  g-invariant equivariant vector fields F_h(y)=u(hy)+u(hgy); descent of F ends at weak source; strict => contradiction
  (kernel det at (B*,F(y*))). Gap: exact flats. RACG route (refined labels) needs Tits word problem + involution
  structure: heavy.
- numerics running: docs/formalization-survey/resto/run_checks.log (own log; never read .output files).
