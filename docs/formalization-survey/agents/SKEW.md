# SKEW agent journal

## Goal
Mutation-acyclicity of skew-symmetrizable integer matrices (symmetrizer d, d_i b_ij = -d_j b_ji, d_i>0 part of
the input) decidable in poly time (n, bit size), in Lean, unconditional, standard axioms. Analogue of
`mutationAcyclic_in_P_N6X`. Lean dir `lean/QuiverMutation/Skew/`, docs `docs/formalization-survey/skew/`.
Phase 1: BLUEPRINT.md (classify G/S/N/L every ingredient; routes for N/L; sizes), then message coordinator.
Phase 2: formalize (copies with suffix S), status after milestones.

## HANDOFF
- M1 is complete. Import `QuiverMutation.Skew.ST.MainS` for `QuiverMutation.Skew.speyerThomasS`, which
  proves `∀ {n : ℕ} (d : Fin n → ℤ) (B : Mat n), IsSymz d B → UpperLabelled B → SpeyerThomasS d B`.
- `Skew/ST/DescentP4S.lean` (230 lines) proves the normalized-height descent and `ncConnectedS`.
  `Skew/ST/MainS.lean` (21 lines) combines the two directions. The forward theorem
  `speyerThomasS_onlyIf` is available from `QuiverMutation.Skew.ST.OnlyIfS`.
- `lake build QuiverMutation.Skew.CheckAxioms` succeeds under Lean 4.30.0-rc2. The new checks report
  `[propext, Classical.choice, Quot.sound]` for the root estimate, descent, connectivity, and main theorem.

### Earlier handoffs
- (SKEW2, 2026-12-08, late) Built (lake build QuiverMutation.Skew.CheckAxioms OK, 28 thms standard axioms):
  Skew/ST/{RepS,RepS2,RepS3,SubRepS,LESS,Ext1S,PrelimS,MutationS,NoncrossingS,CanMutateS,OnlyIfS,ReflS,
  HurwitzBasicS,HurwitzWordsS,HurwitzS,BraidS,ReachS} (~8950 lines). Headlines: speyerThomasS_onlyIf
  (forward direction of SpeyerThomasS, committed 24d3285f), hurwitz_transitiveS, exists_noncrossing_of_conditions,
  reachable_of_conditions (hR) (hc : NCConnectedS S B0) v h : Reachable B0 v.
- (SKEW2 final) Also built: SignedSimpleS.lean (exists_simple_of_gramS), DescentS.lean (route-independent
  descent parts: size, IsHomPair/homPairSet, Lemma 0, Lemma 6 = isSignedSimple_of_no_homPair (needs hroot),
  homPairSet_nonempty, Lemma 2 = s_ne_of_mem_passSet). Skew/ST total 9442 lines; CheckAxioms builds.
  NEXT: species Lemma 5 / new choice rule (external prover prompt P4-SPECIES-DESCENT.md), then
  `ncConnectedS` via ReachS.ncConnected_of_measure, then MainS.
- REMAINING for M1: prove `NCConnectedS S B0` for a realizing species S (e.g. from exists_realizing, k = ZMod 2),
  then MainS: speyerThomasS : ∀ {n} d B, IsSymz d B → UpperLabelled B → SpeyerThomasS d B (uniform, no side
  conditions -- required by SKEWP), from speyerThomasS_onlyIf + reachable_of_conditions.
- The library descent (ST/Descent, Chain, SignedSimple) FAILS for species (see OBSTACLE in Log). Pieces that
  still port: Lemma 0 (hom-pair numerics: chi(x,n)=h, chi(n,x)=0, (x,n)_symz=h), Lemma 2 (min-dim k in H has
  no same-sign partner: HR + right exactness), Lemma 6 (no hom-pair => signed simple): species version needs
  U upper triangular with positive diagonal, Gram triangular with positive diagonal, columns nonneg AND
  primitive (real roots are primitive: ReflS.realRoot_primitive); use beta = det D • adj D e_v (integral).
  Lemma 5 needs a new choice rule for G2-local pairs ((p,q)=(3,1)/(1,3)); experiments suggest
  "min-dim or min-coheight element of H" works.
- API notes: RealS S d B0 := IsSymz ∧ UpperLabelled ∧ Realizes; cmutL (label-free, divides by rootLen c_i);
  HR d B l l' := RRt l ∧ ∃ w, SignEq (hwL w l) l'. Name clashes with ST.* (visible via imports): use
  `Skew.ncMut`, renamed braidActS/braidWordS/reshiftS. `lake env lean` ignores autoImplicit=false: always
  lake build. Tools: scripts/port.py, scripts/rmdecl.py, scripts/descent-experiments/*.py.

## Current state
Phase 1, M0, and M1 are complete. The journal's HANDOFF lists the finished M1 interface and build.

## Plan
The coordinator queues subsequent milestones from the blueprint. The completed Phase 1 checklist follows.

1. Locate headline `mutationAcyclic_in_P_N6X` and walk its import chain (E2E/, DecideFinal.lean).
2. For each ingredient file group, check dependence on IsSkew (where used substantively).
3. Check SignCohSym.rootSC_of_isSymz.
4. Write BLUEPRINT.md, message main.

## Log
- 2026-12-08: start.
- Closure of `E2E.A_XN6` (headline N6X): 343 modules, 114.5k lines, 197 mention IsSkew. DecideFinal (272-exp
  decider): 251 modules / 80k lines. Titles list: docs/formalization-survey/skew/scripts/closure_titles.txt
  (columns lines|#IsSkew|module|title), script closure.py.
- Soundness core: Certificate.Valid.exists_seed uses speyerThomas (ST/, quiver reps: Rep, Ext1, LES) + NZ
  `exchange_eq_cT_mul_mul_c`. Symmetrizable analogue: D B_t = C_t^T D B_0 C_t (NZ: G_t B_t = B_0 C_t, D^{-1}G^T D C = I).
- Existing: SignCohSym `IsSymz d B := (∀i, 0<d i) ∧ ∀ i j, d i * B i j = -(d j * B j i)` (d : Fin n → ℤ).
- Roots.lean: reflMat S v = 1 - v (vᵀS) assumes (v,v)=2; IsRealRoot inductive over simple reflections.
- ST/ rep-dependence: Rep/SubRep/LES/Ext1/Mutation/Noncrossing/CanMutate/OnlyIf/Reach/Braid/Descent use quiver
  reps over a field; Hurwitz*/Prelim/Chain/SignedSimple are rep-free. ST paper (1203.0277) Thm 1.4 IS stated for
  skew-symmetrizable (valued quivers / species) -> (L) published.
- IDEA: every acyclic skew-symmetrizable B0 with integer d is the folding of an acyclic quiver with Z/L action
  (orbit O_i = Z/d_i, m_ij/lcm(d_i,d_j) copies of one pair-orbit, m_ij = d_i|b_ij|). Exponential size irrelevant
  for proofs. But mutation-compatibility of the unfolding along all orbit-mutation sequences = Demonet (categorif.).
- Species exist over finite fields: F_i = GF(q^{d_i}), M_ij = GF(q^{lcm})^{m_ij/lcm}.
- DECLARATION-LEVEL scan (scripts/DepScan.lean -> depscan.out, categorize.py): mutationAcyclic_in_P (exp 272)
  uses 4323 decls / 47.3k lines in 229 modules (666 decls with IsSkew in type); N6X uses 5323 decls / 55.8k.
  By ingredient (272 chain): I accel/UG/roottest/affine 13.5k; C ST+cert 6.6k; E TheoremP/SELECT 6.2k;
  G chamber/descent theory 4.7k; A core/cost/exact (generic) 4.4k; D UNIT 3.5k; F spectral 3.1k;
  B roots/Weyl/NZ 2.0k; J wild assembly 1.8k; H cert stage 1.5k.  => port the 272 chain, not N6X.
- NZ for symmetrizable is ALREADY available: SignCohSym/Cluster.lean `exchange_ofS` (Om d B_q = C_qᵀ (Om d R) C_q
  given SC on shorter paths) + `rootSC_of_isSymz` => unconditional corollary (few lines). Also `dint`
  (d_j | d_i c_ij), IsSymz.mutate/mutateSeq/neg, Om_mutate.
- Observations for the port: `reflMat (cartan B) (simple i)` is already the correct simple reflection for
  NON-symmetric A=cartan B (x - (Ax)_i e_i), so `IsRealRoot (cartan B)` is the right real-root set; but
  reflProd/reflMat at non-simple v need coroots (s_β x = x - ((β,x)_{DA}/d(β)) β). UNIT guard becomes
  |b_ij b_ji| ≤ 4. UG/Affine/RootTest use even-lattice norm-2 + pairings in {-1,0,1}: need new proofs (N).
  Twisted affine (A_{2l}^{(2)}): norm+coroot-integrality does not characterize real roots -> root test terminal
  acceptance needs new criterion.
- Next: write BLUEPRINT.md (Phase 1), message main.
- 2026-12-08 coordinator: blueprint approved; do M0 then M1 species spike myself; keep M3/M4 interfaces precise in
  BLUEPRINT (statements, M0 defs used, file ownership); message after M0 and after M1 spike verdict.
- M0 design: Skew/RootsS.lean (symz d B = D*cartan B; form invariance under Kac.r (cartan B) i; real-root norm
  2 d_i + coroot divisibility; rootLen, corow, reflMatS; reflMatS = word in simple reflections; closure),
  Skew/UnfoldS.lean (Kac positivity for symmetrizable via unfolding to symmetric GCM on Σ i, Fin d_i with
  edges x≡y mod gcd, multiplicity m_ij/lcm; φ(x)_{(j,y)} = x_j intertwines s_i with orbit product; rotation
  symmetry => same sign), Skew/NZS.lean (corollary of exchange_ofS), Skew/CompanionS.lean (U with diag d,
  Uᵀ-U = Om d B, U*coxeter = -Uᵀ).
- M0: Skew/RootsS.lean BUILDS (symz, rS, bil_symz_r, realRoot_symz/rootLen/..., corow, reflMatS,
  reflMatS_eq_prod, realRoot_reflMatS, realRoot_neg). Names avoid `IsRealRoot.` prefix (dot-notation clash).
- Next: Skew/UnfoldS.lean: Kac positivity via unfolding (Atil on Σ i, Fin (d i).toNat; Nat.count_modEq_card for
  row sums; Lst i = finRange N filtered by orbit; intertwining by induction on nodup sublists; rotation R and
  List.Perm.prod_eq' for orbit products).
- M0: Skew/UnfoldS.lean BUILDS: unfolding Atil/At, rowSum_Atil, orbProd_phi, prod_liftW_phi, rotation Rr,
  **realRootS_sign** (Kac positivity for symmetrizable GCM via unfolding + library Kac.realRoot_sign).
- M0 DONE (2026-12-08): Skew/RootsS (256), UnfoldS (455), CompanionS (137), STStmtS (46), CheckAxioms. All
  headline thms standard axioms. BLUEPRINT §8 (interfaces for M1/M3/M4) written. Next: message main, M1 spike.
- 2026-12-08 coordinator: M0 verified+committed (04b71715). Proceed with M1 spike; message verdict.
- M1 spike plan: Skew/ST/RepS.lean: abstract k-species datum SpeciesS (fields F i, arrows p with fields E p ⊇
  F(src p), F(tgt p), all over k); RepS with V i F_i-spaces, arr p : E p ⊗[F src] V src →ₗ[F tgt] V tgt;
  Ringel map via AlgebraTensorModule.lTensor E E f restricted to F tgt; Euler: hom−ext = Σ d_i x_i y_i −
  Σ_p e_p x_src y_tgt. Then existence over ZMod 2 with GaloisField 2 d_i (FiniteField.nonempty_algHom_of_
  finrank_dvd). Typeclass test: Module F' (E ⊗[F] X), Module k ((E⊗X) →ₗ[F'] Y) found automatically;
  FiniteDimensional F' (E⊗[F]X) NOT automatic (derive via E-finite + tower). SMulCommClass F' F E needs instance.
- M1 SPIKE DONE (2026-12-08): Skew/ST/RepS.lean (346 lines): SpeciesS, RepS, deltaS, euler_generalS, eulerS,
  exists_realizing (ZMod 2, GaloisField). Axioms clean. Verdict: feasible (BLUEPRINT §9). Next M1 layers:
  SubRepS (flatness), LESS, Ext1S (End division ring), MutationS (End-basis universal maps), Noncrossing...,
  HurwitzS, Reach/Braid/Descent => speyerThomasS.
- M1: Skew/ST/RepS2.lean BUILDS (mem_HomSpS, HomSpS.id/comp/compL, SESS, pre/post C0S/C1S, delta_comp_*,
  hom/ext Post/Pre, row exactness incl. preC1 via tens1_injective/surjective/exact (flatness), SESS.dimv_eq).
- Design decision for exceptional objects: IsExcS X := X ≠ 0-ish ∧ (∀ f : End X, f = 0 ∨ f invertible) ∧
  extDimS X X = 0 (End = division ring replaces hom(X,X)=1; HR's "φπ = c·id" becomes "φπ = 0 or invertible").
  Universal maps (Ext1/Mutation) need an End(X)-basis of Hom(X,Y): build DivisionRing on End(X) (or use
  Wedderburn: finite fields => End finite => commutative) -- TODO in Ext1S.
- Next: RepS3.lean (RepIsoS, iso invariance, simpleRepS (hom = d_i δ, ext = Σ e_p), RepS.pow with
  TensorProduct.piRight (S := E) restricted to F tgt, pow lemmas, SRepS/IsTriS/IsExcSeqS/IsNoncrossingS).
- M1: Skew/ST/SubRepS.lean BUILDS (kerRepS/cokerRepS (cokerArr via liftQ ∘ quotKerEquivOfSurjective of
  tens1 mkQ; cokerArr_mk)/imRepS, incl/proj morphisms, kerSESS/cokerSESS/imSES*, dimv lemmas, SESS.kerIso/cokerIso).
- Next: LESS (try mechanical rename port of ST/LES.lean).
- M1: Skew/ST/LESS.lean BUILDS (mechanical port via scripts/port.py + fixes: arrow lines use S.tgt p/S.src p
  and tens1_injective; delta_comp_*S names; extPre_* proofs need tens1_id/comp/add/smul; connPre_eq
  arrow computation rewritten with tens1). Port script works well: use it for Ext1/Mutation/etc.
- Ext1S WIP moved OUT of the build glob: docs/formalization-survey/skew/wip/Ext1S.lean (check with
  `cd lean && lake env lean ../docs/formalization-survey/skew/wip/Ext1S.lean`). Done in it: port.py pass,
  extPreS_zero, HomSpS.id_ne_zero (dimv≠0), mono_or_epi_of_leftMinS/rightMinS/mono_or_epiS (EndDivS),
  powProj/powIncl morphisms. TODO: univMap section (replace homBasis k-basis by maximal End-independent
  family: IsBasicIn via Nat.findGreatest bounded by homDimS X Y; ofFamilyIn g := Σ comp (g c) (powProj c);
  extension by Fin.snoc), univMapIn_rightMin etc (use EndDivS), cocycleRep arrows (species: arrows of
  Y⊕X twisted by η: (y,x) ↦ (Y.arr (1⊗y) + η (1⊗x), X.arr(1⊗x)) via tens1 of projections), univExt with
  End-basis of Ext, HomExt acyclicity numerics ((hE.1 a).1 was hom=1).
- Ext1S WIP progress: univMap section DONE & compiling (ofFamIn/ofFamOut, IndepIn/Out, mIn/mOut via
  Nat.findGreatest (open Classical), surjective_of_indepIn/Out (general m + hmax), univMapInS/OutS,
  bijective, homDimS_eq_mIn/mOut (hom(X,Y) = m·hom(X,X)), rightMin/leftMin (no EndDiv needed),
  univMapInS_mono_or_epi(_of)). Added HomSpS.comp_add/add_comp. Remaining errors start at
  IsExcS.dimv_ne_zero (:= hX.1) and the cocycle section (cocycleRep arrows species-ify:
  prod (Y.arr ∘ tens1 fst + η ∘ tens1 snd) (X.arr ∘ tens1 snd)), then univExt (End-basis of Ext), HomExt.

## SKEW2 (continuation agent, 2026-12-08)
- Start: read COMMON, HANDOFF, BLUEPRINT §4.1/§8/§9. Next: check wip/Ext1S.lean error frontier.
- SKEW2: cocyclePushMap/PullMap DONE (lesson: `have e := lemma p (explicit types) v` then `exact congrArg...`;
  rw/erw on cocycleRep instance terms fails/times out). Next: UnivExt via End-independent Ext families:
  evR ξ a = Σ_c extPreS Y (π_c ∘ a) (ξ c) (right End X action), mR := findGreatest; class Ξ = Σ extPreS (powProj c) ξ_c,
  univExtR := cocycleSES of a lift of Ξ (connPost = evR). L-version: evL ξ b = Σ extPostS X (b ∘ ι_c) ξ_c, connPre = -evL.
- Coordinator (2026-12-08): final theorem must be uniform: `speyerThomasS : ∀ {n} (d) (B), IsSymz d B →
  UpperLabelled B → SpeyerThomasS d B` (no connectivity/bounds); SKEWP needs it for block matrices.
- "if" direction plan: port Hurwitz* with reflMatS (coroot reflections) replacing norm-2 reflMat; IsCartanLike S
  → IsSymz d B; norm-2 hypotheses → IsRealRoot (cartan B). Check which reflection axioms are used.
- ReflS (rep-free API: realRoot_primitive, reflMatS_mul_self, reflMatS_conj, reflMatS_neg (real roots only!),
  eq_or_eq_neg_of_reflMatS_eq via primitivity, reflSimple_nonneg_of_neS) DONE. HurwitzBasicS DONE (compiles):
  RRt d B l (all real roots) replaces Norm2; HR d B l l' := RRt l ∧ ∃ w, SignEq (hwL w l) l' (so HR.trans
  needs only hSy); HR.refl/of_signEq/move/cons/append_left/toFront/pullFront take RRt hypotheses.
- HurwitzWordsS (only the symmetric-dependent lemmas re-proved; combinatorial ones reused from ST via open)
  and HurwitzS DONE (build): hurwitz_transitiveS (h : IsSymz d B0) r hr (hprod : reflProdS d B0 r = coxeter B0).
  Tool: /tmp/skew2/rmdecl.py (remove decls by name) -- recreate if needed.
- NEXT: BraidS (exists_noncrossing_of_conditions), then SignedSimple/Chain/Reach/Descent, MainS.
- BraidS DONE (build): exists_noncrossing_of_conditions (hR) v h1 h2 h3 (renamed braidActS/braidWordS/reshiftS
  to avoid clash with ST names visible through imports). NEXT: ReachS, then SignedSimple/Chain/Descent, MainS.
- ReachS DONE (build): Reachable, IsSignedSimpleS, NCConnectedS S B0, cmutL (label-free: divides by rootLen c_i),
  rootLen_cvec (d(c_a) = d_a), cvec_seedOf_appendS, cls_ncMutL, reachable_cmut_iff, exists_seedOf_cvec_signed,
  reachable_of_signedSimple, reachable_of_conditions (hR) (hc : NCConnectedS S B0), ncConnected_of_measure.
  CanMutateS pos_omega_pos/neg generalized to divisor e. NEXT: Chain/SignedSimple/Descent => NCConnectedS.
- **OBSTACLE (2026-12-08, SKEW2): the library's descent lemma does NOT port to species.** descent.md Lemma 4
  (no local minimum) fails: G2, d=(1,3), B0=[[0,3],[-1,0]], x=(2,1), n=(3,1) (chi(x,n)>0, chi(n,x)=0,
  p=<x^v,n>=3, q=<n^v,x>=1, x<=n, x<=3x-n). Real descent failure: noncrossing V={X=(2,1) (shift 0),
  N=(3,1) (shift -1)}, H={X,N}, min-dim rule picks X, mutation increases size 7->8 (mutating at N: 7->5).
  Brute force (scripts/descent-experiments/lemma4b.py): Lemma 4 (+chi(n,x)=0) counterexamples only for
  (p,q) in {(3,1),(1,3)} (rank<=3, |b|<=4, d<=3). descent2.py: "exists k in H with size decrease" holds on
  all seeds explored (rank 2 depth 7, rank 3 depth 5); descent3.py: "min-dim element OR min-coheight element
  (coheight = sum_i d_i|c_i|/d(c)) of H decreases size" holds on the same data. No proof yet.
  ST's own proof of connectivity uses Hubery's completed-tilting-complex connectivity + ART bijection.
- Status at this point: everything of M1 is built EXCEPT NCConnectedS (connectivity) => speyerThomasS "if".
- Coordinator (late): prover prompt P4-SPECIES-DESCENT.md posted externally; do route-independent pieces
  (Lemma 0, Lemma 2, Lemma 6, Lemma 5 for p=q) + interface. Interface already exists: ReachS.ncConnected_of_measure
  (∀ V nc, real roots, ¬signed-simple → ∃ i, μ (ncMut V i) < μ V) ⇒ NCConnectedS. DON'T rename/restate
  speyerThomasS_onlyIf (SKEWP imports it).
- SignedSimpleS.lean DONE (build, axioms clean): exists_simple_of_gramS (Lemma 6 matrix part; U upper
  triangular with positive diagonal, columns nonneg+primitive, Gram triangular with positive diagonal).
- Rule tests (descent4.py): lexicographic (coheight,dim): 275 failures; (dim,coheight): 288; longest-root-first
  then dim: 5423. Only "some k in H decreases size" survives (descent2.py).

## SKEW3 (continuation agent, 2026-12-08)
- Goal: formalize P4 (docs/prover-prompts-2026-12-08/P4-RESPONSE.md): rule k in H minimizing ht^2/d; Lemma 2',
  root estimate, size decrease => NCConnectedS via ncConnected_of_measure => MainS speyerThomasS (uniform).
- Start: read COMMON, journal, P4-RESPONSE. Next: read P4 prompt, DescentS.lean, ReachS interface.
- SKEW3 PLAN (files, all new in Skew/ST/): ChainS.lean (rep-free: reflU = s_v as unit of Mat, rot = s_y s_x,
  orbit u_j = rot^j x, v_j = rot^j y (zpow in units); identities u_{j+1}+u_j = q v_j, v_{j-1}+v_j = p u_j with
  p = (x,y)/d(x), q = (y,x)/d(y); no_nonneg_orbit (strong induction on ht x; no simple term via primitivity;
  i with (Ax)_i>0; conj rot by s_i, conj_zpow); root_estimate: x,y>=0 real roots, x≠y, (x,y)>0,
  d(y)ht(x)^2 <= d(x)ht(y)^2 => p*ht(x) < 2 ht(y)). DescentP4S.lean: IsDescentIndexS (min ht^2/hom(X,X) over H),
  Lemma 2' (univMapOutS/InS + extDimS_pow_left/right + primitivity for strictness), Lemma 5' (new class
  -n+p x resp. x-q n via cls_ncMut_of_ne_pos/neg; sign-coherent => |ht|), size_ncMut_lt, ncConnectedS.
  MainS.lean: speyerThomasS. CheckAxioms: add headline thms.
- SKEW3: Skew/ST/ChainS.lean BUILDS (~370 lines): htS, reflU (s_v as unit), rot = s_y s_x, orbit identities
  orbit_left_succ / orbit_right_pred, realRoot_rot_zpow, no_nonnegOrbit (chain lemma, strong induction on
  ht x, conj_zpow), **root_estimate** (h) hx hy hx0 hy0 hne (hxy : 0 < (x,y)) (hmin : d(y) ht(x)^2 <= d(x) ht(y)^2)
  : (x,y)/d(x) * ht x < 2 ht y. Lessons: use _root_.zpow_add_one/zpow_sub_one/mul_inv_rev (Matrix clash);
  state height sequences via `obtain ⟨U, hU⟩ : ∃ U, ∀ j, U j = ...` (generalize on lambdas fails).
  NEXT: DescentP4S.lean (descent index by ht^2/hom(X,X), Lemma 2', Lemma 5', size, ncConnectedS).

## SKEW4 (astra-formalizer)
- Verified the P4 plan against the existing pass-set and noncrossing APIs. Define the minimizer by integer
  cross-products with the endomorphism dimensions as denominators. Rational scores give an exact finite argmin.
- Lemma 2′ plan. The universal map in the forbidden direction forces the same-sign Ext group to vanish by
  right exactness. The other direction gives `m * ht(partner) < ht(minimizer)`, with strictness from linear
  independence of the classes. Use the two multiplicity formulas for `homDimS` to contradict the argmin.
- Next, identify the endomorphism dimensions with the unsigned root lengths and apply `ChainS.root_estimate`
  to the changed term. Sign coherence equates its coordinatewise absolute sum with `|ht|`. Sum the strict
  inequalities on the nonempty pass set, then apply `ncConnected_of_measure`.
- Lean elaborated the argmin and universal-map branches. The arithmetic helper needed explicit multiplicity
  arguments for `omega`. For the size estimate, use `p = (x,y)/d(x)` with `x` the minimizer's unsigned class.
  The passer's new class is `p • x - y` or its negative. Apply `root_estimate` and positivity of the integral
  coroot coefficient to get `0 < p * ht(x) < 2 * ht(y)`, then convert the height bound to the size bound.
- The termwise size proof, finite sum, and connectivity call are in `DescentP4S.lean`. Assemble both
  directions in `MainS.lean` from `exists_realizing`, `ncConnectedS`, `reachable_of_conditions`, and
  `speyerThomasS_onlyIf`, then run `lake build QuiverMutation.Skew.CheckAxioms`.
- Build verified. `IsDescentIndexS` compares integer cross-products of heights and endomorphism dimensions.
  `exists_isDescentIndexS` proves existence by minimizing the corresponding rational score on the finite
  Hom-pair set. `s_ne_of_mem_passSet_p4` uses the universal maps and independence, and
  `sum_natAbs_cls_ncMut_lt` applies the root estimate using `d(x) = dim End(X)`.
  `size_ncMut_lt`, `ncMut_descent`, `ncConnectedS`, and `speyerThomasS` all pass the axiom check.
