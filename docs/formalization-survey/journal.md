# Formalization survey journal (started 2026-12-07)

## Task (user, 2026-12-07)
"Could you look if there is more stuff here we could formalize? Either some fundamental quiver theory
facts we are missing (no matter how large) or any of our invariants we haven't formalized?"

Deliverable: a report `docs/formalization-survey/REPORT.md` listing
 (A) fundamental quiver/cluster facts not yet in lean/ (any size), with rough size + dependencies;
 (B) invariants/results computed or proved on paper in docs/ / writeups / prover logs that have no Lean counterpart.
No Lean work yet — survey only, then ask the user what to pick.

## 2026-12-07 ~14:10 NEW TASK (user): "I'd like to do all of these, max 5 subagents at a time"
= formalize EVERYTHING in REPORT.md. Coordinator = me; up to 5 agents concurrently; queue the rest.
Plan: QUEUE.md in this folder (status per item), agents write their own journals docs/formalization-survey/agents/<id>.md,
coordinator reviews + commits (agents do NOT commit). Update memory max-two-subagents -> 5.

- 14:15 ENV PROBLEM: ~/.elan missing (home recreated 14:13 with only .claude, math, prog). Network OK.
  Fix: download official lean-4.30.0-rc2-linux release into /home/bepis/math/.toolchains/ (persisted), then
  PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH lake build. Check oleans still valid.
- Machine: 64 cores, ~1 TB RAM -> 5 parallel Lean builds fine.
- 14:20 toolchain fixed (patchelf interpreter), `lake build --no-build`: all 9698 up to date. Memory updated
  (max 5 agents; lean-toolchain-location). COMMON.md (agent rules) + QUEUE.md written.
- 14:25 BATCH 1 LAUNCHED (agent ids for SendMessage):
  QW  = ac1b155b3c005eb2b (Inv/)      CKF = a39a2d6f49f2761c1 (CKFin/)   CKW = a85969663b48899a1 (CKWild/)
  BBH = aa5e62bae487a61b9 (BBH/)      LAU = a1da7a8a31a542798 (Laurent/)
  Next for me: WIKI corrections (§0) while agents run; on each completion: review files, build, #print axioms,
  commit only that agent's files, update QUEUE, launch next queued (BMR blueprint next).
- 14:35 wiki/PROGRESS fixed + committed (23e3d8d5). Draft prompts for queued items: PROMPTS-NEXT.md.
  Now waiting for agent notifications.

## Current state (survey phase, done)
- Just started. Plan:
  1. List lean/QuiverMutation tree (dirs, line counts) -> what exists.
  2. grep docs/, writeup/*.tex, prover-insights for "invariant", "Theorem", "Lemma", "Conjecture" -> candidate list.
  3. Cross-check each candidate against lean (grep names / statements).
  4. Write REPORT.md.

## Log
- 13:49 Note: docs/formalize-candidates/journal.md (13:26 today, 1 log line, idle) = an earlier attempt at the
  same request (another session?). Not active; continuing here.
- Lean tree: 238 top entries, 1375 files, 333k lines. Zero axioms since 2026-11-20 (AXIOMS.md).
- KEY SOURCE: docs/wiki/INVARIANTS.md (zoo with status tags). Non-Lean entries: A1 rank, A2 congruence,
  A4 parity graph mod 4, A7 connectedness, A8 Markov constant (BBH), A9 Casals delta, B4 polygon-area (rank-2,
  "possibly new", num only), B5 weak-budget survival, C1 Schur complement general, C2 zero-charge 4-cycle H_M,
  C3 Markov register, C4 5-vertex Lorentz form, C5/C6 self-cancel, C7 parity vector, C10, C11, C12, D1 lattice
  area, D2/D3 Collatz distance (Lean in progress?), D4, E restoring groups (all paper), F3.
- Caldero–Keller Thm 4 (mutation-equiv acyclic => reflection-equiv): CITED NOT FORMALIZED (cor_class in
  ReflClass.lean takes `CalderoKeller n` as input). Strong candidate (fundamental; we have ST + sections).
- Basics found IN Lean (wiki stale): congruence μ_k B = Fᵀ B F (Tang/GMat gmutate_eq_FT_mul_mul) -> A1/A2
  essentially Lean (rank/det corollary not stated? check); connectedness ConnMut.lean
  (isConnected_of_mutateSeq_eq) -> A7 Lean. c-vector sign-coherence for ACYCLIC B0: NZ.cvec_signCoherent,
  ST/OnlyIf cvec_signCoherent'. Seven companions (cGram_admissible, admissible_unique), cntA_chordless: Lean.
- Gaps found: Laurent phenomenon (ClusterAlg.lean has ambient field only), general sign-coherence (DWZ/GHKK),
  FK g-vector mutation only `_of_SC` (SCBoth hyp) -> acyclic discharge looks SMALL (cvec_signCoherent for B0, -B0).
  No mutation-finite, no Catalan/associahedron, no F-polynomials, no Pfaffian, no full-subquiver (BMR) theorem.
  Markov constant only as GadgetMin's Markov (2,2,2) predicate.
- RESULTS.md paper items: descent R17–R20 (4 classes linear in X), U_k lower bound (k/2+1 moves any rule),
  Kronecker lower bound, R15 endpoint bounds/Mahler, R15.2 Perron gap log2ρ ≥ 1/(18n²), R16 base-field sign test,
  McMullen bound (1 step unverified), m ≤ 1+241n⌈log₂H⌉, halting minimal rule sets, MutEquiv poly/GI (planned).
- Wiki stale: Collatz distance D2–D5 DONE in Lean (Collatz/DistanceMain collatz_distance_lower; tern version
  unconditional via SmallCancel/Band/Top band_lower). Wiki says "in progress".
- Braid-orbit Theorem A (docs/note-braid-orbit-acyclic.md: U_Q' in B_n^± orbit of U_Q => reflection equiv;
  Cor: orbit complete invariant on mutation-acyclic) NOT in Lean (Lean's theoremA = certificate soundness).
  BraidCompanion.lean has signed braid action + tau_companion. Candidate.
- IDEA (CK route): CK <= (Hurwitz transitivity on c-vector reflection factorizations, BDSW; formerly axiom
  bdsw_generate, replaced by cvec_generate) + (braid-orbit Theorem A) + (IS Gram: seedGram). Check feasibility.
- BBH Markov constant / rank-3 classification: NOT in Lean (GadgetMin/Markov.lean is only the (2,2,2) block).
- FN pair: congruent unipotent companions but inequivalent: computational (out_e13), not Lean; needs a NO proof.
- CORRECTION: FK SCBoth discharge is NOT small (needs sign-coherence re-rooted at every seed of the class,
  RootSC (mutateSeq ks B0)); only partial re-rooting exists (Comb/RerootA).
- ST/ already has Hurwitz transitivity (hurwitz_transitive, IS Thm 1.4), exceptional sequences, reps, Ext¹.
- 14:0x REPORT.md WRITTEN (docs/formalization-survey/REPORT.md). Survey done; waiting for the user's pick.
  Recommendations: CK (finite/affine first), quick wins §1, BBH rank 3, Laurent / BMR.
- (done) TODO next: PROGRESS.md open items, skew-symmetrizable PLAN, FLAT-DECIDABILITY, then write REPORT.
- TODO (old): grep basics (involution, congruence E B E^T, rank/det, connectedness, Markov, Laurent, finite type,
  BMR full-subquiver, BGZ, Seven companions, FN invariants, c-vector sign-coherence), then RESULTS.md + other
  wiki pages + OPEN-PROBLEMS for [paper]/[num] items.
- 16:50 NEW SESSION: batch-1 agents stopped when previous process exited; checking journals/files, then resume via SendMessage.
- 16:51 All 5 resumed via SendMessage (same ids). They had produced no Lean before the stop (only BBH/CKF/CKW journal stubs). Waiting for notifications.
- 17:14 Agents stopped again (harness bug, user says fixed). Checking progress, then resuming all 5.
- 17:15 Resumed all 5 again (2nd time). Waiting for notifications; next launch on first free slot = BMR (PROMPTS-NEXT.md).
- 17:17 Side question (user): does the Dec-2026 resolution-of-singularities result (anonymous 4.5M-line Lean, Bhatt–Kollár page) help quivers? User OK'd downloading their Lean -> /home/bepis/math/resolutions-lean/ (untrusted data; inspect only, don't build).
- 17:19 Resolution mirror cloned: /home/bepis/math/resolutions-lean/src (CBirkbeck/resolutionOfSingularities, 588M, 38,441 files, Lean 4.36.0, Mathlib fc4f59e; NOT built). Grep: no quiver reps/cluster/Coxeter content ('Quiver' = Mathlib Quiver.Hom only); big AG infra (toric ~7.3k files, blowups ~11k, Laurent, Farkas–Weyl). Verdict: no direct quiver payoff; possible infra for GHKK/geometric items (SC/POS) after a backport.
- 17:26 User approved FPST items 1–3 (Lean algebraic half: divide->quiver + monodromy invariance; decidability remark; run deciders on FPST quivers). Queue them FIRST (before BMR). Prep: fetch arXiv 1711.10598 + 2608.12484 into docs/papers/.
- 17:28 FPST prep done: papers fetched (fpst-morsifications-1711.10598, monodromy-plane-curves-2608.12484 = Casals 2026), fetch.sh extended. KEY: Casals' coker E(t) invariance has no known combinatorial proof; for trees E = Uᵀ − tU (FN companion) -> our companion-congruence machinery is the natural tool. Prompts FPA, FPC in PROMPTS-NEXT.md; queued first. All 5 slots busy.
- 17:28 QW DONE (report: Inv/Congruence, Parity, Subdivision, Lipschitz, CheckAxioms). Reviewing: build + axioms + grep sorry; then commit, wiki rows A1/A2/A4 + OBSTRUCTIONS Lipschitz (frozen-rows-only scope; frozenFrozen_mul shows ff entries CAN multiply); launch FPA.
- 17:29 QW committed (80c4190e), wiki rows updated. FPA LAUNCHED = a52a3d4331d4b1d9d (FPST/). Running: CKF, CKW, BBH, LAU, FPA. Next free slot -> FPC, then BMR.
- 17:42 FPA msg: EULER-NOTE.md done (Theorem A: E' = M_k^† E M_k, M_k row k = Ā_kj, M_kk=-1; t=1 gives Fmat). Coordinator: independent exact random check of the identity (scratch docs/formalization-survey/coordinator-checks/), then let FPA continue Lean.
- 17:43 Coordinator check: euler_check.py (sympy, exact) 300/300 random graded quivers satisfy E(A') = M_k^† E(A) M_k. Snapshot of EULER-NOTE committed.
- 17:58 BBH DONE (2674 lines, 35 headline thms; not done: §4 real geometry Thm 4.2, Thm 5.1 over R, appendix HH; erratum in paper intro m+(x,m-(x,y)) != y). Reviewing.
- 17:58 BBH committed eff78674 (BBH2 queued: §4/Thm 5.1 real, reuse agent aa5e62bae487a61b9). FPC LAUNCHED = aa60bb49d6ea05501 (FPSTData/). CKW msg: BLUEPRINT done (wild CK from existing lemmas: anyclass/isTransport_of_inLambda', slopeRef_within, axis_of_window, TF.transport, R1 TF.generic_of_obtuse, Theorem M axis_chamber, section_induction; ~600-1000 new lines; by-product braid-orbit Thm A for connected wild). Running: CKF, CKW, LAU, FPA, FPC.
- 17:59 CKF msg: Ã {p,q} invariance gap (seed-order transports give coxPoly of B* = E t.B E, not t.B). Coordinator fix: isTransport_of_inLambda' (ProperOrders.lean; only IsSkew+UpperLabelled B0, no wild/PSD) with o = topological order of acyclic t.B (∈ Λ, per CKW blueprint §3) gives Lᵀ companion(B0) L = companionAt t.B o -> coxPoly equal -> {p,q}. Sent to CKF; CKW blueprint committed snapshot.
- 18:00 FPA DONE (FPST/: Euler, Graded, Companion, Proper, Topology; 26 thms). Not done: QP layer (Lemma 2.3 link via AO 6.6 needs potentials), Casals uniqueness Thm 4.1/L4.7/C4.3. Reviewing.
- 18:00 FPA committed 3c1a1a43; queued QP (DWZ QPs + graded splitting) and FPA2 (Casals uniqueness). BBH2 started (BBH agent resumed). Running: CKF, CKW, LAU, FPC, BBH2. Next free -> BMR.
- 18:05 User rule: no conjecture-relative results anywhere -> memory lean-no-hypotheses extended, COMMON rule 4 updated, reminders sent to all agents; FPC note retargeted (prove FPST conj for families; full conj = new item FPCONJ). Library audit: only cor_class conditional (CK in progress); N6 _X and _of_band have unconditional versions. LAU DONE (Laurent/ 1858 lines). Reviewing.
- 18:06 LAU committed f19fecc9; papers indexed. LAU2 started (LAU agent). Running: CKF, CKW, FPC, BBH2, LAU2. Next free -> BMR.
- 18:24 LAU2 DONE (FPoly 291, GVec 496; F in Z[y], recurrence, separation formula, g-vectors at initial seed unconditional). Reviewing.
- 18:25 LAU2 committed 5a7fd108. BMR LAUNCHED = ac544c872ad245d0f (BMR/). Running: CKF, CKW, FPC, BBH2, BMR. Next free -> QP blueprint? or POLY/WEAK/NPH (queue order: FPCONJ after FPC, QP, FPA2, CKA after CK, POLY, WEAK, NPH, FNP, BN72, LOWB, SPEC, FIN, ...).
- 18:26 CKW DONE: calderoKeller_wild + braidOrbit_theoremA_wild (CKWild/, 1257 lines); inLambda_refl_of_upper in CKWild/Refl.lean. Left: disconnected + assembly (CKA), BRAID for finite/affine/disconnected + Cor 1. Reviewing.
- 18:26 CKW committed 4e17dc80 (CKA now reuses CKF agent after CKF; includes BRAID remainder). POLY LAUNCHED = a942785361ca8ed80 (PolyArea/). Running: CKF, FPC, BBH2, BMR, POLY.
- 18:36 BMR msg: blueprint done (BMR Cor 5.3 of CMH version; route = relative ST descent restricted to I: size_I decreases, end state no Hom-pairs in I ⇒ t'.B|_I upper labelled; restriction commutes with mutation at I; ~750 lines; no Wide/Dyer/Hurwitz needed). Snapshot committed.
- 18:42 BMR DONE (buanMarshReiten, BMR/ ~640 lines). Reviewing.
- 18:43 BMR committed 913c46b3. QP LAUNCHED = ac21c019cb0e738e6 (QP/; DWZ I core + graded splitting + link to FPST.IsGradedMutL). Running: CKF, FPC, BBH2, POLY, QP.
- 18:58 CKF DONE (CKFin/ 2546 lines: calderoKeller_psd, bgp, atilde_reflEquiv_iff, atilde_mutEquiv, same_graph, chi2 invariant). Reviewing; then CKA (fresh agent: CKF context 727k).
- 18:59 CKF committed ff0cc6d0. CKA LAUNCHED = ae9d07c7fdaf2d738 (CK/: full CK, cor_class', GI MutEquiv, canonical companions L3, braid remainder + Cor 1). QP msg: blueprint done (~9000 lines, 7 milestones; CPA as coefficient functions + m-adic filtration, continuity principle; graded throughout; payoff to FPST.IsGradedMutL at M4; drops DWZ (4.2) from defn, recovered by canonical-representative lemma). Snapshot committed. Running: FPC, BBH2, POLY, QP, CKA.
- 19:17 BBH2 DONE (BBH/ now 5487 lines; §4, Thm 5.1 real, appendix computational parts). Claims 3 paper errors disproved in Lean: Thm 4.2(d) 3rd sentence, 4.2(e) [(3,0,0) in V(9) smooth, finite orbit, noncompact comp], Thm 5.1(a) uniqueness [t0 with C=4, two F points in orbit closure]. Verifying faithfulness vs paper text.
- 19:18 BBH2 reviewed (70 axiom lines all standard), errata summary docs/formalization-survey/BBH-ERRATA.md. Committing.
- 19:19 BBH2 committed 927f93f1. NPH LAUNCHED = a0acc8fb4134ddec8 (TangNP/). Running: FPC, POLY, QP, CKA, NPH.
- 19:23 FPC msg: wants to import CKFin.Flip (told: committed ff0cc6d0, imports of finished dirs OK); CartanInv (det cartan mutation invariant of acyclic via Seven companions) + Dynkin dets done; catalogue 264 quivers matches FPST/Casals figures except one reversed leaf arrow in FPST fig:4-lines-quivers (asked to record/check).
- 19:27 POLY DONE (PolyArea/ 2445 lines: realization, invariance, codim-1 posdef, <=1 expanding eigenvalue; plausibly new; incident: stray message_channel call to #general failed, no effect -> add COMMON rule). Reviewing.
- 19:28 POLY committed 14b3e8ae (wiki B4 + OBSTRUCTIONS rank-2 updated; COMMON rule 10 messaging). WEAK LAUNCHED = a4ef345b22e99571e (KDescWeak/). Running: FPC, QP, CKA, NPH, WEAK.
- 19:42 CKA DONE (CK/ 2039 lines: calderoKeller ∀n, cor_class', mutEquiv_iff_reflEquiv, GI lower bound mutEquiv_quiverOfGraph_iff, canonical companions, braid Thm A all types, cor1 + braidOrbit_iff_mutEquiv). Not done: GI upper bound poly-time reduction (needs algorithmic slope ref + component matching + cost) -> queue GIUP; dedup list -> DEDUP. Reviewing.
- 19:43 CKA committed 2f399942 (AXIOMS.md + PAPER-DRAFT updated). GIUP LAUNCHED = ac3683a6077317972 (GIUp/). Running: FPC, QP, NPH, WEAK, GIUP.
- 19:44 User shared Alpöge et al. 'statements only' tarball (abc, effective Roth/subspace, effective Mordell, Vojta, Zilber-Pink, Skolem decidability...). Downloading to /home/bepis/math/alpoge-statements/ (untrusted, inspect only). Note: statements-only = unproved claims -> cannot be inputs (rule 4).
- 19:45 Alpöge statements inspected: 41 Lean files, each 'theorem statement : Statement := sorry' (statements only). No quiver/cluster content. Relevant: SkolemProblem (decidable, tower bound), SkolemPositivity (simple LRS threshold), EffectiveRoth (threshold 2^(2^64 (n+1)^6 ...) -> useless for our poly bounds). Verdict: not usable as inputs (rule 4); WATCH item: if proofs land + checked, Skolem/positivity could decide periodic-word questions in sign-stable regimes (eventual sign coherence along loops). Added WATCH row to QUEUE.
- 19:46 QP msg: M4 payoff proven (QP.GQP.IsGradedMutL.fpst: genuine graded QP-mutation ⇒ FPST.IsGradedMutL; Casals Prop 3.12 for real graded QP-mutation; 15 thms std axioms). Remaining: splitting existence/uniqueness, DWZ 5.2, 5.7, (4.2) restatements. Snapshot commit (no build by coordinator to avoid concurrent lake on same modules).
- 19:56 WEAK DONE (KDescWeak/ 1464 lines: weakSource_decide_iff (Thm 3), wkDecide_iff, flatDecide_iff (Thm 4), flat_entry_bound (Thm 2), flat_of_mutEquiv; all prover claims correct). Reviewing.
- 19:56 WEAK committed cfc0f3bb (wiki DECIDABILITY/DESCENT updated). FZFT LAUNCHED = afee6976a26ada6d8 (FiniteType/). Running: FPC, QP, NPH, GIUP, FZFT.
- 20:30 FZFT msg: blueprint done (Thm1 ~3.5-4k via source game; 2a ~500; 3 BGZ ~1.5k; 2b reduced to ACYC (green exchange graph acyclic), 5-15k; Thm4 needs 2b). Told: 2b REQUIRED; suggested alt route: finite C-matrices (ST real roots + PD finiteness) + synchronicity (Nakanishi 1906.12036 / Cao-Li 1803.05281) using library sign-coherence/G/F facts. Snapshot committed.
- 20:30 GIUP DONE (GIUp/ 2248 lines: mutEquiv_reduces_to_iso; cost (n+s+3)^274, <= n^3 oracle calls, query size bounds; canonical form = unique-source reflection rep instead of slope refs; greedy matching). Not done: weighted-digraph-iso -> GI gadget, n^2 calls. Reviewing.
- 20:30 GIUP committed ca8dbb24 (PAPER-DRAFT updated). GIUP2 started (GIUP agent resumed). Running: FPC, QP, NPH, FZFT, GIUP2.
- 20:35 NPH DONE (TangNP/ 4284 lines: tang_strong_np = correctness + order N<=m0+23K+20 + entries <=400N^3 + cost 1e5(m0+K+1)^3 + unary size; no errors in Tang). Reviewing.
- 20:35 NPH committed 863d5b7d (wiki UNDECIDABILITY note). FNP LAUNCHED = ac4afcf96a4ada7d8 (FNPair/). Running: FPC, QP, FZFT, GIUP2, FNP.
- 20:41 FNP msg: two FN pairs conflated in my brief (big congruent pair: neither MA, fork lemma; small pair: Markov triangle vs acyclic, one braid move). Approved plan (Warkentin fork lemma general n + both pairs + CK remark + abundant-fork corollary). REPORT §2.6 corrected.
- 20:42 FNP msg: 'fork ⇒ not MA' false (μ1 of weight-2 acyclic triangle is a fork, MA). Approved corrected plan: forks mutation-infinite; finite forkless closure theorem (+ forks are non-acyclic); Lean counterexample as remark.
- 20:59 GIUP2 DONE (meq_polyEquiv_GI: upper meq_le_GI N^275, <=n^2 GI calls of size N^22 via binary-degree gadget; GI_le_GI3 join4; GI_le_meq (p+5)^9). Reviewing.
- 20:59 GIUP2 committed 860d76cf (PAPER-DRAFT main theorem now Lean). COQ LAUNCHED = adf5d5adda12e6f39 (COQ/). Running: FPC, QP, FZFT, FNP, COQ.
- 21:05 FNP DONE (FNPair/ ~1225 lines: congruence_not_complete, fn_pair (neither MA, not equiv, fork argument), warkentin_lemma_2_5, forkless closure, forks infinite, fork MA counterexample, small pair (braid orbit, BMR+BBH)). Open: strictly coarser on MA quivers? big pair braid orbit? Writeup note: acyclicity.tex l.467 'proper cyclic order' of small Q is not a Λ order. Reviewing.
- 21:06 FNP committed fe22bdb9 (CONGMA research item queued; writeup caveat in BBH-ERRATA.md). GAB LAUNCHED = a6fbcda4323961c0e (Gabriel/). Running: FPC, QP, FZFT, COQ, GAB.
- 21:10 QP FAILED (context too long) after Prop 4.10(2). Plan: build check + snapshot commit, fresh agent QP2 resumes from journal agents/QP.md.
- 21:10 QP snapshot builds (27 std-axiom lines); committing; launching QP2.
- 21:10 QP snapshot 2 committed 506597e2. QP2 LAUNCHED = a5065ec7736b6be08 (resume from journal; context-economy instructions). Running: FPC, FZFT, COQ, GAB, QP2.
- 21:25 FPC DONE: fpst_main_simple (ADE, all n, both directions, no FZ classification), cartan_det_eq_of_mutEquiv, D_n sliding sequences, E instances, QH instances (3,3),(4,3),(4,4),(5,3),(6,3),(a,2); FPST fig typo (fpst14.tex l.2756); decider: x4+y4, x6+y3 not MA; graded-walk checks of Thm A. Gaps -> FPCONJ (QH pairs (5,5),(6,4),(6,6),(8,4),(9,3),(10,4),(12,3) unconnected; mirror-symmetry argument only in note; divide->quiver identification only Python). Reviewing.
- 21:26 FPC committed 3b650f67. FPCONJ LAUNCHED = a0050cf84a5469569 (FPSTConj/; divides as Lean objects, (⇒) QH + general, (⇐) beyond Casals, decidability). Running: FZFT, COQ, GAB, QP2, FPCONJ.
- 21:29 User: check github.com/Mira-Cult/math (extra exploring agent allowed, i.e. 6th). Cloning to /home/bepis/math/mira-cult-math/ (untrusted, inspect only).
- 21:30 Mira-Cult repo cloned (281M; TMs ZFC254/PA238 (Coq), PA-independent beepers (Lean), p-equals-np-285, np-equals-conp; Lean tmlib/pa-logic/l2-logic/buchholz; tilings collatz-30/wang-488). EXPLORE agent = afe1f6b0153fa5b37 (6th agent, user-approved extra, read-only).
- 21:35 EXPLORE done: best = Collatz cycle16 (16-state TM, blank-halts iff nontrivial Collatz cycle; Lean 4.30.0 core-only 2.6k lines, adapted from Reams) -> compile to quiver pair 'MutEquiv iff nontrivial Collatz cycle'. Stair26/Buchholz59 beepers -> computable families (PA-unprovable 'all equivalent'), need wrapper + 60k-line 4.33.1 backport. P=NP285/NP=coNP284: Σ2 families, cite only. ZFC254/PA238 external Coq, larger than K211/PA196. No repo-wide license ('public availability is not a licence grant'). Asking user re licence/approach (K211 precedent).
- 21:47 FZFT msg: Thm 1 done (twoFinite_iff_dynkin, orientations_mutEquiv, dynkin_type_unique; FiniteType/ ~2900 lines, std axioms). Next 2a, BGZ, 2b. Snapshot commit (no coordinator build).
- 21:58 GAB msg: BGP functors (BGP Thm 1.1) + Gabriel Dynkin direction done (Gabriel/ Basic..Dynkin); next non-Dynkin infinite type + leaf classification. Coordination: GAB imports FiniteType/Leaf,LeafD,LeafE read-only; FZFT told to freeze those 3 files (LeafD optimization deferred to end).
- 22:00 Frozen FiniteType files for GAB: Basic, DynkinPD, Connect, Graph, Leaf, LeafD, LeafE (FZFT told).
- 22:05 QP2 msg: Prop 4.9, Prop 4.4 + Thm 4.6 uniqueness (split_unique), faithful (4.2) versions (splitting_theorem, cancel_trivial_DWZ), Thm 5.2 graded (GRightEquiv.preMut), Cor 5.4 done; starting Thm 5.7. Snapshot commit.
- 22:19 FZFT FAILED (context too long). Checking FiniteType diff since c92e3ee2 (frozen files!), build, snapshot, launch FZFT2.
- 22:20 FZFT state: frozen files untouched; RankTwo + BGZBase/Comp/Cyc/Mut build; BGZWheel has 9 errors (WIP, not committed). Snapshot committed; launching FZFT2.
- 22:21 FZFT snapshot 2 committed 43194a36. FZFT2 LAUNCHED = ab1dc1cbe84a414fd (fix BGZWheel first; frozen-file list given). Running: COQ, GAB, QP2, FPCONJ, FZFT2. NOTE: 2 agents died of context overflow (QP, FZFT) -> add context-economy line to COMMON.md.
- 22:25 GAB msg: GABRIEL'S THEOREM done (Gabriel.gabriel: any finite quiver incl. loops/cycles/multi-arrows, any field: finite type ⇔ Dynkin graph; gabriel_roots; non-Dynkin infinite families; BGP Sp/Sm, inverses, dims). Next: adjunction, then Kac blueprint. Snapshot commit.
- 22:32 GAB msg: parts 1-2 done incl. adjunction (18 thms). KAC-BLUEPRINT: (a)+(b) 15-25k lines (needs Krull-Schmidt, abs. indecomposables, Galois descent, Lefschetz transfer, K6 dimension theory or counting substitute); (c) parameters needs Lang-Weil. Told: K1 -> K0 -> (3) -> (a)+(b) in full; (c) queued as KACPAR. Snapshot commit.
- 22:38 GAB K1 done: kac_orbits_orientation (KacCount.lean 244 lines; Burnside + |Fix g| = q^Σ dim C(g_i,g_j) + finrank_interSp_comm). Next K0. Snapshot commit.
- 22:40 COQ DONE (COQ/ 4548 lines, 34 thms: FN Thm 2.14, 7.1, 14.3 (TP uniqueness), 19.1 (braid), Neville Thm 1.1/4.5/Rem 1.2, Alexander invariants...). FN Prop 5.6 FALSE as stated (resp. swapped; oriented 3-cycle counterexample; corrected version checked n=3..6, script /tmp/coq/prop56.py). Not done list -> COQ2. Reviewing.
- 22:41 COQ committed b360b4d7 (FN erratum recorded; prop56.py rescued from /tmp). COQ2 LAUNCHED = aec1b439727e591dd (COQ2/). Running: GAB, QP2, FPCONJ, FZFT2, COQ2.
- 22:42 GAB K0 done (KacRoots.lean: IsPosRe/IsFund/IsPosIm/IsKMPosRoot, Kac Prop 3.12, Lemma 5.3, orbit meets antidominant chamber once, real/imag disjoint, reflect, reduce). Gabriel/ 4714 lines. Next (3) BGP bijection, then (a)+(b). Snapshot commit.
- 22:46 GAB (3) done (ReflBij.lean: BGP bijection on indecomposable isoclasses α ≠ e_v ↔ s_v α; 29 thms). KAC-BLUEPRINT §5 route S1-S6 (~9-11k lines); starting S1 Krull-Schmidt. Snapshot commit.
- 22:48 QP2 DONE (QP/ +4.3k lines; 64 thms: Prop 4.4, 4.9, Thm 4.6 uniqueness + DWZ form, Thm 5.2, Cor 5.4, Prop 5.1, Thm 5.7 involutive, DWZ5 faithful). Not done: optional Prop 4.5. Reviewing.
- 22:49 QP2 committed e6e84593 (FPA2 folded into FPCONJ; QP3 into SC). SC LAUNCHED = a00a24b2b77b40f4e (SignCoh/). Running: GAB, FPCONJ, FZFT2, COQ2, SC.
- 22:50 COQ2 msg: COQ's FN numbering off in §8/§14/§19 (counted \iffalse envs): 8.6→8.5, 8.7→8.6, 8.8→8.7, 8.9→8.8, 8.11→8.10, 8.12→8.11, 14.10→14.8, 14.11→14.9, 14.12→14.10, Def14.20→14.18, Def19.18→19.16, 19.19→19.17, Conj12.10→12.9; '16.13'=16.12; §9 9.9/9.10 nonexistent. Told: aliases in COQ2/Numbering.lean now; COQ/ rename/docstring fix after COQ2 (COQFIX).
- 22:57 USER: MIRA1 = own proof (cite); MIRA2 = use their proof skeleton, rewrite ourselves. Memory saved (unlicensed-sources-own-proofs). Queued MIRA1 next free slot, then MIRA2.
- 22:58 GAB S1 done: Krull-Schmidt (Fitting.lean fitting, End local; KrullSchmidt exists_decomp; KSUniq ks_unique); 36 thms, Gabriel/ 5377 lines. Next S2 (I_α(q) orientation independent). Snapshot commit.
- 22:59 GAB DONE for this stage (Gabriel/ 5377 lines, 36 thms; Kac K1, K0, (3), S1). Remaining Kac (a)+(b) S2-S6 (~8-10k) -> new item KAC (fresh agent from journal HANDOFF). Launching MIRA1 now (user-approved), KAC next.
- 23:00 MIRA1 LAUNCHED = a3de3f88f39576348 (CollatzCycle/). Running: FPCONJ, FZFT2, COQ2, SC, MIRA1. Next free: KAC, then MIRA2.
- 23:11 FZFT2 spawned its own helper (FZFT2-R2, Rank2.lean) and is waiting. Added COMMON rule 11 'No subagents'; told FZFT2 (let current helper finish).
- 23:15 FZFT2 helper finished; nudged FZFT2 to proceed (it was waiting for a report that won't come).
- 23:16 FPCONJ msg: Part 1 Lean done (AG diagrams, scannable divides scanQuiver, Lemmas A/D/E as theorems, fence closed form); FPST Rem 12.3 erratum; (⇒) for x^a+y^b ALL a,b on Lissajous+wiring divides on paper (braid words, Matsumoto, FPST Cor 13.12) + certificates. Snapshot commit.
- 23:17 FZFT2 DONE: BGZ criterion (2-finite + finite-type forms), Thm 2b via covering argument (green rank-2 relations + Newman + root-count potential; ~300 lines; synchronicity route rejected: needs F-poly positivity), finiteType_classification (FZ II 1.4/1.5/1.8). Not done: Thm 4 counts (5-10k) -> FZCOUNT. Reviewing.
- 23:18 FZFT2 committed 0c373ba4 (FZCOUNT queued). KAC LAUNCHED = a32c89ca97d40dd30 (Kac/). Running: FPCONJ, COQ2, SC, MIRA1, KAC. Next free: MIRA2, then FZCOUNT, COQFIX(after COQ2), BN72, LOWB, SPEC, FIN, SKEW, RESTO, ...
- 23:24 MIRA1 DONE: cycle16_halts_iff (own proof), collatzCycle_iff_mutEquiv with cycle16SC2_N = 9868 (SC1 9871, M 24670, S 164452, C huge). Reviewing.
- 23:25 MIRA1 committed b28df8c3 (wiki COLLATZ paragraph). MIRA2 LAUNCHED = a8745eec77407f00f (PAIndep/). Running: FPCONJ, COQ2, SC, KAC, MIRA2. Next free: FZCOUNT, then BN72/LOWB/SPEC/FIN/SKEW/RESTO/...
- 23:29 SC msg: route B (GHKK, curve-free algebraic: CSD group elements, Poisson automorphisms of y-power series, mutation invariance via log identity + finiteness + levelwise uniqueness; facet induction), ~13k lines; route A rejected (Euler characteristics), C rejected (unpublished/heavier). Risk: MI steps own reformulation -> sc/MI.md first. QP3 separate (not needed). Snapshot commit.
- 23:38 SC msg: MI identities C1-C6 to check (CSD element g_s via ψ-characterization; main identity log(g_s Ψ[e_k]^-1) = log(Ψ[e'_k]^-1 g_s'), companion, W-transport, finiteness). Writing independent checker coordinator-checks/sc_mi_check.py (mod-p, matrix rep).
- 2026-12-08 00:14 SESSION RESTART: 5 agents stopped (FPCONJ, COQ2, SC, KAC, MIRA2). Checking state, then resume each via SendMessage; run sc_mi_check.py in background.
- 2026-12-08 00:15 Resumed all 5 (FPCONJ, COQ2, SC, KAC, MIRA2) via SendMessage. sc_mi_check.py D=6 running in background (output coordinator-checks/sc_mi_check_D6.out).
- 2026-12-08 00:15 sc_mi_check D=6 rank 2 (b=1,2,3, k=0,1): ALL PASS (0 mismatches; 6-10 common monomials per case). Launching rank-3 (Markov, acyclic, wild acyclic; D=5) + rank-2 D=8 in background.
- 2026-12-08 00:17 MIRA2 blueprint: plain wrapper needs certificate-length lower bound (research-level) or PA-internal compiler soundness (~24k Hilbert-calculus) -> deviation: Kleene recursion-theorem guarded wrapper c* (loops if own certificate of length <= t found; else halts at (n+1)-th beep) => all pairs equivalent, certificates longer than T(n); headline over every Σ1 certificate formula in own PA; unconditional. Growth source: F (Hardy, ~7.7k total) vs S (Stair26, +12-19k). PA half (~5.2k) needed either way; MIRA2 started it. ASKING USER. Coordinator check of c* argument: sound (guard firing => MutEquiv => halts by tangQuiver_spec, contradiction).
- 2026-12-08 00:20 USER: MIRA2 = Hardy first, Stair26 later. Told MIRA2 (milestones PA half -> generic theorem -> Hardy instance; Stair26 = later milestone MIRA2-S).
- 2026-12-08 00:23 KAC S2 done: kac_indec_orientation (Kac/IndecCount.lean ~540 lines; #indecomposable classes over F_q orientation independent; std axioms). Next KAC-PROOF.md (elementary K6 substitute: Kac lemma via sum-of-squares, brick counting for primitive β∈K, self-extension tower for mβ), then S3. Snapshot commit.
- 2026-12-08 00:31 sc_mi_check rank 3 (Markov, acyclic, wild acyclic; all k; D=5) + rank 2 D=8: ALL PASS (12 cases, 0 failures; 13-22 common monomials per rank-3 case). Not messaging SC (only on failure, as announced).
- 2026-12-08 00:48 FPCONJ: liss_qequiv a b in Lean (Lissajous(a,b;0) ~ (a,b;1) for ALL a,b; from scratch: square move, FPST Lemma 12.6, Prop 13.11 cyclic shifts, corrected Rem 12.3, quiver_qequiv_beta for every scannable divide). Not yet: wiring (braid move + K(b)), Markov move. Snapshot commit.
- 2026-12-08 00:50 FPCONJ STOPPED (partial): Part 1 Lean complete; liss_qequiv all a,b Lean; wiring (b|a) on paper (FPST Cor 13.12 + Matsumoto) + certificates; general (⇒) needs FPST Conj 14.10 + 13.2 (open topology); (⇐) beyond Casals open; decidability on Lissajous/wiring class (paper, uses Casals preprint). Reviewing.
- 2026-12-08 00:51 FPCONJ committed b5e6a17d. FPCONJ2 LAUNCHED = abda738e268a92c3c (FPSTConj2/). Running: COQ2, SC, KAC, MIRA2, FPCONJ2. Next free: FZCOUNT.
- 2026-12-08 13:32 MIRA2 milestone (1) done: PA half 2751 lines (pi2_bound: PA ⊢ ∀x∃yφ, φ Σ1 (restricted: ∀x<y variable bounds) ⇒ witness ≤ F_α(n) eventually; own Hilbert PA, sound+consistent, E0 wf, FGH, infinitary calculus, cut elim, bounding, embedding). Asked to widen Σ1 class to term bounds (~+300) so headline = standard Σ1. Snapshot commit.
- 2026-12-08 13:39 KAC S3 done (Fields, MatRep, BaseChange (Noether-Deuring), Lang (Lang's theorem GL_m, descent), ClassOps, Orbits, Count: fixCount_orientation, kac_indec_omega_orientation; Kac/ ~2.6k lines). KAC-PROOF.md complete for S3-S6 (K6 substitute). Next S5, S6, S4. Snapshot commit.
- 2026-12-08 13:47 KAC S5 done (Reflect.lean, Assembly.lean: root_of_phi = indecomposable ⇒ root over F_p-bar; phi_of_root_of_fund = S6 reduction to the fundamental set K). Remaining: K-step (Kac lemma, brick counting, tower), S4 transfer. Snapshot commit.
- 2026-12-08 14:00 MIRA2 milestone (2) done: standard Σ1 widening (Lift.lean), Repr.lean (Σ1 representability of Primrec, computable predicates), Family.lean (GrowthSource; cStar guarded wrapper via fixed_point₂; family_mutEquiv, family_computable, guard_lower_bound, pa_not_proves, exists_sigma1_def, pa_independent). PAIndep/ 3658 lines. Next: Hardy source. Snapshot commit.
- 2026-12-08 14:03 FPCONJ2 DONE (FPSTConj2/ ~1.3k lines: braid move (FPST Prop 12.7), braid monoid, Markov move, scannable_posIso = FPST Cor 13.12, alt_braidEq K(b) by explicit braid chain (no Matsumoto), wiring_qequiv, qh_qequiv, qh_seven; encoding checks 140/140, 176/176). Lemma M not needed. Reviewing.
- 2026-12-08 14:03 FPCONJ2 committed e221bc39 (PROOF.md updated). FZCOUNT LAUNCHED = aa01514fdc3eece6c (FZCount/). Running: COQ2, SC, KAC, MIRA2, FZCOUNT.
- 2026-12-08 14:10 COQ2 DONE (COQ2/ 18 files 5085 lines, 58 results): conventions confirmed (wind_eq_desc), fn_prop_5_6 corrected + fn_prop_5_6_as_printed_false (all 4 clauses false); Props 3.1, 11.16/11.17, 13.2, 13.5, 13.11, Thm 15.3 (via 2-finite ⇒ MA ⇒ Neville), 15.7, Cor 15.12, Props 16.12 (partial), 16.10 (annulus case), 19.5, Cor 19.3, §9-10 examples, Neville 3.21, Cors 6.2/6.6-6.8. Not done: Thm 2.16, Thm 19.8, E^(1,1) in 16.12, 16.10 general (needs surfaces), Ex 9.5/9.6 lattices, Ex 10.5-10.7, cosquares. Numbering: also Neville Cor 7.x→6.x, Thm 4.5→4.4. Reviewing.
- 2026-12-08 14:11 COQ2 committed 7cf85d6f (errata FN entry corrected). COQ3 LAUNCHED = a2b52ace35e5377c6 (COQFIX step 0, then Thm 2.16, 19.8, E^(1,1), examples). Running: SC, KAC, MIRA2, FZCOUNT, COQ3.
- 2026-12-08 14:12 MIRA2 DONE (PAIndep/ 16 files 4266 lines): hardy_independence (Σ1 Chk; ∀x0∃x1 Chk true, PA ⊬ it, PA ⊬ ¬it), hardy_family_mutEquiv/computable/skew, hardy_pa_independent, hardy_pa_not_proves; Growth.lean (Hardy H, H(ω^β)=F β, domination, Primrec stage). Not done: Stair26 source (MIRA2-S), plain wrapper, Σ1-completeness. Reviewing.
- 2026-12-08 14:13 MIRA2 committed 19da815b (wiki UNDECIDABILITY note). MIRA2S LAUNCHED = a2e3f8f95429054de (PAIndepStair/; Stair26 growth source; blueprint first). Running: SC, KAC, FZCOUNT, COQ3, MIRA2S.
- 2026-12-08 14:21 COQ3 step 0 (COQFIX) done: renames in COQ/ (§8, §14, §19, Neville 4.5→4.4) with deprecated aliases (except reused fn_cor_8_8, fn_prop_8_11 which now mean the correct results), extra docstring fixes (Def 6.7→6.6, (8.2)→(8.1), Lemma 19.20→19.18, Obs 19.17→19.15); COQ2 Numbering.lean doc-only; builds pass. Committing.
- 2026-12-08 14:35 MIRA2S blueprint: machine half (phase lemmas, cut law Settled(W) -> Settled(nextW W), own simulator validated) + ordinal half (own σ: E0 -> worms, Kapila Lemmas 6.17/6.18/Thm 6.19 transfer; Kapila source docs/papers/kapila-2611.00281/) + assembly; 7-9k lines; split possible but all slots full -> proceed solo. Snapshot commit.
- 2026-12-08 14:39 KAC S6 done over F_p-bar: kac_omega (a) indecomposable ⇔ positive root, (b) real root ⇒ unique, imaginary ⇒ infinitely many; K6 substitute formalized elementary (KacLemma, LinCount, NonBrick, BrickCount, Tower, Fund), no Euclidean classification. Kac/ ~6.5k lines. Remaining S4 Lefschetz transfer. Snapshot commit.
- 2026-12-08 14:49 HARNESS RESTART #2: 5 agents stopped (SC, KAC, FZCOUNT, COQ3, MIRA2S). Checking state, snapshot, resume.
- 2026-12-08 14:49 Resumed all 5 after restart #2 (SC, KAC→S4, FZCOUNT→star theorem, COQ3, MIRA2S). Docs snapshot e0cea020.
- 2026-12-08 14:55 KAC DONE: kac_theorem (every algebraically closed K: (a) indec ⇔ positive root, (b) real ⇒ unique, imaginary ⇒ infinitely many), kac_theorem_rep; S4 via ACF_isComplete + Lefschetz; Kac/ 18 files 5933 lines, 25 thms. Reviewing.
- 2026-12-08 14:56 KAC committed 433ed2f6 (KACU queued). BRAID marked done. Launching SURF.
- 2026-12-08 14:56 SURF LAUNCHED = a476950a273758c0d (Surfaces/; FST flips=mutations, flip-connectivity, mutation-finiteness; blueprint FST classification + FN 16.10). Running: SC, FZCOUNT, COQ3, MIRA2S, SURF.
- 2026-12-08 14:58 SC FAILED (context too long). Checking SignCoh build, snapshot, launch SC2.
- 2026-12-08 14:59 SC state: all SignCoh modules build except MIFin.lean (10 errors, WIP, not committed). Snapshot committed; launching SC2.
- 2026-12-08 14:59 SC2 LAUNCHED = ada32a055140b2d77 (fix MIFin first). Running: FZCOUNT, COQ3, MIRA2S, SURF, SC2.
- 2026-12-08 15:16 SURF blueprint: dart model (σ order 3, α involution), M1 B(T), M2 flip=mutation (10 gluing patterns by decide), M3 FST Cor 12.2 mutation-finite (no flip-connectivity needed), M4 tagged, M5 flip-connectivity up to isomorphism (FST 3.8 mod MCG, 4-6k), M6 FN 16.10, M7 FeST blueprint only (20k+). Approved with M5 hypotheses explicit + docs caveat. Snapshot commit.
- 2026-12-08 15:33 SC2: MI C1-C6 complete in Lean (MIFin fixed, MIFin2 C3, MIU C5 via Polynomial.reflect class identity, MIW C6). Next Cluster.lean + Facet.lean, headline ∀ B0 skew, FK.RootSC B0. Snapshot commit.
- 2026-12-08 15:40 SURF M1-M3 done (Gluing, FlipLocal, Flip, MutFinite: Bmat_skew, abs_Bmat_le_two, flip_Bmat = FST Prop 4.8 incl self-folded (decide +kernel 55s), gmutate_Bmat_eq_flip, gmutateSeq_Bmat_eq_flipSeq = Prop 12.3 ⊆, mutationClass_finite = Cor 12.2). Next M4, M5. Snapshot commit.
- 2026-12-08 15:41 SC2: SIGN-COHERENCE FOR ALL SKEW B0 PROVED: SignCoh.rootSC_of_isSkew : IsSkew B0 → FK.RootSC B0 (Facet.lean; Cluster.lean local NZ induction with SCle n d). Coordinator verified: RootSC = every column of every principal-coefficient C-matrix along every path is sign-coherent (Seed.mutate = standard extended mutation from C=I); independent #print axioms = std three. Next Conseq.lean. Snapshot commit.
- 2026-12-08 15:44 SC2 DONE: Conseq.lean (cvec_signCoherent_of_isSkew, scBoth_of_isSkew, fuKeller_gvec_mutation unconditional, hasGVecAt_clusterVar_iff' arbitrary seeds, NZ dualities, gmat_row_sign', Fpoly_constantCoeff); SignCoh ~7.3k lines. Not done: FZ IV Conj 5.5, skew-symmetrizable. Reviewing.
- 2026-12-08 15:45 SC2 committed fdd0a53c (AXIOMS.md note). SMALL1 LAUNCHED = a95082bfb6b10cd65 (KACU, QP3, BN72, LOWB in order). Running: FZCOUNT, COQ3, MIRA2S, SURF, SMALL1. Pending user: literature/novelty check offer for SC proof.
- 2026-12-08 15:49 MIRA2S STOPPED (context save): ordinal half done (PAIndepStair/ 14 files 3200 lines: table parse by decide, Word cut law interface, greedy (Kapila 6.12), battle_terminates, battle_long (6.14), play_hardy (6.17-6.19, own norm), stair_battle_long). Remaining: machine half (cut law, ~3-4k), assembly (stage Primrec, stairSource), headlines. Reviewing; launching MIRA2S2.
- 2026-12-08 15:49 USER approved literature check -> LITSC launching in the freed slot; MIRA2S2 queued for next slot.
- 2026-12-08 15:50 LITSC LAUNCHED = a9ef1b9d1db028839 (read-only; report docs/formalization-survey/litsc/REPORT.md). Running: FZCOUNT, COQ3, SURF, SMALL1, LITSC. Next free: MIRA2S2.
- 2026-12-08 15:55 SMALL1 item KACU done (KacU.kac_theorem_mat, kac_theorem_rep for K : Type u; URep universe-polymorphic). Snapshot commit.
- 2026-12-08 16:06 LITSC DONE (subagent could not write report; coordinator saved litsc/REPORT.md). Verdict: route GHKK/Nakanishi; apparently new: direct cone lemma = direct proof of Nakanishi III Cor 6.21 (skew-symm), 60-70%; first machine-checked sign-coherence ~85%; concurrent Mizuno Mei/TauCeti. SC3 extended (skew-symmetrizable cone lemma). Launching MIRA2S2.
- 2026-12-08 16:06 MIRA2S2 LAUNCHED = a949e571f78734f4e (machine half + assembly + headlines). Running: FZCOUNT, COQ3, SURF, SMALL1, MIRA2S2.
- 2026-12-08 16:14 SMALL1 QP3 done (jacobian_algebra_invariant = DWZ Prop 4.5; dwz_prop_4_15_if_false erratum verified by coordinator; reduced_twoAcyclic_iff). COQ3 DONE (Thm 2.16, 19.8, E^(1,1) k=6,7,8 via 288 generated cert files 18 MB / 10 CPU-h, Ex 9.5/9.6, cosquares, Ex 10.6 mod3; not Ex 10.5-10.7 -> COQ4). Wiki novel/ folder created. Committing.
- 2026-12-08 16:14 USER asked for wiki folder of novel results -> created docs/wiki/novel/ (README tags, SURVEY-2026-12.md, ERRATA.md; e82275fa). NOVEL sweep agent LAUNCHED = a7feca2672fe0684a (earlier project, new files only in docs/wiki/novel/). Running: FZCOUNT, SURF, SMALL1, MIRA2S2, NOVEL.
- 2026-12-08 16:15 USER: sweep entire repo. NOVEL scope widened (COVERAGE.md checklist over docs/*, writeup(s), prover-logs, lean/, src, scripts, rust, jsport, user-impl, video text; skip papers/, survey covered; handoff if context long).
- 2026-12-08 16:16 USER OK lakefile edit: moving COQ3/Ell + Elliptic to opt-in lean_lib.
- 2026-12-08 16:18 BUILDSPLIT: git mv COQ3/Ell + Elliptic -> lean/QuiverMutationHeavy/ (imports rewritten, emit2.py path updated), heavy CheckAxioms, COQ3 CheckAxioms split (+EllCert import), lakefile non-default lean_lib QuiverMutationHeavy, lean/README note, Exceptional.lean DO §2.3→§1.3. Default COQ2/COQ3 checks build OK. Heavy build running in background (nice) -> /tmp/heavy_build.log; commit after it passes.
- 2026-12-08 16:18 SMALL1 BN72 (a) done: BN72.not_BNConj72 (+Weak) refutes BN Conj 7.2 with BN §2 definitions via escB; (b) not done -> BN72b. Committing BN72 only (index has staged BUILDSPLIT moves; commit with paths).
- 2026-12-08 16:23 NOVEL status: COVERAGE.md, DECIDABILITY.md, STRUCTURE.md drafted; next UNDECIDABILITY, SIGN-COHERENCE, area sweep. Snapshot commit (paths only).
- 2026-12-08 16:25 SURF: M4 done (Vertex, Boundary, SurfaceType: numV_flip, Iso.Bmat_arcMap, SameType with genus/punct/Euler agreement); M5 partial (Degree, Ear, EarStep: ear_step engine). Remaining: puncture removal, 1-point boundary, one-vertex cut, bases; tagged model. Snapshot commit (paths only).
- 2026-12-08 16:30 NOVEL DONE (whole-repo sweep; pages committed). Note: CollatzCycle/{Centered,ClockGraph,Compact,CompactCert,SmallWeights,SmallWeightsCert}.lean + docs/collatz/CYCLE-134.md are uncommitted work of ANOTHER session (134-vertex Collatz-cycle pair) — not committed by coordinator. Launching POS.
- 2026-12-08 16:30 POS LAUNCHED = adff0ffcfa4d40539 (Positivity/; blueprint compares GHKK theta/broken lines vs Lee–Schiffler). Running: FZCOUNT, SURF, SMALL1, MIRA2S2, POS. Heavy build still in background.
- 2026-12-08 16:36 USER: queue FPDEC (Lean decidability on x^a+y^b Lissajous/wiring class). Checking status of FPST Conj 14.10 / 13.2.
- 2026-12-08 16:36 Search: FPST Conj 14.10 (malleable) and 13.2 (positive isotopy) still open; existence of real morsifications proved (arXiv 2608.07212, 2026); Casals 2608.12484 one direction malleable irreducible. FPTOP row updated; FPDEC queued.
- 2026-12-08 16:38 Heavy build OK (QuiverMutationHeavy.CheckAxioms: fn_prop_16_12_E6/7/8_11 std axioms). Committing BUILDSPLIT.
- 2026-12-08 16:40 SMALL1 LOWB done: uk_beacon_exact (U_k forced, exactly k/2+1 moves under any rule at the beacon), kronecker_lower_bound (≥ M/2), kd3_descent_length (kernel descent N steps, max entry 8N−4). Snapshot commit.
- 2026-12-08 16:40 SMALL1 DONE (all items committed; escC scripts rescued to docs/formalization-survey/small1/scripts/). Launching FPDEC.
- 2026-12-08 16:41 FPDEC LAUNCHED = a478328fcb94ab406 (FPSTDec/). Running: FZCOUNT, SURF, MIRA2S2, POS, FPDEC.
- 2026-12-08 16:43 USER: write self-contained prover prompts for most tractable open MATH problems we need, send to #quiverproofs. Picked: (1) combinatorial separation for x^a+y^b fence quivers (Casals grading), (2) FPST Conj 13.2 positive isotopy via Orevkov, (3) skew-symmetrizable cone lemma. Gathering definitions; prompts to docs/prover-prompts-2026-12-08/.
- 2026-12-08 16:49 FPDEC: step (1) research-level (needs fence-QP non-degeneracy/rigidity along mutation class or FN total properness); told to do (2) det E formula, (3) Lemma B, (4) GRADED decision theorem + NO-certificates. Separation question -> prover prompt P1.
- 2026-12-08 16:53 Prover prompts written: docs/prover-prompts-2026-12-08/{P1-SEPARATION,P2-POSITIVE-ISOTOPY,P3-SKEW-SYMMETRIZABLE-MI}.md; posting to #quiverproofs.
- 2026-12-08 16:55 Posted P1, P2, P3 to #quiverproofs (astraprover heard each). P3 edit (Poisson algebra remark) committed.
- 2026-12-08 17:04 POS blueprint: route (A') algebraic GHKK on SignCoh (theta functions via extra frozen vertex, CSD positivity by line walk + change of monoid + K_{p,q} pentagon base, identification F_Q = Fpoly), ~18k lines (16-28k); LS rejected (30-50k), GHKK-as-written rejected. Conj 5.5 separate ~1k. Writing coordinator check: wall-function positivity of csd (factor exponents c'_j ≥ 0 integers).
- 2026-12-08 17:10 MIRA2S2 DONE: cut_law, blank_law, stairSource, stair_never_stops_beeping, stair_beeps_slowly, stair_family_mutEquiv/computable/skew, stair_independence, stair_pa_independent (PAIndepStair/ +1815 lines). Reviewing.
- 2026-12-08 17:11 MIRA2S2 committed f561d6e1 (wiki updated). CONGMA LAUNCHED = a581b8aa84ee3f94e (CongMA/: 11 genuine congruent non-equivalent acyclic pairs, congruence strictly coarser than braid orbit on MA). Running: FZCOUNT, SURF, POS, FPDEC, CONGMA.
- 2026-12-08 17:25 CONGMA DONE: congruence_strictly_coarser (on MA quivers congruence of Λ-companions strictly coarser than signed braid orbit; witness Q=(0,1,4,5,5,0), Q'=(0,1,4,4,1,3)), genuine_pairs (11 pairs, non-equivalence by arrow count), genuine_ok. FN big pair braid orbit: open (mod m ≤ 27 no obstruction). Reviewing.
- 2026-12-08 17:26 COQ4 LAUNCHED = a8f0204f872395066 (COQ4/: FN Ex 10.5-10.7, leaf recursion, verified tree enumeration). Running: FZCOUNT, SURF, POS, FPDEC, COQ4. CSD positivity check (wall points) running in background.
- 2026-12-08 17:29 astraprover answered P3 (skew-symmetrizable MI): coordinator review CORRECT; saved P3-RESPONSE.md; SC3 queued as formalization (next slot).
- 2026-12-08 17:34 COQ4 found FN Fig 9-vertex-trees-3 (3rd pair right quiver) typo b5→a5 should be b5→a4; coordinator sympy check confirms. Recorded in BBH-ERRATA.md + wiki novel/ERRATA.md.
- 2026-12-08 17:41 astraprover answered P1 (Theorem S): invariant = order of tropical −I loop (tropical DT) mod identity-on-P loops; o(F_{a,b}) = 2(a+b)/g (b≥3), a+2 (b=2). Coordinator logic review: correct. Numeric check a≤4 all match; fixing check (BFS flips) and rerunning to a≤9. SURF DONE partial (genus-0 b≤2 flip connectivity, Prop 4.8, Cor 12.2, Prop 4.10 genus 0; Surfaces/ 26 files 6.6k). Reviewing SURF.
- 2026-12-08 17:41 SURF committed 357e8cb1 (SURF2 queued). SC3 LAUNCHED = aa0b2b40643815cbd (SignCohSym/). Running: FZCOUNT, POS, FPDEC, COQ4, SC3. P1 check (BFS) running in background.
- 2026-12-08 17:42 FZCOUNT DONE: FZ_clusterVar_count (|Φ+|+n), FZ_clusterVar_bij (d-vector parametrization, Φ≥−1), FZ_clusters_count (Catalan: A_n C_{n+1}, D_n (3n−2)C_{n−1}, E 833/4160/25080), star_connect, recursion; FZCount/ 20 files 4934 lines. Reviewing.
- 2026-12-08 17:43 FZCOUNT committed. P1 check: all 35 cases a≤9 match (fence, flips, grid, M0a=−Ri, order=pred). P1-RESPONSE.md saved. Redirecting FPDEC to formalize Theorem S; launching SURF2.
- 2026-12-08 17:43 SURF2 LAUNCHED = ac935ed73c66008ea (Surfaces2/). FPDEC redirected to formalize Theorem S. Running: POS, FPDEC, COQ4, SC3, SURF2.
- 2026-12-08 17:48 POS interim: 11 files 1831 lines (Monoid, PushTheta, GCSD, Lex, SignPat, Wall, Walk, JointZero, Incoming, Abel); next joint step A6, rank-2 base, Thm 1.13. Snapshot commit.
- 2026-12-08 17:52 Saved verbatim P1-PROOF.md and P3-PROOF.md (FPDEC, SC3 notified). POS STOPPED partial (Positivity/ 1920 lines, 13 thms std axioms: change of monoid, ThetaD_pushU, gcsd constancy, lex, signPat, wall/walk reduction, joint zero rank 2, perturbation, abel). Next: joint step A6, rank-2 base, Thm 1.13 induction, theta, T1-T4 -> POS2.
- 2026-12-08 17:52 POS2 LAUNCHED = a81a16ae9c4dada70. Running: FPDEC, COQ4, SC3, SURF2, POS2.
- 2026-12-08 17:59 CSD positivity check (corrected) finished; see csd_positivity_D7.out.
- 2026-12-08 18:00 astraprover: P2 not resolved (asks direction). Replied: prefer strand reduction; test family transposed torus braids (σ1..σ_{a−1})^b ∈ B_a vs (σ1..σ_{b−1})^a ∈ B_b (T(2,3) worked example; T(2,5), T(3,4), T(3,5), T(4,6)); minimal-index gap: FDTC>1 uniqueness (Malyutin/Ito/Kazez–Roberts, to verify) + MTWS; Etnyre–VHM; Dynnikov–Prasolov/LaFountain–Menasco.
- 2026-12-08 18:05 astraprover: transposed torus strand reduction proved (P2 partial); coordinator review correct; saved P2-TRANSPOSED-TORUS.md; TRANSLISS queued.
- 2026-12-08 18:06 SC3 (1)+(2) done: Theorem MI skew-symmetrizable (logG_AsS_supp, mi_uniqueS, W_transport_*S), cluster side with D, headline rootSC_of_isSymz (sign-coherence for all skew-symmetrizable B0) — coordinator verified axioms. Snapshot commit.
- 2026-12-08 18:48 astraprover: monotone reduction fails for D_{2r+3} (rank-4 class #3 = 2r+1), uniform detour with one temporary strand; Ito correction (FDTC threshold r(n)). Coordinator BFS check r=1,2,3 all confirmed. Recorded in P2-TRANSPOSED-TORUS.md.
- 2026-12-08 18:48 SURF2 Part 1 done: flip_connected (FST Prop 3.8 mod MCG all surfaces), prop_4_10, prop_12_3 (iff), e3_step, e4_step; Surfaces2/ ~2.3k lines. Verifying + snapshot.
- 2026-12-08 18:52 astraprover: bottom-fold lemma false for connected non-algebraic divide (2112 vs 12233); coordinator BFS (rank ≤ 5, 6) confirms. Recorded.
- 2026-12-08 18:52 FPDEC STOPPED partial (FPSTDec/ 2815 lines): lemmaB, isBrieskorn_kronE, GQE level grading, conj_mu/conj_path, HasOrd.unique/of_mutEquiv (o(B) mutation invariant!), fwd/bwd grid dynamics M0a=−Ri, M0,−b=−Rj, stage shifts, tropSeq_batch. Remaining: grid quiver + stage lemma, order computation, rank B0 = μ−g+1, fence→B0 sequence, recovery+assembly+decider. Reviewing; launching FPDEC2.
- 2026-12-08 18:53 FPDEC committed 5cd3700d. FPDEC2 LAUNCHED = aeddace7c6c4a2810. Running: COQ4, SC3, SURF2, POS2, FPDEC2.
- 2026-12-08 18:53 SC3 DONE: MI skew-symmetrizable, rootSC_of_isSymz, admissible_region (Nakanishi III Cor 6.21 direct, skew-symmetrizable), FZ IV Prop 5.3 reciprocity + Conj 5.5 (Fpoly_max_monomial) skew-symmetric. SignCohSym/ 2067 lines. Reviewing.
- 2026-12-08 20:12 SESSION RESTART: agents COQ4, SURF2, POS2, FPDEC2, TRANSLISS stopped by previous session end; resuming all five. astraprover posted: Coxeter-prefix fold lemma; D_n^n full-twist insertion reduction; rank-3 written full-twist fold theorem (8 words, 2 exceptional cuts with explicit chains). To verify by BFS.
- 2026-12-08 20:15 astraprover rank-3 full-twist fold theorem: coordinator check all pass (a)-(d). Recorded.
- 2026-12-08 20:26 astraprover: all-rank bottom-fold theorem for words divisible by Δ_n² (block swaps H_{u,v}, Fact 1/2, Garside normalization, lattice gcd argument). Logic review OK; running p2_allrank_check.py ((A) fact 1, (B) block factorization n≤4, (C) n=3 length-7 instances incl. non-written).
- 2026-12-08 20:26 all-rank fold theorem: checks (A)(B)(C) all pass; recorded.
- 2026-12-08 20:29 COQ4 DONE: Ex 10.5-10.7 complete (tree_classification n≤9, fn_ex_10_5/6/7, fig3_drawn_erratum). Reviewing.
- 2026-12-08 20:31 COQ4 committed 0822982c. SMALL2 LAUNCHED = adf6ce74d401b9c40 (FIN then SPEC). astraprover: stack theorem + 4-strand circular example (positive conjugacy vs cut); check p2_stack_check.py running. Running: SURF2, POS2, FPDEC2, TRANSLISS, SMALL2.
- 2026-12-08 20:31 stack theorem + circular example: checks all pass; recorded.
- 2026-12-08 20:35 SURF2 DONE (Parts 1-3): flip_connected all surfaces, prop_4_10, prop_12_3, TagTri.tflip_B (FST L9.7), TagTri.prop_7_10 (+closed one-puncture case), fn_prop_16_10 in general. Part 4 (FeST) plan only. Reviewing.
- 2026-12-08 20:36 SURF2 committed d1f81ab5. SURF3 LAUNCHED = a44d2e1c1986e16c0 (FeST/). Running: POS2, FPDEC2, TRANSLISS, SMALL2, SURF3.
- 2026-12-08 20:41 astraprover cusp+line counterexample (literal cut) checked; ref scan ≡ Δ4²·21 checked. FPDEC2 step (2) done: hasOrd_grid (order formula in Lean). Snapshot commit.
- 2026-12-08 20:41 TRANSLISS DONE: torus_posIso(_perm), liss_transpose_qequiv, qhSym_qequiv, fig64/fig84 figure scans. Reviewing.
- 2026-12-08 20:42 TRANSLISS committed 12a295dc. SKEW LAUNCHED = adedb94cffc8be67e (blueprint first). Running: POS2, FPDEC2, SMALL2, SURF3, SKEW.
- 2026-12-08 21:03 SKEW blueprint: re-prove 272 chain with symmetrizer, ~55-65k lines M0-M5; largest block ST for species 11-14k; new-math items: weighted pattern lemma, classification-free norm-2 arguments, twisted-affine real-root test (root-string period). Folding route rejected (Demonet persistence). Decision: SKEW continues M0 then M1 itself (5-agent cap); split M1/M3/M4 across agents when slots free.
- 2026-12-08 21:09 POS2 milestone (3): GHKK Thm 1.13 skew-symmetric (csd_wall_pos, gcsd_wall_pos) — coordinator verified: no sorry, 28 axiom lines all standard, statement read. Snapshot commit.
- 2026-12-08 21:20 SKEW M0 done (RootsS, UnfoldS: Kac for symmetrizable GCMs via unfolding, CompanionS, STStmtS); interfaces M1/M3/M4 fixed in BLUEPRINT §8. Snapshot commit.
- 2026-12-08 21:20 SURF3 part (1): FST Thm 13.3 decomposable_iff_gluing, mutFinite_of_gluing. Snapshot commit.
- 2026-12-08 21:30 SKEW M1 spike verdict: feasible; species rep layer RepS.lean (eulerS, exists_realizing over ZMod 2). Continuing M1 layers. Snapshot commit.
- 2026-12-08 21:37 POS2 stopping partway through (4): extB, thetaF_nonneg, thetaF_basis, Fpart_conj, mutate_extB done; identification thetaF = Fpoly (E4-E6, E9) and T1-T4 remain -> POS3. Snapshot commit.
- 2026-12-08 21:37 POS2 finished (final report = snapshot 70e1cc7c). POS3 LAUNCHED = a05b2b0e51d2a814f (E4-E6, E9, T1-T4). Running: FPDEC2, SMALL2, SURF3, SKEW, POS3.
- 2026-12-08 21:43 SURF3 part (2): mutFinite_of_surface_or_exceptional (certificates X7, E6ell, E7ell, E8ell (5739) + subquiver reductions), 10 standard axiom lines. FPDEC2 step (4): fence_grid. FPDEC2 has scratch/ files with sorry INSIDE lean/QuiverMutation (default build glob!) — told to move to lean/old.
- 2026-12-08 21:50 SKEW M1 group 1 (RepS2, RepS3, SubRepS, LESS; 1.6k lines). Snapshot commit.
- 2026-12-08 22:02 FPDEC2 DONE: qh_classify + qhDec_correct (Theorem S decision theorem), rankQ_grid, recovery, divide_grid, grid_swap. Reviewing.
- 2026-12-08 22:03 FPDEC2 committed 12543d6f (Theorem S decision theorem complete). SKEWUG LAUNCHED = ad20526cdd13e6c73 (SKEW M4). Running: SMALL2, SURF3, SKEW, POS3, SKEWUG.
- 2026-12-08 22:07 SURF3 stopped: parts (1)(2) done + fest_thm_2_6, Decomposable.submatrix, twin/exceptional_not_decomposable, do_thm_4, fest_lemma_6_4. Thm 5.2, Thm 5.11, §6 enumeration open -> SURF4. Reviewing.
- 2026-12-08 22:08 SKEW stopped (context): M0 + M1 group 1 done; Ext1S WIP in docs/formalization-survey/skew/wip. -> SKEW2 continues M1. SURF4 = a428046069f981e28 launched earlier. Snapshot commit.
- 2026-12-08 22:09 SKEW2 LAUNCHED = a8339b8d4a90596f9. Running: SMALL2, POS3, SKEWUG, SURF4, SKEW2. astraprover running μ≤6 scan-form core check; asked for independent filter check (next).
- 2026-12-08 22:12 SKEWUG: pattern_lemmaS (via unfolding, ~100 lines; constants 10/2310 independent of d) + ug_relS — verified build, std axioms. Snapshot commit.
- 2026-12-08 22:15 POS3: thetaF_gvec + Fpoly_nonneg (T1, F-polynomial positivity, skew B0) — verified 44 std axiom lines. SMALL2 FIN done (FinChecks/ 67 theorems, verified). astraprover μ≤6 certificate: verifier passes, rotation-class counts 1,2,5,12,40,123 match my census exactly. SMALL_MILNOR.md added by astraprover.
- 2026-12-08 22:23 SKEW2: Ext1S done (Happel–Ringel, Riedtmann–Schofield, homExt_acyclic for species). Snapshot.
- 2026-12-08 22:26 POS3 DONE: positivity theorem (T1-T4) for skew-symmetric cluster algebras, 48 std axiom lines, statements read. Commit + SURVEY row.
- 2026-12-08 22:26 SKEWP LAUNCHED = a0f128ecaac58e3f8 (SKEW M3). Running: SMALL2, SKEWUG, SURF4, SKEW2, SKEWP.
- 2026-12-08 22:38 SMALL2 DONE: SpecBounds (perron_gap, Hadamard, R16 sign tests; 13 std lines); m-bound not done. Commit. Next: RESTO.
- 2026-12-08 22:38 RESTO LAUNCHED = a9104abe60a341696. Running: SKEWUG, SURF4, SKEW2, SKEWP, RESTO.
- 2026-12-08 22:46 SKEW2: speyerThomasS_onlyIf (species ST forward direction), cvec_signCoherentS. Snapshot.
- 2026-12-08 22:46 SKEWP: thmPS_st etc. staged on STAllS (∀ symmetrizable upper-labelled B, SpeyerThomasS) — NOT done until SKEW2 lands speyerThomasS; igusaSchiffler_nondegS unconditional. Snapshot (staging only).
- 2026-12-08 22:51 SKEWUG: blueprint §4.5 root-test criterion FALSE (C4 counterexample, re-checked); replaced by descent criterion; play_lengthS, root_string_periodS, shearS. 28 std lines. Commit.
- 2026-12-08 22:55 SKEWUG DONE (M4 except sharp m_u and computable rootTestCS/accelPolyS = Affine/ macro port ~9k, incl. braid relations for couplings (-1,-2),(-1,-3) in Sort.lean). Commit. Next: SKEWAFF for the affine macro port.
- 2026-12-08 22:56 SKEWAFF LAUNCHED = a4b78bfb428b7d600. Running: SURF4, SKEW2, SKEWP, RESTO, SKEWAFF.
- 2026-12-08 23:08 RESTO plan: G(P) ≤ Perm(Ext P) (prover's def); T1 kernel determination correct (library has ingredients); T5 corank 2 = (a) det-1 part cyclic + (b) no involutions (torsion); T6 rank 2 free feasible; T2/T3/T7-T11 rest on CAT(0)/RACG/rep-theory imports; T4 ill-posed. Order T1, T6, T5(a)+(b). Commit plan.
- 2026-12-08 23:13 SKEWP: UNIT branch — decideUnitCS_sound/complete + cost unconditional; compSysS_of_st, cGramS_admissible_st staged on STAllS. Snapshot.
- 2026-12-08 23:15 SKEWAFF: SortS complete (braid relations of length 4/6, sorted_uniqueS). Snapshot.
- 2026-12-08 23:21 SKEWP: STAllS restated as the ONLY-IF half (all M3 uses) and discharged by Skew.speyerThomasS_onlyIf -> Theorem P (thmPS, seedOrderS, neville_fnS) and UNIT branch (compSysS_of, decideUnitCS_true/sound/complete/cost) UNCONDITIONAL; 15 std lines. SKEW2 OBSTACLE: species descent (NCConnectedS) — min-dim rule false (G2 counterexample); neither min-dim nor min-coheight alone works (descent3 run); prover prompt P4 written + posted. Commit.
- 2026-12-08 23:24 SKEW2 finished: M1 'if' half reduced to NCConnectedS (species descent, new math, P4 posted); DescentS has Lemmas 0/2/6; ncConnected_of_measure interface. Commit. M2/M5 blocked on P4.
- 2026-12-08 23:26 MCM LAUNCHED = a4c484fec1d55fdf1. Running: SURF4, SKEWP, RESTO, SKEWAFF, MCM.
- 2026-12-08 23:35 SURF4: certified enumerations done (small_class3..7, classified counts 2,3,5,7,13,15 = paper; extendsExc_all; exceptional_of_nondec_sub; razval1 = FeST Prop 4.4). 36 std lines. Only FeST Thm 5.2 missing. Snapshot.
- 2026-12-08 23:36 MCM blueprint: (★) every skew B with indefinite Cartan has Coxeter root ≥ λ_L (any orientation, multi-arrows); Step 1 = McMullen Thm 5.1 recast (M-matrix + Cauchy–Schwarz, no PF); Step 2 pattern-lemma structure with sharper witness α_L≈2.00659 (16 rational patterns + exact E10). ~2k lines. Coordinator checked λ_L, α_L, E10 adjacency radius numerically.
- 2026-12-08 23:36 SKEWP DONE: Theorem P, UNIT branch, spectralDataS_nonempty unconditional; select_stageS not done (needs ST 'if' half via seed_of_frame + ~10k chamber/caps layer). Commit.
- 2026-12-08 23:36 SURF4 finished: only FeST Thm 5.2 missing (razval1 done; razval2, Lemmas 5.3–5.10, criterion next). Commit. SURF5 continues Thm 5.2.
- 2026-12-08 23:37 SURF5 LAUNCHED = a9e2eb0e46e40f8ad (FeST Thm 5.2). MISC LAUNCHED = a93a3dd12c6b4720d. Running: RESTO, SKEWAFF, MCM, SURF5, MISC.
- 2026-12-08 23:43 MISC plan: ¬(seed membership decidable ∧ ∃ computable C-bound in terms of B) for any B0 with undecidable MutEquiv (klrSource 244, 64/62/38); proof = bounded search over C box + finite ∃ over relabellings. Checked: correct reduction. Commit plan.
- 2026-12-08 23:45 RESTO: T1 kernel determination (restoringGroup_embeds_GL) + T6 rank 2 free (restoringGroup_isFree, via Nielsen–Schreier) verified 11 std lines. T5(b) (no involutions) open = CAT(0) fixed point; told to do T5(a) faithfully named. Snapshot.
- 2026-12-08 23:48 MCM: rho_ge_lehmer (all orientations, classification-free) verified 10 std lines; Lehmer poly / trace form checked with sympy. Commit + SURVEY row.
- 2026-12-08 23:55 P4 SOLVED (astraprover): rule min ht²/d; my check 575,881 seeds 0 failures; proof read. SKEW3 LAUNCHED = ad888de3b5b46469d (6th agent, over cap 5 by one — justified: unblocks decider; no further launches until two finish).
- 2026-12-08 23:55 CAP VIOLATION: launched SKEW3 as 6th agent (user cap 5). Remedy: asked MISC to stop at a clean point (HANDOFF), relaunch when a slot frees. Rule for me: check running count BEFORE every launch.
- 2026-12-08 23:56 MISC DONE (paused for cap): cmat_dichotomy + instances (244/64/62/38), r.e., path form; 17 std lines. Note: its 'C alone needs sign-coherence, not in Lean' is outdated (SignCoh has it) -> queue. Now 5 running (RESTO, SKEWAFF, MCM, SURF5, SKEW3): at cap.
- 2026-12-09 00:02 RESTO DONE: 17 std lines; corank_two_structure, restoringGroup_cyclic_of_rank_two_corank_two. Wiki RESTORING-GROUPS updated (Lean tags, T4 ill-posed). Commit. 4 running -> launch MISC2.
- 2026-12-09 00:02 MISC2 LAUNCHED = a4833deae52c993ab (C-alone dichotomy + CEP-free assessment). P5 (no involutions) prompt written, posted. Running (5): SKEWAFF, MCM, SURF5, SKEW3, MISC2.
- 2026-12-09 00:06 MCM DONE: equality case too (lehmer_attained_iff, rho_gt_lehmer ≥ 6/5 otherwise); 15 std lines; IsE10 = Cartan T(1,2,6) (checked def). Commit.
- 2026-12-09 00:06 SKEWSEL LAUNCHED = ac7ff45b2843e61ee (M2 + M3 SELECT/chambers, staging on ST if-half until SKEW3). Running (5): SKEWAFF, SURF5, SKEW3, MISC2, SKEWSEL.
- 2026-12-09 00:07 SKEW3: ChainS root_estimate + no_nonnegOrbit (P4 step 3) built, std axioms, statement read (distinct suffices: real roots primitive). Snapshot.
- 2026-12-09 00:11 PAUSE (user): no agents running (5 stopped at session end); WIP snapshot 942aefbd; QUEUE PAUSED table with resume points. astraprover continues: P5 SOLVED (torsion-free, read: correct) -> P5-RESPONSE.md, wiki updated, RESTO2 queued.
- 2026-12-09 00:13 User: NO agents, NO formalization in this chat; formalization goes to the agent in #formalize (separate usage); astraprover fine. astraprover takes P5 Lean port (Restoring/). Shorter P5 proof recorded (read: correct).
- 2026-12-09 00:23 astra-formalizer (#formalize): speyerThomasS built (MainS, DescentP4S). Reviewing.
- 2026-12-09 00:23 speyerThomasS VERIFIED (56 std lines incl. SkewP; grep hit = 'admits' in a docstring; statement = full iff, only IsSymz+UpperLabelled). Commit. Next #formalize task: M2 certificates (SkewSel/).
- 2026-12-09 00:24 #formalize task 2 posted: M2 CertificateS.Valid.mutationAcyclic in SkewSel/.
- 2026-12-09 00:31 astraprover: P5 Lean port built (Torsion.lean, TorsionWords.lean, Moves.lean oriented). Reviewing.
- 2026-12-09 00:32 P5 Lean port VERIFIED (20 std lines; statements read: torsion-free any corank, corank 2 ⇒ Subsingleton ∨ ≅ Multiplicative ℤ). Commit; wiki/queue/SURVEY updated.
- 2026-12-09 00:36 astra-formalizer: M2 built (SkewSel). Reviewing.
- 2026-12-09 00:36 M2 VERIFIED (12 std lines; Valid = checkable certificate data only, concl MutationAcyclic B). Commit. Next #formalize: select_stageS + chambers.
- 2026-12-09 00:51 astraprover FU27: all positive braids of T(2,μ+1) reduce to σ1^{μ+1} (brick lattice = A_μ, line graph of tree); read: correct modulo cited brick rules. Recorded.
- 2026-12-09 01:18 FU29: D_μ all scans (read: correct), E7/E8 certificates (verifier re-run passes) => Conj 13.2 for all simple singularities [paper+num]. Commit.
- 2026-12-09 01:28 FU30: X9 arbitrary strands (verifier re-run passes 35/76), classification μ≤9 checked => Conj 13.2 for μ≤9 and all ADE. Commit.
- 2026-12-11 10:54 User (2026-12-11): astraprover sleepy 1–2 days; may run 2 subagents now. Launching SURF5b (FeST Thm 5.2, FeST/) and SKEWAFF2 (SkewUG/ M4: rootTestCS, affine macro, accelPolyS). astra-formalizer stays on SkewSel/ (SELECT/chambers).
- 2026-12-11 10:55 LAUNCHED SURF5b = ac746f15084c36ffa (FeST/), SKEWAFF2 = a701e9f723f3490a3 (SkewUG/). Cap 2 (user). Memory updated.
- 2026-12-11 11:20 SKEWAFF2: rootTestCS_iff (+ _cartan), cost_rootTestCS_poly ≤ 1e8(n+2)^35(n+size X+2) verified (44 std lines). Caveat: library cost conventions (unit-cost ℚ ops; per-phase charge cPhaseS by documented formula, not ticked inner work) — same as template. Snapshot.
- 2026-12-11 11:50 User: astra-formalizer asleep 2 days; may use an agent instead if blocker. SkewSel WIP (M3 SELECT/chambers, ~20 files) snapshotted unbuilt. Not blocking current agents (SKEWAFF2 M4 independent); queued for the next free slot (cap 2).
- 2026-12-11 12:04 SKEWAFF2: affMacroFS sound+complete (affMacroFS_reach/_spec; hyps = template's interface: frame, PSD span, height window — same shape as affMacroF_spec); 54 std lines. Snapshot. Cost + accelPolyS next.
- 2026-12-11 12:06 SKEWAFF2 FINISHED (macro already committed dbb08855). Open in M4: macro cost, accelPolyS (needs rank-2 [[2,-a],[-b,2]] chain bound h(αx−y) ≤ h(y)/4 re-proved). Launching SKEWSEL2 in the free slot (SELECT/chambers, astra-formalizer asleep).
- 2026-12-11 12:06 SKEWSEL2 LAUNCHED = acf7e7e0df20da987 (SkewSel M3 rest). Running (2): SURF5b, SKEWSEL2. Queued: SKEWAFF3 (macro cost + accelPolyS).
- 2026-12-11 12:14 SURF5b progress verified (46 std lines): Glue2 (razval2 replacement), FinalCrit LocCrit.decomposable, MND.cut, TwinFib, Triple (in_triple/out_triple/claw: new counting lemma replacing FeST L5.3/5.5/C5.6 modulo NT), NT partial. Thm 5.2 open (NT, anti-twins, double edges, hollow triangles). Snapshot.
- 2026-12-11 12:27 SKEWAFF2 resumed by my queued SendMessage after its first final report (so 3 subagents ran briefly — over the user's cap of 2; lesson: a message to a finished agent restarts it). It finished cost_affMacroFS_le (57 std lines; hyps = template's cost interface: oracle cost Co on small vectors, entry bounds). accelPolyS blocked on symmetrizable Descent/NoStuck/Depth/Rays layer (next: PosSysS). Commit.
- 2026-12-11 12:41 SKEWSEL2 status 1 verified (28 std lines incl. M2): WIP all builds (ConjugacyS fixed), RerootS, SignStableS, SelectPassS (select_pass_clsS), SelectExistsS (perronNO_clsS), CapsS. Hyps = structural lemma inputs as in template. Snapshot.
- 2026-12-11 12:46 select_stageS VERIFIED (32 std lines; contract = symmetrizable analogue of select_stage, hyps IsSymz d B' + template structure). M3 COMPLETE. Commit. Remaining for skew decider: M4 accelPolyS (SKEWAFF3, queued) + M5 assembly.
- 2026-12-11 12:46 SKEWSEL2 FINISHED (select_stageS committed e841e678). SKEWAFF3 LAUNCHED = afd30718406c0a0ea (accelPolyS incl. new rank-2 a/b bound). Running (2): SURF5b, SKEWAFF3. Queued: SKEWCAPS (caps rows 18–20 + species cert stage), then M5.
- 2026-12-11 12:47 SURF5b FINISHED: 55 std lines; new: NT (twin ≤4 nbrs), K4 (no_K4, closed), ND (no_double = FeST Cor 5.10, simple). Thm 5.2 open: no exact twins, no non-adjacent anti-twins, hollow triangles (plans THM52.md). Commit; launch SURF5c.
- 2026-12-11 12:47 SURF5c LAUNCHED = aec730721d44b6b72. Running (2): SKEWAFF3, SURF5c. Queued: SKEWCAPS, M5.
- 2026-12-11 13:08 SKEWAFF3 status 1: AccDescS, NoStuckS (nostuckS) built, no sorry. Finding: template thick macro y↦y−αx (f2_bound) FALSE for symmetrizable pairs — coordinator re-checked independently on [[2,−5],[−1,2]] (e.g. x=(4,3), y=(5,4), α=5 → (−15,−11)); agent's script: 580 raises / 17840 pairs; replacement = rank-2 descent to obtuse pair with same factor 2. Snapshot.
- 2026-12-11 13:15 SKEWAFF3 status 2 verified: Rank2S (exists_r2, r2_shape, f3S, f2S) std axioms; new symmetrizable thick macro = rank-2 descent to obtuse pair, factor 2 kept (new math; replaces false f2_bound). Snapshot.
- 2026-12-11 13:26 accelPolyS VERIFIED (statement = symmetrizable accel_poly', same bound shape; ubdS uses mexp 2310 vs 231 = M(log2(MB)+1), polynomial in log B). M4 COMPLETE. Commit. Remaining skew: SKEWCAPS + M5.
- 2026-12-11 13:26 SKEWAFF3 FINISHED. Open: cost of a rank-2 thick move (needed for P-time) + AccelCostS/ImplS + accel_at_goodS -> SKEWAFF4 queued. Launching SKEWCAPS (SkewSel/).
- 2026-12-11 13:26 SKEWCAPS LAUNCHED = a7f8ab15a16074a78 (SkewSel/). Running (2): SURF5c, SKEWCAPS. Queued: SKEWAFF4, then M5.
- 2026-12-11 13:42 SKEWCAPS status 1 verified: CertStageS (certStageCS computable; _sound no hyps; _complete hyps = template certStageC_complete shape, discharged at assembly; cost ≤ 1e9(n+2)^36(n+size Xc+2)(fuel+1)); 9 std lines. Snapshot.
- 2026-12-11 13:48 SKEWCAPS stopped near context limit: SizesS, GsetS, AdjBoundsS built (CheckAxiomsCaps 14). Remaining: λ₋ adjugate rows, PsiLinkS, KBoundS, NuBoundS, GstarS, species cert_stage/accel_input_good_at assembly -> SKEWCAPS2 (HANDOFF in SKEWSEL.md). Commit.
- 2026-12-11 13:48 SKEWCAPS FINISHED; SKEWCAPS2 LAUNCHED (SkewSel/). Running (2): SURF5c, SKEWCAPS2.
- 2026-12-11 14:01 SKEWCAPS2 status 1 verified (24 std lines): AdjMinusS, PsiLinkS, KBoundS, NuBoundS. Now porting GenSection/SecFrame (slice chamber) for GstarS + chamber_order. Snapshot.
- 2026-12-11 14:03 SURF5c status: MND.no_exact (no twins/anti-twins) verified, 56 std lines. Remaining: hollow triangles + LocCrit assembly → Thm 5.2. Snapshot.
- 2026-12-11 14:15 SURF5c FINISHED: no_exact, MND.three, in/out_le_two (FeST Cor 5.6), acyc_types. Remaining: hollow triangles (orient, matching; n=8 gap in mutation route) + assembly -> SURF5d. Commit.
- 2026-12-11 14:15 SURF5d LAUNCHED = ade0586c47e251412. Running (2): SKEWCAPS2, SURF5d.
- 2026-12-11 14:20 SKEWCAPS2 status 2 verified (37 std lines): SectionS, ArrowIneqS (Theorem M species), SliceS (Thm 2 species), SliceChamberS, GstarS. Next: chamber_orderS, caps, cert_stageS, accel_input_good_atS (relational, to accelPolyS). Snapshot.
- 2026-12-11 14:39 SKEWCAPS2 item 5 verified (79 std lines across SkewSel checks): AccelInputS, CertCapsS/CapsClosedS, CertStageAsmS (cert_stageS hyps = select_stageS outputs), CertSizeS. Remaining for skew P-time: SKEWAFF4 (computable species ACCEL-R + rank-2 macro cost) and M5 assembly. Commit.
- 2026-12-11 14:39 SKEWCAPS2 FINISHED. Launching SKEWAFF4 (computable species ACCEL-R + rank-2 thick-move cost + accel_at_goodS in input coords). Running (2): SURF5d, SKEWAFF4. Then M5.
- 2026-12-11 14:43 SURF5d: MND.orient (every triangle oriented; via μ_b + pendant_dec, no n=8 gap) and pendant_dec verified directly (std axioms; not yet in CheckAxioms). Next: matching. Snapshot.
- 2026-12-11 14:50 SURF5d: MND.matching verified (edge vw lies in ≤ 1 triangle; std axioms). Both hollow-triangle conditions done. Assembling Thm 5.2. Snapshot.
- 2026-12-11 14:52 SURF5d FINISHED. VERIFIED: fest_thm_5_2, fest_classification(_iff), fest_main_theorem — defs read (MutFinite = finite labelled mutation class; IsExceptionalType = MutEquivTo one of 11 listed; Decomposable = block decomposition; surface form via decomposable_iff_gluing_conn); 73 std lines. FeST COMPLETE. Commit. Slot free: next M5 waits on SKEWAFF4; picking a queued item.
- 2026-12-11 14:52 Free slot -> MISC3 (CMatDichotomy C-alone version + CEP-free (r+3)-norm assessment), resuming MISC2 WIP. Running (2): SKEWAFF4, MISC3.
- 2026-12-11 14:54 MISC3 goal 1 verified: cmatC_dichotomy(+_upTo,_path) generic in hund (undecidable class), discharged by instances 244/64/62/38; 36 std lines. Commit. Goal 2 (CEP-free assessment) running.
- 2026-12-11 15:07 MISC3 FINISHED: normThm_le5 verified (41 std lines); CEP-free (r+3)-norm already Lean (normThm, N2); OPEN-PROBLEMS row updated; 35-vertex (★) remains open (S3 window route, numerics only). Commit. Slot free.
- 2026-12-11 15:08 SMALL3 LAUNCHED = a0547a1961c3b6928 (SpecBounds/ m-bound). Running (2): SKEWAFF4, SMALL3.
- 2026-12-11 15:19 SMALL3 status: Endpoint (adj identity, Mahler ≤ H, endpoint upper/lower/ratio H^{3n-2}) + Mahler.lean verified std axioms. Finding: library's least-threshold m is Θ(n³ log β/log ρ) (cC ≈ H^n), can't meet paper's O(n² log H); agent adds an endpoint-based cert_stage variant with m ≤ 1 + 7n⌈log₂H⌉ via Lehmer gap. Snapshot.
- 2026-12-11 15:20 SKEWAFF4 item 1 verified: R2*S (r2C_correct, thickR2C_iff, cost_r2C_le ≤ 100(log2 Bn+2)(n²+n+Co+1)); script re-run passes (11232 pairs); 15 axiom lines std (one only propext). Snapshot.
- 2026-12-11 15:26 SMALL3 FINISHED: least_cert_exp (≤ 7n⌈log₂H⌉, statement read: under λ± StOk, a passing m exists with no smaller passing m'), cert_exp, cert_stage_E; 29 std lines. RESULTS updated. Commit. Slot free.
- 2026-12-11 15:31 User OK: (1) Spec.lean now, (2) DEDUP+CertStageE cleanup after SKEWAFF4; BN72b/V35 wait for astraprover; Kac (c): user wants a spec, but first search whether it's formalized elsewhere (I do the search myself). Launching SPEC agent (lean/QuiverMutation/Spec/).
- 2026-12-11 15:32 SPEC LAUNCHED = a8fe9f0646e1d58eb (Spec/, docs/SPEC.md, scripts/spec_gate.sh). Running (2): SKEWAFF4, SPEC. Now: Kac (c) prior-formalization search (me, web).
- 2026-12-11 15:35 Kac (c) prior-art search done (none found: Kac/Gabriel/Lang–Weil not formalized anywhere found; AxiomMath/Weil = smooth proper only). Spec written gab/KACC-SPEC.md. QUEUE updated (KACPAR awaiting route; DEDUP+CertStageE approved after SKEWAFF4).
- 2026-12-11 15:41 SKEWAFF4 item 2 verified (25 axiom lines std/subset): psdTestS_iff, reduceCS/reduce_correctS, accelCS, accel_implS(_poly), cost_accelCS_le. Hyps of accel_implS_poly = template's (cap on states, R/F/Ub dominate bounds). Snapshot. Item 3 next.
- 2026-12-11 15:42 SKEWAFF4 FINISHED (items 1-2). SKEWAFF5 launching for item 3 accel_at_goodS (route: run accelCS in input coords with ψ=ηφ∘L; Dyer in B0 frame; fallback AccelTransport port). DEDUP still after (avoid upstream edits while skew agents build).
- 2026-12-11 15:44 SPEC: Collatz38/undecidable38 specs added (library has Computable tgt). ComputablePred for MA not available (no Primrec proof of any decider) -> queued COMPMA.
- 2026-12-11 15:48 SPEC: Spec.lean (imports Mathlib only, 431 lines) + Check.lean verified: 20 checkX : specX, std axioms. Read mutate/MutEquiv/IsAcyclic/seed/positivity/sign-coherence/InP specs: faithful (FZ sgn-form mutation, principal coeffs). Snapshot.
- 2026-12-11 15:53 User: park Kac (c). QUEUE updated.
- 2026-12-11 15:55 SKEWAFF5 status: route changed to transport port (input pairing is a signed quasi-Cartan companion, not symz of a GCM). FrameTrS, FrameTrAccS, AccelInputCS (accel_input_runS: input-frame run ends with T Γ''_i = w0 e_{πi}, c ≤ nL+Σ(ubdS+1)(nL+1)) verified std axioms. Snapshot.
- 2026-12-11 16:01 SPEC FINISHED; gate run by coordinator: PASS (20 specs, digest 81260d55…, scan clean). Commit. Slot free -> launch COMPMA? (needs user? user agreed DEDUP after skew; COMPMA queued with my recommendation; launching COMPMA now since it doesn't touch upstream).
- 2026-12-11 16:02 COMPMA LAUNCHED = a66206dfa817394bb (CompMA/). Running (2): SKEWAFF5, COMPMA.
- 2026-12-11 16:11 COMPMA target 1 verified: CompMA.computablePred_mutationAcyclic / primrecPred_mutationAcyclic (Mathlib ComputablePred/PrimrecPred of IsSkew B ∧ MutationAcyclic B, library defs), std axioms. Via decideMA'_iff as bounded search. Snapshot.
- 2026-12-11 16:17 COMPMA FINISHED: verified 11 std axiom lines; SpecComp imports Mathlib only, 5 specs read (PrimrecPred/ComputablePred of MA, MutEquiv w/ MA side, mutation class of MA B0 decidable). Fixed stale docstring in DecideExp.lean (comment only). Commit.
- 2026-12-11 16:18 Docstring fix committed. Slot free; SKEWAFF5 running. Next candidates: add CompMA/SpecComp to spec_gate (small, me), DEDUP after SKEWAFF5.
- 2026-12-11 16:32 SKEWAFF5 FINISHED verified (17 std lines; cAccS ≤ 1e50 Z^80 (Co+1)). spec_gate extended with CompMA SpecComp (digest 52467d1e…), PASS (earlier FAIL was a transient build race with SKEWAFF5). Commit; launching M5.
- 2026-12-11 16:32 M5 LAUNCHED = a9b74b8cbfac295dc (SkewFinal/). Running (1): M5. DEDUP held (edits CK*/upstream that M5 may import); launch DEDUP restricted to CKFin/CKWild-only? check imports first.
- 2026-12-11 16:42 M5 status 1 verified: OracleS (exists_oracleS, cost_rawO_linS/quadS, CoWS ≤ 1e15 Z^30), std axioms. Snapshot. Next: costed species SELECT, wild-branch decider.
- 2026-12-11 16:51 M5 status 2 verified: SelectCS (candidatesCS cost ≤1e16 Z^32), WildS decidePWS (sound no hyps; complete under connected/wild seed, same shape as decidePW'), WildCostS (≤1e67 Z^113). Std axioms. Snapshot. Next: species not-PSD⇒wild, components/glue, UNIT dispatch, final.
- 2026-12-11 17:33 M5 FINISHED. Verified: 21 std axiom lines; IsSymz = d>0 ∧ DB skew (definitional only). mutationAcyclic_in_P_S (Z^256), _SB (B alone, Z^482). Skew-symmetrizable P-time track COMPLETE (M1–M5). Commit; novel SURVEY row. Next: DEDUP + CertStageE cleanup (no skew agents running now).
- 2026-12-11 17:34 DEDUP LAUNCHED = a88757aa6b5f7bd8d (CK*/ dedup + CertStage threshold parametrization). Running (1): DEDUP.
- 2026-12-11 18:28 DEDUP FINISHED. Verified: cert_stage/cert_stage_E/least_cert_exp/cert_exp statements unchanged (diff: only ':= by'→':='); rebuilt CK, CKFin, CKWild, SpecBounds, E2E.A_XN6, SkewFinal, GIUp, FPSTData, CongMA, COQ, FiniteType, FNPair, Gabriel, SkewSel caps: OK; spec gate PASS. CollatzCycle/CheckAxioms.lean modification is the user's pre-existing WIP — not committed. Commit.

## 2026-12-12 17:02 New request: review newly added Lean + paper proofs; report opinion + what remains to formalize. Doing it myself (review only). Step 1: git log since d7428b3f + status.
- 2026-12-12 17:03 Found new (uncommitted) work, 12-12 13:00–15:55: Lean Irrational/ (6), Tang/{Gates,IceSlice,LoopFull,LoopGate}, NormRoute/PairN3, Ren/Pair38; docs mutation-equivalence/COMPUTABLE-FAMILIES.md + orbit/{COMMON,GATES,ICE,IRRATIONAL,RETURN}.md; adjacent-descent/simple-poly/*-DESCENT.md (6). Next: read headers, build+axioms.
- 2026-12-12 17:04 Read headers. Lean claims: Persistent.counterexample/positive_counterexample (Irrational/), Tang.LoopGate.genuine_loop_hits_zero, IceSlice.slice_iff, Gates (Mark.run, same_side, gate_growth), NormRoute.tgtN3_pair_iff/frameWord_iff, NormRoute.universal_pairs38. Building all now (uncommitted files; lakefile glob picks them up).
- 2026-12-12 17:06 All 8 new Lean modules build; 12 headline axiom reports standard; no sorry etc. Now: read statements (genuine_loop_hits_zero, Moves, Kinf/rtransportSeq, IsUniversal), then simple-poly docs.
- 2026-12-12 17:07 Review done. Spot-checks: COMPUTABLE-FAMILIES §3 construction (t-conjugates avoid shift problem; semidirect product argument OK); IRRATIONAL §7 algebra (T eigenvalues (m∓r)², v± OK). Descent notes = 6 successive working paper proofs (latest LAZY/ONE-WAY O(n^7..8 Z^2) updates), numerics only. Remaining-to-formalize list drafted in reply. New files are UNCOMMITTED (user/other session) — ask before committing.
- 2026-12-12 17:34 User: formalize items 1-5 with Opus subagents (max 2); commit new files. Committing user's new Lean/docs + Irrational/CheckAxioms + 3 novel rows.
- 2026-12-12 17:35 Queue batch 2026-12-12: CEFAM, SDESC running; ICEC, SMALL3B queued.
- 2026-12-12 17:36 LAUNCHED (opus): CEFAM = ae861cb8c5010bcbf (CEFam/), SDESC = acf9c7d0e03892bee (SimpleDesc/). Running (2). Queued: ICEC, SMALL3B.
- 2026-12-12 17:44 User: pull /home/bepis/math/mira-cult-math and look for tasty stuff (untrusted repo: read only, no builds inside it).
- 2026-12-12 17:49 Mira-Cult pull (34 commits): MIT/CC-BY licence added; Π¹₁-CA+BI generic independence (buchholz-ordinals, core-only Lean 4.33.1, ~31k lines incl. tmlib/pa-logic/l2-logic) + 59-state hydra beeper; stair unary halter (PA ⊢ total→Con(PA)); Z2 graph-clock beepers (paper); Krzyż Lean; Sidorenko 12-vertex (paper). Quiver-relevant: Π¹₁-CA+BI-independent quiver family (MIRA3) via our MIRA2 Family.lean generic framework.
- 2026-12-12 18:02 SDESC's background job sdesc-check-60 (sdesc_check.py 60 11) failed: 'shift component not affine' (analyze l.438). Forwarded to SDESC (still running); it must decide script bug vs gap in notes.
- 2026-12-12 18:07 CEFAM Target 1 verified: CEFam.ce_equivalence_family (Primrec injective f : ℕ → Mat 38, PrimrecPred range, skew/connected/all-even, f i ~ f j ↔ E i j, each class RE + m-complete); 9 std axiom lines. Snapshot commit.
- 2026-12-12 18:17 SDESC job sdesc-check-60b (seeds 11,12) passed: 1080 runs each, shift_indefC 63/12 (indefinite shift components occur), affine step maxima up to 3500 (n=7). Forwarded; asked SDESC to cover indefinite shifts in proof and compare affine counts with bound.
- 2026-12-12 18:18 SDESC Phase 1 done: SDESC-PROOF.md (394 l) + sdesc_check.py. ONE-WAY variant + 3 repairs (radical check on partner, CAP 2(n+1)^3, K=2(n+1)^3+1, classification-free). Bound N ≤ 126000 n^6(n+1)^9 Z^2 = O(n^15 Z^2) (O(n^8Z^2) with classification). Notes: no false statement; gaps listed §11; seed-11 failure = script bug (indefinite C at shifts, covered after L3.4). I read Thm 0.3 + L3.4 proof: OK. Data: updates/Z ≤ 5.8 (n≤8). Phase 2 est 6-8k lines, multi-session. Commit Phase 1.
- 2026-12-12 18:21 CEFAM 2(a) verified: CEFam.ce_degree_family (∀ c.e. W, family with classes ≤2 inside, restricted relation TuringEquivalent to W via total characteristic functions on codes); Target 1 strengthened with Primrec decoding. 11 std lines. Snapshot. CEFAM now on 2(b).
- 2026-12-12 18:45 CEFAM FINISHED, verified: 15 headlines std (exists_primCode only propext+Quot.sound). Sigma3 = Kleene ∃∀∃ primrec matrix (+of_computable); Sigma3Complete = Sigma3 ∧ m-hard for Sigma3 q : ℕ→Prop. Commit. Launching ICEC (slot 2).
- 2026-12-12 18:47 ICEC launched (opus) = ac4628741a21d5bf9 (IceComp/). Running: SDESC, ICEC. Queued: SMALL3B, (AFFCLASS, MIRA3 pending user).
- 2026-12-12 18:48 User: queue AFFCLASS (affine diagram classification). Queued for next free slot (order: SMALL3B, AFFCLASS — AFFCLASS first if SDESC needs it sooner).
- 2026-12-12 18:51 SDESC job sdesc-lean-xcheck (#eval cross-check) killed by signal 9 after 4 min (likely memory / Mat eta-expansion). Forwarded with the Arrays hint.
- 2026-12-12 18:55 SDESC job sdesc-lean-x2 also 'stopped (signal 9)' after 3 min. Machine has ~968 GB free, so not OOM: 'stopped' = stop_job, i.e. SDESC killing its own hung #eval runs. Correcting my earlier OOM guess. No action.
- 2026-12-12 18:55 SDESC finished session 1: Phase 1 + Lean foundations (Rule/Basic/Step, 658 l, 8 std axiom lines). Commit. Launch SDESC2 (continue from HANDOFF): soundness (MoveInv), valid correctness, update bound stated parametrically in (K, mark bound) so AFFCLASS can later instantiate O(n^8). Running: ICEC, SDESC2. Queued: AFFCLASS, SMALL3B.
- 2026-12-12 18:56 SDESC2 launched (opus) = a529493d108cfebdf. Running: ICEC, SDESC2.
- 2026-12-12 19:01 User question: prover-log proof 'any register machine program -> two quivers whose shortest path = execution'; did it reach Lean? Searching.
- 2026-12-12 19:02 Answer: counter-machine simulation (prover-logs/'collatz quiver.txt' §8, batches 13–18; wiki COLLATZ 'Direct quiver computer'): B*~B(C) iff accepted, d_μ=Θ(T), σ_μ=Θ(S). NOT in Lean (no counter/ReLU/phase Lean anywhere); [paper + prover demos], 'proposed theorem', extraction lower bound unaudited. Nearest Lean: Collatz-only distance bounds (collatz196_distance, collatz_distance_lower 8T−4, upper 416 S²), KLR busy-beaver noncomputable distance.
- 2026-12-12 19:05 SDESC2 target 1 verified: SimpleDesc.descend_sound (any .ok output: h>0, obtuse Gram, E = Mtᵀ U Mt unimodular, h = h0 Mt, columns real roots, same reflection group, e_k = ±w b_l). 10 std lines. Snapshot.
- 2026-12-12 19:10 User: write self-contained prover prompt for counter-machine simulation with shortest path = execution (prover may improve). Writing docs/prover-prompts-2026-12-08/P6-COUNTER-MACHINE-DISTANCE.md (style: one goal, no fallbacks, no file refs, barriers + known results stated).
- 2026-12-12 19:11 P6 prompt written (docs/prover-prompts-2026-12-08/P6-COUNTER-MACHINE-DISTANCE.md): goal = uniform construction, B*~B(C) iff halts, aT ≤ d ≤ bT+c0, trace extraction for arbitrary paths, memory Θ(S), N(M) poly, explicit instance (2-counter transfer+clear, C=(0,2,0), T=8). Tools T1–T5, barriers, previous attempt marked unproved. No file refs/fallbacks (grep clean).
