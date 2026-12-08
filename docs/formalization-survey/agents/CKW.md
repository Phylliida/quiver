# CKW journal (Caldero–Keller, wild case)

## Goal
Lean, standard axioms, unconditional: Q skew, acyclic, connected, Cartan form not PSD; Q' acyclic;
MutEquiv Q Q' ⇒ ReflEquiv Q Q'. Phase 1: blueprint `docs/formalization-survey/ck-wild/BLUEPRINT.md`
(routes (a) braid/Hurwitz + Theorem A, (b) slope ref + Theorem M), referee-level proof, Lean inventory,
milestones. Phase 2: formalize in `lean/QuiverMutation/CKWild/`. Message `main` when blueprint done.
Rules: COMMON.md (no transcripts, no edits outside my dirs, no git writes, zero axioms).

## Current state
- 2026-12-07: Phase 1 DONE: docs/formalization-survey/ck-wild/BLUEPRINT.md written, main messaged.
- Phase 2 DONE (2026-12-07): `QuiverMutation.CKWild.calderoKeller_wild` (Main.lean) and
  `QuiverMutation.CKWild.braidOrbit_theoremA_wild` (TheoremA.lean), standard axioms only.
  BLUEPRINT.md updated (status line, §6 rewritten). Final report sent.

## Plan (Phase 2)
Files in lean/QuiverMutation/CKWild/:
- `Refl.lean`: M1 (inLambda_refl_of_upper), M2 (ReflEquiv algebra), M3 (reflTrans_secQ).
- `Transport.lean`: M4, M5 (axis transport, -L normalization).
- `Main.lean`: M6 (slope reference => R = relabel secQ), M7 final theorem `calderoKeller_wild`.
- `CheckAxioms.lean`: M8.
Build: cd lean && PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH lake build QuiverMutation.CKWild.Main
- Coordinator (2026-12-07): after main theorem, also formalize braid-orbit Theorem A by-product (§6,
  queue item BRAID). Report name of the identity-in-Λ lemma (CKF uses same step): it is
  `QuiverMutation.CKWild.inLambda_refl_of_upper` (CKWild/Refl.lean). No cross-imports CKFin/CKWild.
- DONE: CKWild/Refl.lean builds clean (M1 inLambda_refl_of_upper, M2 reflWithin_symm,
  reflEquiv_iff_reflWithin, reflEquiv_symm/trans, M3 reflTrans_secQ).
- DONE: CKWild/Core.lean (isTransport_neg, axis_transport, slopeRef_core, slopeRef_eq_secQ),
  CKWild/Main.lean (`calderoKeller_wild`, PSD relabel invariance), CheckAxioms.lean.
  `#print axioms calderoKeller_wild`: [propext, Classical.choice, Quot.sound]. MAIN GOAL PROVED.
- Coordinator rule: no conditional results (COMMON rule 4). Theorem is unconditional.
- NEXT (BRAID, §6): Theorem A for Q connected wild, Q' acyclic. Plan: derive Q' connected
  (projector E_P commutes with c'; eigvecs Y^± of c' in one block since chi'(Y^-,Y^+) = l+(y+) > 0;
  then phi_u(L e_q) = 0 for q in other block, contradicting genericity phiU_generic'). Then
  slope-reference step needs transport for slope reference R of Q': get it from the class
  (MutEquiv Q R via Theorem A's own conclusion? NO -- circular). Must re-think: for Theorem A,
  the transport L for Q' comes from the braid orbit, not from a seed. Need transport for R
  (source steps of Q'): use rotation lemma on L (source rotation: (s_{g1} g2,...,-g1)).
- BETTER (slice-to-slice, no slope reference): in Q''s own frame take Theorem M at generic u'
  (axis_chamber for Q'): slice frame w', section k', Gram G' (sliceChamber), quiver
  R' = quiverOfGram G' = relabel s' (secQ Q' k'). L2 := L * colMat(w' e_{s' a}): IsTransport Q
  (companion R') L2, psi(z) := phi'_{u'}(W z) > 0 on e_a, psi = kappa*phi_u∘L2 (axis_transport for
  Q'). Then generic core => R' = relabel (secQ Q k). Q' ~ R' (reflTrans_secQ for Q'). Done.
  Steps: (1) refactor Core: `transport_secQ` (core given psi). (2) BraidA.lean: orbit defs
  (braidSig, braidSigInv, braidRho closure), orbit => IsTransport; Q' connected from transport
  (block projector + left_eig_eq_smul_ellP + axisFacts.pq_ne); slice-to-slice; Theorem A.
- DONE (refactor): Core.lean `transport_secQ` (generic core: transport + psi>0 on e => R = relabel
  secQ). DONE: CKWild/BraidOrbit.lean: braidSigInv, BraidStep, InBraidOrbit,
  isTransport_of_braidOrbit (builds clean).
- NEXT: CKWild/SliceTransport.lean: (a) transport through W(Q')-element: L2 = L*colMat(w' e_{s'});
  (b) Q' connected from transport; then CKWild/TheoremA.lean.
- DONE: SliceTransport.lean (isTransport_frame, isConnected_of_transport), TheoremA.lean
  (exists_generic_pos, slice_to_slice_core, slice_to_slice, braidOrbit_theoremA_wild).
  All CKWild modules build, 0 warnings, no sorry/axiom. 1257 lines total.
  #print axioms: calderoKeller_wild, braidOrbit_theoremA_wild: [propext, Classical.choice, Quot.sound].
- Remaining: update BLUEPRINT.md status/§6 (Q' connectedness now proved, slice-to-slice route),
  final report.

## Log
- 2026-12-07 (session 2, resumed after coordinator restart). Read writeup/readable-decidability.tex
  (Theorem M = `axis_chamber`/`SecFrame.sliceChamber`, Lemma tau = `select_exists_lambda_cls`,
  completeness = `wild_complete`/`slice_candidate`). SeedOrder.lean: `seedGram`, `seedOrder`,
  `cvec_mutate_mem` (new c-vector = old or s_{c_k}(old)), `cvec_generate`, `transport_coxeter`.
- Observation: c-vectors of an acyclic seed are NOT an exceptional basis of type Q' in general
  (sink mutation at n of B0: c = (e_1..e_{n-1}, -e_n), Gram U(mu_n B0, id) has positive entries).
  Gram of c-vectors in ST order = U(Q', sigma), sigma = (positives, negatives).
- Idea (completeness reuse): wild_complete gives, for Q' in the class, S = eta*theta_Gamma*L with
  S^T U(Q_kappa) S = U(Q',sigma), rows = c-vectors in Gamma-coords, eps-signed Gamma-positive,
  StOk(U(Q',sigma),eps). Reorder (+ block, - block): Gram obtuse except +/- pairs (entry b'_{ab}).
  If fully obtuse => (Lemma L*: full obtuse exceptional seq of positive real roots = simples)
  => Q' = Q_kappa with arrows between blocks reversed => reflections. Gap: the +/- entries.
- (long exploration of "purity" = c-vectors pairwise obtuse; equivalent to rigidity G^{-1}>=0 via
  Lemma P; no direct combinatorial proof found; abandoned.)
- **KEY (route found).** Do NOT use the c-vectors directly. Use Prop `anyclass`
  (`isTransport_of_inLambda'`, ProperOrders.lean): for ANY order o in Lambda(B'), B' in the class of
  upper-labelled acyclic B0, there is L with L^T U0 L = companionAt B' o, L e_a real roots,
  s_{L e_a} generate W. (Theorem P `thmP` + FN wiggle `fn_wiggle` + rotation formula.)
  For B' = R upper labelled acyclic, o = id is in Lambda(R) (winding numbers 0, no oriented cycles).
  => transport basis of type R in TOPOLOGICAL order. Then:
  * R slope reference (slopeRef_within) => window: phi^R_{u1}(e_a) > 0 (axis_of_window, phi_simple_pos)
  * TF.transport (DescentT.lean): ellP_R = kp*ellP_0∘L, -ellM_R = km*ellM_0∘L, kp*km<0
    => phi^R_{u1} = kp * phi_u ∘ L with u = -u1*km/kp > 0. WLOG kp>0 (replace L by -L).
  * start basis e (psi = phi^R_{u1}) obtuse, positive heights, terminal for DStep.
  * TF.generic_of_obtuse (PortsT.lean) => u generic; TF.prop_descent_terminal + axis_chamber +
    simple_system_unique + SecFrame.sliceChamber (.2: quiverOfGram = relabel sigma (secQ B0 k))
    => R = relabel (secQ B0 k).
  * secQ B0 k is reached by sink/source reflections: section_induction + IsMove.levels
    (new small lemma; IsMove.secQ_mutate exists).
  Bonus: same argument proves braid-orbit Theorem A for connected wild Q, Q' connected.
