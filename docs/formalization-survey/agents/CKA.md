# CKA journal

## Goal
1. `calderoKeller : ∀ n, CalderoKeller n` (full CK incl. disconnected mixed), then `cor_class'`.
2. GI mutation version: G,H simple graphs on Fin p, m edges, min deg ≥ 3: MutEquiv Q_G Q_H ↔ G ≃g H. (+ upper bound if feasible)
3. Canonical companions over mutation class (L3; PAPER-DRAFT conclusions 1, 3).
4. Braid-orbit Theorem A for all acyclic Q + Corollary 1.
Also: list duplicate lemmas CKFin/ vs CKWild/.

## Current state (DONE 2026-12-07; all CK modules build, 0 warnings in CK/, standard axioms only)
Build: `cd lean && lake build QuiverMutation.CK.CheckAxioms` (imports everything). 21 headline thms checked.
Files (lean/QuiverMutation/CK/): Full, GI, Canon, CanonTau, Criteria, Transport, GlueT, TheoremA, BraidEquiv,
Cor1, CheckAxioms.
Headlines:
1. `CK.calderoKeller : ∀ n, CalderoKeller n`; `CK.cor_class'`; `CK.mutEquiv_iff_reflEquiv` (Full.lean).
2. `CK.mutEquiv_quiverOfGraph_iff` (GI.lean). Upper bound: only the mathematical component criteria
   (`mutEquiv_forest_iff`, `mutEquiv_cycle_iff` in Criteria.lean; wild: canonical_companions). No complexity
   statement (no cost model in the library; slope-ref computation is existential there).
3. `CK.slopeRefs_in_class`, `slopeRef_class_rotation`, `rotation_isSlopeRef`, `mutEquiv_iff_rotation`,
   `exists_slopeRef` (Canon.lean); `rot`, `tauAct`, `tauAct_mem`, `rot_iterate`, `slopeRef_class_tau`,
   `rot_iterate_isSlopeRef`, `sorted_slopeRef`, `canonical_companions` (CanonTau.lean).
4. `CK.theoremA_transport` (all acyclic, transport form), `CK.braidOrbit_theoremA`, `braidOrbit_mutEquiv`
   (TheoremA.lean); `isConnected_of_transport_gen` (Transport.lean, any type); `braidOrbit_of_transport`
   (Hurwitz), `isTransport_of_transport_braidOrbit`, `InBraidOrbit.trans'`, `InBraidOrbit.symm_companion`
   (BraidEquiv.lean); `braidOrbit_of_inLambda`, `cor1`, `braidOrbit_of_mutEquiv`, `braidOrbit_iff_mutEquiv`
   (Cor1.lean).

Duplicates CKFin/ vs CKWild/ (and upstream):
- CKFin.inLambda_of_upper (any o with relabel o B upper) ⊇ CKWild.inLambda_refl_of_upper (o = refl);
  helpers CKFin.opos_lt_of_pos ~ CKWild.lt_of_pos_upper.
- CKFin.cartan_relabel = CKWild.cartan_relabel (identical).
- CKFin.psd_relabel (one direction) vs CKWild.isPSD_cartan_relabel_iff (iff); CKFin.bil_relabel_self vs
  CKWild.bil_relabel_comp.
- CKFin.reflEquiv_symm = CKWild.reflEquiv_symm; CKFin.reflEquiv_trans = CKWild.reflEquiv_trans;
  CKFin.reflEquiv_of_reflTransGen = CKWild.reflEquiv_of_reflTrans; CKFin.reflEquiv_relabel_right (iff, B')
  vs CKWild.reflEquiv_relabel_right (ReflEquiv B (relabel π B)).
- CKFin.mutEquiv_relabel_right (MutEquiv Q Q' → MutEquiv Q (relabel τ Q')) vs CKWild.mutEquiv_relabel_right
  (MutEquiv Q (relabel τ Q)); CKFin.mutEquiv_of_reflEquiv vs ReflWithin.mutEquiv ∘ CKWild.reflEquiv_iff_reflWithin.
- CKFin.isSkew_relabel' = upstream isSkew_relabel (SmallSeed.lean, used by CKWild); CKWild.isSkew_of_mutEquiv
  inlined in CKFin.
- bil on simple vectors: CKWild.ck_bil_simple = CKFin.bil_simple_simple'' = CKFin.bilss = upstream
  bil_simple_simple_U (BraidCompanion.lean); CKFin.bil_simple_simple' (diagonal case).
- CKFin.isUnit_det_of_transport vs upstream det_isUnit_of_gram (CoxConj.lean, more general).
- CKFin.gram_cartan_of_transport vs the inline `hiso` in CKWild.isTransport_frame (SliceTransport).
- CKFin.isWgen_neg vs the inline negation step in CKWild.isTransport_neg (Core).
- Same transport step: CKFin.exists_transport and CKWild.calderoKeller_wild both = isTransport_of_inLambda' +
  their identity/topological-order-in-Λ lemma.
- (New, CK/) CK.isConnected_of_transport_gen generalizes CKWild.isConnected_of_transport (wild only);
  CK.braidOrbit_theoremA generalizes CKWild.braidOrbit_theoremA_wild.

## Plan
Files in lean/QuiverMutation/CK/:
- Full.lean: `calderoKeller` (strong induction on n like CKFin.ck_psd; connected: PSD -> CKFin.ck_connected,
  not PSD -> CKWild.calderoKeller_wild), `cor_class'`, `mutEquiv_iff_reflEquiv` (acyclic).
- GI.lean: `mutEquiv_quiverOfGraph_iff` = CK + Inv.reflEquiv_quiverOfGraph_iff. Upper bound: maybe later.
- Canon.lean: slope refs in a mutation class = rotations (CK + reflEquiv_iff_reflWithin + slopeRef_refl_rotations);
  converse (rotation by strict initial slope segment is again a slope ref, after sorting); B~B' criterion.
- TransConn.lean: GENERAL lemma transport L : Q -> companion Q', Q connected => Q' connected (pull back to
  Q'-coords: s'_{f_k} in W(Q') preserves coordinate blocks of Q' => f_k = L^{-1} e_k in one block).
  Block decomposition of transports for disconnected Q (order-preserving enumerations; |P1| = |S| via
  L : Z^{P1} = Z^S).
- TheoremA.lean: `theoremA_transport`: Q,Q' skew upper-labelled, IsTransport Q (companion Q') L => ReflEquiv.
  Strong induction on n: connected PSD -> CKFin.same_graph + bgp / cycle via det_two_add_transpose_of_gram,
  pq_of_chi2, atilde_reflEquiv_iff; connected wild -> CKWild.slice_to_slice; disconnected -> blocks + glue.
  Then braid version via CKWild.isTransport_of_braidOrbit.
- BraidEquiv.lean: transport => InBraidOrbit (ST.hurwitz_transitive; need reflProd of transport columns =
  coxeter); InBraidOrbit symm/trans (isometries commute with braid steps).
- Cor1.lean: Q1,Q2 mutation-acyclic, o_i in Lambda, InBraidOrbit (companionAt Q1 o1) (companionAt Q2 o2)
  => MutEquiv (via isTransport_of_inLambda' -> orbit, trans/symm, Theorem A, ReflEquiv -> MutEquiv).

## Log
- 2026-12-07 start.
- 2026-12-07 FINAL: all parts done except the complexity-level GI upper bound (not formalized: needs a cost
  model and an algorithmic slope-reference computation; the library's slope references are existential).
  Proposed upstream edits: none required. Final report sent.
