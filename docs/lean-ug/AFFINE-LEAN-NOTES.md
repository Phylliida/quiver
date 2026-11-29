# Affine macro in Lean: progress journal

Task: formalize the elementary affine macro (prover-logs-12.txt l.246-332; Python affine_elem.py) as
`affM` satisfying `AffSpec` (AccelReduceProof.lean). Files: lean/QuiverMutation/Affine/*.lean only.

## 2026-11-29 plan

Design decision (soundness/efficiency split):
* `affM` = fast path (prover algorithm) returning `Option`, with a naive fallback (step-by-step play with
  fuel found by an oracle search `Nat.find`: K with K*phi(v_s) > phi(x) for all s in the component).
  Correctness (AffSpec) needs only SOUNDNESS of the fast path: when it returns a state, it is right.
  Completeness (fast path never fails, polynomial) belongs to the cost theorem.
* Soundness of the fast path uses: lex functionals (G-valued, G linear ordered add group, here
  Lex (Q x Q) for q - eps b), positive roots = nonneg norm-2 vectors, sign coherence (affine: needs
  `hker : Q x x = 0 -> x in Z delta`), N-set count, uniqueness of the sorting action (diamond with
  commutation/braid of the extended matrices), signed preliminary words, prefix property, actual
  positivity for t <= U, flag monotonicity.  It does NOT need: finiteness of root classes, BFS
  completeness, discrepancy existence, shear identity, rounding/tail/separation bounds (cost only).
* Disconnected P: play component by component (components do not interact).

Core lemmas (item 1): (a) root classes mod delta <= 2(m+1)^3 (cubic argument generalized from
UGFinitePlay.card_le); (b) shear identity; (c) uniqueness of sorting action; (d) prefix property.

## Progress
- Affine/Roots.lean (compiles): AffData (GCM, PSD, delta>0, A delta=0, proper: nonzero vectors with a
  zero coordinate have positive norm), sign_coherent_aff, refl_mem_aff, neg_two_le, fireG/evG over an
  ordered group G, evG_fire, level invariance, Nset, Nset_fire, finiteness/ncard lemmas.
- Affine/Sort.lean (compiles): playG, PosPlay, Sorted, counts (PosPlay.ncard, Sorted.ncard),
  exists_sorted, EMat monoid (S,R), actS/actR, letter, mats, regG, letter_sq/comm/braid,
  **sorted_unique (c)**, IsAct, isAct_pre, Regular, **isAct_word** (signed preliminary words),
  **posPlay_mono / prefix_property / isAct_prefix (d)**.
- Next: Affine/Classes.lean: (a) cubic bound on root classes mod delta, (b) shear identity,
  AffData.of_connected (bridge from connected+PSD+positive null vector).
- Affine/Classes.lean (compiles, axioms OK): ker_rat, pair_aff, card_le_pair, card_classes_pm_le,
  **card_classes_le (a)** (<= 2(s+1)^3 norm-2 vectors pairwise incongruent mod Q delta), cong_int
  (Bezout-primitive delta => integer multiples), reflV, **shear (b)**, shear_evG, Conn,
  Q_eq_zero_of_psd, **AffData.of_connected**.
- Design refinement (2026-11-29): affM Γ P = naiveFinish (phase1 Γ P) P where phase1 advances a legal
  play component by component (short simulation, then fast affine macro from where it stopped) and
  naiveFinish = check end condition, else simulate with Nat.find fuel K (K*phi(v_s) >= phi(x)).
  Soundness only needs: every phase returns a state reachable by a legal play (`Reach`), plus
  completeness of the naive simulation. Algorithm computes directly with G = Lex (Q x Q) functionals
  (q - eps b) using the same fireG/actS as the theory. Component indices Fin m via a node list cs.
- COORDINATOR REQUEST (2026-11-29): computable macro must be generic over a pairing matrix `A : Mat n`
  (pairings via `bil A`, posR A / fireAt A / tposC O A after their refactor) plus the oracle; prove
  AffSpec at A := cartan B. Rebuild QuiverMutation.AccelReduceProof before stating the final theorem.
  Pitfall: always write `(cartan B)`, never `posR B`.
- Pitfall found: `abbrev LQ := Lex (ℚ × ℚ)` breaks instance matching when generic lemmas
  ([LinearOrder G] [IsOrderedAddMonoid G]) are applied at G := LQ (Preorder path via DistribLattice vs
  Prod.Lex.partialOrder). Fix: `def LQ := Lex (ℚ × ℚ)` with inferInstanceAs instances, and `LQ.mk`.
- Affine/Family.lean (compiles): LQ (def synonym of Lex (Q x Q)), LQ.mk, lexF, evQ, evG_lexF, rootW,
  playG_apply, Q_rootW, bdel/lev/vvec/qfam/Qfam, Qfam_level, Qfam_regular, **Qfam_mono** (prefix property
  of the family), **Qfam_actual** (actual positivity for t <= 1/|l| or l >= 0), Qfam_zero_nonpos.
- Affine/Play.lean (compiles; uses refactored posR A / fireAt A / tposC O A / simBlock O A): TPosR, Flag,
  EndP, val_tposC_raw, flagC, Reach (+trans, mono, single), Frame, **flag_fire**, simBlock_reach,
  simBlock_complete.
- Next: Comp.lean (component words <-> Accel states: compM a b = bil(Γ c_b, Γ c_a), posV, runW,
  stateOf, reach_runW), then computable LinAlg/BFS/shears, Macro.lean, Correct.lean.
- NOTE: check files with 'lake env lean -DautoImplicit=false' (lakefile sets autoImplicit false; plain lake env lean does not).
- Coordinator (commit 5cfd1b8): simBlock/reduceC now take a cap test; posR/fireAt/selC/tposC/gramR
  unchanged. I use my own `simP` (Play.lean) to avoid churn. Later they want transport:
  (affMacro O A (tr T Γ) P).val = tr T (affMacro O' A' Γ P).val; keep the macro expressed only via
  pairings bil A, linear combinations of Γ vectors, and oracle queries (lin) -> mechanical.
- Algo.lean (compiles): solveQ, integerize, kernelVec (tested: A2~ -> 111, D4~ -> 21111, A1~ -> 11),
  gcmCheck, nullCheck, connCheck (+conn_of_connCheck), Ent/keyV/consider/bfsStep/bfs, shearData,
  basisCoeffs, powSq (+powSq_eq), IsWordMat closure, firstPos, tailSort (+tailSort_sound).
- Evaluation performance: function-valued vectors/matrices are re-evaluated (Lean compiler expands
  arity / floats lets into lambdas; memo via closures did NOT help in tests). #eval is fast only on
  tiny inputs (A2~ BFS ok; D4~ BFS too slow). Formal cost is via ticks (unit-cost model), unaffected.
  A data (Array) representation would be needed for practical runs; not done.
- Macro.lean (compiles): chooseB(+pos), ExpOK/heightExpC (Nat.find oracle search, cost counts queries),
  Ubig, sepBound, bisectLen, tailFuel, shearPre, raC, raCost, bisectC, blockC, preCost, fastC,
  nodesOf, compOf, compRun, phase1, endC, naiveFinish, affMacro (generic A, oracle O, S, y).
- Correct.lean (compiles so far): transfer_fire/play, shearPre_word, raC_sound, stateOf_one, PsdSpan,
  psd_compM, Frame.reach, reach_ne, reach_pos, PsdSpan.reach, stateOf_reach, blockC_sound,
  bisectC_inv, bdel_pos, **fastC_sound** (fast path returns a Reach-able state). Next: compRun/phase1/
  naiveFinish/affMacro_reach, then AffSpec at cartan B (file AffSpec.lean).
- MILESTONE (2026-11-29): items 1-3 done, all with axioms [propext, Classical.choice, Quot.sound].
  Correct.lean: compRun_reach, compOf_sub, phase1_reach, heightExpC_spec, naiveFinish_spec,
  **affMacro_spec** (generic A: Reach + EndP under Frame, PsdSpan, positive height).
  Spec.lean: frame_of_valid, psdSpan_of_psdOn, reach_seq, **affMacro_affSpec**:
    AffSpec S y Γ0 (affMacro (cartan B) O S y)  given IsSkew B, Generic B φ, y ∉ S, S pairwise nonpos.
- Next: item 4 (cost). Plan: structural cost bound of affMacro in terms of parameters (oracle cost cO,
  height exponents K, bisection lengths, shear word lengths, rounding exponents), under the hypothesis that
  phase 1 reaches the end; list the completeness lemmas (fast path never fails; parameters polynomial).
- 2026-11-29 (resumed): coordinator committed Affine/ through affMacro_affSpec (4cc477f). NEW GOAL:
  Affine/Transport.lean: (affMacro A O S y (Accel.tr T Γ) P).val = Accel.tr T (affMacro A' O' S y Γ P).val
  under Accel.FrameChange A A' T φ ψ η (no inverse of T). Then item 4 (cost on capped inputs).
  Plan: compM_tr/posV_tr (pairings), flagC_tr, simP_tr, ExpOK/heightExpC_tr (Nat.find congr),
  stateOf_tr (linear), bisectC/blockC congruence, fastC_tr, compOf/compRun/phase1/endC/naiveFinish_tr.
- DONE: Affine/Transport.lean (builds, standard axioms): compM_tr, posV_tr, flagC_tr, simP_tr, expOK_tr,
  heightExpC_tr (Nat.find_congr'), stateOf_tr, bisectC_congr, blockC_tr, fastC_tr, compOf_tr,
  compRun_tr, phase1_tr, endC_tr, naiveFinish_tr, **affMacro_tr**:
    FrameChange A A' T φ ψ η → (affMacro A O S y (tr T Γ) P).val = tr T (affMacro A' O' S y Γ P).val.
  No inverse of T needed; no barrier (all decisions via pairings, integer combinations, oracle signs).
- DONE (structural cost): Affine/Cost.lean (builds, standard axioms). With hO : ∀ v, (O.lin v).cost ≤ Co:
  cost_tposC_le', cost_flagC_le, cost_simP_le, cost_heightExpC_le (linear in K), cost_blockC_le,
  cost_bisectC_le, raCostT/raCost_le_T, **cost_fastC_le** (cost ≤ fastBound: preCost + 2 flag tests +
  height search + (nb+1) random accesses + block, explicit in K, U, bisectLen U, shear words, cv),
  cost_compRun_le, cost_phase1_le', cost_naiveFinish_of_end, **cost_affMacro_le'**: if phase 1 reaches
  the end and every component run from a reachable state costs <= C, then
  cost(affMacro) <= n (n^3 + n^2 + C) + cTp n Co + n^3.

## What remains for a polynomial cost bound (item 4)
(R1) Completeness: EndP (phase1 ... (nodesOf P) Γ).val on valid inputs. Needs:
  (a) compOf saturates to a connected component of P, components do not interact;
  (b) PD components: simP with (m+1)^3+1 fuel completes (UGFinite.play_length on compM, PD from PSD+proper);
  (c) affine components: fastC returns some: kernelVec passes nullCheck/connCheck; rootBFS finds a
      discrepancy within classBound+1 rounds (card_classes_le + infinite positive play at positive level);
      orbit images give m-1 independent d_j; shear words act as translations (shear + conjugation of
      reflection words); tail completes within tailFuel (|eta_j| <= 1/2, coordinate bound 1+2M on
      representatives of root images); flag at U when l >= 0 (roots z + l D delta, N from heightExpC) /
      exhaustion at U = 1/|l|; final block within classBound+1 letters (separation 1/H^2, H = sepBound)
      and reaches a flag (uniqueness: completing the block gives the flagged state at tR).
(R2) Parameter bounds: K <= log2(h/h_min)+1; bisectLen, word lengths, log2(U |cv_j|) (Cramer), tailFuel
  polynomial in n, X and input bits.
(R3) Oracle cost: hO is uniform over all vectors; queried vectors (2^k Γσ - Γy, end states) have large
  entries, so a size-dependent oracle cost needs entry bounds on them.
(R4) BARRIER for a bound "on every capped input, whatever the oracle answers" (AccelCost style): the
  height search (Nat.find) and the naive fallback are unbounded for arbitrary oracles/height ratios, and
  h/h_min is not bounded by the cap E alone. Options: (a) a search bound from a Liouville-type lower bound
  on h_min (X = poly(log E)) passed as a parameter; (b) relax AffSpec to allow returning a reachable state
  failing the cap (reduceC aborts on it anyway). Either way a bounded fallback then needs (R1) for AffSpec.

## 2026-11-29 NEW GOAL: fueled macro affMacroF A O X S y
(a) cost on every input with entries <= E, any oracle (Small V v -> cost <= Co), explicit poly C;
(b) correctness under height hypothesis; frame change for affMacroF.

KEY ISSUE: AffSpec quantifies over ALL valid Γ with SameS (Γ y arbitrary height). A fuel-bounded macro
cannot satisfy that literally (height of Γ y unbounded). Plan: prove AffSpecH = AffSpec restricted to
Γ with ev φ (Γ.1 y) ≤ hmin * 2^X (states reachable from Γ0 satisfy it; reduce_spec only applies hAff to
PRun states, whose y-height is ≤ Γ0's). Report to coordinator.

Design of affMacroF (no Nat.find, no unbounded fallback):
* VS := maxEntry(input) * (2^X + 2): states over cap are treated as flagged (flagF) / stop simulation.
  Valid plays stay under cap: fired total ≤ 2^X (each unit costs ≥ hmin height).
* Fast path fastF per component (list cs, m = |cs|):
  - discrepancy WITHOUT δ: positive play from q0 = (1..1) for M+1 = classBound m + 1 steps; inversion
    roots z_j = rootW (w.take j) e_{w_j}; first pair j<j' with Q(z_j - z_j') = 0; δ := ±(z_j' - z_j)
    oriented positive (so k = 1, |δ| ≤ 2(1+2M) by |(z,e_i)| ≤ 2); check nullCheck, δ cap.
  - shear words: T_base = wu.rev ++ W ++ wu (functional row au of M), path words π_c from au to c
    (step [p,c] if M p c = -1, [p] if -2), T_c = π_c ++ T_base ++ π_c.rev, functional = row c.
  - coefficients cv: verified Gaussian solve (gsolve, recursive elimination, correct when injective)
    on the principal submatrix without the last index; cap |cv_i| ≤ Cramer bound (else none).
  - U = 1/|l| (l<0) or (2 + N)/|v_i0| with N = 2^X + 1 (no oracle search).
  - tail fuel classBound*(m*bδ+1)+1 (per class, b(z) determines z, b(z) ≤ (m-1) bδ);
    block fuel classBound+1; bisectLen U with sepBound.
Completeness (b) plan: inversion roots distinct; pigeonhole with card_classes_le; descent (every
nonneg norm-2 vector is rootW g e_a); stabilization => representatives with |coords| ≤ 1+2M;
separation via b(z') - b(z) = j bδ ∈ Z; counting lemma (per-class bound K => |T| ≤ M K);
flag at U via ≥ N letters and heights; components saturate, PD components finish (play_length).
- DESIGN CHANGE: entry caps (maxEntry) break frame-change equivariance (raw coordinates). Replace by a
  FIRED-TOTAL BUDGET 2^X (frame independent: pairings only): legal plays from heights ≤ hmin 2^X fire
  a total < 2^X. simPB/fastB/blockB/phase1B thread the remaining budget; a state whose fired total
  exceeds the budget counts as flagged / stops. Queried states are Γ_in with y-vector
  Γ_in y − Σ F_σ Γ_in σ, Σ|F| ≤ 2^X, so entries ≤ E (1 + 2^X) (R3).
- DONE: MacroF.lean (affMacroF with budget: simPB, firedSum, discF/playList/invRoot/findPair,
  stepWord/pathsStep/pathWords, ShearF/shearF, gsolve, emb, coeffF, cvB, bvBound, shearPreF, raF,
  raCostF, Uf, tailFuelF, blockB, flagX, fastB, compRunB, phase1B, affMacroF). CorrectF.lean:
  flagX_false, simPB_reach, blockB_sound, shearPreF_word, raF_sound, fastB_sound, compRunB_reach,
  phase1B_reach, **affMacroF_reach**. TransportF.lean: **affMacroF_tr**. All build.
- Next: CostF.lean (a), then completeness (b).
- DONE (a): CostF.lean: SmallV, Vw/Vq, cost_tposC_small, cost_flagC_small, WB (budget invariant),
  WB.fire/endState/small/init, parameter bounds (bdel, lev, Uf, sepBound, bisectLen, bvBound, cvB,
  raCostF, tailFuelF, word lengths), cost_simPB_le', cost_flagX_le, cost_blockB_le', cost_fastB_le',
  cost_compRunB_le', cost_phase1B_le', **cost_affMacroF_le**: (hO : ∀ v, SmallV V v → cost ≤ Co)
  (hA : |A i j| ≤ a) (hV : Vq n a E X ≤ V) (hΓ : entries ≤ E) → cost ≤ CF n a E X Co, any oracle.
  Macro changes for robustness: guard `y ∈ P → return Γ`; block fires only positive positions;
  over-budget block step returns the current state; honest ticks (preCostF, raCostF 5m³ products).
- NEXT: (b) completeness (AffSpecH under height hypothesis).
- DONE: Affine/Solve.lean: Inj, gsolve_spec (Gaussian elimination exact on injective systems),
  Inj.unique, cramer_bound (|x_i| ≤ k! B^k via Matrix.cramer + det_le).
- NEXT: Affine/Words.lean: rootW isometry/linearity/inverse, reflection words, shear words act as
  x ↦ x − (e_c, x) δ (shearF_words_spec), path words; then discrepancy existence, counting, completeness.
- DONE: Affine/Words.lean: refl/rootW linearity, isometry (rootW_isom), inverse (rootW_reverse),
  rootW_delta, rootW_reflWord, rootW_conj, rootW_shear, rootW_base, pathsStep_some', step_spec,
  pathWords_spec, discF_spec, **shearF_words_spec** (words act as x ↦ x − (e_c,x) δ).
- NEXT: Affine/Exist.lean: playList full length (positive level), inversion roots in Nset and distinct,
  pigeonhole (card_classes_le) => findPair/discF succeed, pathWords total (connectivity) => shearF some.
- DONE: Affine/Exist.lean: playList_spec (positive level), invRoot_mem, invRoot_injective,
  exists_cong_pair (pigeonhole), findPair_mem/isSome, discF_isSome, pathWords_total, **shearF_isSome**.
- NEXT: Affine/Count.lean: counting lemma (maximal incongruent subset), per-class injectivity of b,
  descent (every nonneg norm-2 vector is rootW g e_a), stabilization (representatives with |g| ≤ M),
  coordinate bound 1+2|g|, separation (block roots one per class).
- DONE: Affine/Count.lean: cong_trans, card_le_classes_mul (counting by classes), eq_of_cong_of_eval_eq,
  descent, exists_short_rep (stabilization, |g| ≤ classBound), abs_Q_e_le, abs_rootW_le.
- PLAN (b) remaining: Complete1 (solver matrix injective, cv Cramer bound, v = Σ cv_i row_i, shear word of
  shearPreF acts as x ↦ x + Σ e_i (e_{emb i},x) δ, tail count => raF some), Complete2 (discF null+cap,
  separation, bisection width, fastB completeness), Complete3 (components saturate/non-interacting,
  connCheck/gcmCheck complete, PD components finish, phase1B EndP, AffSpecH).
  Key simplification: at ℓ ≥ 0 the U-state is flagged because its fired total ≥ N = 2^X+1 > budget.
- DONE: Affine/Complete1.lean: solver_inj, coeffF_spec, vvec_decomp, coeffF_bound (Cramer cap),
  powWord/shearWordF/mats_shearWordF, rootW_shearWordF (x ↦ x + Σ e_i (e_{emb i},x) δ), tail_b_bound,
  tailSort_isSome, ncard_le_of_b_bound (counting with bounded b-values), **raF_isSome**.
- NEXT: Complete2 (helpers: regG ≥ 0 & ≥ length, height along runW, separation |N(tR)\N(tL)| ≤ M,
  N(Qfam U) ≥ 2^X+1 at ℓ ≥ 0, bisection width, blockB_complete, fastB_complete).
- DONE: Affine/Complete2.lean: regG_pos, firedSum_mats, Dfun_delta/Dfun_cong, Qfam_mem_iff,
  Dfun_lt_sep (via short reps), **sep_ncard** (≤ classBound roots cross between tL,tR), ncard_Qfam_ge.
  Pitfall: push_cast pushes casts into sums and breaks linarith atoms; use Int.cast_sub etc.
- NEXT: Complete3 (height_runW, bisectC_width, connCheck_of_conn, gcmCheck_of_frame, discF_null/cap,
  blockB_complete), Complete4 (fastB_complete), Complete5 (components, phase1B EndP, AffSpecH).
- DONE: Complete3.lean: bisectC_width, connCheck_of_conn, length_playList', discF_null, shearF_null,
  ev_sub_sum, height_runW, **blockB_complete**. fastB gained a check "no positive node of cs → return Γ"
  (needed: after simPB runs out of fuel the state may have p = 0 on cs, where v = 0 for every b);
  CorrectF/TransportF/CostF updated, all build.
- NEXT: Complete4: helpers (lexF/playG, chooseB_v_ne, gcmCheck_of_frame, two_le_of_aff, bisectC_isSome) and
  fastB_complete.
- DONE: Complete4.lean: fireG_lexF/playG_lexF/playG_cast/playG_smul, two_le_of_aff, chooseB_spec,
  chooseB_v_ne, bisectC_isSome, qfam_at_U, gcmCheck_of_frame, **fastB_complete** (on an affine component:
  fastB returns some r with EndP for cs, positive height, budget ev(r.1 y) ≤ hmin (bud − r.2), r.2 ≤ bud).
- NEXT: Complete5: components (compOf saturated & connected, non-interaction), PD components finish in
  simPB fuel, compRunB EndP, phase1B EndP (TPos or P exhausted), affMacroF_affSpecH.
- DONE: Complete5.lean (part): AdjP, cstep, compOf_eq, iter_sub/reach/closed, mem_compOf, mem_compOf_iff,
  adjP_symm. NEXT: conn_compM, compOf_congr (depends only on P-vectors), proper_of_conn, affdata_of_not_pd,
  simPB_PD (N-count), simPB_inv (budget), compRunB_complete, phase1B_complete, affMacroF_affSpecH.
- DONE: Complete5: nodup_compOf, compOf_sub', conn_compM, compOf_congr. Complete6: proper_of_conn,
  affData_of_not_pd, step_budget, simPB_inv, simPB_PD. NEXT: compRunB_complete (needs reading compRunB def).
- PLAN Complete7: gcm_compM_frame, compRunB_complete (simPB; PD ⇒ finishes via N_le; else affData_of_not_pd +
  fastB_complete), posR_reach_out (non-interaction), inv_step, phase1B_complete (invariant TPosR ∨ D ≤ 0),
  affMacroF_spec (Reach ∧ EndP under ev(Γ y) ≤ hmin 2^X). Then SpecF.lean: AffSpecH + theorem at cartan B.
- DONE Complete7 (compRunB_complete, posR_reach_out, inv_step, phase1B_complete, affMacroF_spec). NEXT SpecF.lean.
- DONE SpecF.lean (AffSpecH, affMacroF_affSpecH, affMacroF_affSpecH_le, ev_reach_le); all axioms standard. NEXT: CostPoly.lean: CF ≤ CFP n a (Nat.size E) X Co explicit polynomial (Z=2^W, W=n+a+s+X+1).

## Fueled macro: final status (2026-11-29)

All files build (`lake build QuiverMutation.Affine.SpecF QuiverMutation.Affine.CostPoly QuiverMutation.Affine.TransportF`);
no sorry/axiom/native_decide/admit in `Affine/`; `#print axioms` = [propext, Classical.choice, Quot.sound] for
every headline theorem.

- (a) cost: `cost_affMacroF_le` (CostF.lean, bound `CF n a E X Co`) and `cost_affMacroF_le_poly`
  (CostPoly.lean, explicit polynomial `CFP n a (Nat.size E) X Co`; `CF_le_CFP` via `bits_le`: the two bit lengths
  are ≤ (19n+12)W and 62W+2, W = n+a+size E+X+1). Hypotheses: inputs entries ≤ E, |A_ij| ≤ a, oracle cost ≤ Co on
  vectors with entries ≤ V, Vq n a E X ≤ V. Holds whatever the oracle answers.
- (b) correctness: `affMacroF_spec` (generic A; Reach ∧ EndP when ev φ (Γ y) ≤ hmin·2^X),
  `affMacroF_affSpecH` (cartan B; AffSpecH S y Γ0 (hmin·2^X)), `affMacroF_affSpecH_le` (coordinator's hypothesis
  form ∀ i, ev φ (Γ0 i) ≤ hmin·2^X ⇒ AffSpecH S y Γ0 (ev φ (Γ0 y))), `ev_reach_le` (plays lower y-height).
  Literal `AffSpec` is NOT provable for a fueled macro: it quantifies over every valid Γ agreeing with Γ0 on S,
  so ev φ (Γ y) is unbounded while the cost is bounded independently of heights. `AffSpecH` adds the
  hypothesis `ev φ (Γ.1 y) ≤ H`; reduce_spec only calls the macro on states reached by legal plays from Γ0,
  whose y-height is ≤ ev φ (Γ0 y) (ev_reach_le), so weakening its AffSpec hypothesis to AffSpecH S y Γ0
  (ev φ (Γ0.1 y)) should suffice (not done: AccelReduceProof is off limits).
- transport: `affMacroF_tr` (TransportF.lean).
- the unfueled `affMacro` and all its lemmas are unchanged.
