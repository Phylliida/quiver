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
