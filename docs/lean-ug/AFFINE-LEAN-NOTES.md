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
