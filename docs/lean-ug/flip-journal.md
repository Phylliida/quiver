# Flip rule (WP2) Lean journal

Task (2026-11-29): new file lean/QuiverMutation/UserImpl/RulesFlip.lean: `FlipFires U ψ C` at the selected move
(first move of `adjMoves n` passing `AdjTest U ψ C`), soundness `flipFires_contra` mirroring `pairFires_contra`
(RulesPair.lean:202). Math: PROVER-INSIGHTS.md §R6.2, prover-logs/prover-logs-5.txt. Don't edit RulesProgram.lean.

## Log
- Start: read TERMINATION-LEAN-BLUEPRINT WP2, PROVER-INSIGHTS §R6.2, RulesPair.lean.
- Read WP2, R6.2 (prover-logs-5 not in repo), RulesPair.lean. Proof design (discrete, no limits):
  * transport to the obtuse end's coordinates (copy of pair_pos_of_obtuse's block): B0 = quiverOfGram G, φ > 0.
  * Lemma M: g : ℤ → ℝ, g(j+2) = α g(j+1) − g(j), α ≥ 2, g ≥ 0 far left, ≤ 0 far right ⇒ g nonincreasing
    (a rise d_j > 0 propagates: forward if g_{j+1} ≥ 0, backward if g_{j+1} < 0, since d_{j+1} = d_j + (α−2)g_{j+1}).
  * Lemma H: heights with D = h0²+h1²−α h0 h1 > 0 and h1 < h0 are strictly decreasing (local min > 0 or local
    max < 0 forces D ≤ 0) and change sign (|d| ≥ √D while same sign).
  * WNN: bi-infinite chain e (e_j real roots, e_{j+2} = α e_{j+1} − e_j) with such heights ⇒ for every w ∈ W and
    coordinate i, (w e_j)_i is nonincreasing (finite inversion sets + injectivity from strict heights).
    u = 2m − αp = e_0 − e_2 for e_0 = m, e_1 = p (D > 0 from pair_pos_of_obtuse, h_p < h_m from AdjTest);
    v = p + k = e_0 − e_1 for e_0 = p, e_1 = −k (b = −A(p,k) ≥ 2, D > 0 automatic).
  * DESC: x, y integral, all W-translates nonneg ⇒ ⟨x,y⟩ ≤ 0 (reflect x at simples with positive pairing;
    coordinate sum drops by ≥ 1; at the end ⟨x,y⟩ = Σ y_i⟨x,e_i⟩ ≤ 0).
- API: Accel.chain/chain_props (AccelRoots), posSys_inv_finite (NoStuck:407, w0 = 1), mem_adjMoves, adjGram_apply,
  IsUnitri.lower, strictAnti_int_of_succ_lt, Set.Finite.preimage. Writing RulesFlip.lean part 1: rec_noninc (M),
  rec_heights (H), biChain (bi-infinite chain from two Accel.chains), biChain_noninc (WNN), wnn_bil_nonpos (DESC),
  flip_core (in obtuse coordinates).
- Part 1 (int_ind, rec_noninc, rec_heights) compiles. Writing part 2 (biChain, biChain_noninc, wnn_bil_nonpos, flip_core).
- Part 2 compiles (biChain, biChain_noninc, wnn_bil_nonpos, flip_core). Writing part 3: obtuse_frame (copy of pair transport), FlipFires, flipFires_contra.
- DONE: RulesFlip.lean compiles (FlipFires, flipFires_contra + lemmas). Registered root import + 7 #print axioms;
  check_axioms 1,2,3 OK (14529 constants, standard axioms). Not wired into the loop (coordinator's RulesGen.lean
  will import FlipFires / flipFires_contra). Committing.
