# LinN journal (Theorem N formalization helper) — started 2026-11-30

## Session 1
* Read sources: prover-logs/reduce-n-power.txt, PROVER-PROMPT-NEXPONENT.md, INSIGHTS RN, LIN28-BLUEPRINT.md.
* Next: read Lin28/Local*.lean, Strategy.lean, Causal.lean, UGPattern/UGRel/UGFinite to learn definitions.
* Read Lin28/Local.lean, Strategy.lean (LStep, phases, ResetAt), Causal.lean, UGStrategy/UGRel (pairing-level
  UG model), UGFinitePlay (S A, N_fire, play_length with (s+1)^3: the firing half of Lemma 2.1 already exists),
  Affine/Classes + Complete6 (Q_eq_zero_of_psd, proper_of_conn, affData_of_not_pd).
* Lemma 2.1 plan (no classification-free O(r^2) bound found; chose a "classification-light" route):
  - |U| <= 8: distinct positive roots are distinct mod 2 => |R(U)| <= 2^|U| - 1 <= 4|U|^2 (255 <= 256 at 8).
    This removes E6/E7/E8 root counting (no E8 lattice).
  - U disconnected: split, strong induction on |U| (Finset-supported roots inside a fixed ι).
  - U connected, |U| >= 9: longest path P; forbidden configs (cycle/chord, D~4, D~m, E~6, E~7, E~8) force
    U = P (A) or U = P + {u}, u ~ p_1 (D); embed into Z^(|U|+1) by b_k = f_{k+1} - f_k (and f_1 + f_0 for u);
    norm-2 vectors of Z^N number <= 2N(N-1) <= 4r^2.
* Next: write LINN-BLUEPRINT.md and commit.
* Blueprint committed (f773e185). Starting LinN/RootBasic.lean: RS, mod-2 bound, split, induction skeleton.
* RootBasic.lean and RootConfig.lean build (mod 2, split, induction skeleton; path/chord/cycle/D~ lemmas,
  config_false with decide for E~ null vectors). Writing RootStruct.lean (longest path, case analysis).
* Coordinator message: Lin28 global layer complete (lin28_main hypothesis-free). IsMacro counts PSD-macro
  selections only; firings inside PSD blocks are uncounted and (F) is not formalized. => Lemma 2.2 must bound
  ALL steps of a phase (batch firings + finite-component firings + one per affine macro-firing).
* Coordinator message 2: reduce-n-power.txt now has an n^5 proof (line ~981, INSIGHTS "RN5"). Priorities 1-4
  unchanged. Certificate lemma: anchors may vary per reset; each reset's anchor gets depth 0 given an M bound
  (<= 10 improvements per position, <= 20n bad resets per segment). Final assembly target: 3e7 n^5 (X+1).
* **Lemma 2.1 done**: RootBasic (175) + RootConfig (225) + RootStruct (343) + RootCount (353) = ~1100 lines.
  `card_S_le` (|S A| <= 4 r^2), `play_length_sq` (plays <= 4 r^2), standard axioms only. Committing.
* Next: Batched.lean (§1.1 model, Lemma 1.1) then PhaseCost.lean (Lemma 2.2, bound ALL steps of a phase).
* Design for §1.1/2.2 (firing-level model so it matches Lin28's LStep style): BCfg = p, h, I, B (batch),
  rst, aff (affine block in progress). Steps: round (J = positive nodes; I := I ∪ J if PSD else reset batch),
  batch (fire min B; completed reset empties I), fold (fire positive σ whose component in I is PD),
  affStart/affCont (firings inside a non-PD component of I; one block = one macro-step).
  Macro-steps = batch + fold + affStart. Lemma 2.2 counts per component of the final PSD set F
  (stutter plays on D, or on D ∩ I(t_c) for affine D), with the affine facts proved for Finset supports.
* Writing LinN/PSDComp.lean (PDon, components, proper subsets of connected PSD non-PD sets are PD,
  stutter_play).
* **§1.1 / Lemma 1.1 / Lemma 2.2 done**: PSDComp.lean, Batched.lean, PhaseCost.lean. `phase_cost`:
  macro-steps (batch + finite-component firings + affine blocks) of a phase <= 4n^2 + 3n; `phase_cost_six`
  (<= 6n^2 for n >= 2). `fairness` (first-batch firing with amplitude >= initial pairing), `fired_inv`,
  `round_disjoint`, `step_pos`, `good_step`. Standard axioms. Committing.
* Next: Lemma 6.2 (certificates; anchors may vary per reset — read the n^5 part first), then 7.1, 4.1-4.3.
* Read n^5 part (lines 981-1530). Lemma 5.2 (multi-anchor) = Lemma 6.2 with anchor i_b per reset, depth-0
  certificate from "anchor total amplitude on [s_b, T) <= M"; <= 10 improvements per position; discard final
  10 resets; <= 10n + 10 exceptions (also <= 20n, covers n^6 version). Writing LinN/Certificate.lean
  (abstract SegHyp, propagation lemma 4C_d, certificate state by recursion, potential sum (10 - depth)).
* **Lemma 6.2 / 5.2 (multi-anchor) done**: Certificate.lean `cert_count` (<= 10n + 10 bad resets per segment),
  `propagate` (4C_d). Standard axioms. Next: Geometric.lean (Lemma 7.1), Budget.lean (4.1-4.3).
* **Lemma 7.1 and Lemmas 4.1-4.3 done**: Geometric.lean (`geometric_count`, `geometric_count'`), Budget.lean
  (`UK_ge(_wired)`, `UK_step`, `UK_end_le`, `UK_sign_reversal(_wired)`, `UK_compression_short(_wired)`,
  `UK_compression_tall`, `disc_step`, `disc_telescope`, `future_budget`). Standard axioms. Committing.
* Next: Lemma 3.1 (causal chain 1 + 2ΔL), then counting arithmetic for n^5 (§3-§8 of the n^5 part).
* **Lemma 3.1 done**: CausalN.lean `causal_chain_N` (log2(H/h_i(t0)) <= 1 + 2ΔL), abstract over CausalHypN
  (partner not taller except at compressions, compression divides the height product by 4). Committing.
* Next: update blueprint status; then counting arithmetic for the n^5 assembly (§3-§8 of the n^5 part).
* Count.lean (overlap_telescope, good_sum, n^5/n^6 totals) committed. Imports appended to QuiverMutation.lean,
  33 #print axioms lines appended to Tests/Axioms5.lean. Full library build OK; check_axioms.sh: 558 reports, 0
  problems; check_closure --strict clean on all final LinN modules. Blueprint status + assembly checklist written.
* Coordinator asked for the full assembly (state-level batched strategy -> linN_main, n^5). Context is long, so
  per the coordinator's fallback I wrote an exact handoff (blueprint "Assembly: exact status and next steps",
  steps A-G with the Lin28 declarations to reuse) and stopped. Assembly steps A-G not started.
