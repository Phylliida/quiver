# LinN assembly journal

## Agent A–D

* 2026-11-30: start. Read LINN-BLUEPRINT.md. Next: read Lin28/Strategy.lean, LinN/Batched.lean, PhaseCost, CausalN, Lin28/Final.lean (krun_of_firings, reset_pattern).

## Agent E–G

* 2026-11-30: start. Read LINN-BLUEPRINT.md (whole), reduce-n-power.txt n⁵ part (lines 981–1450), INSIGHTS RN/RN5.
  Next: read LinN/Certificate, Count, CausalN, Budget, Geometric to learn the abstract interfaces; then write
  LinN/GroupsN.lean with abstract group combinatorics (step E).
* Design (A): `CfgN` with fields `st cur I bat rst aff` (field `bat` = blueprint's `B`, to avoid clash with `B : Mat n`).
  Nodes of the fold = all of `Fin n`, with `AS` = Gram matrix on `S = low y` extended by the identity
  (GCM under `Clean`), `pS` = pairings extended by `0`, `hαS` = heights on `S` (1 outside): no subtypes, and
  `AS`/`hαS` frozen while `S` is. `bcfg c y` = the BCfg view if `cur = some y` and `GoodN` holds, else fresh
  (robust: progress needs no global invariant). `FoldStep c c' y k σ`: BStep from `bcfg c y`, state = fireV
  (or unchanged at a round), control from the BStep output unless the bin of `y` drops (then cleared).
  `LStepN` = blocked | within | fold; `CountedN` same with `IsMacro k`.
* Committed defs (StrategyN), sent API names to main. Next: basic lemmas (AS_gcm, pS_fire, GoodN step, bcfg_of_step,
  fold_data), then step_shapeN & ports, then progress/halt/exists_halt.
* Design (E, abstract): `RunCore ι α` (T, g, ht, bin, Pos, Comp, hmin, H0; `CausalHypN` on [0,T], `bin_half`),
  per-position `Resets C ℓ` (Rs = end times of completed resets, st, K, Lst = last completed reset of each fold
  call; `K_low`, `phase_quiet`, `call_quiet`, `clean`). Defined: `FailPos`, `fail` (first failure step ≥ st R, or T),
  `anc`, `ref` (max reset end ≤ fail), `key : Option ℕ` (none = terminal), groups, sG/tG/uG, dG/lamG/logM.
  Theorems planned: ref ∈ Lst, #groups ≤ |Lst|+1, overlap ≤ n (first-anchor injectivity), disjoint [tG,uG),
  anchor ratio ≤ 2^logM via causal_chain_N at tG, sums via overlap_telescope, segments ≤ #groups + n|Ex|.
  Then SegData (firing data) → SegHyp per segment → cert_count. Writing GroupsN.lean part 1 now.
* Coordinator relayed StrategyN names. Mapping planned: Rs = {t+1 : ResetDone g ℓ t}, st R = phStart g ℓ (R−1),
  K R = resetPat g ℓ (R−1); phase_quiet from CalmFold on [s,t]; K_low from PattProps (K ⊆ low) + frozen low roots.
* GroupsN part 1–2 compile: fail/anc/ref/key, ref_mem_Lst, card_grps, group interval lemmas, overlap_le,
  overlap_lam. Next: RunCore height lemmas, anchor_ratio (M_G), sums, segments.
* StrategyN: fold facts (AS_gcm, pS_fire, fold_view, bcfg_of_fold, step_shapeN, ht/bin), runs (noncalm_cardN,
  noncalm_leN, frozenN, never_returnN, calmFold_of_cur, call_sepN) compile. Next: progressN/halt_piN/exists_haltN.
* GroupsN part 3 compiles: RunCore (X, L, fpos, Lc), dG/lamG/logM, anchor_at_ref, anchor_ratio (M_G, both
  failure kinds), sum_overlap, sum_dG, sum_lamG, sum_logM, segIdx/segs, card_segs, sum_segs.
  Next: SegData (firing data), enumeration of a segment, SegHyp instance, seg_bad via cert_count.
* StrategyN complete for A (progressN, halt_piN, no_round_round, exists_haltN); committed d7f014c1.
* B plan (ProjectN): kkN/nnN (choice of kind/node), window_frozen, brun_window (G t = bcfg (g t) ℓ, A = AS at s),
  kindOf + BStep.kind_eq ⇒ fold_kind_unique, counted_kind; phase_costN (≤ 6n²); phase_back (backward walk to the
  phase start, = phStart); reset round = lastRound via rst_back; reset_props (pattern, fired, fairness, frozen).
* ProjectN part 1 compiles: kkN/nnN, kindOf/BStep.kind_eq, fold_kind_unique, counted_kind, firesAt_unique/data,
  window_frozen/low/AS/hαS, brun_window, good_window, gcm_window, window_view, phase_costN. Next: part 2
  (phase_back, phStart_eq, fresh_after_reset, psdOn_AS_of_psdSel, structure ResetData + reset_data).
* GroupsN.lean complete (≈1070 lines, compiles, no sorry): SegData, enum, segHyp (SegHyp instance per segment,
  anchor field via anchor_ratio + height telescoping), seg_bad (≤ 10|ι|+10 per segment). Committing.
  Next: BudgetWire.lean (F, abstract): Q, U_R data → tail inequality → geometric count per (group, charge pos).
* ProjectN complete (committed 0c1123cf): reset_data/ResetData (pattern, fired, fairness, frozen), phase_back,
  phStart_eq, fresh_after_reset, phase_costN. Sent API to main. Next C (EpochN): counted_le, phases_le, counted_total.
* EpochN (C) compiles & committed: BStep.rst_of_fresh, phEnd/phEnd_spec/phEnd_window, counted_le, phases_le,
  counted_total (needs only the reset bound 4·10⁶n³(X+1) from E–F). Next D (CausalWire): CompN, causalHypN_of_run,
  causal_chain_stateN.
* BudgetWire.lean compiles (no sorry): Tj, charge, Good, goodj, BudData (Q, U), tail (n⁵ (6.1) via
  disc_telescope), good_count (geometric_count'), sum_qG, bad_group, good_group, resets_pos. Committing.
  Coordinator: ProjectN.lean (reset_data, firesAt_data, …) landed. Next: FinalN.lean abstract totals, then wiring.
* CausalWire (D) committed e14f6883: CompN, rootsN, step_partnerN, comp_dropN, causalHypN_of_run, causal_chain_stateN.
  Appended imports to QuiverMutation.lean and 17 #print axioms lines to Tests/Axioms5.lean; strict closure clean
  for all four modules; full library build running in background. Next: axioms check, blueprint status, report.
* Full library build OK; check_axioms part 5: 177/177 OK; strict closure clean (137–141 modules). Wiring committed
  b6d0d8ba; blueprint assembly section updated (A–D done). A–D complete.
* TotalEG.lean (abstract RunDataN, total_resets: Σ_ℓ |Rs_ℓ| ≤ 4·10⁶ n³(X+1)) committed. FinalN.lean will hold
  linN_main. A–D all landed (CausalWire: causalHypN_of_run). Next: wiring file WireEG.lean: RunCore from a run,
  Resets/SegData/BudData per ℓ, globals (Lst_le, Ex_le, Q_le), then FinalN: resets bound + counted_total.
* Coordinator: exact remaining target = `#{t<T | ∃ℓ, ResetDone g ℓ t} ≤ 4·10⁶ n³(X+1)`; then counted_total.
  Wiring plan: WireCoreEG (coreN, resetsN, Lst/Ex bounds), WireSegEG (segN), WireBudEG (Q = ∏ 2·h_old/h_new over
  non-fold steps changing ℓ; U = U_{K_R} with frozen roots σ₀ = roots at R; U_step adapted from Lin28.pot_step,
  U_end via a KRun of the phase), FinalN (RunDataN instance, reset bound, linN_main).
  Note: Q doubles at every Ex step, so Σ log Q ≤ 2E + nX (not E + nX); TotalEG adjusted accordingly.
* WireCoreEG.lean compiles: coreN, RsN/resetsN (all Resets fields from reset_data), Lst_sep/Lst_card_le
  (never_returnN), ExN, ExN_move, sum_ExN_le. TotalEG: Q_le now ≤ 2E + nX (direct final arithmetic). Committing.
  Next: WireSegEG (SegData from FiresAt/firesAt_data/clean_obtuse/fairness).
* WireSegEG.lean compiles: firedN/ampN, segN (all SegData fields). Committing. Next: WireBudEG (QN, UN, U_end via
  KRun of the phase, U_step: firing/move cases after Lin28.pot_step, U_nonneg via UK_ge_wired).
* WireBudEG part 1 compiles: PK_member/PK_obtuse/PK_pivot/PK_sub_smul, UK_move (Euclidean step on ℓ:
  U' ≤ 2(h/h')U; compression tall/short, sign reversal, plain, after Lin28.pot_step). Next: ExN_cases, QN, UN,
  krunN, budN fields, sum_logQ.
* WireBudEG + FinalN compile. **linN_main and linN_main_simple proved** (FinalN.lean), via runDataN →
  RunDataN.total_resets → resets_le → EpochN.counted_total. Axioms: 19 checks, standard only (propext,
  Classical.choice, Quot.sound). Strict closure: 153 modules, forbidden []. Full library build running; then commit
  and update the blueprint assembly section.
* Library root `QuiverMutation` builds with the new imports (`lake build QuiverMutation` reports a failure only in
  the untracked, unimported `SmallCancel/Certificate.lean` of another agent, picked up by the lib glob).
  `check_axioms.sh 5`: 196 reports, 0 problems. Blueprint assembly section updated (E–G done). Committing.
* Full `check_axioms.sh`: 594 reports, 0 problems. Agent E–G done; final report sent.
