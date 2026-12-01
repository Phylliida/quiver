# Lin28 global layer (prover log 28 §1, §6–§10) — journal (helper: global)

## 2026-11-30 start
- Owned files: lean/QuiverMutation/Lin28/{Causal,Strategy,Count,Final}.lean.
- Other agent (local layer): Lin28/Local*.lean + docs/lean-ug/LIN28-BLUEPRINT.md.
- Step 1: read prover-logs-28.txt (all), V12 prompt §2, log 27; then Lean infra.
- Read log 28 fully. Now V12 prompt §2 (defs) and log 27.
- Read V12 §0–§2, log 27. Now looking at Lean infra (UGPattern, UGRel, AccelReduce, AccelPoly).
- Math check of §6–§8 (first pass): causal chain OK; chain of distinct positions has s+1 ≤ n, so the bound is
  actually log₂(H/h_i(t₁)) ≤ n + L(t₀) − L(t₁) (log 28's n+1 is loose but correct). §7 telescoping OK.
  §3: D = max{1, 2310−P} equals 2310−P whenever h(y) ≥ max_K h (P integer < 2310), so D_start−D_end ≥ T holds.
- Plan for Causal.lean: abstract run g : ℕ → ι → α, height ht, positive-pairing predicate Pos; strong induction
  on first-modification time with invariant H ≤ 2^|C| · Π_{C\{i}} r_k · h_i(t₀), r_k = h_k(t₀)/h_k(t₁).
- Now: check Lean env (lakefile, Mathlib lemma names), then write Lin28/Causal.lean.
- Message from main: §6–§8 checked by hand, no gap; partner bound per move type confirmed; same-bin pairings
  are 1 or 2 only. Agrees with my first pass. Proceeding to write Causal.lean.
- Wrote Causal.lean draft; building QuiverMutation.Lin28.Causal (background).
- Causal.lean builds clean (causal_chain_mul/log/L/L'). Committing; checking for blueprint.
- Blueprint LIN28-BLUEPRINT.md appeared (commit 6fb5467). Local interface: PK/defK/FK on pairings, KStep,
  reset_contraction, amplitude_propagation (FK ≤ 21 + log₂ C), FK_sign_reversal (≤12), FK_compression_*.
  Inputs I1–I3 (PE, dominance, imaginary direction) are hypotheses of local lemmas.
- Now: survey existing Accel strategy infra (AccelPoly, AccelConcrete, AccelRun, AccelRel) for reuse in Strategy.lean.
- Existing infra: Accel.St/macroNew/Fire/TPos (AccelConcrete), UGStrategy/UGRel (pairing-level witnessed
  folding), red_rel (concrete reduction → PSD macros ≤ ubd). Log 28's strategy (bin order) is new.
- Decision: three levels. (A) Count.lean: abstract counting lemmas (episode-ratio telescoping, per-episode reset
  bound from a potential with contraction/amplitude/increase hypotheses, sums, final arithmetic). (B) trace
  model of the strategy on concrete states. (C) concrete strategy + termination. Start with (A).
- Per-episode bound plan: windows of 2r−1 consecutive resets; "dirty" = contains an exceptional op; each op
  makes ≤ 2r−1 windows dirty ⇒ first clean window m₀ ≤ (2r−1)E; then G(t) = F(t) − Σ inc telescopes.
  Gives N ≤ (2r−1)E + 2r + (M+I)/c ≤ 20(E+1) + 7200(M+I) (needs M, I ≥ 0; M = 21 + log₂R_ε, R_ε > 1).
- Wrote Count.lean part 1 (episode_ratio_sum, dirty_card, episode_reset_bound(')); building.
- Count.lean level A builds: episode_ratio_sum, episode_reset_bound('), pair_reset_bound, card_patterns_le, reset_total_bound, macro_bound. Committing.
- Local layer is in (Local.lean, LocalHeights.lean): KRun, phase_reset_contraction, FK_after_central
  (PropData needs distance fn d / neighbour nb on K ⇒ K connected), FK_sign_reversal, FK_compression_*.
- Design of the concrete strategy (Strategy.lean): Cfg = (Γ : St B φ, ℓ : Option (Fin n), I : Finset (Fin n)).
  LStep constructors: blocked (Euclid on blocking pair), macroFire (σ ∈ I), select (least σ in low(y); PSD test
  via gram Γ (low y); reset clears I), within (Euclid on within-bin pair when bin has no Bad root).
  FoldRoot y = Bad y ∧ Clean(bin y) ∧ y least Bad in its bin. Observations: thickness of all Euclid steps from
  Accel.f3 (αh(x) ≥ h(y)/2 in both cases); every Euclid step changes the bin vector (thick single-root move
  halves the height; compression: 4h(a)h(b) < h(x)h(y)); so dominance (I2) is NOT needed globally; inputs
  needed: (I1) PE and (I3) imaginary direction only.
- Now writing Strategy.lean part 1 (defs + per-step facts).
- Strategy.lean part 1 (defs, LStep, IsMacro, bin arithmetic) written; building.
- Strategy part 1 builds. Writing part 2: Setting structure, FireStep/MoveStep, step_shape, heights, partner, bins, binsum decrease.
- Strategy part 2 builds (step_shape, step_ht_le, step_partner, step_bin_le, move_binsum_lt, clean_obtuse). Committing. Next: part 3 = runs, calm steps, frozen lemma, progress/termination, Π_φ at halt.
- Strategy part 3a builds (progress, halt_pi, exists_halt, Run). Writing 3b: run monotonicity, Calm, noncalm count, frozen lemma, separation counting lemma.
- Strategy 3b builds (run_ht_anti, Calm, noncalm_card, frozen, sep_card, binsum_le). Committing.
- Plan for the per-pair analysis: single time-indexed potential F(t) = FK(PK K v_t p_t) with v_t chosen from the
  Gram matrix of the K-roots at t (constant inside an episode). Abstract lemma `pair_total` (Count.lean): all
  resets of a pair in time order (a m < b m ≤ a(m+1)), break predicate brk (K changed between m and m+1);
  peel off the first episode by strong induction; gives N ≤ 20(E + B) + 7200(21B + Σ_starts ρ + Σ inc).
  Then `pair_final` with causal-chain telescoping over episode starts.
- Count.lean: pair_total, single_episode, phase_or_gap, pair_final build. Committing. Next: Strategy phase invariant + pattern selection (connected witness, distance fn).
- Next (Strategy part 4): (A) exists_conn_witness: minimal-card sub-witness is connected, BFS reach sets give
  the distance fn d ≤ |K|−1 and neighbours nb required by Local.PropData; reset_pattern via Accel.pat_gram on
  the subtype low(y). (B) phase_inv: InPhase g y s t (all steps in [s,t) are calm firings of y keeping
  cur = some y, I ≠ ∅) and every node of I_t fired in [s,t). ResetAt includes cur' = some y, I' = ∅.
- Message from main: local layer now input-free: LocalPE.lean (pe_bound, PK_lt_of_tall), LocalWired.lean (wired versions: phase_reset_contraction_wired, imaginary_direction_wired, FK_sign_reversal_wired, FK_compression_short_wired). FK_compression_tall not wired (my P_K(x) ≤ 0). generic_of_chamber. Will consume wired versions so the final theorem is hypothesis-free.
- Strategy part 4 builds: phase_inv, ResetAt, select_reset, reset_phase. Committing. Next: reset_pattern + Final.lean per-pair analysis using LocalWired.
- Final.lean part 1 written (Fpot, vK, incE, pivot_unique, step_cases, PK_pivot_nonpos, pot_step using FK_sign_reversal_wired / FK_compression_short_wired / FK_compression_tall). Building (background; LocalWired deps may need building).
- Final part 1 builds (pot_step: one-step potential bound, fully wired, no inputs). Committing.
- Final part 2a: reset_pattern/pattAt/Charged/charged_props, krun_of_firings (KRun from a firing-only stretch with K fixed), phase_contract (Q2) via phase_reset_contraction_wired.
- Final 2a builds (reset_pattern, pattAt, Charged, charged_props, krun_of_firings). Committing; next 2b: phase_contract, window_amp.
- Final 2b builds: phase_contract (§3 contraction along the phase) and window_amp (§4 amplitude over 2R+1 phases). Committing. Next 2c: causal chain at episode starts, counts, pair_bound.
- Plan 2c (pair_bound): index resets of (ℓ,K) by orderEmbOfFin; choose! pivots σf and phase starts sf;
  a m = sf m, b m = rr m + 1; brk m = some K-position moves in [rr m, rr(m+1)); F = Fpot, inc = incE;
  helpers: nomove_cover (K fixed across phases+gaps without breaks), low_of_fixed, FK_nonneg,
  connData_congr, episode_start_ratio (causal_chain_L' on g(min t T)), break/Euclid counts via noncalm steps.
- pair_bound first half compiles (indexing, phases, hph/hgap/hcontr/hamp). Writing second half.
- pair_bound COMPLETE (no sorry). Committing. Next: Strategy part 5 (never_return, fresh-select separation), then Final macro count + main theorem.
- Strategy part 5 builds (never_return, FreshSel, fresh_sep). Committed. Next: Final macro count.
- psi_step, macro_class build. Next: macro_count + lin28_main.
- resets_bound and macro_count build (no sorry). Committed. Next: lin28_main (existence + Π_φ + bound) and axioms check.
- lin28_main builds; #print axioms: propext, Classical.choice, Quot.sound only. Committed. Next: derive Generic from chamber (drop Setting.gen), variant with hsimple, imports + Tests/Axioms5.
- Setting no longer carries genericity (Setting.gen := generic_of_chamber; Strategy imports LocalPE, PSDsel now
  uses Accel.gram explicitly to avoid the Lin28.gram name clash). Added lin28_main_simple (h_min from target
  simple roots via Accel.height_ge_of_simple). Final.lean header rewritten.
- Appended 4 imports to lean/QuiverMutation.lean and 24 #print axioms lines to Tests/Axioms5.lean; root build
  running in background. check_closure on my modules: clean (130 modules, nothing forbidden).

## Status summary (2026-11-30)
- lin28_main / lin28_main_simple: UNCONDITIONAL (standard axioms only). Count is in PSD-macro selections +
  Euclidean macro-moves (the Accel.MacroUG currency); (F) for executing a PSD macro is not formalized.
- Log 28 §6–§9: no mathematical gap. Made explicit: chain has distinct positions (n, not n+1); B−1 ≤ #bin-change
  steps (frozen lower bins); within an epoch the fold never returns to a root (never_return), which is what
  "each position is folded at most once per epoch" needs; macro count via |I|-potential + fresh-selection
  separation instead of "≤ 2(n+1)^4 per phase".
- Root module built (unrelated untracked KLR/Explicit/Support.lean fails, not imported by the root). Tests/Axioms5: all 24 Lin28 global lines report [propext, Classical.choice, Quot.sound]. Final commit.
