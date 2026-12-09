# MIRA2S journal (Stair26 growth source)

## Goal
`GrowthSource` instance `stairSource` from Stair26 (Mira-Cult/math, after Kapila's 51-state beeper):
(1) transcribe the 26-state table in the library TM format + `decide` check against the table string;
(2) prove Stair26 beeps forever from blank tape (own proof, following their skeleton);
(3) beep times eventually dominate every F_α (α<ε₀) in `GrowthSource` form;
(4) `stair_independence`, `stair_family_mutEquiv` by instantiating `PAIndep/Family.lean`.
Lean dir `lean/QuiverMutation/PAIndepStair/`; blueprint `docs/formalization-survey/mira2/STAIR-BLUEPRINT.md`.

GrowthSource fields (PAIndep/Family.lean:35): `stage : ℕ → ℕ → Bool`, `computable : Computable₂ stage`,
`total : ∀ n, ∃ t, stage n t = true`, `dominates : ∀ α K, ∃ n, K ≤ n ∧ ∀ t ≤ E0.F α n, stage n t = false`.

## HANDOFF (keep current) — 2026-12-08, MIRA2S2: ALL GOALS DONE
Everything builds: `lake build QuiverMutation.PAIndepStair.CheckAxioms` (prints axioms; all headlines
[propext, Classical.choice, Quot.sound]). Files (lean/QuiverMutation/PAIndepStair/):
* ordinal half (MIRA2S): Table, Word, Sigma, Closure, Cut, Greedy, Battle, PlayOrd, PlayNorm, Plays,
  PlayHardy, Markers, StairGrowth (stair_battle_long).
* machine half (MIRA2S2): StairSem (Go, tb, stp/nrm tactics, glyphs, gsw, settled), StairLoops (sweeps),
  StairCopy (copy-loop iterations), StairFifo (positive/terminal FIFO block lemmas), StairCmp (opening,
  comparator), StairCut (cut_pos'), StairCutLaw (restart, blank_law, cut_law).
* assembly (MIRA2S2): StairZip (zipper simulation, primrec_stairStage, step_run), StairSource (reach,
  totality, domination, stairSource), StairMain (stair_never_stops_beeping, stair_beeps_slowly,
  stair_family_mutEquiv, stair_family_computable, stair_family_skew, stair_independence,
  stair_pa_independent).
Nothing remains for the stated goal. Possible polish: speed of StairCmp (≈60 s), exact step count 40 for the
blank start (not needed; Go hides step counts).

Earlier MIRA2S plan text (historical names, phase map) is superseded by the MIRA2S2 design section below.

## MIRA2S2 machine-half design (2026-12-08, successor agent MIRA2S2)
Configs `C q L R := ⟨q, Tape.mk' L R⟩` (ListBlank ℕ, head = R.head). `Go c c' m := ∃ n, run n c = c' ∧
marks n c = m`. Glyph lists in CHRONOLOGICAL order; left tape (nearest first) = `lt chron` (glyph ↦ [v,t]),
right tape = `rt phys` (glyph ↦ [t,v]); `rt (reverse l) = reverse (lt l)`. Word glyphs: `gsw W₀ :=
flatten (W₀.map (U :: X^w))`, zero-led `W₀ = 0 :: W` (protected UU = implicit leading 0). Settled W =
`C 0 blank (app (0::0::rt (gsw (0::W)).reverse) blank)`.
Copy-loop abstraction: `St A (g :: L) := C 5 (cons g.t (app (lt L) blank)) (cons g.v (app (rt A.reverse) blank))`
(row5 at V of source g; A = older chron glyphs, L = window ++ frontier ++ coupons). Iteration lemmas (Q true
glyphs X/U): positive `St A (g::Q++O::Os) → St (A++[g]) (Q++g::Os)`; terminal (frontier G, coupons O^r):
X,r≥1 → Q++[X,G]++O^{r-1}; U,r≥2 → Q++[U,X,G]++O^{r-2}; U,r=1 → Q++[U,G]; r=0 → Q++[G]; end
`St A [G]` → settled (1 step). Delayed delimiter = positive U iteration started at row2 (after 1st step).
Comparator: smoothness ⇒ every tested digit ≥ c-1; each test restores exactly c-1 loans, then low (=c-1,
accept y = s_i) or high (≥c, new loan digit chron X^{u-c} G^{c-1} X). Files: StairSem (semantics, step
tactic), StairLoops, StairCmp, StairCopy, StairRestart, StairCutLaw; then StairSource, StairMain.

## Current state
2026-12-08: ordinal half complete through stair_battle_long (see HANDOFF). Machine half + assembly remain.
MIRA2S2 started machine half (design above). DONE (compile): StairSem (Go, tb, stp tactic, glyphs, gsw,
settled), StairLoops (collect, loans, scanG, backG, skipX, walkV0, restoreG, upath, xpath, fwd, sweep;
tnorm tactic), StairCopy (Sx, S2, copyX, copyU2, copyU, toS2, termX, termU2, termU1, extX, extU2, finish).
StairFifo (extRun, copyRun, termXRun, win, posBlocks, termBlocks) and StairCmp (Cmp, restoreIter,
restoreLoop, lowFinish, highFinish, comparator, opening) compile. StairCut (split_high, smooth_step,
cut_pos'), StairCutLaw (restart, blank_law, **cut_law**: Smooth W → Go (settled W) (settled (nextW W))
(if allZero W then 2 else 0)) BUILD OK, axioms standard. MACHINE HALF DONE.
StairZip (zipper zstep/zit, toCfg_zstep, step_run = never halts, primrec_stairStage, stairStage_iff) OK.
StairSource (Wq, zc, settled_ne, reach, zc_unbounded, marks_unbounded, stairStage_total,
stairStage_dominates, stairSource) and StairMain (headlines) compile; CheckAxioms updated, all standard
axioms. Scratch StairTest.lean retired to lean/old/PAIndepStair/. DONE (new files 1815 lines).
Validation scripts (not part of proofs): /tmp/mira2s-scripts/{sim.py,sigma.py,norm.py}.

## Plan (see blueprint §4 for files)
1. Table.lean (transcription + own parser + decide). 2. Word.lean (cost, smooth, clip, cutW, stair, nextW).
3. Sigma.lean, Greedy.lean (ordinal half). 4. Plays.lean, Battle.lean (Kapila 6.17-6.19, markers, growth).
5. Tape/Phases/CutLaw (machine half). 6. Source.lean, Main.lean, CheckAxioms.lean.

## Log
- 2026-12-08 MIRA2S2: machine half via glyph-level abstraction (see design section): loop lemmas by
  induction with the `stp` symbolic-step tactic; copy loop as an abstract queue (Sx states), block-level
  FIFO lemmas by strong induction on coupons (posBlocks with window `win B j |B|`, termBlocks for the
  staircase); comparator by reverse induction over the high suffix H (smoothness ⇒ tested digits ≥ c-1,
  accepted digit = c-1); positive cut assembled with determinism (Go.next). Assembly: zipper simulation
  (Primrec), settled_ne (blank-equal tapes ending in 1 have equal length) for ≥1 step per cut, domination
  from stair_battle_long with n = 2 + 2·zc(ℓ+1) ≤ 2r.
- 2026-12-08 Read M26/PROOF.md (their written proof), their Lean skeleton (decl names/docstrings only).
  Key: machine = glyph tape (T,V pairs; X=10 U=11 O=01 G=00), settled tape encodes chronological word W;
  cut law C_{z+1}(Y) on W = Y0^z (no marks), all-zero 0^ζ -> staircase of size ζ+2 with 2 marks;
  blank -> (0) at t=40 with marks at 11,15. Growth via Kapila Thm 6.19 (plays: descents with norm <= t+i,
  length >= H_α(t/(8N(α)))) + limit markers ω²α+ω·r + exact greedy optimum (Prop 6.12 analogue for SF).
  Downloaded Kapila PDF to docs/papers/kapila-2611.00281/kapila-v1.pdf (hexagonmath.org).
  MY DESIGN IDEA (ordinal side): define σ : E0 → List ℕ (smoothed canonical word) recursively on CNF;
  SF := range σ; rank of SF word := σ⁻¹. Needed: σ strictly monotone (CNF < ⇒ lex <); SF closed under
  prefix + last-digit lowering; cut-structure lemma (U(c-1)B^m ∈ SF, cofinal in α); greedy by lex argument
  (V=U(c-1)V' with V' exceeding B^∞ contradicts cofinality; clipped prefix is lex-max of cost n+1).
- 2026-12-08 Simulator confirms word model exactly (restart keeps h, positive cut moves h by -2; marks only
  in restarts; stair r = clipped prefix of 1,2,3.. with cost exactly r). sigma.py confirms σ monotone,
  prefix/lowering closure, greedy = lexmax over SF (cost<=19). norm.py: ‖λ[y]‖<=(y+1)‖λ‖, normal-sum law.
  Blueprint written + sent.
- 2026-12-08 Sigma.lean BUILD OK: lift, ZL, lift_append_lt (key lemma A), sz, sz_term', sz_lt (fuel induction
  `sz_lt_aux` — termination_by with nested `cases` loses facts; use fuel + CNF.term.sizeOf_spec), sig, sig_inf,
  sig_lt, sig_le (as `<` ∨ `=`), lt_of_sig_lt, sig_lt_iff, le_of_sig_le (hyp `¬ sig β < sig α`),
  sig_injective, smoothFrom_lift/append, smooth_sz, smooth_sig, cost_sz_term.
  NOTE: never write `≤` on Word (elaborates to Mathlib List.LE', mismatches core); use `¬ b < a` or `<`∨`=`.
  DESIGN DECISION: work with zero-led words throughout: battle invariant `0 :: W ∈ Z` (Z = range sz on NF);
  norm for plays nz α := cost (sz α) (additive on normal sums; = Kapila ‖α‖+1 for infinite α); adapt
  Kapila's constants. Greedy/cofinality/closure all stated for sz words (see plan in Closure/Cut files).
- 2026-12-08 Closure.lean BUILD OK: ExpLe(+of_le, of_expLt), cterm (ω^e+γ) + sz_cterm (unconditional) +
  NF.cterm, rest + sz_term_split + NF.rest + expLe_rest, lt_of_sz_lt, sz_lt_iff, le_of_not_sz_lt,
  sz_injective, not_lt_take, prefix_closed(+'), lower_closed. Next: Cut.lean (blockB lemmas, cut_struct
  with cofinality (cases: last term not alone / ω^e with sz e ending >0 (lift IH) / ending 0 (iterate cterm)),
  Below + clip_max + exceed lemma (spre), greedy).
- 2026-12-08 Cut.lean BUILD OK: rp (B^m), rp_succ/rp_succ'/lift_rp/rp_prefix/cons_rp_snoc, takeWhile lemmas,
  blockB_append/zero_cons/lift/zero_lift_one, lex_append_cases, lift_append_inj, tail_canonical,
  lt_of_lift_append_lt, cand, cand_prefix, iter_cterm_spec, cut_struct (cand canonical + cofinal ∃ m).
  Greedy.lean BUILD OK: Below, spre(+add, eq_map, cyc_block), rp_eq_spre, spre_lt_of_not_below, clip_max,
  clip_struct, greedy (C canonical, C < sz λ, ∀ canonical δ < sz λ with cost ≤ cost(sz λ)+n: ¬ C < sz δ).
  NOTE: `λ` is not an identifier char (hλ breaks); use lam/hlam.
  Next: Battle.lean (word level): Canon W := ∃ α NF, sz α = 0 :: W; canon_next (positive via greedy with
  Û = 0::U, n = z+1; allZero via sz τ_k = range k + clip/stair lowered prefix); battle termination by WF on
  E0; comparison theorem (decreasing canonical V_j ending positive, V_0 ≤ 0::W_0, cost V_{j+1} ≤ cost W_0+j+2
  ⇒ nextW^[j] W_0 not allZero for j ≤ L).
- 2026-12-08 Battle.lean BUILD OK: Canon, EndsPos, replicate_zero_lt, lex_prefix_cases, not_lt_of_endsPos,
  lt_of_lt_of_not_lt (core has no List.lt_of_lt_of_le), canon_next_pos (Canon, cost+1, decrease, greedy wrt
  stripped Y), sz_tau (sz τ_k = range k), canon_stair, canon_next_zero, canon_next, canon_iterate, canon_zero,
  battle_terminates (WF on E0), battle_long (comparison principle). ORDINAL WORD HALF DONE.
  Next: Plays.lean = Kapila Lemmas 6.17/6.18 + Thm 6.19 with norm nz = cost∘sz (identities: nz m = m,
  nz(ρ⊕ζ)=nzρ+nzζ, nz ω=3, nz ω·k=3k, nz ω²=5; Kapila's arithmetic transfers: slack recursion σ'=2σ+8 same).
  Need oadd (ρ⊕ζ via iterated cterm; sz additive unconditionally), H_{ρ⊕ζ}=H_ρ∘H_ζ, nz(λ[y]) ≤ (y+1)nz λ.
- 2026-12-08 PlayOrd.lean BUILD OK: nz, oadd (iterated cterm), sz_iter_cterm, sz_oadd (unconditional),
  nz_oadd, AllGe(+of_le), expLe_cterm, iter_cterm_nf, nf_oadd/NF.oadd, oadd_lt, iter_cterm_term, oadd_zero,
  H_cterm, H_iter_cterm, H_oadd (A.8a), H_mono_succ/H_mono (A.6), le_H.
  Adding: limit_decomp, AllGe_oadd, nz_fund_le (via nu_j weights), succ/addNat sz, nz values, F_2 bound.
- 2026-12-08 PlayNorm.lean BUILD OK: nu (weighted cost), nu_lift/rp, sz_of_isSucc, nz_fund_le (‖λ[y]‖ ≤
  (y+1)‖λ‖), sz_ofNat, nz_ofNat, sz_succ, nz_succ, nz_addNat, omul1 (ω(k+1)), sz/nz_omul1 (=3(k+1)), osq (ω²),
  sz_osq=[0,1,1], nz_osq=5, F_two_le (F_2 y + 1 = 2^(y+1)(y+1)). PlayOrd also has limit_decomp,
  allGe_oadd/cterm, iter_cterm_same, oadd_term_lead, fund_oadd_opow (needs NF δ).
- PLAYS PLAN: inductive Play : CNF → ℕ → ℕ → Prop (done: Play zero t t; step: NF β → nz α ≤ t → lt β α →
  Play β (t+1) T → Play α t T); PlayGe α t X := ∃ T ≥ X, Play α t T.
  6.17 (a) move (b) more time (c) tail via E0.addNat (d) finite (e) sum: Play ζ s T₁ → Play ρ (T₁+nzρ) T₂ →
  Play (oadd ρ ζ) (s+nzρ) T₂ (AllGe ρ ζ, NF ρ ζ). Uniform in ρ incl. zero.
  6.18 (a) PlayGe (ρ⊕ω) t X ← PlayGe ρ (2t+2-nzρ) X [K=t+1-nzρ, β=ρ⊕K via sz-injectivity]; (b) ρ⊕ωk:
  t = nzρ+3k+σ → PlayGe ρ (nzρ+2^k(σ+8)-8) X → PlayGe (ρ⊕ωk) t X; (c) ρ⊕ω²: σ=t-nzρ-5, k=(σ+6)/6,
  K=σ+6-3k, β=ρ⊕ωk⊕K, ⇒ PlayGe ρ (nzρ+2^k(2K+8)-8).
  6.19: ∀α≠0 NF, t ≥ 8nz²+1000 → PlayGe α t (H α (t/(8nz α))). Cases: finite (H m y = y+m); succ (infinite
  γ): 8(n-1)(y+1) ≤ t+1; limit via limit_decomp ρ⊕ω^δ: δ=1 (t'=2t+2-m, need 8m(2y+1) ≤ t'), δ=2 (ρ=0:
  2^(y+1)(y+1) ≤ 2^k(t+1); ρ≠0 via exponential lemma), else λ'=λ[y] (fund_oadd_opow), β=λ'⊕ω² < λ (sz),
  nz λ' ≤ (y+1)n ≤ t/4, sum lemma with ω² regains time T ≥ 2^((s+1)/6)(s+1), IH at T.
  Exponential lemma: ∀ d ≥ 100, (10d+10)²+1000 ≤ 2^d.
- 2026-12-08 Plays.lean BUILD OK: Play, PlayGe, playGe_zero, PlayGe.mono, playGe_move (6.17a), Play.more_time,
  PlayGe.time (6.17b), playGe_tail (6.17c, via E0.addNat), addNat_zero_val, playGe_finite (6.17d),
  Play.oadd/playGe_oadd (6.17e), omul (ωk), sz/nz/nf_omul, nf_osq, allGe_omul/ofNat/omul_of_osq,
  sz_addNat, oadd_ofNat_eq, playGe_add_omega (6.18a), allGe_oadd_omul, oadd_omul_succ, playGe_add_omul
  (6.18b), playGe_add_osq (6.18c). Next: PlayHardy.lean = Thm 6.19.
- 2026-12-08 PlayHardy.lean BUILD OK: exp_big, H_ofNat, H_omega, H_osq, nz_pos, nz_ge_three, lt_oadd_right,
  lt_two_of, arithmetic lemmas ar_div/ar_3a_time/ar_3a/ar_3b0/ar_3b/ar_3c/ar_succ (kept separate: big nlinarith
  in the main proof timed out), oadd_zero_left, **play_hardy (Kapila Thm 6.19)**: ∀ a : E0, a ≠ 0, t ≥ 8nz²+1000
  → PlayGe a t (H a (t/(8 nz a))). LESSON: omega cannot use nonlinear hyps (give linear consequences);
  `(⟨ρ,h⟩:E0).1` is a different omega atom than ρ — use `show`.
  NEXT (Markers.lean): two_plus, omul2 (ω²·δ), NF, cost(sz omul2 δ) ≤ 5 nz δ, EndsPos, lex lemma
  sz(omul2 δ')++rp[0,1]R < sz(omul2 δ) for δ'<δ, battle_step (one step of battle_long), run_play by induction
  on Play with invariant cost W ≥ 3t²+3t+100, R = 6t+6; then Growth: stair_battle_long.
- 2026-12-08 Markers.lean BUILD OK: twoPlus, omul2 (ω²δ), nf_twoPlus, twoPlus_lt, one_lt_twoPlus, nf_omul2,
  allGe_omul2_omul, cost_sz_omul2 (≤ 5 nz), rp01_lt, marker_lt (sz(omul2 δ')++rp[0,1]R < sz(omul2 δ) for δ'<δ),
  endsPos_append/zero_lift/omul2, marker δ r := sz(omul2 δ) ++ rp [0,1] r, marker_canon, marker_endsPos,
  marker_cost (≤ 5nzδ+3r), marker_lt_succ.
  NEXT: StairGrowth.lean: battle_step, run_markers, run_play (invariant cost W ≥ 3t²+3t+100, R=6t+6),
  stair_battle_long (α): ∃ R₀ ∀ r ≥ R₀ ∀ i ≤ F α (2r), allZero (nextW^[i] (stair r)) = false.
  Proof sketch: β=α+3 < τ_{j0}, j=j0+2, δ₀=τ_{j+1} (omul2 δ₀ = δ₀ by rfl, sz = range (j+1)), t₀=sqrt(r/7),
  play_hardy ⇒ T ≥ F(τ_j) y (H_opow), F(τ_j)y ≥ F(α+3)y ≥ F(α+2)(F(α+2)y) ≥ Fα(2^(y+1)(y+1)-1) ≥ Fα(Q y).
- 2026-12-08 StairGrowth.lean BUILD OK: battle_step, run_markers, pos_of_not_lt, ar_run, run_play,
  F_succ_ge_comp, F_le_F_succ, iterate_le_of_le, F_two_step, F_add_le, cost_spre_succ_le, stair_shape,
  lt_of_proper_prefix, marker_tau, ar_sqrt, ar_height, ar_exp, **stair_battle_long**. CheckAxioms.lean:
  all headlines [propext, Classical.choice, Quot.sound]. Copied validation scripts to mira2/stair-sim.py,
  mira2/stair-sigma-check.py (not proofs).
