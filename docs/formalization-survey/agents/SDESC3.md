# SDESC3 journal

## Goal
Phase 1 (paper): `docs/adjacent-descent/simple-poly/PHASE-PROOF.md` = complete proof of PHASE-DESCENT working
theorem (phase / batched-update counts, correctness on valid frames), explicit items (i)-(iv) from task;
`phase_check.py` exact check (fold endpoint = positive sorting, t >= 0, <= 96 m^2 corrections; full loop on valid
frames; generators from sdesc_check.py read-only). Status message to main.
Phase 2 (Lean): PHASE rule as function (fuel, .ok/.rejected/.outOfFuel) in `SimpleDesc/Phase*.lean`, soundness,
valid correctness (reuse MoveInv framework), termination with explicit polynomial fuel bound. Headlines in
`SimpleDesc/PhaseCheckAxioms.lean`.

## Current state
2026-12-12 (resumed after restart, build OK at ad882cd4 + PhaseGrow.lean). M1-M4 done: rule, soundness
(`descendPh_sound`), fold endpoint (`fold_endTot`), validity (`descendPh_valid`). M5 started: PhaseGrow.lean
(dominance invariant, clear-at-7 lemma, growth fuel). Context of SDESC3 nearly used up: see HANDOFF 2 at the end.
2026-12-12: PHASE 1 DONE. PHASE-PROOF.md (521 lines, §0-§13) + phase_check.py (parts A folds, B loop, C seed 3714
reproduces note's 384 folds / 47 fallbacks); all checks pass seeds 11, 12 (output in /tmp/sdesc3_phase_check.txt).
No gap found. Status message sent (Phase 1 + Lean plan M1-M6, ~5k lines).
Phase 2 M1: SimpleDesc/PhaseRule.lean written (Fuel, hcheck, PO/GO/CO/SO, growLoop, comp, Ctx.{p,ht,fire,chk,sweep,
pdSort,corrLoop,lev,node1,delList,fvec,foldT,affOp,marks,sortComp,insertAll,sortAll,nbr,chooseJ,enlarge,posList,
phase,callLoop}, stepPh, loopPh, descendPh). Building (log /tmp/sdesc3_build.txt).

## Plan
1. Read SDESC-PROOF.md §2 and needed Lean names (AffClass, Affine, LinN, UGPattern).
2. Analyse PHASE proof; list gaps.
3. Write PHASE-PROOF.md + phase_check.py.
4. Status to main.

## Library facts gathered (Lean names)
- SimpleDesc: Rule.lean (choosePair, colOp, pdivMat, Out, Res, act, signMat, descend), Sound.lean (FInv, MoveInv.word,
  descend_sound), Valid.lean (Valid, pair_pos_std, Valid.pair_pos), ValidRun.lean (flip_arith, output_simple via
  dyer_simple_system), Trace/Count (Run, no_return, length_le), Mono (bin = Nat.log 2 (h^4)), Graph (CutConn, comp,
  PDon), Aff (gv, PSDJ, AffB, exists_affB, affB_eq_of_psd), Path (sos_identity), Search35.
- AffClass/Bound.lean `affB_bound (hG : GCM G) (hA : AffB G J d) (hJ) : Σd ≤ 2|J|+12 ∧ ∀c, d c ≤ 6`;
  `affB_classify`; Family `exists_delta_eq_one` (mark-1 vertex, via classify).
- Affine/Roots.lean: AffData, sign_coherent_aff, refl_mem_aff, fireG, evG, Nset, Nset_fire, Nset_fire_ncard,
  Nset_eq_empty_iff. Affine/Sort.lean: playG, PosPlay, Sorted, sorted_unique (mats equal), IsAct, isAct_pre
  (q i ≠ 0), exists_sorted', EMat (actS/actR = R-part regG). Affine/Count.lean `descent` (nonneg norm-2 = rootW g (e a)),
  Classes.lean `shear` (s_u s_{u+kδ} x = x − k(u,x)δ), `AffData.of_connected`, `card_classes_le`.
- LinN/RootCount.lean: `card_S_le` (PD: ≤ 4r² positive roots), `play_length_sq` (positive play on PD ≤ 4r²).
- UGPattern.lean `pattern_lemma (hA : GCM A) (P) (hP : ¬ PSDon A P) : ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ 10 ∧ ∃ v,
  Witness A K v 231` (Witness: 1 ≤ v ≤ M on K, Σ_{i∈K} v_i A_ij ≤ −1 for j ∈ K). UGStrategy.PSDon.
- UGFinitePlay.GCM (diag 2, off ≤ 0, symm), PosDefZ.

## Key proof decisions (Phase 1)
- (iv) PD least vector ≤ 6 WITHOUT Dynkin tables: growth on PD comp visits only positive roots (Q ≤ 2 at insertion,
  additions don't raise Q, PD+even ⇒ Q = 2), finitely many (card_S_le) ⇒ stabilizes at θ with Gθ ≥ 0, Q(θ)=2; the
  extension C ∪ {o}, G_{o l} = −(Gθ)_l, is affine with null vector (θ,1) ⇒ affB_bound ⇒ θ ≤ 6.
- Calls: drops via bin22(h) = ⌊log₂ h^22⌋ ((31/32)^22 < 1/2); ≤ n non-drop calls between drops.
- Fold correctness: pre-letter invariance of the sorted endpoint (sorted_unique), T_f as a word (t_{e_i} = s_i s_{e_i+d},
  e_i+d = rootW g (e a) by descent), R-part formula by induction on f.

## Lean design (Phase 2)
- Call state = total subtraction W (U_call + T); pairings `c.p W j = G y j − Σ_l W l G l j`, height `c.ht W`.
- Soundness invariant: Legal W := ∃ P, IsWgen S (update (col Mt) y 0) P ∧ Mt *ᵥ (ev y − W) = P *ᵥ col Mt y; then
  MoveInv.word + MoveInv.signs as in SDESC frame_step. Moves: simple firing (reflMat γ_i), general reflection
  W + a•β with reflMat (Mt β) ∈ IsWgen (fallback; fold T_f = Π τ_i^{±1}, τ_i = s_i s_{e_i+d}); crux lemma:
  reflMat(Mt(ev i + d)) ∈ IsWgen via descent on ↥J (re-prove Affine.descent for general ι or transport).
- Fuels: Fuel {phases, grow, pd, corr, enl}; outer fuel separate.

## Log
- M1 PhaseRule.lean BUILDS (PO.reset carries the occupied set, for proofs). PhaseGen.lean BUILDS: POk/ElemOK generic
  framework (fire/aff/stop/indef/indef₀ fields) ⇒ sweep_ok, pdSort_ok, sortComp_ok, sortAll_ok, enlarge_ok, phase_ok,
  callLoop_ok (COk); comp lemmas (comp_subset, comp_closed, mem_comp_path, iterate_fixed); GrowOK, growLoop_ok,
  insertAll_ok. PhaseTrans.lean BUILDS: trM (Eichler–Siegel), trM_mulVec/mul/zero/unit/neg_unit, trM_mem.
  PhaseLegal.lean BUILDS: Legal, legal_zero, pr_lin, p_eq(_pr), pair_eq, ht_eq, legal_refl, gen_inS, legal_fire,
  GJ, gcm_C, affData_comp (AffData on ↥(comp)), bil_col_ext. NEXT: refl_mem_S (descent ⇒ IsWgen), legal_fallback,
  legal_fold (trM_mem + formula), corrLoop legal, ElemOK instance, stepPh frame, descendPh_sound (PhaseSound.lean).
- MILESTONE M3 DONE: PhaseSound.lean BUILDS: extC lemmas, refl_mem_S (descent ⇒ IsWgen), marks_eq, comp_inS,
  bil_col_d, bil_d_d, refl_e_add_d, legal_fallback (string_mem), legal_fold (trM_mem, any integral f), corrLoop_legal,
  fvec_supp, find_mem, hcheck_cases, SP/SQ/chk_sound, elemOK_sound, callLoop_sound, frame_colOp, stepPh_frame,
  loopPh_frame, **descendPh_sound** (same conclusion as descend_sound). PhaseCheckAxioms.lean: axioms clean.
  Build: `lake build QuiverMutation.SimpleDesc.PhaseCheckAxioms`.
  NEXT (M2 rest + M4): fold endpoint theory (t = sorted total R*(p) ≥ 0) via sorted_unique on ↥C; then validity.
- refl_mem_S / refl_e_add_d generalized to any product-closed Gp (for W(J)-restricted words). PhaseEnd.lean BUILDS:
  EndTot (sorted total), endTot_unique, pre_letter (any sign), pre_word, regG_append, regG_nonneg, EndTot.nonneg.
  NEXT: PhaseFold.lean: qW, p_add, qW_fire, corr_sort, gsJ, group_play, fold_formula, fold_mem, fold_endTot.
- PhaseFold.lean BUILDS: qW, p_add, qW_fire, corr_sort, extC_add_single, gsJ, group_play, fold_mem, fold_formula,
  **fold_endTot** (Theorem 4.1 value form: W' − W = sorted total of p_C(W), = 0 off C; for every integral f).

### HANDOFF PLAN (validity M4), written before the PhaseGen refactor
1. Refactor PhaseGen: POk/COk get a Prop `Rj` for rej outcomes (True for soundness, False for validity); P and R
   get the phase start W₀ as first argument (P W₀ A W); ElemOK.fire gets hypothesis `0 < c.p W i`; new field
   `sweepFire : ∀ W₀ A W i, P W₀ A W → i ∈ c.posList W₀ → i ∉ A → POk (P W₀) .. (insert i A) (chk (fire W i))`
   (sweep_ok supplies i ∉ A from posList nodup); callLoop_ok: R W₀ A W → P W ∅ W. Update elemOK_sound.
2. Validity invariant VP W₀ A W := Legal ∧ 31H < 32 ht W ∧ W₀ ≤ W ∧ (∀ l ∈ A, W₀ l + 1 ≤ W l) ∧
   (∀ l, W l ≠ W₀ l → l ∈ A) ∧ 0 ≤ W₀ ∧ A ⊆ S. Sweep positivity: p W i ≥ p W₀ i (changes on A ∌ i, G ≤ 0 off-diag).
3. g bound: Σ_{l∈C} h_l ≤ H − ht W < H/32, d ≤ 6 (AffClass.affB_bound via AffB from AffData? or direct) ⇒ 4g < ht W.
4. Lemma 7.1 (non-strict) via Valid.pair_pos on (−Y', e_i + k d) for large k (no F2 needed): h(Y') ≥ −g/L.
5. Flip guards: simple firing (pair_pos with γ_i, b ≤ H/2, ht > 31H/32), fold (7.1 + g bound), fallback
   (pair_pos with β = e_i + kd, k ≥ 1 from h_i ≤ g < ht/4). Zero heights: real roots (Valid.height_ne).
6. Outer: equal heights / close pair R ≥ 3 / pdiv zero as in SDESC ValidRun (step_ne_reject, flip_arith).
- HANDOFF step 1 DONE: PhaseGen refactored (P/R take W₀; POk/COk take Rj; ElemOK.fire needs 0 < p; new
  ElemOK.sweep field; posList_nodup); PhaseSound instance updated (Rj := True). All builds, axioms clean.
- GrowOK now has `le6 : ∀ l, b l ≤ 6` (cap ⇒ marks ≤ 6 WITHOUT classification; used for the g bound). Builds.
- Validity design (PhaseValid.lean, in progress): structure VP U Mt c W₀ A W {legal, big : 31H < 32 ht W,
  mono : W₀ ≤ W, fired : ∀ l ∈ A, W₀ l + 1 ≤ W l, supp : W l ≠ W₀ l → l ∈ A, nonneg : 0 ≤ W₀, inS : A ⊆ S,
  y0 : W₀ y = 0}; R W₀ A W := VP W ∅ W; Q := True; Rj := False. Needed lemmas: hcheck_cont/hcheck_rej,
  flip_arith3 (2b ≤ H, 32H' > 31H, D(H',b,a) > 0, H < 2(ab − H') ⇒ False), root_mem_S (Mt ext u real root,
  copy of refl_mem_S induction), lev invariance under C-supported changes (bil_col_d), lemma71_arith
  (∀ k:ℕ, 0 < a² + (h+kg)² − (kL − p)a(h+kg), g,a,h ≥ 1 ⇒ aL ≤ g), find_mem with positivity, sweep positivity
  p W₀ i ≤ p W i (lower_obtuse), g bound: g ≤ 6 Σ_C h ≤ 6(H − ht W) ⇒ 16g < 3H.
- PhaseValid.lean part 1 BUILDS: hcheck_cont, hcheck_rej, flip_arith3, lemma71_arith, root_mem_S, legal_root.
  Next: part 2 (VP structure, chk_valid, fire_valid, p_mono, VP_reset), part 3 (aff_valid: fold via fold_endTot +
  lemma71 with j ∈ C, β_k = ev j + k d via string_root; fallback via flip_arith1), part 4 (elemOK_valid,
  callLoop_valid, stepPh_ne_reject [copy SDESC step_ne_reject pieces], loopPh_ne_rejected, descendPh_valid).
- PhaseValid part 2 BUILDS: VP (+Hpos), VP.reset, VP.Wy, VOk, chk_valid, posList_pos, ht_fire, hhv, tgt_ne, ne_y,
  p_mono, fire_valid. Next: comp helpers (g bound, lev_invar, root_e_add_d, beta_root) + aff_valid.
- PhaseValid part 3 BUILDS: find_pos, root_e_add_d, beta_root, dsum_eq, lev_invar, g_bound, **aff_valid** (fold flip
  via lemma71_arith + pair_pos on (−Y', e_j + k d); fallback via flip_arith1). Next: elemOK_valid, callLoop_valid,
  stepPh_ne_reject (copy SDESC pieces), loopPh_ne_rejected, descendPh_valid.

## HANDOFF (after M4, 2026-12-12) — precise state for the successor / resume
Build: `cd lean && lake build QuiverMutation.SimpleDesc.PhaseCheckAxioms` — all green, no sorry, axioms
propext/Classical.choice/Quot.sound only. Files (2515 lines): PhaseRule, PhaseGen, PhaseTrans, PhaseLegal,
PhaseSound, PhaseEnd, PhaseFold, PhaseValid, PhaseCheckAxioms (all in lean/QuiverMutation/SimpleDesc/).
DONE headlines:
- `descendPh_sound (hU) (hd : descendPh F U h₀ fuel = .ok E h)`: as SimpleDesc.descend_sound (any fuels).
- `descendPh_valid (hU) (hV : Valid U h₀ P) F fuel`: never `.rejected`; `.ok E h` ⇒ columns = Π up to σ.
- `fold_endTot`: rounded fold adds exactly the sorted total (≥ 0, supported on C), for every integral f.
- generic `ElemOK`/`POk`/`COk` framework (PhaseGen): P W₀ A W, R W₀ A W, Q, Rj; fields fire (with 0 < p),
  sweep, aff, stop, indef, indef₀; lemmas sweep_ok … phase_ok, callLoop_ok.
NOT DONE (M5/M6, termination with explicit fuel bound; paper PHASE-PROOF.md §2, §4.3, §8, §9):
1. growth exactness (Cor. 2.5: indef ⇒ occupied set not PSD; needs Lemma 2.4 PD least vector ≤ 6 via the
   extension trick + AffClass.affB_bound, and Lemma 2.2 leastness) — needed so every reset has a
   UGPattern.pattern_lemma witness.
2. inner fuel adequacy: growLoop ≤ 5n+1 increments (b ≤ 6, trivial from GrowOK.le6 + sum increasing), pdSort ≤
   4m² (LinN.play_length_sq on ↥C, positive play), corrLoop ≤ |N(q⁰)| ≤ 96m² (§4.3: needs |𝓑| ≤ 8m² via
   LinN.card_S_le, ‖Gv‖₁ ≤ 24 via sos_identity + d ≤ 6, q⁰ = Gz − L e_o from Affine.gsolve_spec + rounding,
   Affine.Nset_fire_ncard), enlarge ≤ n+1 (each round inserts a new label), phases per call (§9).
3. counting: calls (Lemma 8.1 bin22 drops, 8.2 nondecreasing starting heights after an exhausted call; needs an
   "exhausted ⇒ all S-pairings ≤ 0" fact: stop W 1 arises only from posList = [] or chooseJ = none with the
   occupied set sorted — add a `sorted` conjunct to a counting invariant), phases per call (§9: score monotone
   via Witness; reset sets indefinite; (P2) p ≥ −2T on fired labels; (P3) sweep amounts ≥ initial pairings).
   Suggested: a counting ElemOK instance with P W₀ A W := VP-like ∧ (∀ l ∈ A, p W l ≤ 0 after sorts?) — note
   POk's `cont` invariant is checked mid-sort too, so sortedness must be tracked by a separate lemma on
   sortComp/enlarge outputs rather than inside P.
Paper/script: PHASE-PROOF.md (521 lines), phase_check.py — done, all checks pass (seeds 11, 12, 3714).

## HANDOFF 2 (SDESC3, after PhaseGrow; termination plan in build order)
Build: `lake build QuiverMutation.SimpleDesc.PhaseCheckAxioms` (green, 2678 lines, no sorry).
PhaseGrow.lean (NEW, builds): `Dom G A D` (dominant: ≥1 on A, 0 off A, gb ≥ 0 on A), `Below G A b`
(b ≤ every dominant D), `Obt G A`, `below_empty`, `Below.insert` (Lemma 2.2 insertion, j ∉ A),
`below_step`, `growLoop_below` (ok ⇒ Below; indef ⇒ ¬∃ D, Dom ∧ D ≤ 6), `growLoop_ne_oof`
(fuel > Σ_{l∈A}(6 − b_l) suffices; with b ≤ 6 so fuel 6n+1 always works).
Remaining steps (each a file; all statements are in PHASE-PROOF.md):
T1 `PhaseDom.lean`: PSDon G A (A obtuse, diag 2) ⇒ ∃ D, Dom G A D ∧ D ≤ 6. Per component C (use `comp`):
   affine (¬PD): SimpleDesc.exists_affB + AffClass.affB_bound (d ≤ 6); PD: Lemma 2.4 = uncapped growth from e_j
   stays on positive roots (Q ≤ 2, PD, even) — finitely many (LinN.card_S_le on ↥C) ⇒ θ with Gθ ≥ 0, Q(θ)=2,
   θ ≥ 1 on C; extension node o with G' o l = −(Gθ)_l (index Option (Fin n) or Fin (n+1)) is AffB with null
   (θ,1) (primitive: coordinate 1; PSD via UGPattern.psd_of_u; gen via Affine.ker_rat/cong_int) ⇒
   affB_bound ⇒ θ ≤ 6. Sum over components. Then with growLoop_below: indef ⇒ ¬PSDon (Cor. 2.5) ⇒
   UGPattern.pattern_lemma witness at every reset. Also ok+affine-report ⇒ b = primitive marks (Lemma 2.3:
   Below + d dominant ⇒ b ≤ d, and b ∈ ℚd ⇒ b = d), needed for the mark-1 node of the fold.
T2 Inner fuels: thread `Below` (and Obt, b = 0 off A) through insertAll/enlarge (like GrowOK); enlarge ≤ n+1
   rounds (|A| grows, A ⊆ S, y ∉ S); pdSort ≤ 4|C|²: C PD from ok-report with some (Gb)_l > 0 (Lemma 2.1 SOS,
   connected comp, cf. UGPattern.psd_of_u proof) then LinN.play_length_sq on ↥C (firings = UGCharge.fire);
   corrLoop ≤ 96m²: §4.3 (q⁰ = Gz − L e_o via Affine.gsolve_spec on G_FF (PD ⇒ Inj), |w/L − f| ≤ 1/2 from
   roundQ; ‖Gv‖₁ ≤ 24 (sos_identity, d ≤ 6) or the cruder ≤ 14Σd ≤ 14(2m+12) via column sums; |𝓑| ≤ 8m² via
   card_S_le on ↥(C∖o) and complements; N(q⁰) ⊆ 𝓑 + {0..11}d; corrections = positive firings ⇒ ≤ |N| by
   Affine.Nset_fire_ncard; mark-1 node: AffClass.affB_classify + AffFamily.exists_delta_eq_one).
T3 Calls (§8): trace of loopPh (like SimpleDesc.Run); drop count via bin22 = Nat.log 2 (h^22) (2·31^22 < 32^22);
   Lemma 8.2 needs "call ended exhausted ⇒ ∀ j ∈ S, p_j ≤ 0" (prove a `sorted` output lemma: stop W 1 comes from
   posList = [] or chooseJ = none after sortComp left every occupied component nonpositive).
T4 Resets (§9): per call, phase trace (p⁰_φ, T_φ); score monotone (UGCharge.Witness); (P2) p ≥ −2T on fired;
   (P3) sweep amount ≥ initial pairing; counting ≤ 9241 per (i,r) + 231(Z+8).
T5 Assembly: `descendPh_terminates`: F.grow ≥ 6n+1, F.enl ≥ n+1, F.pd ≥ 4n²+1, F.corr ≥ 96n²+1,
   F.phases ≥ N_ph, fuel > N_it ⇒ ≠ outOfFuel; instantiate and bound O(n³Z²) phases.

# SDESC4 (successor of SDESC3, started 2026-12-12)
## Goal
Termination of `descendPh` with explicit polynomial fuel bound (T1-T5 of HANDOFF 2), unconditional.
## Current state
2026-12-13: T1-T5 DONE, corrections sharpened to 96n² (sos ‖Av‖₁ ≤ 24, `sum_abs_gv_le`).
`lake build QuiverMutation.SimpleDesc.PhaseCheckAxioms` green (8570 jobs), axioms clean, no sorry.
Headlines: `descendPh_terminates`, `descendPh_phaseFuel`, `phase_total_le` (PhaseOuter.lean).
## Log
- T1 plan (PhaseDom.lean): general ι: exists_top (max coordinate sum over finite S, Gθ ≥ 0), top_pos (CutConn),
  extG/extθ on Option ι (AffB univ) ⇒ AffClass.affB_bound ⇒ θ ≤ 6 (pd_top); conn_dom (PD via subtype ↥C / affine via
  exists_affB); psd_dom_gen (strong induction on A, peel SimpleDesc.comp). Phase level: gcmOn G A (GCM from symm,
  diag on A, Obt) ⇒ psd_dom, growLoop_indef_psd (Cor 2.5), Phase.comp = SimpleDesc.comp, affine_marks (Lemma 2.3:
  AffB (gcmOn G A) C (marks C b), needs Below + Gb ≥ 0 on A from growLoop ok).
- T1 DONE: PhaseDom.lean compiles (exists_top, top_pos, extG, affB_extG, pd_top [Lemma 2.4], conn_dom,
  psd_dom_gen, gcmOn, gcm_gcmOn, Q_gcmOn, gv_gcmOn, psd_dom, growLoop_indef_psd [Cor 2.5], growLoop_stab,
  comp_eq_comp, comp_cutConn', comp_sep, affine_marks [Lemma 2.3: AffB (gcmOn G A) (comp) (marks comp b)]).
### SDESC4 design for T2-T5 (2026-12-12)
- New framework PhaseTGen.lean: `TOk P R Q A o` (= POk but rej ↦ True, oof ↦ False), bind with different P's;
  `CtxOK c` (diag 2, obtuse on S, H > 0, h > 0); `GI c A b` (GrowOK ∧ Below ∧ Gb ≥ 0 on A); `ElemT` fields:
  fire, sweep, aff (TOk ∧ cont ⇒ comp sorted & W unchanged off comp), stop (needs ∀ j ∈ S, p ≤ 0 = exhaustion),
  indef (needs A.Nonempty, posList W₀ ⊆ A, ¬PSDon c.G A). Lemmas: pdSort potential = LinN `N` on ↥C (PD from GI:
  affine null d would give dᵀGb > 0 = 0), growLoop fuel ≥ 6n+1, enlarge fuel > |S∖A|, sortAll/enlarge track
  sortedness of A; phase_tok, callLoop trace.
- PhaseCorr.lean: affOp ≠ oof. corrLoop potential = (Nset (GJ c C) q).ncard (Nset_fire_ncard); bound at q⁰:
  q⁰ = Gz − L e_o (z from gsolve, |z| ≤ L/2 by roundQ), crude ‖Gv‖₁ ≤ 2Σd ≤ 4m+24 for 0 ≤ v ≤ d (|(Gv)_j| ≤ 2d_j
  since 2v_j and Σ_{l≠j} b_jl v_l both lie in [0, 2d_j]) ⇒ layers k < 2m+12; |𝓑| ≤ 8m² via card_RS_le on a
  PD gcmOn of C∖{o} + v ↦ d − v. (Sharper sos ‖Gv‖₁ ≤ 24 ⇒ 96m²: optional upgrade.)
- Instance TP W₀ A W: big, mono, fired, supp, nonneg, inS, y0, Hpos, p2 (1 ≤ p W l + 2(W l − W₀ l) on A),
  p3 (p W₀ l ≤ W l − W₀ l on A), start (W₀ ≠ 0 ∨ ∃ j ∈ S, 0 < p W₀ j). Fallback ends the call (Lemma 5.4, own
  g bound). R = TP ∧ A ≠ ∅ ∧ posList ⊆ A ∧ ¬PSD. Q W ε = drop-or-exhausted with 0 ≤ W, W y = 0, supp ⊆ S.
- T4 on sequences (W φ, A φ): scores via UGPattern.pattern_lemma on gcmOn c.G S; part (a) fibers (i, Nat.log 2 T_i)
  ≤ 9241 each (telescoping lemma), part (b) 231^m P ≥ 232^m P₀, P < 231H < 2^{Z+8}.
- T3 potential: Φ(E,h) = (n+1)·Σ_j bin22(h_j) + ψ, ψ = #{j : h_y ≤ h_j} if the step is a call (else 0);
  every step lowers Φ (drop: bins; non-drop: Lemma 8.2 ⇒ next is close-pair (ψ = 0) or H' ≥ H). bin22 = Nat.log 2 (v^22).
- PhaseTGen.lean COMPILES (TOk framework, CtxOK, GI, pd_of_GI, pdSort/sortComp/sortAll/enlarge/phase_tok,
  callLoop_trace). PhaseCorr.lean part 1 COMPILES (delG, Bset_card ≤ 8r², decomp, abs_gv_le, evG_le_of_z,
  Nset_fold_bound: ncard ≤ (Σδ)·8r²). Next: PhaseCorr part 2 (fold: affData_of_affB, exists_mark_one, node1_spec,
  gsolve Inj via clear denominators + AffData.proper, z by push, q⁰ identity, corrLoop_ne_none, affOp_ne_oof with
  fuel (2n+12)·8n² < F.corr).
- T2 DONE (modulo instance): PhaseCorr.lean COMPILES, no sorry: fold_corr_bound (|N(q⁰)| ≤ (2n+12)·8n²),
  corrLoop_ne_none, affOp_ne_oof (fuel (2n+12)·8n² < fc). Correction bound is cubic (crude ‖Gv‖₁ ≤ 2Σd); sos
  upgrade to 96m² optional (only `abs_gv_le`/`evG_le_of_z` would change, K = 12).
  Next: PhaseTP.lean (instance TP of ElemT, fallback ends call, Q = drop-or-exhausted), then T4 counting.
- PhaseTP.lean plan: TP fields (big, mono, fired, supp, nonneg, inS, s0 [W₀ supp ⊆ S], p2, p3, start), TR = TP ∧
  A ≠ ∅ ∧ posList ⊆ A ∧ ¬PSD, QC = W ≥ 0 ∧ supp ⊆ S ∧ (flip-drop ∨ chk-drop ∨ exhausted with 31H < 32ht < 32H).
  Instance needs frame (fold_endTot: hU hF hc) → section variables; ctxOK_of_frame. phase_ne_cont for callLoop.
- PhaseTP.lean COMPILES (TP/TR/QC, chk_tp, TP.fire, TP.add, TP.p_mono, phase_ne_cont, corrLoop_sorted,
  ctxOK_of_frame, aff_tp [fold via fold_endTot; fallback never cont (Lemma 5.4)], elemT_tp).
  Next PhaseCount.lean: score, score_step, AllNonpos, card_nonpos_le (fibers (i, Nat.log 2 T_i) ≤ 9241),
  card_pos_le (232^m ≤ 231^m σ, Bernoulli 232^231 ≥ 2·231^231), resets_le, callLoop_ne_oof, callLoop_qc.
- PhaseCount.lean COMPILES: score_step (L9.1), telescope, reset_witness (pattern_lemma on SG c = gcmOn c.G S),
  card_nonpos_le (≤ 9241nZ), bernoulli231, card_pos_le (≤ 231(Z+8)), resets_le (T4), tp_start, callLoop_qc,
  callLoop_ne_oof (F.phases > 9241nZ + 231(Z+8)).
  Next PhaseOuter.lean (T3+T5): bin22, Phi = (n+1)Σbin22 + psi, Phi_step (drop / Lemma 8.2), loopPh_ne_oof,
  descendPh_terminates, phase_total_le (≤ 520766 n³Z²).
- T3+T5 DONE: PhaseOuter.lean COMPILES: bin22 (bin22_lt drop, bin22_lt_Z), IsCall, psi, Phi, Phi_drop, lemma82,
  psi_lt, Phi_step (Φ drops and heights nonincreasing), phaseFuel, outerFuel, PhaseFuelOK, stepPh_ne_oof,
  loopPh_ne_oof, **descendPh_terminates**, descendPh_phaseFuel, phase_total_le (outerFuel·phases ≤ 520766 n³Z²).
  PhaseCheckAxioms extended; full build green; all axioms propext/Classical.choice/Quot.sound.
- Upgrade in progress: sum_abs_gv_le (Σ_a |(Av)_a| ≤ 24 for Q(v) = 2, δ ≤ 6; sos via c_ab = δ_a v_b − v_a δ_b,
  2S ≤ 12·Σ(−A)c²/(δδ) = 12·2Q = 48) ⇒ K = 12 layers ⇒ corrections ≤ 96n²; then replace the constant
  (2n+12)·(8n²) by 96n² in PhaseCorr/PhaseTP/PhaseOuter.
- Upgrade DONE: sum_abs_gv_le, evG_le_of_z12, Nset_fold_bound (≤ 96r²), fold_corr_bound (≤ 96n²),
  affOp_ne_oof (96n² < fc); crude abs_gv_le/evG_le_of_z removed; constants updated in PhaseTP/PhaseOuter.
### FINAL STATE (SDESC4)
New files (2,963 lines before upgrade): PhaseDom (T1), PhaseTGen (framework, T2), PhaseCorr (T2 corrections),
PhaseTP (instance), PhaseCount (T4), PhaseOuter (T3, T5). Fuels: phaseFuel n Z = ⟨phases 9241nZ+231(Z+8)+1,
grow 6n+1, pd 4n²+1, corr 96n²+1, enl n+1⟩, outerFuel n Z = 22n(n+1)Z + n + 1 (= paper's N_it + 1).
outerFuel·phases ≤ 520766 n³Z² (n, Z ≥ 1). Deviations from PHASE-PROOF: Lemma 2.4 via a positive root of maximal
coordinate sum (no addition process; leastness not needed); §8 via the potential Φ = (n+1)Σbin22 + ψ (same bound
as N_it); (i, r) pairs counted in Fin n × range Z (9241nZ). Nothing left open for termination.
