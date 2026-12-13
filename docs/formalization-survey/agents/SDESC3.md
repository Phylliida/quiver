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
2026-12-12: PHASE 1 DONE. PHASE-PROOF.md (521 lines, §0-§13) + phase_check.py (parts A folds, B loop, C seed 3714
reproduces note's 384 folds / 47 fallbacks); all checks pass seeds 11, 12 (output in /tmp/sdesc3_phase_check.txt).
No gap found. Next: status message to main, then Phase 2 Lean.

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

## Log
