# Frames modulo Coxeter shift (v4) — journal

## 2026-11-29 start (helper 2, continuing from Readable/)
- Task: docs/lean-ug/FRAMES-DECIDE-BLUEPRINT.md; files Frames/*.lean, namespace QuiverMutation.Frames.
- Closure survey: Comb/ is unavoidable (SpectralExists → … → CoxConj → Comb.RerootA; Certexists, Axioms.FiniteType
  have it). TauShift comes with GenSection (StdChamber → PsiBound → NuBound → SignStable → TauShift), so (F1) via
  axis_chamber brings TauShift. SelectExists comes only via DecideComp → DecideConn (the component split) —
  avoidable by a local copy of the split (DecideComp's split part needs only Glue). DecideExp (reach) brings
  TauShift but not SelectExists.
- Plan: Defs+(S)+(C) first, then shift/conjugation, (W), (F), (D).
- Refactor (my Readable files): BoxYes, boxYes_sound, acyclic_seed, entries_le_two, boxReach_of_le_two,
  boxYes_of_le_two moved to new light `Readable/Box.lean` (imports DecideExp, SmallFinite, Axioms.FiniteType;
  no SelectExists). Readable.Decide still builds.
- Frames/Defs.lean builds: IsFrame, cpow, phiPow, frameRow, RowsOK, OrbitCertifies; (S) orbitCertifies_sound;
  (C) seed_frame; shift: IsFrame.conj (coxPow_conj from SmallWild), isFrame_shift (coxPow_preserves),
  frameRow_shift, orbitCertifies_shift, frameRow_isRealRoot. Next: Window.lean (W), then Finite.lean (F).
- Frames/Window.lean builds: lamP/lamM (ℓ±∘L), eigen relations, nonvanishing (pq_ne_zero), rowsOK_iff_of_coherent,
  `window`, `orbitCertifies_iff_window`.
- (F) plan: Normalized via S⁺(L) = Σ_k |ℓ⁺(L e_k)| ∈ (ρ⁻¹, 1] (fixed sd := Nonempty.some). Compare frames L, L₀:
  N = L L₀⁻¹ ∈ Aut(V), ΦN = NΦ, ℓ⁺∘N = aℓ⁺, ℓ⁻∘N = bℓ⁻ (left_eig_eq_smul_ellP/M), ab = 1 via χ(N y⁻, N y⁺) =
  χ(y⁻, y⁺) = ℓ⁺(y⁺) ≠ 0 with nondegeneracy of χ. (F1) roots with |φ_u| ≤ H finite via axis_chamber + abs_coord_le.
- Frames/Finite.lean builds: (F1) roots_bounded_finite (axis_chamber + abs_coord_le), chiR_nondeg, chiR_aut,
  (F3) frame_compare (a b = 1), sP, NormalizedBy, ev_ellP_phiPow, sP_shift, exists_normalized_shift,
  (F) normalized_frames_finite. Next: Frames/Decide.lean ((D), all-B, halting).
- Frames/Decide.lean builds: Target, Normalized, FramesYes, abs_le_trace, target_of_frame, targets_finite,
  (D) framesYes_iff (connected), (H) frames_halts. Closure: no Wide/Cap./Term, no SelectExists (TauShift and
  Comb.* present, unavoidable: GenSection/SpectralExists). Next: DecideAll.lean (component recursion via DecideTop,
  which brings SelectExists through DecideComp → DecideConn).

## Final state (2026-11-30) — v4 done
- Files: Frames/{Defs (181), Window (167), Finite (285), Decide (149), DecideAll (86)}.lean = 868 lines;
  plus Readable/Box.lean (75, moved from Readable/Defs+Decide).
- Final: `framesYes_iff` (connected), `framesYesAll_iff` (all skew B; split via Glue's disconnected_split /
  eq_glue_of_split / mutationAcyclic_glue + new converse `mutationAcyclic_glue_of`; FramesYesAll is an inductive
  predicate: connected → FramesYes, or a split into two nonempty glued blocks), `frames_halts`.
- Closure of Frames.DecideAll: 123 modules; no Wide*, no UserImpl.Cap* (even --strict passes), no UserImpl.Term*,
  no SelectExists/SelectPass/SelectLambda. Present (unavoidable): QuiverMutation.TauShift + Comb.TauShift via
  GenSection → StdChamber → PsiBound → NuBound → SignStable → TauShift (axis_chamber for (F1)); Comb.Weyl/DualSign/
  RerootA/Reroot via CoxConj (TheoremB, SpectralExists).
- Axioms: `lake build +QuiverMutation` OK; check_axioms.sh 454 reports, 0 problems (Axioms5 has framesYesAll_iff);
  scratch check of 17 Frames/Readable theorems: standard axioms only.
- Blueprint notes: (C) needs only B0 skew+upper (no wildness); normalization uses S⁺(L) = Σ|ℓ⁺(L e_k)| ∈ (ρ⁻¹,1]
  with the fixed Perron data `Nonempty.some` instead of λ₊-relative |a|; ab = 1 proved via χ(N y⁻, N y⁺) (no LemmaP,
  which would bring SelectExists through No.lean). Component split uses Glue instead of DecideComp/DecideTop.

## 2026-11-30 follow-up: effective lemmas (E1) explicit bound, (E2) sign stability + effective window
- Plan E1: pairing L U⁻¹ Lᵀ = V⁻¹; J_V(ℓ⁺,ℓ⁻) = χ(y⁺,y⁻) = −ρ ℓ⁺(y⁺) (check in Lean); ℓ±∘L = a λ₊, b λ₋ via
  left eigenlines of c_U (transport by L to Φ); explicit H; subset version of normalized_frames_finite.
- Plan E2: inversion sets of Φ, Φ⁻¹ ({P_m}, {I_m}); sign stability; GoodPlus/GoodMinus; existence via Perron
  limits (window_plus only gives ∃ s0); constancy by induction; OrbitCertifies ↔ ∃ m ∈ [−M₋, M₊].
- E1 done in Frames/Effective.lean (builds): ellM_ym (ℓ⁻(y⁻) = −ρ ℓ⁺(y⁺), confirmed), jU, frame_pairing
  (L U⁻¹ Lᵀ = V⁻¹), jU_frame, jU_ell (jU V ℓ⁺ ℓ⁻ = −ρ ℓ⁺(y⁺), coordinator's sign confirmed), lamP_line, lamM_line,
  normalized_bound (jU U λ₊ λ₋ ≠ 0 and explicit H(k)), normalized_frames_explicit (subset + finite for generic u).
  Next: E2 (sign stability, GoodPlus/GoodMinus, effective window) appended to Effective.lean.
- E2 done (builds): qF_injClass, phi_nonneg_of_p_neg, phi_nonpos_of_p_pos, phiInv_nonneg_of_q_pos,
  phiInv_nonpos_of_q_neg, ev_phiPow_of_eig, frameRow_succ/pred, SignedAs, GoodPlus, GoodMinus, signedP_succ,
  signedM_pred, goodPlus_stable, goodMinus_stable, exists_goodPlus, exists_goodMinus (Perron limits; minus side uses
  ℓ⁻(y⁻) = −ρℓ⁺(y⁺) < 0, coordinator's sign confirmed), rowsOK_iff_of_signs, orbitCertifies_iff_good.
- Addendum: paper names. Adding lemma_ab (lem:ab), thm_finite (thm:finite, per-column H_k with κ_Q),
  cor_height, lemma_inv, lemma_stable, prop_window, chiV_yp_ym (lem:psigns(a)); replacing
  normalized_frames_explicit by thm_finite.
- Paper-named statements done in Frames/Effective.lean (792 lines): chiV_yp_ym (lem:psigns(a)) :597, lemma_ab :622,
  thm_finite :659, cor_height :693, lemma_inv :742, lemma_stable :756, prop_window :777; underlying normalized_bound
  :168, orbitCertifies_iff_good :568. normalized_frames_explicit removed (superseded by thm_finite, per-column H_k).
- Signs confirmed in Lean: χ_V(y⁺,y⁻) = ℓ⁻(y⁻) = −ρ ℓ⁺(y⁺) < 0; jU V ℓ⁺ ℓ⁻ = χ_V(y⁺,y⁻); m → −∞ rows have sign
  of q = −ℓ⁻. Root imports Frames.Effective; Axioms5 gained 9 lines; check_axioms 463 reports, 0 problems;
  closure of Frames.Effective 108 modules, --strict clean, no Select*.

## 2026-11-30 Two-test criterion (Frames/TwoTest.lean)
- Plan: two_test_sound (good forward time → RowsOK with g = η → orbitCertifies_sound), two_test_complete
  (select_exists_lambda_cls: o, L transport, ℓ⁺(L e_a) ≠ 0, StOk with sgn ℓ⁺∘L; IsTransport ⇒ IsFrame),
  two_test_iff, sign_test_from_U (lamP_line).
- TwoTest.lean done (235 lines, builds): orbitCertifies_seed :36, pattern_of_signed :58, rowsOK_of_goodPlus :84,
  two_test_sound :104 (gives mutateSeq ks Q = relabel π B), two_test_mutationAcyclic :113, sign_test_from_U :123,
  signTest_iff :139, two_test_complete :165 (σ ∈ Λ(B)), two_test_complete_U :178 (every left ρ-eigenvector passes,
  so σ ∈ O⁺), two_test_iff :193, two_test_iff_U :211. Final iffs take only IsSkew B (connectivity of B not needed).
  Closure 132 modules, --strict clean; contains SelectExists, SelectPass, TauShift, Comb.* (expected).
  check_axioms 471 reports, 0 problems.
