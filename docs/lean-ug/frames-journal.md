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
