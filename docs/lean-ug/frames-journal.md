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
