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
