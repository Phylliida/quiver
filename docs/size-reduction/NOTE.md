# Making Tang quivers smaller (2026-11-29; user: "let's do size reduction work")

Current size (closed forms, `Exec/PerProgram.lean`): quads = (3nQ+2)(nS+1), rels = 4·quads+2, k = quads+4,
mT = (4+2k)(1+rels), N = 4mT + 4(2mT+4)² + 7(2mT+4) ≈ 16·mT² ≈ 1024·quads⁴.
- universal instance (nQ = 416,006, nS = 1250): quads 1.56e9, mT 1.95e19, **N ≈ 6.08e39**.
- K215 (ZFC machine, 215 states): N ≈ 1.17e18; Antihydra: 882,867,421,892.

Three independent reductions:
- **(A) gadgets only where frozen–frozen entries can change.** Frozen = |K| markers + 4 data rows; Tang/our Q2–Q4
  attach a gadget to every ordered frozen pair (|Fr|² ≈ 4mT²). Marker rows are supported on their own mate pair and a
  pair move mutates one pair, so marker–marker corrections vanish: those entries never change. Only marker–data and
  data–data pairs need gadgets (O(mT)); every frozen vertex still meets a gadget (gcd argument of Q6 unchanged).
  Effect: N ≈ 16 mT² → ≈ 80 mT. Numerics (`markers.py`, 3600 random pair moves): marker–marker entries never nonzero;
  marker–data 36,138 and data–data 9,925 nonzero occurrences.
- **(B) 2-generator embedding** of the finitely presented group before Tang's §2 (𝒯 contains generator × relator
  products, mT ≈ 2k·|rels|): with k = 2, mT ≈ 8·|rels| (≈ 50·quads instead of ≈ 8·quads²). Needs a verified
  word-problem-preserving embedding (HNN/amalgam style, Lyndon–Schupp IV) or a few-generator Aanderaa–Cohen variant.
- **(C) direct standard-TM → modular machine** (Aanderaa–Cohen's native 2 quadruples per quintuple; no TM0 move/write
  split, no back states): K215 quads 5,811 → ≈ 1,300.
Estimates for K215: (A) ≈ 2e10, (A)+(C) ≈ 1e9, (A)+(B)+(C) ≈ 4e6.
Next: blueprint agent (when a slot frees): verify (A) rigorously, design (B)/(C), Lean plan + estimates.

## Results (2026-11-30; all standard axioms only)
- (A) slim gadgets: `Tang/SlimMarker.lean`, `Q6Gen.lean`, `SlimGadget.lean`, `SlimLift.lean`, `InstanceS.lean`
  (`isTrivial_iff_mutEquivS`, N = 50 mT + 52), exporter `Exec/ExportS.lean` + `lake exe group2quiverS`.
- (B) two generators: `WordProblem/TwoGen.lean` (`isTrivial_twoGen_iff`).
- (C) standard TMs: `WordProblem/StdTM.lean`, `StdBridge.lean` (`stdToTM0_halts_iff`), `SimulateStd.lean`
  (`simStd_halts_iff`), `Exec/StdMachines.lean`, `Exec/PerProgramC.lean`.
- Combined: `Exec/PerProgramS.lean`: `std_halts_iff_mutEquiv`, N = 3200(Q+1)(nS+1) + 1252; Antihydra 68,452;
  K211 2,046,052; K215 2,084,452 (proved exact sizes).
- Universal slim + two-generator instance: `Tang/MainS.lean` (`mutEquiv_undecidableS`, `exists_undecidable_sourceS`,
  `tangQuiverS_computable`); size `tangNS = 6004800·nQ + 4004452` (theorem) = 2,498,036,833,252 given nQ = 416,006
  (`tangNS_of_nQ`; nQ checked by #eval only — kernel `decide` too slow).
- Self-cancelling stage 2 (no global markers; `Tang/FrameQ`, `SC2Core`, `SC2Freeze`, `SC2Mod4`, `InstanceSC2`):
  `isTrivial_iff_mutEquivSC2`, N = 4·mTP + 4 (`NSC2_eq'`); ⟨a⟩ 20, ℤ² 52, S₃ 100. Per program
  (`Exec/PerProgramSC2.lean`): N = 192(Q+1)(nS+1) + 76; Antihydra 4,108; K211 122,764; K215 125,068 (theorems).
  Correction to claim 6 of SELF-CANCEL.md: reflection-group elements are ≡ I or ≡ Smat (mod 4) by parity of length,
  not ≡ I; −L_w ≡ −I is neither, so the conclusion stands.
- **Smallest verified undecidable mutation class: 244 vertices** (`KLR/Bridge.lean`): `klr_undecidable_quiver :
  ∃ B₀ : Mat 244, IsSkew B₀ ∧ ¬ ComputablePred (MutEquiv B₀ ·)`. Kegel–Li–Ren's 3/9 group (backported, `KLR/`) +
  TwoGen + SC2 (24·9 + 28); reduction computable by `Tang/ComputabilitySC2.lean`. Existential seed (explicit seed: phase B).
