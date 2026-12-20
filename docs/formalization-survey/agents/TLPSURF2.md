# TLPSURF2 journal (successor of TLPSURF: type D, then affine A)

## Goal
Continue the formalization in `lean/QuiverMutation/TLPSurf/` started by TLPSURF. Type A (M1) is done and committed
(`TLPSurf/TypeA.lean`, `tlp_typeA_iff`). Your milestones are TLPSURF's **M2 (type D)** and, if it fits, **M3
(affine A)**, exactly as specified in `docs/formalization-survey/agents/TLPSURF.md`. That journal has the M2/M3
design, the handoff and the exact next step (a new `DFace.lean` with apexes and sectors for `IsDTri`); read it fully
first. Built and committed already: `Deg.lean` (model-independent degree tracking, family ⇒ `TLPOnline`),
`DModel.lean` (tagged arcs, compatibility, `IsDTri`, radius existence, spoke form vs folded), `DMat.lean` (`polyD`,
skewness).

Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D" and "All ranks of affine
type A"; status `P10-RESULTS.md` items 14–15.

Headlines: `tlp_typeD_iff` (and `tlpOnline_typeD`), then `tlp_affineA_iff`; add them to `TLPSurf/Index.lean` and
`TLPSurf/CheckAxioms.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you
and TLP3, which works in `lean/QuiverMutation/TLPRank4/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPSurf.<File>` (background for long builds).
- You may edit files in `lean/QuiverMutation/TLPSurf/` (including TLPSURF's M2 files and Index/CheckAxioms) but do
  not change the statements of committed type A headlines. Never edit `lean/QuiverMutation/Spec/`,
  `lean/QuiverMutation/TLP/`, `lean/QuiverMutation/Surfaces/`; never run `scripts/spec_gate.sh`; do not touch the
  CollatzCycle WIP files or `lean/scratch-*`.
- Context budget: if you approach your limit, stop at a building state, update Current state with the exact next step,
  and send the final report; the coordinator will launch a successor from this journal.
- If a statement is false as written, stop and report with evidence.

## Current state
2026-12-20 session 1: `DMat.lean` rewritten (face-sum `polyD`, `Sits` with shifts `Sh n s` ∈ {0,n,2n,3n,4n},
window `[0,5n)`; old ArrD version backed up in `lean/old/TLPSurf/DMat_ArrD.lean`). `DGeom.lean` (~430 l)
builds: sits lemmas, `folded_rad`, `noncross_fin/spoke`, translations `edgeF/S_add/sub`, maximality
`edge_of_free` (chords starting in `[n,4n)`), `exists_inner`, `spoke_tag`, `spoke_of_free`, `QuadD`,
`exists_quad_per` (peripheral label at lift `+2n` has a quad, `x = ac` or `x = bd`, `d` may be `∞`).
`DQuad.lean` (107 l, `exists_sector`), `DCompl.lean` (392 l: constraint lemmas, two-completion lemmas
`compl_fin_ac/bd`, `compl_inf_ac/bd`, `compl_S2`, `compl_S1`), `DFlip.lean` (563 l: `FlipData`,
`FlipData.isDTri`, `FlipData.eq`, per-configuration `flipData_fin_ac/bd`, `flipData_inf_ac/bd`,
`flipData_S2`, `flipData_S1`, `exists_flipData` (n ≥ 2), `dflipArc`, `dflip`, `dflipArc_eq`,
`isDTri_dflip`, `dflip_dflip`) build.
`DFaces.lean` (~330 l) builds: `fadd`, `sits_add`, `edgeL_add`, `isFace_add`, `fw_add`, `fadd_mul_iff`,
`normT`, `normF`, `normF_mem`, `eq_normF`, `isFace_fadd_of_mem`, `face_ac`, `face_bd` (faces on the
diagonals of a quad).
`DMut.lean` (~560 l) builds: `quad_ind_identity`, `sum_surgery`, `KSide`, `sits_inj`, `sits_congr`,
`transfer`, `polyD_split`, `rem_k`, **`polyD_flip_of_local`** (abstract flip = mutation from local face
contributions), `lift_add`, `kside_shift`, `sits_sub`, `sum_two_faces`, `sits_two`, `sits_same`,
`one_of_five`, `qF1/qF2/qG1/qG2`, `local_quad`, **`polyD_update_ac`** (flip of the diagonal `ac` of a quad,
`d` finite or `∞`, is the mutation).
`DMutS.lean` (~600 l) builds: `NoRad`, `transfer_rad`, `polyD_flip_of_split`, `face_base`,
`sum_one_face`, `sF/sG1/sG2`, `local_S1`, **`polyD_dflip_S1`** (flipping a folded radius is the mutation).
`DFlipMut.lean` (~220 l) builds: `folded_iff_per`, `not_folded_of_tag`, `quadD_update`,
`flipData_back`, `update_back`, **`polyD_dflip`** (every flip is the mutation; axioms [propext,
Classical.choice, Quot.sound], in `CheckAxioms.lean`). FLIP = MUTATION DONE (2026-12-20).
**Next (gauge + sufficiency)**: `DGauge.lean`: `mD n x y` (0/1/2: `x ≤ y`, `x ≤ Ty`, else; tagged order:
equal coordinates with different tags incomparable); face lemma (sides of a face in arrow position:
`mD = pos value + shift_j - shift_i`); `dstep` identity for each flip (via the four faces); then `DSuff`
(p̂ over DArcs with shifts, family over `{T // IsDTri n T}` with `dflip`, `family_tlpOnline`).

## Plan
M2: DFace → flips (three types) with flip = mutation → gauges → sufficiency → necessity → `tlp_typeD_iff`. Then M3.

**Design decisions (TLPSURF2, 2026-12-20).**
- Lifted points in ℕ, translations by explicit `0, n, 2n` only (omega cannot do `s * n`); geometry is done
  for chords with first endpoint `< 3n`, faces normalized to lowest vertex `< n`.
- LChord `ℕ × Option ℕ` (`none` = puncture). `lift T x s` (existing): spoke `(a+s, none)` in spoke form,
  else `(a+s, some (b+s))` (folded radius = base chord). `Sits T i c` := `c = lift (T i) 0 ∨ … n ∨ … 2n`.
  `EdgeL T c` := side `(u, some (u+1))` ∨ `∃ i, Sits T i c`.
- **Matrix = sum over faces** (textbook `B = Σ_Δ B^Δ`, avoids multiplicity issues of the Prop `ArrD`):
  `IsFace T (u,v,w)`: `u < v < w` (`w = none` ok), three sides edges; `faceSet T` = faces with `u < n`
  (box `range n × range 2n × (range 2n).insertNone`); face weight: arrows `uv → uw → vw → uv` between labels
  sitting on the sides; `polyD T i j = Σ_F (w_F i j - w_F j i)`.
- Flip: `flipD T k` := choice of `y ≠ T k` with `IsDTri (update T k y)`; uniqueness ⇒ `flip_flip`. Core
  lemmas: (K1) every label has a quad `a<b<c<d` (`d` may be `∞`; peripheral: inner apex + minimal
  containing edge, or spokes at both ends; spoke with ≥3 spokes: neighbouring spokes) or is a radius in
  the 2-radius situation (S); (K2/K3) two completions: a valid arc compatible with all other labels is
  `x` or `y`. Faces change locally: `faces T' = faces T - {F1,F2} + {G1,G2}`; local ind identity.
- Gauge: face lemma `mD(T i, T j) = position value (0,0,1) + shift_j - shift_i` for sides of a face; the
  dstep identity follows from face values in F1,F2,G1,G2.

## Log
- 2026-12-20: DMat (face sum), DGeom, DQuad, DCompl, DFlip, DFaces, DMut, DMutS, DFlipMut build;
  `polyD_dflip` proved (flip = mutation for all labels of every tagged triangulation, n ≥ 2).
