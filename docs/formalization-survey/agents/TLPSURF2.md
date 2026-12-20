# TLPSURF2 journal (successor of TLPSURF: type D, then affine A) — also the journal of successor TLPSURF3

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
**TLPSURF3 (2026-12-20)**: sufficiency DONE (`tlpOnline_typeD` in `TypeDSuff.lean`, with
`exists_refD`, `gauge_dflip`); remaining: necessity `TestD` ⇐ TLP, then `tlp_typeD_iff` in `TypeD.lean`.
See "TLPSURF3 session" below for files and the necessity plan.

Older state (TLPSURF2, end of session 1): Everything below builds; no sorry/axioms; `CheckAxioms.lean`
prints [propext, Classical.choice, Quot.sound] for `isDTri_dflip`, `dflip_dflip`, `polyD_dflip`.
Files (lines): DMat 115 (face-sum `polyD`, `Sh`, `Sits`, `EdgeL`, `IsFace`, `faceSet`, `fw`), DGeom 438,
DQuad 107, DCompl 392, DFlip 563, DFaces 331, DMut 577, DMutS 577, DFlipMut 221, DGauge 63 (`mD`, `cnt`,
`cnt_cases`, `mD_nonneg/le_two/self`, `mD_eq`); Index/CheckAxioms updated (Index has an `example` for
the D flip results). Old ArrD-based DMat backed up in `lean/old/TLPSurf/DMat_ArrD.lean`.
**DONE for M2**: model, flips (`dflip`, `isDTri_dflip`, `dflip_dflip`, uniqueness `FlipData.eq`),
**flip = mutation `polyD_dflip`** (all 6 configurations).
**EXACT NEXT STEP**: in `DGauge.lean`, the face lemma `face_mD`: for `IsFace n T (u,v,w)` and labels
`i, j` sitting (shifts `si, sj ∈ Sh`) on sides in arrow position 12 / 23 / 31, `mD n (T i) (T j) =
v + cnt n sj - cnt n si` with `v = 0, 0, 1` (use `mD_eq`; side coordinates `(u,v)`, `(u,w*)`, `(v,w*)`,
`w* = w` or `u+n`/`v+n` at ∞; distinct numbered coordinates: sides of a face are never translates —
needs: finite edges have length ≤ n, length n only for base chords (folded), no spoke faces with
`v = u+n`). Then the local neighbour formula `polyD T i k = ind PA + ind PC - ind PB - ind PD` for
config ac (extract from the `hBk` step of `polyD_flip_of_local` / `hL` in `polyD_update_ac`; config bd
by negation via `dflip_dflip`), then the dstep identities, then `DSuff`.

**Next (gauge + sufficiency), detailed plan** (`DGauge.lean`, `DSuff.lean`):
- `mD n x y := if x.a ≤ y.a ∧ x.b ≤ y.b ∧ (x.a = y.a ∧ x.b = y.b → x.t = y.t) then 0 else if
  x.a ≤ y.a + n ∧ x.b ≤ y.b + n then 1 else 2` (= min {r : x ≤ T^r y} for numbered arcs, tags
  incomparable at equal coordinates). Shift count `cnt s` (0..4 for s ∈ Sh).
- Coordinates of a lift: `(T i).a + s, (T i).b + s` (spokes: `(u, u+n)`). Face lemma: for a face
  `(u,v,w)` the side coordinates `s1=(u,v)`, `s2=(u,w*)`, `s3=(v,w*)` (`w* = w`, or `u+n`/`v+n` for ∞)
  satisfy `s1 ≤ s2 ≤ s3 ≤ T s1`; for i→j in position 12/23/31: `mD(Ti,Tj) = v + cnt sj - cnt si`,
  `v = 0/0/1` (coordinates distinct, so tags irrelevant).
- Gauge (dstep) per config via position values: new arrows `ab→ad` (0=0+0), `cd→bc` (1=1+0); reversed:
  `v_G(Y→J) = 1 - v_F(J→X)`, `v_G(I→Y) = -v_F(X→I)`; sign `s = P(Y) - P(X)` with a lift `Y` of the
  new arc in `[X, TX]` (`P = p̂ + cnt`): ac: Y = bd; bd: Y = T(ac); S1: Y = spoke lift; S2: Y = T(other tag).
  Neighbour signs from the local formula `polyD T i k = ind PA + ind PC - ind PB - ind PD` (extract
  from `polyD_flip_of_local`'s `hBk`).
- `phatD T₀ p x = sup_i (p i - mD (T₀ i) x)`; monotone along lifts (`p̂ x + cnt s ≤ p̂ y + cnt t` when
  `x+s ≤ y+t`), `≤ +1` under `T`; `= p` on `T₀` when the test passes. Family over `{T // IsDTri n T}`
  with `dflip` (`polyD_dflip`), `family_tlpOnline`.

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
- 2026-12-20 (end of session 1): DGauge started (`mD`, `mD_eq`); Index/CheckAxioms updated;
  final report sent. Remaining for M2: gauge, sufficiency (p̂ family), reference order (folded fan
  reachability), necessity (folding constructions), `tlp_typeD_iff`; M3 not started.
- 2026-12-20: DMat (face sum), DGeom, DQuad, DCompl, DFlip, DFaces, DMut, DMutS, DFlipMut build;
  `polyD_dflip` proved (flip = mutation for all labels of every tagged triangulation, n ≥ 2).

## TLPSURF3 session

### Plan (TLPSURF3, 2026-12-20)
- **DGauge.lean** (rewrite of the 63-line stub, old one backed up): `LCh x s y t` (lifted coordinates
  `X = (x.a+s, x.b+s)`, `X ≤ Y ≤ X+n`, `Y ≠ X`, `Y ≠ X+n`); `mD_chain` (`mD x y = cnt t - cnt s`,
  `mD y x = 1 + cnt s - cnt t`); tag-free `mD_cases`; abstract certificate `GCert B k g g' c`
  (ha: in-nbrs `g j k + g' k j = 1+c`, hb: out-nbrs `g k i + g' i k = -c`, hd/hd': paths through k
  old/new), `GCert.inv` (c ↦ -1-c), `dstep_of_gcert` (dstep = new degrees with `q' k = q k + s + c`).
- **DNbr.lean**: neighbour formulas of `k` for config ac (`polyD T i k = ind PA + ind PC - ind PB - ind PD`)
  and S1 (`ind (A,b) - ind (b,A+n)`) via `polyD_split`/`rem_k`/`sum_two_faces`/`sum_one_face`;
  then `gcert_ac`, `gcert_S1`, and `gauge_dflip` (all 6 configs, inverses by `GCert.inv`) with a lift
  relation `LCh` between old and new arc giving `s ∈ {0,1}` from a monotone `P = p̂ + cnt`.
- **DSuff.lean**: `phatD`, monotonicity on lifts (`P` monotone, `+1` per period), arrow lemma (an arrow
  lies in a face: `LCh` between the two lifts), family over `{T // IsDTri n T}` with `dflip`,
  `tlpOnline_of_hdegD`.
- Reference order: reach all-spokes? / folded fan; then necessity.

### Log (TLPSURF3)
- DGauge (207 l: + mD_of_ne, mD_cases, Num, LCh, mD_chain, GCert, GCert.inv, pos_of_mutate,
  dstep_of_gcert), DNbr (337 l: polyD_ik, mDg, wst, sits_coord, nbr_ac, gcert_ac, nbr_S1, gcert_S1),
  DGaugeFlip (193 l: GData, GData.inv, **gauge_dflip** for all six configurations) build.
- DSuff (251 l: mD_lift_mono/succ, phatD, phatD_lch, TestD, phatD_eq, arrow_lch, phatD_arrow,
  DTri, hdegD, typeD_step, tlpOnline_of_hdegD) builds.
- DReach (376 l: dflipSeq, folded_of_spoke_flip, exists_folded, exists_fan_at (longest non-a arc
  flips to an a-arc), exists_face_pos, fan_arrow, fanD_topological, **exists_refD**) builds.
- TypeDSuff (124 l: exists_heightsD_of_tlp, **tlpOnline_typeD**, track_runD, nec_word, test_of_adj)
  builds; CheckAxioms updated (all [propext, Classical.choice, Quot.sound]).
- Next: necessity (`TestD` from TLP): needs a D-insertion lemma (words avoiding e, f reaching a
  triangulation where e, f are adjacent or chained through z); see "Necessity plan" below.
