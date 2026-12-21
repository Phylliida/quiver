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
**TLPSURF3 (2026-12-20): M2 (type D) DONE.** `tlp_typeD_iff` (n ≥ 3), `tlpOnline_typeD` (n ≥ 2),
`tlp_iff_tlpOnline_typeD` in `TypeD.lean`/`TypeDSuff.lean`; `#print axioms` = [propext,
Classical.choice, Quot.sound] (CheckAxioms.lean); Index.lean updated (old Index backed up to
lean/old/TLPSurf/Index_v1.lean). Build: `lake build QuiverMutation.TLPSurf.Index
QuiverMutation.TLPSurf.CheckAxioms`. **Next step: M3 (affine A), not started**, design in TLPSURF.md
("Affine A model"). Reusable for M3: Deg.lean (family_tlpOnline, family_run), GCert/dstep_of_gcert
(DGauge), test_by_word/test_by_word2 pattern (nec_word + LinProper.not_cut_cut).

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
- DNec1 (229 l: nbr_bd, quad_of_per, quad_excl, arrow_S1/S2/S3 = arrows between a peripheral label
  on a face side (lift 2n) and the labels on the other sides) builds.
- DNec2 (143 l: cnt_vals, **left_mono**, **right_mono**: universal monotonicity along nested arcs
  with a common end, from degrees in {0,1}) builds.
- DNec3 (299 l: Cont, cont_of_edge, clear_t, spoke_at, fold_spokes, **exists_fold_at**: fold at a
  chosen t never flipping kept labels (kept peripheral labels do not contain t, kept radii at t)) builds.
- DNec4 (346 l: wL, wR, InsideW, noin_of_folded, per_facts, insideW_of_lift, insideW_trans, GoodL,
  GoodR, **left_fan**, **right_fan**) builds.
- DNec5 (176 l: folded_lt, fanL_edge/fanR_edge (fan arcs not crossing g are labels, by
  maximality), test_by_word, KeepAt, exists_left_config/exists_right_config (fold at t + fan keeping
  g ∈ {e,f}, word avoiding e, f)) builds.
- DNec6 (≈220 l, builds): nec_disj (P4: x before y ⇒ p x - p y ≤ cnt sy - 2), adj_both (arrow after
  a word ⇒ both bounds), nec_cend (P2), nec_cstart (P1). sits_at helper added to DNec5.
  + nec_nest1, nec_nest2 (DNec6 345 l builds).
- DNec7 (87 l): **nec_per**: TestD inequality for every pair of distinct peripheral labels (dispatch
  by lifting f to start in [U, U+n)). BUILDS.
- DNec8 (94 l): hdeg_of_hd, **nec_fpair** (R1, folded pair, n ≥ 3) BUILDS.
- DNec9 (350 l, BUILDS): cnt_add, nec_rad_start, nec_rad_end, nec_rad_in1, nec_rad_in2 (all of R2).
- NEXT: DNec10 = R3 two spokes: (1) reduce to exactly two radii e,f keeping them (flip other radii;
  a spoke flipped into a radius would fold, impossible with e,f at different points); (2) exists_sector
  for f gives a' = U = u+2n, c' = U+n, sector bases z=(U,W), z'=(W,U+n); arrow_S1 at a sector base
  label with the spoke face (d = none) gives z→r_u, r_w→z resp. r_u→z', z'→r_w; mD values 0/1 via
  mD_chain; boundary-base cases need the no-cut-cut fact (test_by_word2 from LinProper.not_cut_cut);
  then TypeD.lean: test_of_tlpD dispatch (both peripheral: nec_per; radius/peripheral: window lift,
  nec_rad_start/end/in1/in2; folded pair: nec_fpair; spokes: DNec10), tlp_typeD_iff.
- (R2 plan) DNec9 = R2 (radius r at u vs peripheral y; fold at u keeping r,y via exists_left/right_config
  with g = y; window lift of y: (Y1,Y2) in [A, A+n], A = u+n (nbr_S1 frame)): (a) Y1 = A: right fan ⇒
  (Y2, A+n) edge (fanR_edge or boundary) ⇒ base face (A,Y2,A+n) ⇒ nbr_S1 arrow y→r ⇒ adj_both;
  (b) Y2 = A+n: left fan ⇒ (A,Y1) edge ⇒ arrow r→y ⇒ adj_both; (c) strictly inside: (i) left fan:
  z=(A,Y2) label, face (A,Y1,Y2) ⇒ z→y (arrow_S2 in the +n frame), l=(A,A+n-1) ⇒ l→r (nbr_S1),
  left_mono z⊆l ⇒ p y - p r ≤ 2 - cnt sy = mD(y,r); (ii) right fan: z'=(Y1,A+n), y→z' (arrow_S1),
  l'=(A+1,A+n) ⇒ r→l' (nbr_S1), right_mono l'⊃z' ⇒ p r - p y ≤ cnt sy = mD(r,y).
  Then R3 two spokes (DNec10), TypeD.lean.
- (old plan) NEXT: radius cases (DNec8): R1 folded pair, R2 radius vs peripheral (fold at the radius point, then
  left/right fan; base face via fanL/R_edge + nbr_S1 for arrows), R3 two spokes; then TypeD.lean:
  test_of_tlpD (dispatch on IsRad), tlp_typeD_iff, Index/CheckAxioms.
- DNec10 (247 l): test_by_word2, two_radii, nec_spokes; TypeD (113 l): test_of_tlpD,
  **tlp_typeD_iff**, tlp_iff_tlpOnline_typeD. ALL BUILD; M2 complete.
- (old) NEXT: DNec6 = case lemmas P1–P4 stated with x at lift 2n, y at lift sy ∈ {2n,3n} (faces built from
  edges: labels via fanL/R_edge, boundary sides, base chord; arrows via arrow_S1/S2/S3 at the 2n lift
  of the relevant label (translate the frame by -n when that label sits at 3n); mD values via
  mD_chain/mD_eq), then dispatch of all pairs (e at 2n, f lifted with start in [U, U+n)),
  radius cases (R1–R3), TypeD.lean assembly.
  Case plan (pairs x,y; numbered; P(·) = p' + cnt on lifts):
  (P1) common start (u,v)⊂(u,v'): fold at v' (mod n), right_fan keeping x ⇒ inner apex of y is v ⇒
       arrow x→y (arrow_S2 at l=y) ⇒ test_of_adj (both directions).
  (P2) common end (u,v)⊃(u',v): fold at u, left_fan keeping y ⇒ inner apex of x is u' ⇒ arrow x→y
       (arrow_S2 at l=x) ⇒ test_of_adj.
  (P3) strictly nested x⊃y: (i) fold at u, left_fan keeping y: z=(u,v') with face (u,u',v'), arrow
       z→y (arrow_S2 at z) + left_mono z⊂x ⇒ p y - p x ≤ 1; (ii) fold at v, right_fan keeping y:
       z'=(u',v), face (u',v',v), arrow y→z' (arrow_S1 at y) + right_mono x⊃z' ⇒ p x - p y ≤ 1.
  (P4) disjoint x=(u,v) before y=(u',v') (v ≤ u', v' ≤ u+n): fold at u, left_fan keeping y ⇒ face
       (u,u',v') with z=(u,u'), arrow y→z (arrow_S3 at y), left_mono x⊆z ⇒ P(x) ≤ P(y); the other
       direction is the same lemma for (y, x+n) (fold at u').
  (R1) folded pair: base face (A,b,A+n) from flipData_S1, n ≥ 3 ⇒ a label on a base side, nbr_S1 ⇒
       both radii adjacent to it in the same direction ⇒ |Δ| ≤ 1 (no word).
  (R2) radius r at u vs peripheral y: fold at u keeping r,y; y starts at u: right_fan keeping y ⇒
       base apex v ⇒ arrow y→r (nbr_S1) ⇒ test_of_adj; y ends at u: left_fan ⇒ arrow r→y; y strictly
       inside: nested (i)/(ii) with mono through the base face (left/right_mono + nbr_S1).
  (R3) two spokes r_u, r_w (u<w): flip other spokes until exactly two (keep r_u, r_w); sector bases
       z=(u,w), z'=(w,u+n) (n ≥ 3 ⇒ one is a label); arrows z→r_u, r_w→z, r_u→z', z'→r_w
       (arrow_S1 with d = none); bounds from {0,1} degrees plus no cut-cut 2-path at the linearly
       proper endpoint (linProper_iff_not_cut_cut; extend nec_word to return LinProper).
- Next (DNec4): window fans in the fold at t keeping one peripheral arc g. Window coordinates
  `wL t x = if t ≤ x.a then x.a + n else x.a + 2n`, `wR` likewise (window [t+n, t+2n]);
  `InsideW t x g := wL g ≤ wL x ∧ wR x ≤ wR g ∧ coords differ`. Left fan: good = starts at t ∨ = g ∨
  radius ∨ InsideW x g; flip the longest bad k (quad_of_per: config ac impossible (containing label
  starts like k, is bad and longer, or makes k inside g); config bd: containing label l starts at t
  or is a radius ⇒ flip (flipData_fin_bd) starts at t). Right fan: mirror (good = wR = t+2n; config
  bd impossible; config ac ⇒ flip ends at t). Conclusion: ∀ kept-good i, i ∉ ks; final ∀ i good.
  Then DNec5: the case analysis using inner apexes of final configurations + arrow_S1/2/3 +
  left/right_mono + test_of_adj; then TypeD.lean with `tlp_typeD_iff`.
- Next: necessity (`TestD` from TLP): needs a D-insertion lemma (words avoiding e, f reaching a
  triangulation where e, f are adjacent or chained through z); see "Necessity plan" below.

### Necessity plan (TLPSURF3, written before starting it)
Goal `test_of_tlpD : TLP (polyD n T) o → HasCut (mDg + δp) → TestD n T p` (needs `3 ≤ n` at least:
for n = 2 the quiver has no arrows and heights are arbitrary; headline `tlp_typeD_iff` will be stated
as `TLP ↔ ∃ p, HasCut ∧ TestD` like type A, with `4 ≤ n` as in [P10]).
Tools already proved: `nec_word` (word avoiding e, f ⇒ heights p' = p at e, f, degrees in {0,1}),
`test_of_adj` (an arrow between e, f gives both bounds), `nbr_ac`/`nbr_S1` (arrows at a label from its
quad), `exists_quad_per` (quad of a peripheral label; in folded form config bd at a vertex t is
impossible for arcs starting at t since the containing edge would contain t), `exists_fan_at`.
Key facts for chains: for an arrow i → j with `LCh (T i) s (T j) t` the degree is
`P(j,t) - P(i,s) ∈ {0,1}` (`P = p' + cnt`), so P is monotone along chains of arrows going up in the
lifted order. Linear properness also forbids 2-paths with both degrees 1
(`linProper_iff_not_cut_cut`), needed for two spokes (paper: sector bases).
Planned lemmas:
1. `fan_mono`: T' folded at t, labels i, j with `(T' i).a = (T' j).a = t`, `(T' i).b < (T' j).b`
   ⇒ `p' i ≤ p' j` (induction on `(T' j).b`: quad of j is `(t, w, x, y)` (config ac); w = b_i gives
   the arrow i → j by `nbr_ac`; w > b_i gives a label (t, w) in between; w < b_i crosses).
2. Relative fan reachability `exists_rfan`: folded at t, K = labels kept; flip the longest label that
   is not in K, does not start at t and is not inside a K-arc (window [t, t+n]); its flip starts at t.
3. Folding at t keeping K (paper: keep spoke at t, remove other spokes; or create the spoke at t by a
   sector-base flip after inserting two sides) — the hardest remaining piece.
4. Case analysis: disjoint/common end/nested peripheral pairs via fold at the start of e and chains
   e → fan → (t, g) → f; radius vs peripheral via fold at the radius point; two spokes via the 4-cycle
   / 2-path argument; folded pair via a common neighbour.
Refined necessity plan (TLPSURF3): P(X) := p' + cnt on lifts; test ⟺ P(X_e) ≤ P(Y) for Y the minimal
lift of f above X_e. Universal (no word) facts: an arrow i→j with LCh(i,j) gives P(i) ≤ P(j) ≤ P(i)+1;
**left-mono**: labels (P,x) ⊂ (P,y) (common start, any T) have P((P,x)) ≤ P((P,y)) (induction via the
inner face (P,w,y) of the longer one; nbr_ac at l = (P,w) whose outer face is (P,w,y));
**right-mono**: (x,Q) ⊃ (y,Q) gives P((x,Q)) ≤ P((y,Q)) (needs nbr_bd = nbr_ac for k at (b,d),
derivable by flipping). Words: (R1) `fold_at t` keeping labels not containing t (clear t by flipping
the SHORTEST label containing t: its inner apex is t so the flip ends/starts at t; then S1-flip of the
tag at a ≠ t gives a spoke at t; then flip other spokes); (R2) left fan at t in the folded window with
one kept arc K (bad = not K, not starting at t, not inside K; flip the longest bad); (R3) right fan
(mirror). Cases: common start (u,v)⊂(u,v'): fold at v', right fan K={e} ⇒ face (u,v,v') ⇒ arrow;
common end (u,v)⊃(u',v): fold at u, left fan K={f} ⇒ arrow; disjoint v ≤ u' (window of u): fold at u,
left fan K={f} ⇒ f → (u,u') (31) + left-mono; other direction = same lemma for (f, e+n); nested
(u,v)⊃(u',v'): (i) fold u, left fan K={f}: (u,v')→f + left-mono; (ii) fold v, right fan K={f}:
f→(u',v) + right-mono; radius at u vs arcs: fold at u, radius = base, nbr_S1 + fans; folded pair:
common neighbour on the base face (n ≥ 3); two spokes: make them consecutive with ≥ 3 spokes (arrow).
