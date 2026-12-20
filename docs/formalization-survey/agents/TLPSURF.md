# TLPSURF journal (types A, D, affine A)

## Goal
Formalize, in `lean/QuiverMutation/TLPSurf/` (namespace `QuiverMutation.TLP`), the polynomial TLP criteria for the
mutation classes of type A (triangulated polygons), type D (once-punctured polygons) and affine type A (annuli).
Builds on the committed TLP library in `lean/QuiverMutation/TLP/` (do not edit it; see `TLP/Index.lean` for the
headlines: `TLP`, `TLPOnline`, `cutDeg`, heights `IsHeight`, `tlp_iff_sol_height`, the one-move degree rules
`hasDeg_mutPlus/Minus`, `exists_plusAt/minusAt`, `linProper_iff_not_cut_cut`, `exists_order_of_prescribed`,
`tlp_acyclic_iff` in `TLP/Acyc.lean`), and on the surface library `lean/QuiverMutation/Surfaces/` (gluings of
triangles, `Gluing.flip`, `flip_Bmat : (G.flip e).Bmat = gmutate … G.Bmat`, punctures) and `FiniteType/`
(Dynkin types, `orientations_mutEquiv`).

Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, sections "All ranks of type A", "All ranks of
type D", "All ranks of affine type A" (test, necessity, sufficiency; the reconstruction sections are optional).
Status: `P10-RESULTS.md` items 13–15 (hand-checked; numerical checks listed there). Reference implementations:
`checks/p10_polygon.py` (`tlp_type_a`), `checks/p10_punctured.py` (`tlp_type_d`), `checks/p10_affine_a.py`.

Milestones (headlines unconditional apart from problem hypotheses). Choose the model so that statements are about
the library's matrices: a quiver is given together with a triangulation whose signed adjacency matrix it is (or
relabelling of it); the criterion is stated in terms of the triangulation's arcs and the order's heights.
- **M1 type A** (`TLPSurf/TypeA.lean`): polygon model (diagonals as pairs (a,b), lift T(a,b) = (b, a+N), heights
  extended by p(Tx) = p(x)+1, reference degrees g = 1 only on bc → ab in each face a < b < c). Theorem
  `tlp_typeA_iff`: TLP B o ↔ p(e) − p(f) ≤ min{r : e ≤ Tʳ f} for all diagonals e, f (r ∈ {0,1,2}), and
  `TLPOnline` holds when the test passes. Necessity via flips keeping two diagonals (common end, disjoint, nested
  cases); sufficiency via the monotone periodic extension p̂ and legal flips.
- **M2 type D** (`TLPSurf/TypeD.lean`): punctured polygon model (peripheral arcs, tagged radii, T(i,j) = (i+n, j+n)),
  `tlp_typeD_iff` with the same form of test.
- **M3 affine A** (`TLPSurf/AffineA.lean`): annulus model (bridges and peripheral sectors),
  `tlp_affineA_iff`: TLP ⇔ consistency ∧ spread ≤ 1 ∧ peripheral ≤ bridge heights ∧ equal peripheral heights on
  boundaries with ≥ 4 marked points.
- Optional M4: polynomial reconstruction of the model from the matrix (only if M1–M3 are done).
- `TLPSurf/Index.lean`, `TLPSurf/CheckAxioms.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you
and TLP3, which works in `lean/QuiverMutation/TLPRank4/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPSurf.<File>` (background for long builds).
- Never edit `lean/QuiverMutation/Spec/`, `lean/QuiverMutation/TLP/` or `lean/QuiverMutation/Surfaces/`; never run
  `scripts/spec_gate.sh`; do not touch the CollatzCycle WIP files or `lean/scratch-*`.
- If a statement is false as written, or the surface library forces a different model, stop and report with evidence.

## Current state
Not started.

## Plan
M1 → M3 (→ M4).

## Log
