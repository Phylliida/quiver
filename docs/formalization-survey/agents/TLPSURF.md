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
2026-12-20: M1 in progress. Built: `Deg.lean` (dstep, exists_step, family_run/tlpOnline), `PolyGeom.lean`
(chords, IsTri, apexes, Quad, flipD/flip, isTri_flip, eq_flipD_of_isTri, flip_flip), `PolyMat.lean` (ArrE, polyB,
gref, arr_to/from_ac/bd neighbour lemmas, arr_update_ac). `PolyMut.lean` built (polyB_flip, dstep_gref_ac/bd, flip_cases). `PolyReach.lean` built (flipSeq, exists_insert(_list), exists_fan, fan_topological).
`TypeASuff.lean`, `TypeA.lean` built: **`tlp_typeA_iff`, `tlpOnline_typeA`, `tlp_iff_tlpOnline_typeA` proved**,
axioms [propext, Classical.choice, Quot.sound] (`CheckAxioms.lean`). M1 core DONE 2026-12-20.
Next: `LiftSpec.lean` (mT = min{r : x ≤ T^r y} with T an Equiv.Perm of ℤ×ℤ and zpow), `Index.lean`, report M1,
then M2 (type D).

## Plan
M1 → M3 (→ M4).

**M1 design (own coordinate model, not the `Surfaces/` gluings: the test is coordinate based).**
- Polygon `N`, diagonals numbered pairs `(a,b) : ℕ × ℕ`, `a < b < N`; labelled triangulation
  `T : Fin n → ℕ × ℕ` (`IsTri N T`: diagonals, injective, pairwise noncrossing, maximal).
  `Edge T z` = side or diagonal of `T`. Arrows `Arr T x y` (three shapes: `ab→ac`, `ac→bc`, `bc→ab`,
  third side an edge); `polyB N T i j = 1/-1/0`; `gref T i j = [ (T j).1 < (T i).1 ]` (lex cut degrees).
  `mT N x y = 0 if x ≤ y, 1 if x ≤ T y = (y.2, y.1+N), else 2`.
- General (`Deg.lean`): `dstep B k D s` (degrees after a move with sign s); one step from a totally proper
  order with degrees `D` when `dstep` is `{0,1}` on new arrows (`exists_plusAt/minusAt`, `hasDeg_mutPlus/Minus`);
  family lemma ⇒ `TLPOnline` + states along any word; LRun tracking lemma for necessity.
- Geometry (`PolyGeom.lean`): inner/outer apex existence and uniqueness (from noncrossing + maximality).
- Flip (`PolyFlip.lean`): config F (`T k = ac`, quad a<b<c<d → `bd`) / config R (`T k = bd` → `ac`);
  flip is a triangulation, unique, involutive.
- Matrix (`PolyMat.lean`): neighbours of `T k` are the quad sides; `polyB (flip) = mutate k polyB`;
  gauge identity: `dstep (gref + δq) s = gref' + δ(update q k (q k + s + c))`, `c = 0` (F) / `-1` (R).
- Reach (`PolyReach.lean`): insertion of a noncrossing diagonal keeping labels not crossing it
  (flip the face at one end); fan at 0 reachable; fan has a topological order with `gref = 0`.
- `TypeA.lean`: `phat y = max_i (p i - mT (T i) y)`; sufficiency via family; reference totally proper
  order for every `T` (from the fan with p = 0); necessity by insertion (common end / disjoint / nested).

## Log
- 2026-12-20: Deg, PolyGeom (503 l), PolyMat (294 l) build clean.
- 2026-12-20: TypeA builds; M1 headline theorems proved.
- 2026-12-20: PolyMut builds (indicator `ind` avoids Decidable-instance mismatch in `ite`; 25-case identity
  via rcases + simp only, not simp_all).
