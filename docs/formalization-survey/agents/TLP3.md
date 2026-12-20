# TLP3 journal (rank ≤ 4 and two-index words)

## Goal
Formalize, in `lean/QuiverMutation/TLPRank4/` (namespace `QuiverMutation.TLP`), the rank-≤4 recognition of totally
linearly proper (TLP) orders and the two-index-word algorithm. Builds on the committed TLP library in
`lean/QuiverMutation/TLP/` (do not edit it): `Defs` (`LWEquiv`, `PlusAt`, `MinusAt`, `LinProper`, `mutPlus`,
`mutMinus`, `LStep`, `LRun`, `TLP`, `TLPOnline`, `cutDeg`), `Cyclic` (`tlp_cyclic_totallyProper`), `L2`
(`linProper_iff_not_cut_cut`, prescribed windings), `Polytope` (heights `IsHeight`, `Sol`, `run_iff_sol`,
`tlp_iff_sol_height`, `tlp_inf/sup`), `Projection` (forward update, `tlp_iff_no_stall`), `Seed`
(`exists_tlp_of_mutationAcyclic`), `Acyc`, `Star`.

Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, sections "Acceleration for words on two indices
in arbitrary rank" (+ "Computing the whole table for the two-index restriction") and "Full recognition on at most
four vertices" ("Intervals from freezing a pair", "Width lemma", "Triangle inequalities and extension across one
mutation"). Status: `P10-RESULTS.md` items 6 and 7 (hand-checked; numerical checks listed there). Reference
implementations: `docs/prover-prompts-2026-12-19/checks/p10_alternating.py` (`all_two_index_words`, `tlp_rank4`).

Milestones (headlines unconditional apart from problem hypotheses: `IsSkew B`, `MutationAcyclic B`, n ≤ 4):
- **M1 two-index words** (`TLPRank4/TwoIndex.lean`): for indices f ≠ s, the restriction of the TLP condition to
  words in {f, s}: the recurrence x_{t+1} = r[x_t]₊ − x_{t−1} along alternating words, the compression of long
  stretches, and a computable decision procedure `twoIndexOK B o f s` with
  `twoIndexOK_iff : twoIndexOK B o f s = true ↔ ∀ w ∈ words on {f, s}, ∃ lift of w from o ending linearly proper`.
- **M2 frozen-pair intervals and width lemma** (`TLPRank4/Width.lean`): the intervals C_ij from freezing a pair,
  the width lemma C_ij + C_ji ≥ 1 (n ≤ 4), covariance.
- **M3 rank ≤ 4 theorem** (`TLPRank4/Main.lean`): `tlp_rank4_iff`: for mutation-acyclic B with n ≤ 4,
  TLP B o ↔ (prescribed windings ∧ every two-index word passes) (equivalently all frozen-pair bounds hold in the
  order's own gauge); hence TLP is decidable for n ≤ 4 (`decidable_tlp_rank4` via a computable test).
  Also `tlpOnline_iff_tlp_rank4` (online = lookahead for n ≤ 4) if the proof gives it.
- **M4 (cost)**: if feasible, a polynomial bound (in bit size) on the two-index procedure in the library's
  `Costed` tick model; otherwise report precisely what is missing.
- `TLPRank4/Index.lean`, `TLPRank4/CheckAxioms.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you
and TLPSURF, which works in `lean/QuiverMutation/TLPSurf/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPRank4.<File>` (background for long builds).
- Never edit `lean/QuiverMutation/Spec/` or `lean/QuiverMutation/TLP/`; never run `scripts/spec_gate.sh`; do not
  touch the CollatzCycle WIP files or `lean/scratch-*`.
- If a statement is false as written, stop and report with evidence (do not weaken silently).

## Current state
2026-12-20: **M2 done** (width lemma). Files (all build, axioms clean): `Frozen.lean`, `Line.lean`,
`Seq.lean`, `ZLine.lean`, `Tests.lean`, `WidthLine.lean`, `WidthZero.lean`, `Width.lean`,
`CheckAxioms.lean` (+ `scratch/` test files, not part of the build target list).
Headlines: `width` (n ≤ 4, mutation-acyclic B, IsRef B g, x ≠ y ⇒ ∃ m, Allowed m ∧ Allowed (m+1)),
`allowed_edge_iff`, `allowed_dir_iff`, `fpok_of_twoIndex` (necessity), `Allowed.mutate` (covariance).
Next: M3 — `Triangle.lean` (acyclic exact table; cyclic component cases; TriLemma), `Main.lean`
(Helly via median of 3, extension across one mutation, strategy, `tlp_rank4_iff`), then decidability.

## Plan
Order: M3 first (headline; M1's procedure is not a prerequisite), then decidability, then M1/M4.
Architecture (all in namespace QuiverMutation.TLP, dir TLPRank4/):
1. `Frozen.lean`: `ftrans` (fold of `fstep`), coboundary linearity `fstep (g+δp) = fstep g + δp`;
   `PTest B g i j δ` = path tests (edge, directed two-paths, eliminated centre) for δ = p_i - p_j;
   `Allowed B g i j` = {δ | ∀ words w avoiding i,j, PTest (μ_w B) (ftrans B g w) i j δ};
   `FPOK B g` = ∀ i≠j, 0 ∈ Allowed; necessity (two-index pass ⇒ FPOK via run_iff_sol);
   windings of ftrans at every position (via a TLP order o₀ + gauge).
2. Width lemma (M2): ∃ m, m, m+1 ∈ Allowed x y (n ≤ 4). Proof plan: ℤ-line of the two centres,
   recurrence X(t+1)=r[X t]₊-X(t-1); costs Λ_u(slot) with relations (R1) within a time,
   (R2) same slot across a step, (R3) Λ(s+2)=Λ(s)-[X s<0]; key fact D=Λ_x-Λ_y takes ≤2
   consecutive values (r≥2: ≤1 negative block; r=1: period 5); directed paths have interval
   [min,max] of D at slots s,s±2; edge x–y: interval = directed-path interval whenever one occurs,
   otherwise persistent. r=0 / n<4: finite cases.
3. Triangle lemma (for δ∈A(i,j) ∃ y∈A(k,j), y-δ∈A(k,i)): B acyclic → exact formula C∈{0,1}
   (upper: tests incl. P4 shortcut; lower: tearings, `tlpOnline_of_tear`); B with cyclic component
   (n≤4 ⇒ rest ≤ 1 isolated vertex): common-neighbour triples / triangle+leaf triple, via width +
   exactness (edge, directed two-path).
4. Main: 1-D Helly (median of 3 convex sets), extension across one mutation (mixed: edges;
   source/sink: width in μ_k B + triangle), strategy S = TP ∧ FPOK ⇒ TLPOnline; `tlp_rank4_iff`.
5. Decidability: computable FPOK check (positions |t| ≤ T, T from transient bound; r≤1 periodic).

## Log
- Width-lemma refined plan (r ≥ 1): ℤ-line (Bt t, Gt t), c t = a/b by parity, Gt(t+1) =arr fstep;
  negative side via bwd steps `cob (fstep ..) e_c` (double step = cob (-e_c)). X_u(t)=Bt t u (c t),
  κ_t=cost to c t, κ'_t = cost to c(t+1). Λ_u(s) := κ_s if X s ≠ 0 else κ'_{s-1}; Inc(s) := X s≠0 ∨
  X(s-2)≠0; BS(t) := X t<0 ∧ X(t-1)≥0. Local: Inc σ ∧ Inc(σ+1) → Λ(σ+1)=Λσ-[BS(σ-1)];
  Inc σ ∧ ¬Inc(σ+1) → Λ(σ+2)=Λσ-[BS σ]. Count: Λ s - Λ(s+m) = #BS in [s-1, s+m-2].
  r≥2: ≤1 BS; r=1: period 5, one BS per window ⇒ D=Λx-Λy has diameter ≤1 ⇒ S := max.
  Directed path at slot s ⇒ D(s±2) = D s ± 1 ⇒ interval [S-1,S]. Edge: = directed interval at times
  with a directed path; unchanged across steps without one. r=0: interval at each centre constant;
  link by triangles / chordless square (winding 0 ⇒ D_a = D_b).
