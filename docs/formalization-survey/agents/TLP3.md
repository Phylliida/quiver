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
2026-12-20: **M2 and M3 done** (incl. decidability), axioms clean, ~5.1k lines in
`lean/QuiverMutation/TLPRank4/` (Frozen, Line, Seq, ZLine, Tests, WidthLine, WidthZero, Width,
Triangle, Acyc4, TriAll, Extend, Main, DecideLine, Decide, Index, CheckAxioms). Scratch test files
retired to `lean/old/TLPRank4/scratch/` (T1 contains a sorry — not built).
Headlines: `width`, `allowed_edge_iff`, `allowed_dir_iff`, `tri_all`, `extend`, `tlp_rank4_iff`,
`tlp_rank4_iff_fpok`, `tlpOnline_iff_tlp_rank4`, `allowed_iff_finCond`, `tlpRank4Test_iff`,
`decidable_tlp_rank4`. `#eval tlpRank4Test` checked on small examples (B_2, B_5 of the
exponential example → false; paths/triangles as expected).
Build: `lake build QuiverMutation.TLPRank4.CheckAxioms QuiverMutation.TLPRank4.Index`.
Not done: M1 (two-index procedure in arbitrary rank), M4 (cost bound). Precisely missing for M1:
(i) the exact state-set update on the line (reachable cut sets of the two centres, ≤ 4 per
position; available pieces: `fstep`, `hasDeg_mutPlus/Minus`, `run_iff_sol`, and for a fixed word
the computable exact test `sol_iff_satAll`/`solCons`); (ii) exactness of compressing stable
intervals (deletion argument for shortest failing walks, R^j = R^2) for r ≥ 2 and periodicity of
state sets for r ≤ 1 (the rank-4 line lemmas `recSeq`, `lam_count`, `stab_bound`, `cfs_period`
cover only the frozen-pair tests, not the end condition at all vertices); (iii) the graph search
and its correctness. M4: no cost accounting; note `tlpRank4Test` scans O(max entry) positions for
weight ≥ 2 (pseudo-polynomial), the source's affine skip for r = 2 is not formalized.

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
- Decidability progress: `DecideLine.lean` builds: CF/CFs, ptest_line_iff, dirf_bound, etest_all,
  etest_const, `window` (abstract), StabF/PosAt, RecSeq.reflect/stab_succ/stab_ge/posAt_of_stab/
  exists_stab, cfs_step, `window_pos` (r≥2, [lo,hi]), cf_congr, int_period, cfs_period,
  `window_one` (r=1, [0,4]), `window_zero` (r=0, position 0).
  Next `Decide.lean`: stab_bound (StabF f (max (f 0) 0 + 4)); window [-N,N],
  N = max(B x a,0)+max(B y a,0)+4; line positions are words (fwdW/bwdW, qb);
  FinCond B g x y := (∀ a b distinct off {x,y}, 0 ≤ B a b → LineOK) ∧ (n=3 conjunct) ∧ (n=2);
  LineOK := if B a b = 0 then PTest B g x y 0 elif = 1 then ∀ t∈[0,4] else ∀ t∈[-N,N] (line of
  cob g (ind b (-g a b))); tlpRank4Test B o := decide (InLambda B o ∧ ∀ i j, i≠j → FinCond ..).
- Decidability plan v2: on a line (r ≥ 1) PTest t ↔ ETest t ∧ CF(X_x t, X_y t, D t) ∧
  CF(-X_x(t-1), -X_y(t-1), D(t+1)) [CF a b D δ: (0<a→b<0→δ∈[D,D+1]) ∧ (0<b→a<0→δ∈[D-1,D]) ∧
  (a≠0→b≠0→|δ-D|≤1)]. Window W: (W1) CF parts at any t equal CF parts at some t'∈W (r≥2: regime
  beyond stable times T±: X(t-1),X(t)>0, D const via lam_succ; r=1: period 5 of X and D via
  cnt_five + lam_count); (W2) DirF t ⇒ DirF t' for some t'∈W; (W3) no DirF ⇒ ETest const.
  Then ∀t PTest ⇔ ∀t∈W PTest (DirF at t0 ∧ PTest t0 ⇒ δ∈{S-1,S} ⇒ all ETest). r=0: W={0}.
  Stable time existence (r≥2): some f t0 ≤ 0 (t0≥0) ⇒ stable by t0+4; else positive, cannot
  strictly decrease forever. Backward via g t = f (-t). Line positions = words (fwdWord/bwdWord).
- Decidability design (2026-12-20): test := InLambda-check (cycles via Fin ℓ → Fin n, ℓ ≤ n) ∧
  FPOK-check. FPOK ⟺ ∀ pairs, PTest at every line position (word_pos). Finite reduction:
  r = |B_ab| ≥ 2: beyond the stable time (all xs positive increasing or zero) the line tests are
  constant (lam_succ/R1-R3 show D constant, no DirF, edge persists); r = 1: period 10 of matrices
  + D periodic (cnt five) ⇒ tests periodic; r = 0: tests at the two centres constant
  (ctest_const), edge changes only through directed paths. Alternative cheaper route to explore:
  decide FPOK via exact interval data: A(x,y) determined by S (D-values) + directed/edge
  occurrences, all of which appear within the transient.
- M3 design (2026-12-20). Tri B g i j k := ∀ δ ∈ A(i,j), ∃ y ∈ A(k,j), y-δ ∈ A(k,i) (p_j=0,p_i=δ,p_k=y).
  Extension at k in B'=μ_k B: need y∈{0,1}∩⋂_{i≠k} A'(k,i); 1-D Helly (median of 3 convex sets);
  pairwise from Tri(B') with δ=0∈A'(i,j) (covariance); mixed k: edges force ⋂ ⊆ [0,1]
  (out-arrow k→j: A'(k,j)=[g_kj, g_kj+1]... via allowed_edge_iff in B'); source k: need each
  A'(k,i) ∋ value ≤ 1 (adjacent: edge; nonadjacent cyclic: triangle on others, common nbr j:
  j→i: Tri(B') + edges; i→j: new directed path i→j→k exact); acyclic: gauge 0. Sink symmetric.
  Tri cases: (1) some member adjacent to both others → TriCommon (edges exact, D ∈ A(u,v) from width
  + two-path bound) works in any gauge; (2) some pair in different components → A = ℤ;
  (3) ≤1 internal edge, connected, n=4: star / P4 / transitive triangle+leaf (acyclic: potential f)
  or directed triangle+leaf (cyclic: 6 instances via edge/dir exactness + winding).
  Acyclic toolkit (potential f strictly increasing on arrows): IsRef B 0; isotone 0-1 h ⇒ order
  via exists_order_of_cutDeg (key (1-h)N+f) ⇒ IsTear ⇒ TLP ⇒ h_i-h_j ∈ A_0(i,j); upper bounds:
  reach i j ⇒ A_0 ≤ 0 (shortest directed walk, length ≤3; length 3 at position [a]: shortcut);
  same component ⇒ A_0 ⊆ [-1,1] (distance 3 = P4: positions [a],[b],[a,b],[b,a]).
- Source k (X1'), i ≁ k: common neighbour j0 (k→j0): if j0→i: D' = cost'(k,j0)-cost'(i,j0)
  = g_kj0+g_j0i ∈ A'(k,i) (common-nbr fact in B') and old 0∈A(k,i)=dir interval ⇒ D' ≤ 1;
  if i→j0: new directed i→j0→k in B', exact, lower end g_kj0-g_ij0 ≤ 1. No common nbr: P4 → toolkit;
  separated → ℤ. Sink symmetric (need y ≥ 0). Toolkit needed only for star / P4 / transitive
  triangle+leaf (all have explicit potentials: star f(m)=1, leaves 0/2; P4 signed distance;
  transitive triangle in-degree, leaf f(m)±1).
- Width-lemma refined plan (r ≥ 1): ℤ-line (Bt t, Gt t), c t = a/b by parity, Gt(t+1) =arr fstep;
  negative side via bwd steps `cob (fstep ..) e_c` (double step = cob (-e_c)). X_u(t)=Bt t u (c t),
  κ_t=cost to c t, κ'_t = cost to c(t+1). Λ_u(s) := κ_s if X s ≠ 0 else κ'_{s-1}; Inc(s) := X s≠0 ∨
  X(s-2)≠0; BS(t) := X t<0 ∧ X(t-1)≥0. Local: Inc σ ∧ Inc(σ+1) → Λ(σ+1)=Λσ-[BS(σ-1)];
  Inc σ ∧ ¬Inc(σ+1) → Λ(σ+2)=Λσ-[BS σ]. Count: Λ s - Λ(s+m) = #BS in [s-1, s+m-2].
  r≥2: ≤1 BS; r=1: period 5, one BS per window ⇒ D=Λx-Λy has diameter ≤1 ⇒ S := max.
  Directed path at slot s ⇒ D(s±2) = D s ± 1 ⇒ interval [S-1,S]. Edge: = directed interval at times
  with a directed path; unchanged across steps without one. r=0: interval at each centre constant;
  link by triangles / chordless square (winding 0 ⇒ D_a = D_b).
