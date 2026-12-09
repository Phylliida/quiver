# FZCOUNT journal

## Goal
FZ counting theorems for simply-laced finite type (A_n, D_n, E_6,7,8), skew-symmetric B:
1. #cluster variables = |Φ⁺| + n (principal + coefficient-free), bijection with Φ_{≥-1} (FZ II Thm 1.9).
2. #clusters = generalized Catalan number (A_n, D_n all n by a model; E by kernel decide).
Lean dir lean/QuiverMutation/FZCount/ (FiniteType/ frozen, read-only). Blueprint docs/formalization-survey/fzft/COUNT-BLUEPRINT.md.

## Current state
2026-12-08: **COMPLETE.** All goals formalized in lean/QuiverMutation/FZCount/ (4934 lines, 20 files), build
`lake build QuiverMutation.FZCount.CheckAxioms` succeeds; axioms of all headlines: propext, Classical.choice,
Quot.sound. Headlines (Main.lean): FZ_clusterVar_count, FZ_clusterVar_bij, FZ_clusters_count, numClusters_A/D.
Not done: LeafD omega speed-up (not mine). TypeD.lean compiles slowly (~3 min: T1..T5 split_ifs) — could be
sped up by the explicit-condition technique used in T3.

## Plan
1. Explore library (FiniteType/Covering, Finite2bCore, Finite2b, Laurent/GVec, FPoly, Potential, ST/).
2. Write COUNT-BLUEPRINT.md, message main.
3. Formalize.

## Log
- 2026-12-08: blueprint fzft/COUNT-BLUEPRINT.md written, approved by coordinator. Route: star theorem
  (Thm S) -> realized d-vectors/segments -> cluster vars (joint states upper bound, bipartite w-argument +
  cf transport lower bound) -> clusters (cluster determines joint state; YGA recursion n N = sum r_i N(Q\i);
  product formula; r_i per type A (intervals), D (epsilon coords), E (decide)).

## HANDOFF
- Lean files: lean/QuiverMutation/FZCount/ (see Current state for which exist/build).
- Read COUNT-BLUEPRINT.md for the math. Phase order: Basic -> Restrict -> Star -> Tau -> Joint -> CoeffFree
  -> Recursion/Product -> Type A/D/E -> Main/CheckAxioms.
