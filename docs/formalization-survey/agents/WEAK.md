# Agent WEAK journal

## Goal
Formalize Theorem 3 (corank 1, weak budgets, decidable B ~ B*) and Theorem 4 (any corank, target universally
nondecreasing) of docs/kernel-descent/FLAT-DECIDABILITY.md as computable decision procedures with correctness
theorems (`decide… = true ↔ MutEquiv B B*`), style of KDesc.kdDecide_iff. First: referee-level NOTE.md in
docs/formalization-survey/weak/ (check every claim; flat-orbit bound explicit). Lean dir lean/QuiverMutation/KDescWeak/.

## Current state
- 2026-12-07: DONE. NOTE.md (all claims of Thms 1-4 verified correct, no corrections) + KDescWeak/ (7 files,
  1463 lines) built, standard axioms. Headlines: flat_entry_bound, flat_of_mutEquiv, flatDecide_iff,
  wkDecide_iff, weakSource_decide_iff.

## Plan
1. Read prover log improved-gadget-3.txt 2192–3147, KDesc/*, Tang/Normalize.lean, GMat kernel transport, wiki rows.
2. Write NOTE.md proofs.
3. Formalize.

## Log
- 2026-12-07: read prover log 2192-3147, KDesc/{Main,Descent,Kernel,Compute,BusyBeaver}, Tang/Normalize.
  Math checked: Lemma 1, Thm 1 (weight sorting), Gamma mod-4 invariance, Thm 2 (finite flat orbits), Thm 3, Thm 4
  all CORRECT as stated (Thm 2 per-block argument is right; subtle point: "row of contributing k changes only via
  weight-h Gamma-neighbours" holds because any l changing row k at its flat time has |P_lk|=2).
  Lean plan (decided):
  * Thm 2 via a potential: within a constant-weight block R with no i,j letters, L=letters(R),
    G={k in L : no Gamma-neighbour in L\{k}} (Gamma invariant), Phi = 2A_ij + sum_{k in G} corr(A_ik,A_kj) is
    invariant; |corr(A_ik,A_kj)| invariant for k in G; bounded by C^2 at k's flat time. C = max_{k,m} 2v_k/v_m.
    Whole word: sort by weight (insertion via commuting different-weight flat steps), split at last i/j letter,
    split suffix into weight blocks.
  * Thm 4: shortest word is NonDec (bubble) both ways (reverse from s1 with target weak) => sum const => flat.
  * Thm 3: KDesc-style: descend both inputs to weak sources (greedy, fuel sum q), then BFS flat orbit of one and
    test relabellings of the other (weak sources of a corank-1 class = one flat orbit, = Thm4 special case).
    Unconditional: wkDecide B B' = true <-> InWK B /\ MutEquiv B B'.
  * BFS generic closure with early stop; fuel (2K+1)^(n*n) via KDesc.boxCode.
- Flat.lean BUILT (defs FlatAt/FlatPath/Kst, Lemma 1 incl. flat_exhaust/flat_corr_zero, mutate_emod_four,
  flat_comm, flat_sort). Next: Orbit.lean (block lemma + flat_box).
- Orbit.lean BUILT: block_step/block_run/block_bound/sorted_bound, flat_entry_bound (Theorem 2, C = flatC v),
  flatBound, flat_inBox. Next: Shortest.lean (IsWeakSource, PosNonDec/UnivNonDec, flat_of_mutEquiv = Thm 4 core).
- Shortest.lean, Closure.lean, Decide.lean BUILT. Headlines: flatDecide_iff (Thm 4), wkDecide_iff (class version
  of Thm 3, unconditional), weakSource_decide_iff (Thm 3), flat_entry_bound (Thm 2), flat_of_mutEquiv.
  Next: CheckAxioms.lean, Tests.lean (#guard on Markov, 5-vertex P5 v=(2,2,1,1,1), flat cycles), NOTE Lean map.
- ALL BUILT, zero warnings in KDescWeak, axioms standard. Tests.lean #guards pass (orbit sizes 2, 4, 11, 29, 1).
  Added strictCount_le / exists_nonDec_strictCount_le (log's Σu−Σv bound). NOTE.md §10 Lean map written.
  Remaining: final report.
