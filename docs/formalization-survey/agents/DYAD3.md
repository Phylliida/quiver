# DYAD3 journal

## Goal
Prove DYAD2's obligation `WindingOK` (`lean/QuiverMutation/DyadicDecide/Complete.lean` l.30) for the computable
transcription `Wind.windingOrder` in `DyadicDecide/Winding.lean` (do not edit). New files only:
`lean/QuiverMutation/DyadicDecide/Winding*.lean` (not Winding.lean), headline `windingOK : WindingOK` in
`DyadicDecide/WindingOK.lean`, `#print axioms` in `DyadicDecide/WindingCheckAxioms.lean`.
Paper outline: `docs/dyadic-descent/WINDING-PROOF.md`; test script `docs/dyadic-descent/winding_check.py`.

## Current state
- 2026-12-14: **DONE.** `windingOK : WindingOK` (DyadicDecide/WindingOK.lean) and `decideDyadic_iff` (DyadicDecide/Main.lean,
  per main's request) build; `#print axioms` = [propext, Classical.choice, Quot.sound] (WindingCheckAxioms.lean; also
  added to DyadicDecide/CheckAxioms.lean). No sorry/native_decide/axiom. Status sent to main.
- Build: `lake build QuiverMutation.DyadicDecide.WindingCheckAxioms QuiverMutation.DyadicDecide.CheckAxioms`.

## Plan
1. DONE outline `docs/dyadic-descent/WINDING-PROOF.md` (§0 BFS … §8). Status sent to main.
2. Lean files (all `lean/QuiverMutation/DyadicDecide/`), generic ones first:
   - `WindingBF.lean`: bfLoop correctness (walks; round n no change; output feasible).
   - `WindingGJ.lean`: gaussJordan correctness (solution-set invariant, injective A ⇒ returns x*).
   - `WindingGF2.lean`: bitsOf, `independent l = true ↔ LinearIndependent (ZMod 2) (bits ∘ l)`.
   - `WindingBFS.lean`: bfs invariants ⇒ (T) par/depth facts, spanning.
   - `WindingTree.lean`: treePath ⇒ fundamental list cycles.
   - `WindingCyc.lean`: steps/cycSum, split identity, findChordP spec, chordless conversion.
   - `WindingBasis.lean`: chordlessBasis invariants.
   - `WindingRestrict.lean`: tree lemma, |fam| = k, det odd, A injective.
   - `WindingOK.lean`: κ, assembly, `windingOK : WindingOK`. `WindingCheckAxioms.lean`.
Useful existing: `Sel.windingorder_sound_of`, `Sel.opos_sortBy_lt` (SelectLambda.lean l.667-675),
`windingorder_complete` (WindingOrder.lean), `eta_anti`, `wind_eq_sum_eta`, `wsum`, `cyc_sum` (Wiggle.lean).

## Log
- MAIN REQUEST (2026-12-14): after windingOK builds, create `DyadicDecide/Main.lean`: `theorem decideDyadic_iff {n : ℕ} {B : Mat n} (hB : IsSkew B) : decideDyadic B = true ↔ MutationAcyclic B := decideDyadic_iff_of_windingOK windingOK hB` (namespace QuiverMutation.Dyadic; import MainStaged + WindingOK); add #print axioms windingOK + decideDyadic_iff to WindingCheckAxioms.lean; may edit DyadicDecide/CheckAxioms.lean to import Main and print decideDyadic_iff.
- outline written; no code gaps found.
- WindingBF.lean DONE (builds, no sorry): `bfLoop_some` (feasible Z ⇒ bfLoop cons (m+2) 0 0 = some Y, Y feasible).
- WindingGJ.lean DONE: `gaussJordan_spec` (WF k rows, xs solves (resid=0), A injective ⇒ gaussJordan = some r, ent r c k = xs c). `ent rows i j = (rows.getD i []).getD j 0`.
- WindingGF2.lean DONE: `bitsOf`, `bitsOf_xor`, `LIL l` (Fin-indexed LinearIndependent of bitsOf l[i]), `independent_iff : independent vs = true ↔ LIL vs`, `LI_update` (v i0 = x + y, LI v, ¬LI(update v i0 x) ⇒ LI(update v i0 y)).
- WindingBFS.lean DONE: `bfs_spec` (order nodup, head 0, par 0 = none, v≠0 → par v = some p, B p v ≠ 0, p before v), `depth_spec` (depthF 0 = 0; par v = some p → B p v ≠ 0 ∧ depthF v = depthF p + 1).
- WindingCyc.lean DONE: `LCyc` (three, nodup, chain, close), `psum`, `csum`, `csum_split` (antisym F), `findChordP_some/none`, `LCyc.adj` (finRotate), `split_lcyc` (A++p::(M++q::Z), halves p::(M++[q]), q::(Z++A++[p])), `chord_lists` (take/drop forms of h1,h2), `chordless_of_findChordP`. NOTE: never name a list `c` (c[i] = cycle notation!).
- WindingTree.lean DONE: `treePath_spec` (abstract par/depth: hpar depth v = depth p + 1, hroot unique none, hd0): nodup, head? a, getLast? b, IsChain tree pairs.
- WindingBasis.lean DONE: `eF`, `bitsOf_vecC` (= csum eF), `split_spec`, `FInv` (vecs_eq, lcyc, indep), `splitLoop_spec`, `basis_spec` (FInv fam0 ⇒ FInv chordlessBasis ∧ same length ∧ all findChordP none).
- REMAINING PLAN:
  - WindingEdges.lean DONE (mem_edgesL, nodup_edgesL, mem_arrowsL, mem_colL, edgeIdx_lt/edgesL_edgeIdx/edgeIdx_inj/edgeIdx_comm/edgeIdx_of_mem, eF_apply, isTreeE_swap, card_nontree, length_fam0): edgesL/arrowsL/colL membership+nodup, edgeIdx (<E, edgesL[idx]=(min,max), injective on joined), eF eval = indicator, |edgesL.filter nontree| = |colL|.
  - WindingRestrict.lean DONE (steps_eq_ofFn, mem_steps, degL linear map, degL_eF, degL_csum, csum_apply, csum_eF_high, child, tree_lemma). WindingFam.lean DONE: `bfs_tree`, `fund_spec`, `LIL_map`, `fam0_finv`, `eps`, `LCyc.joined`, `exists_eps`, `restricted_LI`. WindingMatrix.lean DONE: wf_rows, rows_inj (hF : fam.length = k, FInv ⇒ injective), row_eqs (κ antisym, 0 on tree pairs, periods ⇒ resid = 0 at xs c = κ colL[c]), target_eq, sum_steps. WindingOK.lean DONE (hpot, kapT, kapT_anti/tree/period, keOf, consL_feasible, windingOK). Main.lean, WindingCheckAxioms.lean DONE. [old plan:] degree functional, tree lemma (max-depth child), FInv fam0 (treePath LCyc + unit vectors), restricted LI of final family (Fin k → ZMod 2 via ε c = edgeIdx colL[c]).
  - WindingMatrix.lean: Aℤ from rowOf, mod-2 = restricted bits, det odd ⇒ ℚ-injective; row equations for κ (steps ↔ Fin sums, target ↔ windTarget).
  - WindingOK.lean: κ = η_o + h u − h v (h by depth recursion), GJ + integrality + BF + sortBy ⇒ windingOK; Main.lean per main's request.
- FINAL: all files build; WINDING-PROOF.md has Lean map; winding_check.py passes (278 nonempty-Λ instances). Final report sent.
