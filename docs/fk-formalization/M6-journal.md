# M6 journal (separation of additions, g-vectors at any seed, final theorem)

Files planned: `lean/QuiverMutation/FK/Separation.lean`, `lean/QuiverMutation/FK/Main.lean`.

## 2026-11-20 session 1
- Read BLUEPRINT §3, §4 M6, §6 and PROGRESS (M1–M5 interfaces).
- Next: read ClusterAlg.lean, Axioms/FuKeller.lean (statement only), FK/Transport.lean, existing g-vector
  lemmas (hasGVecAt_init_gmat, hasGVecAt_init_unique), ClusterDegree.exch_div_rep.
- Read ClusterAlg, ClusterDegree (hasGVecAt_init_gmat, CoherentPath), Transport (M5), FuKeller axiom.
- Math plan (all checked by hand):
  * exch_eq_yhat: exch = ymon(c⁻) x^{b⁻} (1 + ŷ_k)  (c⁺ = c⁻ + c, b⁺ = b⁻ + b). Needs hx only.
  * yhat_mutate: needs hx and B k k = 0 (IsSkew); hex NOT needed (div_zpow/mul_zpow hold always)
    -> drop hex (deviation). Helper xm x a := ∏ x_i^{a_i}; xm_add (hx), xm_zsmul, xm_update.
    Exponent identities: C'_ij - b pos(-C_ik) = C_ij + pos b C_ik (b = B_kj); same for B, i ≠ k; i = k uses B_kk = 0.
  * transp_clusOf: reverseRecOn on q; B parts agree (mutateSeq_append). x_k: h' = C_ks c⁻_t + Σ b⁻_i h_i - h_k - c⁻_u.
  * hasGVecAt_transp_iff: drop hCinv (C * C⁻¹ = 1 from hC via mul_nonsing_inv) (deviation); needs IsSkew B0.
  * clusOf_append_reverse: generalize to clusOf B0 (p ++ q ++ q.reverse ++ r) = clusOf B0 (p ++ r), induction on q,
    with clusOf_append (foldl_append) + clusOf_append_pair.
  * Main: hasGVecAt_clusterVar_iff via transp_clusOf at q = ks.reverse ++ ks', clusOf_append_reverse,
    hasGVecAt_transp_iff, hasGVecAt_init_gmat (coherentPath'), hasGVecAt_init_unique; final via gvec_transition_seq.
- Next: API probe file in scratchpad (RingHom.toRatAlgHom, MvPolynomial.comp_aeval, Finset.prod_zpow, ...).
- API: RingHom.toRatAlgHom + MvPolynomial.comp_aeval_apply (map through T), Finset.prod_zpow, mul_nonsing_inv. No name clashes
  for planned names (grep). Structure: transp_step_x / transp_step_yhat abstract over T, C (hT : T (ymon h) = ymon (C *ᵥ h)).
- Next: write FK/Separation.lean draft and build.
- FK/Separation.lean builds with no warnings (fixes: `_root_.zpow_mul/zpow_neg` because of `open Matrix`;
  `simp only [ymon_add, xm_add hx]` instead of rw; transp_aeval_yhat via funext `e`).
- Next: FK/Main.lean (hasGVecAt_clusterVar_iff, fuKeller_gvec_mutation_of_SC).
- FK/Main.lean builds first try (hasGVecAt_clusterVar_iff, fuKeller_gvec_mutation_of_SC). No FK/ warnings.
- Next: acceptance: grep sorry/admit/native_decide/axiom; collectAxioms over all FK.Separation/FK.Main constants;
  closure check; type-match scratch (imports Axioms.FuKeller + FK.Main); fresh `lake env lean` on both files.
- Acceptance so far: grep -w sorry/admit/native_decide/axiom clean (reworded two docstrings to avoid the word);
  collectAxioms over all 43 constants of FK.Separation + FK.Main and all 225 QuiverMutation.FK.* constants: standard only
  (scratchpad M6CheckAll.lean); closure: 44 QuiverMutation modules, none of Axioms.FuKeller/FKChain/ClusterIndex/ClusterCat.
- Type match (scratchpad M6TypeMatch.lean, imports Axioms.FuKeller + FK.Main): `swap_check (hSC) : type_of% @fuKeller_gvec_mutation`
  and `after_hsc B0 hsc : type_of% (@fuKeller_gvec_mutation n B0)` compile, axioms standard; MetaM: all binder types identical,
  conclusion structurally equal after FK.gMut -> gMut, and defeq without renaming. Scratch file to be deleted.
- Next: fresh `lake env lean` on both files, delete scratch, PROGRESS.md update (M6 section + M7 recipe).
- Fresh `lake env lean` on both files: no messages. Scratch M6TypeMatch.lean deleted (results recorded here and in PROGRESS).
- Surveyed M7 consumers: Axioms/FuKeller.lean (axiom), FKChain.hasGVecAt_backFrom (only Lean use), docstrings in
  ClusterIndex.lean:234, ClusterCat.lean:32, Axioms/Literature.lean:10; lean/README.md, lean/AXIOMS.md, lean/Tests/Axioms.lean,
  QuiverMutation.lean (no FK modules yet). Phase II options: PHASE2-BLUEPRINT §1 (scMutAcyclic), §6 Option Z, BLUEPRINT §6(B),(C).
- Next: write PROGRESS.md M6 section + M7 recipe.
- M7 pre-check (scratch M6WholeLib.lean, deleted): `import QuiverMutation` + `import QuiverMutation.FK.Main` load together
  (no duplicate declarations, against the existing whole-library oleans) and the swap term elaborates there.
- Now writing PROGRESS.md M6 section.
- PROGRESS.md: M6 section (files, statements, proofs, deviations, acceptance) and M7 recipe (options A/B/Z/C, file list) appended.
- Final: re-run full acceptance build of FK.Main once more (unchanged since), done.
