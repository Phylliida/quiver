# Readable decidability proof (reusing the search rule) — journal

## 2026-11-29 start
- Task: READABLE-DECIDE-BLUEPRINT.md. Plan: read blueprint, then R0 refactor (light Search base), then
  cand_of_seed, then Readable/Decide.lean.
- R0 plan: SearchDefs becomes the light base (imports ZEmptyCPlus, EigenBounds, SpectralExists, DominantLimit;
  `EigenLines` := same body as TermMain's EigenCheck); chain SearchDefs → SearchCong → SearchConn → SearchFin →
  SearchHalt is light; SearchSound (Theorem S via visited_lift, best class, adjS_correct_best) is the heavy leaf.
  Closure checker: scratchpad closure.py (parses import lines transitively).
- R0 done: light chain builds; closure of SearchHalt has no Wide/Cap/Term (closure.py). SearchSound (heavy)
  builds; root builds; Axioms5 OK. Committing.

## State at clean stop (context budget), 2026-11-29
- **Done (committed 06eb0a0):** R0. Light chain `SearchDefs → SearchCong → SearchConn → SearchFin → SearchHalt`
  (closure 155 modules, no Wide/Cap/Term: `python3 lean/scripts/check_closure.py QuiverMutation.UserImpl.SearchHalt`).
  `EigenLines` (SearchDefs) has the same body as TermMain's `EigenCheck` (definitionally equal; `exact` converts).
  Heavy leaf `SearchSound` (Theorem S via visited_lift, best class, `adjS_correct_best`) imports SearchHalt + TermCorrect.
  Available light results: `IsCand`, `CandOK`, `candSet`, `loopBodyS`, `sStart`, `SRunsTo`, `AdjSRunsWith`,
  `sIter_run_visited`, `sIter_done_cases`, `sRunsTo_true`, `sIter_follow`, `sRunsTo_of_noFire`,
  `adjReturns_of_sRunsTo_noFire`, `cand_conj`, `cand_charpoly`, `cand_wild`, `cand_rho`, `cand_connected`,
  `cand0_finite`, `cand_dies`, `loopBodyS_run`, `sRunsTo_halts`, `adjS_halts`, `adjS_correct`.
- **GAP in the blueprint (R4, genericity at sageS n):** the cited `sage_hgen`, `sage_rows_mem` live in
  `UserImpl/CapSage.lean`, `theoremB_at_adj_s` in `UserImpl/CapGenericB.lean`, `sageS_sq_not_mem` /
  `eigvec_mem_adjoin` in `UserImpl/CapGeneric.lean` — all `UserImpl/Cap*`, forbidden by R0 (their content is
  genericity, not the cap; CapGeneric imports only RulesProgram, closure otherwise clean). Also `adj_sage_run`,
  `adj_no_at_sage` (CapSage) are forbidden. Resolutions: (a) allow CapGeneric/CapGenericB/(CapSage's first 60 lines)
  in R0; or (b) copy ~400 lines into a new `Readable/SageGeneric.lean` under namespace `QuiverMutation.Readable`
  (no name clash since the Cap files are not in its closure). Reported to the coordinator; not yet done.
- **Notes for R3 `cand_of_seed`:** positivity of L-images of reachable vectors comes from the DInv invariant
  (`TF.descent_start_inv` + `(dstep_transport hiso hη hψ hstep).inv hskew0 hφgen`, as inside
  `heights_pos_of_transport`, No.lean:771; `DInv.pos : ∀ i, Γ i ∈ PosSys B φ`). With `PosSys B φ = WPos B w`
  and `L Γ_i = w e_{π i}` from `adj_descent_correct_lambda`, coordinates `(colMat Γ)⁻¹ C a = u ∘ π` with `u`
  Nonneg (w injective: IsW ⇒ det ±1). Visited C ⇒ AStep-reachable (`Visited.reach`) ⇒ `reach_dstep` gives
  `ReflTransGen DStep init (C ∘ Q)`.
- **Notes for R2 (S):** `certexists_plus` (Certexists.lean:180) needs `hlam` w.r.t. sdQ.ρ for `quiverOfGram G`;
  get sdQ from `spectralData_nonempty` (connected by acceptance, wild as in `cand_wild` using
  charpoly(coxeter (quivN N)) with N := 1 − G; or directly `quiverOfGram`), ρ_Q = lp as in `cand_rho`.
  Then `theoremA` (TheoremA.lean:366) gives `mutateSeq ks (quiverOfGram G) = relabel π' B`.
- **Remaining WPs:** R1 defs (`OrderAccepts`, fires/ends, `ReadableYes`), R2, R3, R4, R5 (box: `reach`,
  `mem_reach`, `exists_seq_of_mem_reach` in DecideExp.lean; `weights_le_two_of_psd` SmallFinite.lean:109;
  `isWild_of_not_psd` Axioms/FiniteType.lean:30), R6 (`mutationAcyclic_iff_split` DecideComp.lean:174).
