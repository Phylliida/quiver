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

## 2026-11-29 (helper 2) start — R1–R6
- Decision (a) from coordinator: may import UserImpl/CapGeneric, CapGenericB, CapSage (genericity only).
  New rule: closure has no `QuiverMutation.Wide*`, no `QuiverMutation.UserImpl.Cap.` (directory, with dot),
  no `QuiverMutation.UserImpl.Term*`. Adjust scripts/check_closure.py accordingly (old behaviour via flag).
- Plan: survey cited lemmas (statements), then write Readable/Decide.lean incrementally: R1 defs, R5 (easy),
  R2, R3, R4, R6.
- Survey done (before course correction): (S) via certexists_plus+theoremA mapped; for (C) `adj_descent_correct_lambda`
  picks its own L (from isTransport_of_inLambda), so the plan was the underlying `adj_descent_correct` with select's L
  (or −L when κ₊<0). `eigenCheck_sage` lives in TermCorrect (forbidden) — must be re-proved locally (short).
  Useful: `selected_plus_exists` (No.lean:1310) = select + Sage eigen data + SignTest vp;
  `beaconOK_exists`, `vp_eq_transport` (No.lean); `reach_inv` (AdjDescent/Correct.lean:137) gives L Γ ∈ PosSys.
  scripts/check_closure.py rewritten: default rule = no Wide*, no UserImpl.Cap.*, no UserImpl.Term*; `--strict`
  = old rule (also no UserImpl.Cap*); `--list` prints the closure.
- **COURSE CORRECTION (coordinator, v3): drop the descent.** No descent pieces were built yet. New algorithm:
  box BFS (R5) ∨ ∃ σ with spectral data, ∃ candidate (N,S) ∈ Cand0 := {IsCand ∧ CandOK S (initFamily ψ)} (finite,
  cand0_finite), at m* (first m with all γ-rows of c^m e_k strictly sign-coherent with ±sgn vp) some g=±1 gives rows
  satisfying theoremA_core (TheoremA.lean:178). (S) via theoremA_core + Certificate.Valid.exists_seed. (C) via
  select_exists_lambda_cls, eigen data, genericity, axis_chamber (GenSection.lean:928) slice candidate, certexists_plus.

### v3 plan (2026-11-29, helper 2)
Files (namespace QuiverMutation.Readable):
1. `Readable/Defs.lean` — R1 defs: SpecData, beacon (= beaconOfR U (sageS n)), Cand0, rowsAt U S m k = S c_U^m e_k,
   Coherent (∃ s=±1, all rows strictly sign-coherent with s·sgn vp), IsFirstCoherent (m*), RowsCertify (hyps of
   theoremA_core for g•rows), CandCertifies, OrderCertifies, BoxYes (∃ M ∈ reach 2 B acyclic), ReadableYes.
   (S) via theoremA_core (γ = cols of S⁻¹, π = 1, G = 1−N) + Certificate.Valid.exists_seed.
   (H) Cand0 finite (cand0_finite); m* exists for every candidate (window_plus + cand_connected/cand_wild/cand_rho,
   quiverOfGram (1−N) = quivN N).
2. `Readable/Complete.lean` — (C): select_exists_lambda_cls → o, L, StOk; theoremB_at → charpoly; beaconOK_exists +
   vp_eq_transport → eigen data + SignTest vp; EigenLines re-proved (copy of eigenCheck_sage, TermCorrect is
   forbidden); genericity (sage_rows_mem, sage_hgen + copy of the hsgen block of theoremB_at_adj_s); L' = ±L so η>0;
   axis_chamber + sliceChamber → slice basis Γ_a = L'⁻¹ w e_{π a}; candidate (1 − gram, (colMat Γ)⁻¹) ∈ Cand0
   (start family: L'(init k) ∈ PosSys = WPos w ⇒ coordinates x∘π ≥ 0); rows real roots (S x = (w⁻¹ L' x)∘π,
   L' c^m = Φ^m L', isRealRoot_reindex, cartan_relabel_secQ); at m*: g = g0·s gives StOk from SignTest (sign_facts).
   certexists_plus is NOT needed (only window_plus for m*).
3. `Readable/Decide.lean` — (F) entries ≤ 2 (weights_le_two_of_psd), BoxReach, box soundness; (D) connected iff;
   general B by component recursion (DecideTop closure/closed_closure/isConnected_subM_closure); halting.
- Defs.lean builds (R1 defs, (S) `orderCertifies_sound`, `boxYes_sound`, `readableYes_sound`, (H) `cand0_finite'`,
  `exists_firstCoherent`). Committing; next Complete.lean ((C)).
- Complete.lean builds: (C) `wild_complete` via `select_exists_lambda_cls`, `theoremB_at` (charpoly), `beaconOK_exists`,
  `vp_eq_transport`, `eigenLines_of_charpoly` (local copy of eigenCheck_sage's proof), `sage_transport` (genericity
  block of theoremB_at_adj_s + sage_hgen; L' = ±L), `slice_candidate` (axis_chamber + sliceChamber), then m* from
  `exists_firstCoherent` and g = sgn κ · s. Deviation from blueprint: `adj_descent_correct_lambda` and
  `certexists_plus` are not used (descent dropped per coordinator; m* existence comes from `window_plus`).
  Committing; next Decide.lean ((F), (D)).
- Decide.lean builds ((F) `entries_le_two`, `boxYes_of_le_two`; (D) `readableYes_iff`, `readableYesAll_iff`;
  (H) `readable_halts`). Closure check: 276 modules, forbidden [] (default rule); strict rule lists only
  CapGeneric/CapGenericB/CapSage (allowed by decision (a)). Appended import to QuiverMutation.lean and
  `#print axioms ...readableYesAll_iff` to Tests/Axioms5.lean. Next: `lake build +QuiverMutation`, check_axioms.

## Final state (2026-11-29, helper 2) — R1–R6 done (v3, no descent)
- Files: `lean/QuiverMutation/Readable/{Defs,Complete,Decide}.lean` (213 + 304 + 155 lines).
- Final statements: `readableYes_iff` (connected: ReadableYes B ↔ MutationAcyclic B), `readableYesAll_iff`
  (all skew B, component recursion), `readable_halts` (Cand0 finite, unique m* per candidate), plus
  `orderCertifies_sound` (S), `wild_complete` (C), `entries_le_two`/`boxYes_of_le_two` (F).
- Closure check `python3 scripts/check_closure.py QuiverMutation.Readable.Decide`: 276 modules, forbidden [] ;
  `--strict` flags only CapGeneric, CapGenericB, CapSage (allowed by decision (a)).
- `lake build +QuiverMutation` OK; `bash scripts/check_axioms.sh`: 453 reports, 0 problems (part 5 now includes
  readableYesAll_iff); scratch check of all 14 Readable theorems: standard axioms only.
- Blueprint deviations (recorded): no descent (coordinator v3); `adj_descent_correct_lambda`, `certexists_plus`,
  `cand_of_seed` unused — the slice candidate is built directly from `axis_chamber`/`sliceChamber` with the
  transport from `select_exists_lambda_cls` (adj_descent_correct_lambda picks its own L, which would not match the
  sign test's L); `eigenCheck_sage` (TermCorrect, forbidden) re-proved as `eigenLines_of_charpoly`; the genericity
  block of `theoremB_at_adj_s` (not exported) copied into `sage_transport`. `mutationAcyclic_iff_split` lives in
  DecideComp, whose closure (via DecideConn) is large but clean.
