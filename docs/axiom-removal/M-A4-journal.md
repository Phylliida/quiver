# M-A4 journal (Comb/TauShift.lean + rewire)

## 2026-11-20 start
- Read BLUEPRINT §1, §3.3, §5 (M-A4), §6; M-A3 journal (advice); PROGRESS M-A1..M-A3; TauShift.lean,
  ClusterStab.lean (stable_dvec, stable_C, tauShift_of_cluster), SignStable.lean, TheoremBT2.lean,
  Discharged.lean (theoremB' := TF.theoremB), SelectExists.stable_C_of_dvec; Comb/Reroot API.

## Import-closure findings (important)
- `TF.tclass_nonneg'` (TheoremBpT) and `tclass_inj` (GenPSet) sit behind GenSection, whose closure
  contains the object layer AND `TauShift`/`SignStable` (GenPSet <- GenSection <- StdChamber <- PsiBound
  <- NuBound <- SignStable <- TauShift). So TauShift.lean cannot import them (cycle), and Comb files
  cannot either (forbidden closure).
- `Perron` (pF_tclass_pos) and `SpectralExists` (spectralData_nonempty): closure has the object layer
  only via CoxConj -> PrefixRoot (known M-A8 item), and NO path to TauShift. So TauShift.lean (existing
  file) may import Perron; Comb files may not.
- `ClusterCat` holds coxPow_mul_coxPow / coxPow_mulVec_tclass / coxPow_natCast_eq -> re-prove primed.
- `ProjRoots` (tclass_isRealRoot) is clean for Comb.

## Design
- Single wildness input, as a hypothesis in the Comb file:
  `TclassSep B0 := ∀ a b i j, tclass B0 a i ≠ -tclass B0 b j` (from pF_tclass_pos; discharged in
  TauShift.lean via spectralData_nonempty + pF_tclass_pos, 4 lines).
- From TclassSep + Weyl dichotomies (M-A1): tclass nonneg for a ≤ 0 (coxeter_inv_nonneg_or_eq_injClass:
  a bad step would give Φ⁻¹[I_l] = -[P_l] = tclass), nonpos for a ≥ 1 (coxeter_nonneg_or_eq_projClass),
  injectivity (signs). So no need for tclass_nonneg'/tclass_inj (GenSection).
- tcls, IsRegClass, trichotomy (dvec_tcls_or_regClass), tcls_injective, tcls_not_regClass,
  tauInvD_tcls / tauD_tcls (+ iterates), tauInvD/tauD on regular classes, regularity preserved
  (via tauD_tauInvD_dvec / tauInvD_tauD_dvec + trichotomy), stable_dvec', stable_C_of_dvec' (copy),
  stable_C', tauShift_of_tclassSep; bonus for M-A5: stable_dvec_plus', stable_C_plus' (srcRep' ++ ks).
- Rewire: TauShift.lean imports Comb.TauShift + Perron, adds `tclassSep`, tauShift body;
  SignStable.lean: new model-free `signstable_of_tauShift` (body moved from signstable_of_cluster),
  signstable/signstable_of_cluster one-liners, + explicit `import ClusterStab` (ClusterModel in a
  statement); TheoremBT2.TF.signstable body; Discharged unchanged (theoremB' := TF.theoremB).

## Log
- Writing Comb/TauShift.lean (first draft).
- Draft written (~470 lines). Compiling with lake env lean (first pass), Comb.Reroot oleans should be built.
- Comb/TauShift.lean compiles with lake env lean after 3 fixes (omega for toNat bounds; hBre as fun). Now lake build QuiverMutation.Comb.TauShift.
- lake build Comb.TauShift OK, no warnings. Name clashes: tclass_zero' (GenSection, same namespace!), ST-namespaced eq_zero_of_nonneg_of_nonpos / nonneg_neg_iff -> renaming to tclass_zero_eq, vec_eq_zero_of_nonneg_nonpos, nonpos_neg_iff_nonneg, nonneg_neg_iff_nonpos.
- TauShift.lean rewritten: imports Comb.TauShift + Perron; new tclassSep (spectralData_nonempty + pF_tclass_pos); tauShift := tauShift_of_tclassSep (statement unchanged). Next: SignStable.lean (move signstable_of_cluster body into model-free signstable_of_tauShift).
- SignStable.lean + TheoremBT2.lean rewired (bodies + docstrings). Building QuiverMutation.TheoremBT2 and Discharged.
- TheoremBT2 build OK (1m30). Warnings: unused C/i0/D in signstable_of_cluster, signstable, TF.signstable (statements kept) -> silence with set_option ... in. Building Discharged + axioms check.
- Discharged build OK (2m08), no warnings in rewired files. Running #print axioms.
- AXIOMS OK: tauShift, theoremB', TF.theoremB, DerivedModel.signstable, TF.signstable (+ signstable_of_tauShift, signstable_of_cluster, DerivedModel.theoremB, tclassSep) all standard three. Next: closure / all-constants axiom scan of Comb.TauShift, grep sorry.
- Closure of Comb.TauShift: 53 QM modules, none forbidden. All 43 + 2 constants standard axioms. No sorry etc. Next: list remaining clusterModel_exists users.
- Discharged.lean: only docstrings stale (theoremB' := TF.theoremB already). Updating the two doc lines. UserImpl/No.lean doc line 27 stale too (not in edit list -> report).
- Fixed one >100-char line. Starting full lake build (background) -> scratchpad/fullbuild.log; meanwhile PROGRESS.md section.
- Object-layer name scan (scratchpad/objuse.py): outside consumers/FK only CoxConj (5), FlipMoves (3), Arbor (1), SlopeRef (srcPrefix_inv + PrefixFrame.coxeter_projClass) use object-layer names -> M-A5/M-A8 advice.
- PROGRESS.md M-A4 section appended (line count 507 after split line; verify).
- Prepared scratchpad/ax2.lean (post-build axioms incl. UserImpl/No and the remaining select/chain theorems). Waiting for full build.
- Full build nearly done (8498/8507). Decision: after it, switch SignStable's explicit import ClusterStab -> ClusterCat (only ClusterModel is needed: realRoot_cases in Slices, qv_tobj_pos TheoremM, perron_regular/toReal_pow Perron) and rerun the full build.
- Full build #1 OK (8507 jobs, EXIT 0). Switching SignStable import ClusterStab -> ClusterCat; full build #2 (background) -> scratchpad/fullbuild2.log.

## Result (2026-11-20)
`lean/QuiverMutation/Comb/TauShift.lean` (507 lines, 43 constants, all standard axioms; closure
53 QM modules, no object layer / PrefixFrame / GenSection). Rewired: `TauShift.lean` (43 lines;
+`tclassSep`), `SignStable.lean` (+`signstable_of_tauShift`), `TheoremBT2.lean` (`TF.signstable`),
`Discharged.lean` (docstrings). Statements of `tauShift`, `signstable_of_cluster`, `signstable`,
`TF.signstable`, `TF.theoremB`, `theoremB'` byte-identical. Cumulative M-A1–M-A4 = 2579 lines
(estimate for M-A4: 300–500; G3 threshold M-A4 + M-A5 ≤ 2.6k).

**First payoff**: `#print axioms` of `tauShift`, `theoremB'`, `TF.theoremB`,
`DerivedModel.signstable`, `TF.signstable` (also `DerivedModel.theoremB`,
`signstable_of_cluster`, `signstable_of_tauShift`, `tclassSep`) = [propext, Classical.choice,
Quot.sound].

### Deviations
1. Wildness enters as the single hypothesis `TclassSep B⁰` (`tclass a i ≠ -tclass b j`), not via
   `TF.tclass_nonneg'` / `tclass_inj`: those live behind `GenSection`, whose closure contains the
   object layer and also `TauShift`/`SignStable` (GenPSet <- GenSection <- StdChamber <- PsiBound <-
   NuBound <- SignStable <- TauShift), so neither the Comb file nor `TauShift.lean` can import them.
   Nonneg/nonpos/inj of `tclass` are re-derived from `TclassSep` + the M-A1 Weyl dichotomies.
2. `TclassSep` is discharged in `TauShift.lean` by a new 7-line theorem `tclassSep`
   (`spectralData_nonempty` + `pF_tclass_pos`); `TauShift.lean` imports `Perron`, whose closure has
   the object layer only through `CoxConj -> PrefixRoot` (pre-existing, M-A8 item).
3. `SignStable.lean` gains a model-free theorem `signstable_of_tauShift` (the former body of
   `signstable_of_cluster`, with `tauShift` instead of `tauShift_of_cluster`); the unused
   `C`/`i0`/`D` binders of the kept statements are silenced with `set_option linter.* false in`.
4. Extras for M-A5: `stable_dvec_plus'`, `stable_C_plus'` (the `srcRep' m ++ ks` side),
   `tcls_or_regClass` (trichotomy for any sign-shaped real root), `regClass_srcRep`.
5. `IsRegClass v := Nonpos v ∧ IsRealRoot v ∧ v ≠ ±tclass` (blueprint: "−v a positive real root not
   ±tclass"; same thing since real roots are closed under negation).
6. Renamed to avoid clashes: `tclass_zero_eq` (GenSection has `tclass_zero'` in the same namespace),
   `vec_eq_zero_of_nonneg_nonpos`, `nonpos_neg_iff_nonneg`, `nonneg_neg_iff_nonpos` (ST-namespaced
   homonyms).
- Full build #2 OK (8507 jobs, EXIT 0). Running final axioms check (ax2.lean).

### Full build and side effects
* `lake build` (whole package, after the last edit): 8507 jobs, success, no warnings in the edited
  files or in `Comb/`.
* Also axiom-free now: `UserImpl.no`, `no_runsWith`, `no_of_eigenOK`, `no_core`, `no_best_class`
  (their docstring in `UserImpl/No.lean` l. 27 still names both axioms: stale, file not in the M-A4
  edit list; fix in M-A8). `select_exists_minus'` lost `fuKeller_gvec_mutation` (it used
  `signstable_of_cluster`); it still uses `clusterModel_exists`.
* Still on the axioms: `select_pass'`, `select_unique'`, `select_exists'`, `perronNO'` (M-A5,
  via `SelectPass`/`SelectExists`: `ctOf`, `fd_cases`, `stable_C_plus`, `PerronCT.pF_cls_neg_ct`),
  `select_*_minus'`, `perronNO_minus'` (M-A6, `SelectMinus`: `perron_regular_ct`, model), `chain`
  (M-A7, `ChainCore`/`ChainFull`), `UserImpl.selected_plus_exists`, `selected_plus_sameOr`,
  `no_plus_class` (through `select_*'`), `FK/Main` (Phase I, FK axiom by design).

### Advice for M-A5
* `stable_C_plus'` (in `Comb/TauShift`) already replaces `SelectExists.stable_C_plus` (path
  `srcRep' m ++ ks`; `srcRep'` = `ClusterRound.srcRep` by definition, `rfl`/`simp [srcRep']`).
* Perron signs on the trichotomy: `tcls y` is `-tclass y₁` (`y₁ ≤ 0`) or `tclass (y₁-1)` (`y₁ ≥ 1`),
  so `pF_tclass_pos`/`qF_tclass_pos` give the signs; regular `v`: `-v` is a positive real root not
  `±tclass`, so `GenPSet.perron_regular'` applies to `-v`.
* Import constraints: new `Comb/` files cannot import `Perron`, `GenPSet`, `TheoremBpT`,
  `AxisFactsProof` (closure contains the object layer via `CoxConj -> PrefixRoot`, and `GenSection`
  is forbidden). Pattern used here: state the class-level lemma in `Comb/` with a hypothesis
  (`TclassSep`, or a Perron-sign hypothesis) and discharge it in the existing consumer file
  (`SelectPass`, `SelectExists`, `SelectMinus`, `ChainCore` may import `GenPSet`/`TauShift` — no
  cycle). If G3 suggests an interface, bundle `TclassSep` + the Perron signs on `tcls`/regular
  classes into one Prop structure.
* Cheaper alternative needing the user's go: re-point the imports of `CoxConj` (5 names),
  `FlipMoves` (3), `Arbor` (1) and `SlopeRef` (`srcPrefix_inv`, `PrefixFrame.coxeter_projClass`) to
  `Comb.RerootA` (lexical scan: these are the only non-consumer files using object-layer names).
  Then `Perron`/`SpectralExists` become object-free and Comb files could import them directly
  (`GenSection` would still reach `SignStable`, which imports `ClusterCat` until M-A6 retires
  `signstable_of_cluster`). Not probed (would rebuild most of the library).
