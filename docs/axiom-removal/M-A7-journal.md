# M-A7 journal (Chain)

## 2026-11-20 start
- Read BLUEPRINT §0-2, §5 (M-A7, M-A8), §6; M-A5, M-A6 journals; PROGRESS M-A3..M-A6.
- Next: read ChainCore.lean, ChainFull.lean, Comb/Reroot.lean (dual_at_prefix, liftD,
  dvec_srcRound_append), Comb/PerronSign.lean, Comb/TauShift.lean (tcls); previous scratchpad scripts.

## Log
- Read ChainCore.lean (1413 l.) and ChainFull.lean (312 l.). Observations:
  * ChainFull.gnonI_iff_frame: `include D`, D unused in body -> model-free in substance.
    gnon_iff_gnonI only calls it. chain: clusterModel_exists at l.273; D.uT, D.uT_zero.
  * ChainCore model users: deep_ratio (C.lemmaD, ctOf_srcRep_append, cT, perron_regular_ct, uT),
    prefix_sign (prefix_coord_nonneg C ...), pF_liftP (D.liftP, fd_cases), sign_at_prefix
    (lemmaD_prefix C, Dmat), window_index/window_shift (D.uT only), chain_sub, shift_ctOf, chain_sup.
- Next: grep uT/tu/tobj/liftP/prefix_coord_nonneg/lemmaD_prefix/Dmat/phiU_generic'; read Comb files.
- Read Comb/Reroot (liftD, dual_at_prefix, srcRep', dvec_srcRep_append/revRep), Comb/TauShift (tcls,
  trichotomy, iterate_tau*D_tcls, regClass_srcRep/revRep), Comb/PerronSign; PrefixFrame
  (prefix_coord_nonneg: takes C but uses only D.cls_mod_nonneg/tobj/tclass_nonpos/uT -> class port
  needs TclassSep only), PrefixRoot (liftP, Dmat, lemmaD_prefix), SelectMinus (_cls pattern).
  tu (StdChamber) = class function for D.uT (D.uT_eq_tu); tu_eq/tu_shift/ev_phiU_tclass in GenSection
  (in ChainCore closure); tu_zero (StdChamber) vs D.uT_zero (SlopeRef, ratY).
- ax6e baseline: prefix_sign, pF_liftP, window_* and chain_minus already axiom-free (take D/C only).

## Design
- New `Comb/ChainSign.lean` (imports Comb.PerronSign): `pF_liftD` (class pF_liftP: d in trichotomy,
  p(liftD j d) ≠ 0, tcls y: p < 0 iff y below Σ_j; regular: p > 0), `dvec_shift` (class shift_ctOf:
  srcRep' a ++ (srcRep' b).reverse moves tcls y to tcls (y1+a-b, y2), keeps regular).
- ChainCore.lean (top-level `_cls`, model-free): `deep_ratio_cls` (dvec p (lam x) = tcls y, tu y;
  deep seed srcRep' M ++ p), `window_index_cls`, `window_shift_cls` (tu), `prefix_coord_nonneg_cls`
  (port of PrefixFrame lemma, hT), `prefix_sign_cls`, `sign_at_prefix_cls` (Dm = liftD j d, via
  dual_at_prefix; z<0 iff p(liftD j d) < 0), `chain_sub_cls`, `chain_sup_cls` (hqd via
  seedOf_append_reverse_append), `chain_minus_cls` (perronNO_minus_cls).
  Wrappers (statement kept, D/C unused): window_index, window_shift, prefix_sign, chain_sub, chain_sup,
  chain_minus. Kept with old object-level bodies (object statements): deep_ratio, pF_liftP,
  sign_at_prefix, shift_ctOf (unused afterwards; M-A8).
- ChainFull: `gnonI_iff_frame_cls`, `gnon_iff_gnonI_cls` (no D); D-versions wrappers; `chain` body
  without clusterModel_exists (tu_zero, *_cls).
- Prefer Comb primes in new bodies: coxPow_mul_coxPow', coxPow_mulVec_tclass', srcRep', mutateSeq_srcRep'.
- Writing lean/QuiverMutation/Comb/ChainSign.lean.
- Comb/ChainSign.lean draft written (~105 l.). Building QuiverMutation.Comb.ChainSign.
- Fix: rfl -> hd.symm (2x). Rebuilding.
- Comb.ChainSign builds, no warnings. Backing up ChainCore.lean, ChainFull.lean to scratchpad/*.M-A7.orig; writing scratchpad/mk_chaincore.py.
- Plan detail: deep_ratio_cls drops unused hzm0; gnonI_iff_frame_cls/gnon_iff_gnonI_cls drop unused i0; prefix_coord_nonneg_cls drops C,hconn,hwild,i0. Writing scratchpad/mk_chaincore.py (line ranges asserted by first/last line text).
- mk_chaincore.py written; fixed clean() regexes, range 907-957, chain_sub hgenb sub. Running.
- Generated ChainCore.lean (wrapped new long lines). Building QuiverMutation.ChainCore.
- ChainCore builds first try. New warnings: unused hzm0 in chain_sub_cls/chain_sup_cls (deep_ratio_cls dropped it). Decision: drop hzm0 from chain_sub_cls/chain_sup_cls (redundant: implied by hnorm); chain (ChainFull) will need the unused-variable linter silenced for its kept hzm0. Also rewrap docstring line 398. Regenerating.
- ChainCore builds; only pre-existing warnings (frame_aux, frame_vec, deep_ratio hzm0, push_cast, pF_liftP). Writing scratchpad/mk_chainfull.py.
- Generated ChainFull.lean (348 l.). Building QuiverMutation.ChainFull.
- ChainFull builds first try (only pre-existing warnings: gnonI_iff_frame D/i0, exists_normPair i0). Axiom check scratchpad/ax7a.lean.
- AXIOMS OK (ax7a): chain, exists_normPair', all 11 new _cls/Comb lemmas, wrappers window_index/window_shift/prefix_sign/chain_sub/chain_sup/chain_minus/gnonI_iff_frame/gnon_iff_gnonI = standard three. FK axiom only in kept object-level deep_ratio, sign_at_prefix, shift_ctOf. Statement comparison scratchpad/stmtcmp7.py.
- Statements byte-identical (stmtcmp7: 58 decls: 44 ChainCore + 14 ChainFull; 11 new decls; none removed). Checking forbidden words + Comb.ChainSign closure.
- Rewrapped chain docstring so no line starts with 'axiom' (M-A8 grep test).
- ChainFull regenerated (stmtcmp7 still 58 ALL SAME). Starting full lake build (background) -> scratchpad/fullbuild7.log.
- Full lake build OK (8509 jobs, EXIT 0; +1 = Comb.ChainSign); only pre-existing warnings in ChainCore/ChainFull, none in Comb. Writing scratchpad/ax7e.lean: whole-library axiom scan (ax6e + Comb.ChainSign) + object-layer dependency scan for the M-A8 plan.
- ax7e imports cover all 186 modules. Running ax7e (background) -> scratchpad/ax7e.out.
- ax7e done (4675 constants, EXIT 0): non-standard axioms only in object layer + ChainCore kept object-level deep_ratio/shift_ctOf/sign_at_prefix + SelectExists.DerivedModel.stable_C_plus. Running ax7f.lean (#print axioms of those 19, to split clusterModel_exists vs FK).
- ax7f: clusterModel_exists has NO user left (only itself); FK axiom: 18 users, all with a ClusterModel argument (15 object layer + ChainCore deep_ratio/shift_ctOf/sign_at_prefix + SelectExists.DerivedModel.stable_C_plus). Gathering M-A8 facts (imports of O-modules, Tests/Axioms entries).
- Appending PROGRESS.md M-A7 section.
- PROGRESS.md M-A7 section appended.

## Result (2026-11-20)
New `lean/QuiverMutation/Comb/ChainSign.lean` (101 lines: `pF_liftD`, `dvec_shift`; standard axioms;
closure 55 QM modules, none forbidden). `ChainCore.lean` 1413 -> 1852 (+439; scratchpad/mk_chaincore.py
from the backup ChainCore.M-A7.orig.lean), `ChainFull.lean` 312 -> 348 (+36; mk_chainfull.py).
Statements of all 58 pre-existing declarations byte-identical (stmtcmp7.py). `#print axioms chain` =
[propext, Classical.choice, Quot.sound], also for every new `_cls` theorem, `pF_liftD`, `dvec_shift`
and the wrappers `window_index`, `window_shift`, `prefix_sign`, `chain_sub`, `chain_sup`,
`chain_minus`, `gnonI_iff_frame`, `gnon_iff_gnonI` (ax7a). Full `lake build` 8509 jobs, EXIT 0
(fullbuild7.log); only pre-existing warnings in ChainCore/ChainFull, none in Comb.
Whole-library scan (ax7e, 186 modules, 4675 constants) + ax7f: `clusterModel_exists` has no user but
itself. `fuKeller_gvec_mutation` users (18, all with a `ClusterModel` argument): ClusterIndex
(`ClusterModel.lemmaD`, `lemmaD_of_index`), ClusterRound (`ctOf_srcRep_append`, `ctOf_srcRound`),
ClusterStab (`iter_ctOf_reroot`, `stable_C`, `stable_dvec`, `tauShift_of_cluster`), PerronCT
(`pF_cls_neg_ct`, `perron_regular_ct`), PrefixRoot (`ctOf_srcPrefix`, `lemmaD_prefix`), FKChain
(`backFrom_neg_round`, `hasGVecAt_backFrom`), ChainCore (`DerivedModel.deep_ratio`, `shift_ctOf`,
`sign_at_prefix`: kept object-level, unused), SelectExists (`DerivedModel.stable_C_plus`, unused).

### Deviations
1. Only two lemmas went into a new Comb file; the other class-level theorems live in ChainCore /
   ChainFull (`_cls`), since they need the consumer closure (`seedOrder`, `thmP`, `frameP`,
   `perron_line`, ...), as in M-A5/M-A6.
2. `prefix_coord_nonneg_cls` (port of `PrefixFrame.DerivedModel.prefix_coord_nonneg`) is in
   ChainCore because PrefixFrame is not on the list of editable files; it takes `hT : TclassSep`
   and drops `C`, `hconn`, `hwild`, `i0`.
3. Unused hypotheses dropped from the new theorems: `hzm0` (`deep_ratio_cls`, `chain_sub_cls`,
   `chain_sup_cls`), `i0` (`prefix_sign_cls`, `sign_at_prefix_cls`, `gnonI_iff_frame_cls`,
   `gnon_iff_gnonI_cls`). Consequently `chain`'s `hzm0` (implied by `hnorm`) is unused:
   `set_option linter.unusedVariables false in` before `chain` (statement unchanged).
4. `deep_ratio`, `sign_at_prefix`, `shift_ctOf`, `pF_liftP` (statements about objects) keep their
   object-level proofs; a wrapper would need `lemmaD` (FK axiom). They are unused.
5. QuiverMutation.lean not edited (Comb files are built by the glob, like the other Comb files).

## Plan for M-A8 (from ax7e KEEPREF/OBJREF/CM output)
Object layer O = ClusterCat, ClusterMut, ClusterIndex, ClusterRound, ClusterStab, PerronCT,
PrefixRoot, FKChain, Axioms/FuKeller (1916 lines). Keep Derived, Transjective (DerivedModel is in
axiom-free statements of 28 modules), FuKeller.lean (`dvec`), FieldRedundancy, FK/*.
1. Leftovers in O referenced by surviving axiom-free code (re-point first):
   * ClusterCat `coxPow_mul_coxPow` (PrefixFrame.prefix_coord, SelectPass, SelectExists, SelectMinus)
     -> `coxPow_mul_coxPow'`; `coxPow_natCast_eq` (SelectPass, SelectExists) -> new Comb copy
     (none exists yet); `coxPow_mulVec_tclass` only in object-level constants (else the primed copy).
     `DerivedModel.toReal_pow` is in Perron.lean (not O): no move needed (optional rename).
   * ClusterRound `srcPrefix_inv` (PrefixFrame, CoxConj, SlopeRef, FlipMoves) -> `srcPrefix_inv'`.
   * PrefixRoot `rotKey` (in `CoxConj.rotPerm`; CoxConj, ChainCore, FlipMoves, PrefixFrame),
     `rotKey_injective` (CoxConj), `upper_of_key` (Arbor, FlipMoves), `upper_rot` (ChainCore, CoxConj,
     FlipMoves), `source_rot` (CoxConj, PrefixFrame), `seedOf_relabel`, `exchange_of_relabel`,
     `companion_eq_sub` (ChainCore) -> RerootA primes (check each statement matches; redefine
     `rotPerm := Tuple.sort (rotKey' j)`).
2. Object-level constants outside O (statements mention ClusterModel / cT / liftP): extract to
   lean/old/: ChainCore `DerivedModel.{deep_ratio, sign_at_prefix, shift_ctOf, pF_liftP,
   prefix_sign, chain_sub, chain_sup, chain_minus}`; PrefixFrame `DerivedModel.prefix_coord_nonneg`;
   SelectPass `DerivedModel.select_pass`, `select_unique`; SelectExists
   `DerivedModel.{select_exists, select_exists_lambda, signstable_plus, stable_C_plus}`, `perronNO`;
   SelectMinus `DerivedModel.{select_exists_minus, select_pass_minus}`, `select_unique_minus`,
   `perronNO_minus`; SignStable `DerivedModel.signstable_of_cluster` (21; no surviving user).
3. Imports: CoxConj `PrefixRoot` -> `Comb.RerootA` (+ `Transjective`, `Sizes` as needed; acyclic,
   no Comb file reaches CoxConj); SignStable drop `ClusterCat`; SelectPass `ClusterIndex`,
   `PerronCT` -> `Comb.PerronSign`; SelectExists `ClusterStab` -> `Comb.TauShift`; SelectMinus,
   ChainCore drop `PerronCT` (add `DualRoots`/`Perron` if a build asks); QuiverMutation.lean drop
   the 9 O imports.
4. git mv the 9 O files to lean/old/ (out of the `QuiverMutation` glob); then optionally drop the
   primes of RerootA/TauShift copies (`srcRep'` too).
5. Tests/Axioms.lean: replace moved names by class-level ones (`select_pass_cls`,
   `select_unique_cls`, `select_exists_cls`, `signstable_plus_cls`, `perronNO_cls`,
   `select_pass_minus_cls`, `select_exists_minus_cls`, `select_unique_minus_cls`,
   `perronNO_minus_cls`, `dual_at_prefix`, `chain_sub_cls`, `chain_sup_cls`, `deep_ratio_cls`,
   `chain_minus_cls`, `perron_regClass`); drop `backFrom_neg_round`, `foldl_srcRound_P`,
   `lemmaD_of_index`, `ClusterModel.lemmaD`, `ClusterModel.cls_inj`; add the `^axiom` grep test.
6. Docs: lean/AXIOMS.md, lean/README.md, BLUEPRINT status, writeup (Lemma `dual` sign form,
   `sec:tauproof` via (TS), status table l. 139), PROGRESS M-A8, M-A8 journal. Full `lake build`.
- Checked (python statement diff): RerootA primes are drop-in for `rotKey`, `upper_of_key`,
  `source_rot`, `seedOf_relabel`, `exchange_of_relabel`, `srcPrefix_inv` (identical statements),
  `rotKey'_injective`, `upper_rot'` (identical after rotKey -> rotKey'), `companion_eq_sub'` (binder
  `_hup` only). DONE (not committed).
