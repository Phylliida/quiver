# M-A8 journal (final cleanup of route U0)

## 2026-11-20 start
- Task: re-point leftovers, extract 21 object-level constants to lean/old/, fix imports,
  git mv the 9 object-layer files to lean/old/, update Tests/Axioms.lean, docs, writeup.
- Read M-A7 journal "Plan for M-A8".
- Next: inspect lakefile, lean/ layout, Tests/Axioms.lean, the 9 O files, grep leftover users.

## Log
- Layout: lakefile has one lib (glob QuiverMutation); Tests/ is NOT a lake target (check with
  `lake env lean Tests/Axioms.lean`). Surviving modules importing O directly: ChainCore (PerronCT),
  CoxConj (PrefixRoot), SelectExists (ClusterStab), SelectMinus (PerronCT), SelectPass
  (ClusterIndex, PerronCT), SignStable (ClusterCat). 79 surviving modules reach O transitively
  (Arbor via BipartiteSpec -> WildDeg -> FlipMoves -> CoxConj -> PrefixRoot).
- Non-O frontier of O: FuKeller, Transjective, Sizes, DualRoots, AxisFacts, Perron, LeftEnd,
  Mathlib Tuple.Sort, NegPattern, ClusterAlg (add as builds ask).
- FK/* has its own gMut/backFrom copies; Axioms/FuKeller's gMut has no surviving user.
- Step 1 (re-point): adding `coxPow_natCast_eq'` to Comb/TauShift.lean; perl replacements in
  SelectMinus, SelectExists, SelectPass, PrefixFrame, CoxConj, SlopeRef, FlipMoves, ChainCore, Arbor
  (only lines outside the 21 extracted constants). Backups: scratchpad/*.M-A8.orig.lean.
- Step 1 applied (diffs checked: only the intended lines). Step 2: writing scratchpad/mk_extract.py
  (line ranges asserted by first-line text; chunks wrapped in `section`/`namespace DerivedModel`
  with the source `variable` lines; output lean/old/ObjectLevel.lean; removal from 6 files).
- mk_extract.py ran: lean/old/ObjectLevel.lean (838 l., 21 decls, header objlevel_header.lean);
  removed lines: SignStable 13, SelectPass 44, SelectExists 75, SelectMinus 79, PrefixFrame 94,
  ChainCore 412. Step 3: computing which non-O modules each import change would drop from the
  closure (scratchpad/lostclos.py), to re-add exactly those.
- lostclos.py: only CoxConj loses a non-O module (Transjective). Imports changed: CoxConj
  PrefixRoot -> Comb.RerootA + Transjective; SignStable -ClusterCat; SelectPass -ClusterIndex
  -PerronCT; SelectExists ClusterStab -> Comb.TauShift; SelectMinus, ChainCore -PerronCT.
  QuiverMutation.lean untouched for now (O still in the glob: intermediate build + compile check of
  ObjectLevel.lean against O). Starting full lake build (background) -> scratchpad/build8a.log.
- Build 8a running. Meanwhile: backups of AXIOMS.md, README.md, PROGRESS.md, BLUEPRINT.md,
  acyclicity.tex in scratchpad; editing AXIOMS.md (new top section: zero axioms, lean/old/ table).
- Build 8a (steps 1-3, O still in glob): EXIT 0, 8509 jobs; warnings only fewer (ChainCore 7->2,
  PrefixFrame 6->2: the removed constants carried them). AXIOMS.md, README.md edited meanwhile.
- Compile check of lean/old/ObjectLevel.lean against library + O (lake env lean) -> scratchpad/objlevel.out.
- ObjectLevel.lean compiles against library + O: EXIT 0, no errors (only the moved constants' old
  unused-variable / push_cast warnings). Step 4: git mv of the 9 O files to lean/old/ (Axioms/FuKeller
  -> lean/old/Axioms/FuKeller.lean); QuiverMutation.lean: drop the 9 O imports.
- git mv done (9 renames staged; ObjectLevel.lean untracked). Root imports dropped (137 -> 128).
  Now docstring fixes (scratchpad/fixdoc8.py): Literature (header + line 25 'axiom:'), UserImpl/No
  l.27 and l.33-34, Derived l.12/105, FieldRedundancy, FuKeller.lean, NegPattern, FK/{Defs,Main,
  Transition} paths, SelectPass/SelectExists/SelectMinus/ChainCore module docs, Discharged title.
- Docstrings fixed (fixdoc8.py + rewraps of Literature.lean so that no line starts with "axiom":
  acceptance grep `^axiom\|^\s*axiom ` over lean/QuiverMutation/ now finds nothing, exit 1).
- Starting full lake build after the move (background) -> scratchpad/build8b.log.
- Tests is not a lake target. Rewriting Tests/Axioms.lean (backup scratchpad/Tests_Axioms.M-A8.orig.lean):
  moved names -> class-level ones; drop backFrom_neg_round, foldl_srcRound_P, lemmaD_of_index,
  ClusterModel.lemmaD, ClusterModel.cls_inj; add headline theorems (imports UserImpl.No,
  AdjDescent.Correct, FK.Main); add `#check_no_axioms` (no axiomInfo in QM modules + union of
  `collectAxioms` over all QM constants is standard) and a source scan (no line starts with "axiom").
- Tests/Axioms.lean rewritten (137 #print axioms lines; imports cover all 177 modules, testcover.py).
  Build 8b running. Editing writeup/acyclicity.tex: rows tau-shift (l.139), Lemma dual (l.140, one
  sentence: sign form F1, tau-shift via source-round re-rooting F2), Theorem B (l.141), select
  (l.150), chain (l.151); "What decidability rests on" (+1 sentence); final-remarks bullet l.1646
  (otherwise inaccurate).
- Writeup edits done. pdflatex: not on PATH; using nix texlive-combined-full. Baseline acyclicity.log:
  0 Overfull. Rebuilding PDF (3 passes) -> writeup/build.log.
- PDF rebuilt: 50 pp, 0 Overfull (before 0), 21 Underfull (before 21). Now BLUEPRINT status note.
- Build 8b (after move): EXIT 0, 8500 jobs (= 8509 - 9). Next: explicit build of UserImpl/AdjDescent/FK
  modules, then `lake env lean Tests/Axioms.lean` -> scratchpad/tests8.out.
- Tests/Axioms.lean: EXIT 0; 137 #print axioms lines, 136 = [propext, Classical.choice, Quot.sound],
  1 = [propext, Quot.sound] (B33_mutationAcyclic'); #check_no_axioms: 7396 QM constants (incl.
  auxiliary), union of axioms = the standard three; source scan: no line starts with `axiom` (177 files).
- Negative control of the scan logic (scratchpad/negctl.lean: same code with root `Lean`, must flag
  Lean.ofReduceBool etc.).
- Negative control OK: same scan with root `Init` flags Lean.ofReduceBool, Lean.trustCompiler, lc*,
  with root `Lean` finds lcProof reachable. Writing PROGRESS.md (top summary + M-A8 section).
- PROGRESS.md: top summary (2026-11-20, zero axioms) + M-A8 section appended.

## Result (2026-11-20)
**Zero axioms.** Full `lake build` 8500 jobs, EXIT 0 (scratchpad/build8b.log; 8509 - 9 moved modules;
warnings only fewer than M-A7: the removed constants and PrefixRoot carried them). Acceptance:
* `command grep -rn '^axiom\|^\s*axiom ' lean/QuiverMutation/` finds nothing (exit 1).
* `lake env lean Tests/Axioms.lean` (Tests is not a lake target): EXIT 0; all 137 `#print axioms`
  standard (136 `[propext, Classical.choice, Quot.sound]`, `B33_mutationAcyclic'` `[propext,
  Quot.sound]`), including theoremA, decideSimpleC_iff, speyerThomas, theoremB', TF.theoremBp,
  tauShift, select_pass', chain, UserImpl.yes/no/no_best_class, AdjDescent.adj_descent_correct,
  FK.fuKeller_gvec_mutation_of_SC; `#check_no_axioms` (imports cover all 177 modules): no axiom
  constant, union of `collectAxioms` over 7396 QM constants = the standard three (negative control
  negctl.lean flags Init's axioms); source scan clean (177 files).
* UserImpl/AdjDescent/FK modules also built explicitly (`lake build QuiverMutation.UserImpl.No …`).
Moved (`git mv`, staged renames): ClusterCat, ClusterMut, ClusterIndex, ClusterRound, ClusterStab,
PerronCT, PrefixRoot, FKChain -> lean/old/; Axioms/FuKeller -> lean/old/Axioms/ (1915 lines). New,
untracked: lean/old/ObjectLevel.lean (838 lines, the 21 extracted declarations; compiled against the
library + object layer before the move, EXIT 0). Nothing deleted, nothing committed.

### Deviations / notes
1. Writeup: besides the status rows and "What decidability rests on", the final-remarks bullet
   (l. 1646, "Formalized in Lean") was edited, since it still said Theorem B and `select` use cluster
   axioms. PDF rebuilt with nix texlive-combined-full (no latexmk/pdflatex on PATH).
2. Docstrings of surviving files that made stale axiom claims were fixed (list in PROGRESS M-A8);
   provenance notes such as "copy of `PrefixRoot.rotKey`" in Comb/ were left as they are.
3. The primes of the RerootA/TauShift copies (`rotKey'`, `srcRep'`, …) were not dropped (optional
   step of the plan; would touch many files for no gain in axioms).
4. `CoxConj` additionally imports `Transjective` (the only non-object module its closure would
   otherwise lose; lostclos.py).
- README/AXIOMS wording: ObjectLevel.lean marked as new (extracted), the 9 others as git mv. DONE (not committed).
