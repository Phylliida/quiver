# T2 assembly (correctness of the full program AdjFullRunsWith) — journal

## 2026-11-29 start
- Task from coordinator: cap-free AdjFullRunsWith analogues of Cap/CapFinal.lean theorems; at the best class:
  AdjFullRunsWith (companionAt B σ) (sageS n) true, ¬ ... false; combine with adjFullRunsWith_yes and
  adjFull_halts. New file UserImpl/TermCorrect.lean.
- Plan: read blueprint "T2 assembly recipe", TermMain, TermFinal, CapFinal, CapSage, Wide/Shadow.
- Read: AdjFullRunsWith (TermMain:108), adjFull_halts (TermFinal), CapFinal theorems, CapSage adj_sage_run /
  adjRules_sage_noFire, prefix_silent_of_visited (Wide/Shadow:97), exists_final_of_true (RulesProgram:141).
- Next: (d) EigenCheck at best class — look at eigenOK_unique / eigenOK_lambda / SpectralData.
- (d) plan: copy eigenOK_unique's argument (eq_smul_of_eigvec with sd.simple, coxInv for ρ⁻¹) into
  `eigenCheck_sage` in TermCorrect.lean.
- Wrote TermCorrect.lean draft (eigenCheck_sage, allRules_sage_noFire, adjFull_sage_run, *_sage_true/_not_false/
  _iff/_iff_adj/_iff_capE, adjFull_correct, adjFull_false_of_cyclic, adjFull_correct_best). Building.
- TermCorrect.lean builds; +QuiverMutation builds; check_axioms.sh all parts OK (429 reports, Axioms5: 31).
