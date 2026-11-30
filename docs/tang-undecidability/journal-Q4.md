# Journal: milestone Q4 (Tang/Gadget.lean, §6)

## 2026-11-29 start
- Plan (parts): A MutEquivFix, gad6 + decide at b=0, iterate shift -> gad6_word; B gadEntry/GadPristine, locality iteration
  (letters L ⊆ S, support), submatrix iteration (T7), embedding Fin 6 ↪ I6, gmutateSeq_gadWord (+ reverse); C ff_mod16
  (invariant: 4 | Fr×Kp, Kp×Fr; 16 | Fr×Fr); D ff_correct (strong induction on ff mass, Finset.sum_lt_sum);
  E mutEquivFix_of_reach5; F BD, Kp-row locality P, KpConn, component argument (block fn, card), Shape; G iff.
- Next: scratch-Q4/GadA.lean (parts A,B).
- Part A+B draft written (scratch-Q4/GadA.lean); compiling.
- Fixes: gad6_add (avoid zsmul simp), drop set e in gmutateSeq_gadWord, conv_lhs in _rev, omit lint.
- Part A+B compile. Testing omega with natAbs, then writing parts C (ff_mod16), D (ff_correct), E (mutEquivFix_of_reach5).
- Parts C,D,E appended; compiling.
- Div4.gmutate: split_ifs produced extra cases; switching to by_cases + if_pos/if_neg.
- Parts A-E compile; checking warnings.
- Cleaning warnings (omit zeroFF lemmas, drop unused simp args, push_neg->not_forall), then appending part F (BD, P-locality, KpConn, components, reach5_of_mutEquivFix, iff).
- Part F: two small fixes (ne_eq rewrite, skew argument order).
- Whole draft compiles cleanly. Creating Tang/Gadget.lean; lake build; axioms.
- DONE 2026-11-29: Tang/Gadget.lean 764 lines; targeted build OK, warning-free; axioms standard; decide only.
  Deviations: ff_correct states result with zeroFF (def) instead of inline match lambda; GadPristine is a structure
  (row/col via gadEntry); MutEquivFix and data need no Fintype except ffMass/ff_correct/final theorems.
  Extras: gmutateSeq_add_sh, gad6_add, gmutateSeq_local, gmutateSeq_submatrix, gadEmb, gmutateSeq_gadWord_rev, Div4,
  zeroFF, ffMass, BD, KpConn, kpPart, gmutateSeq_kp_row, blk.
