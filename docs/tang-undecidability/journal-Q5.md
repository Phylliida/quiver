# Journal: milestone Q5 (Tang/Unfreeze.lean, Prop 7.1)

## 2026-11-29 start
- Plan part 1: Tri, cyc3, att, attach (match), block simp lemmas, attach_skew, attach_even, restricted_charge (T11),
  gmutate_oa_attach (old-active mutation commutes with attach), grelabel_attach, unfreeze_backward.
- Plan part 2 (forward): v0 = indicator of Tri; Good (act = True), Inc everywhere; normalize; endpoint kernel via relabel
  pull-back -> w(of f) = 0 (sum over triangle (f,true)); monotone -> 0 throughout; first old-frozen letter contradiction via
  TriInv (I1 triangles disjoint, I2 attached only at own f) + restricted charge (I3); old-block evolution lemma; restrict π.
- Next: scratch-Q5/UnfA.lean (part 1).
- Part 1 draft written; compiling.
- Part 1 compiles (only lints). Restructuring variables (DecidableEq α only where gmutate on N used). Writing part 2 (forward).
- Part 2 appended; compiling.
- Fixing sum_att, mulVec_grelabel, oldBlock skew direction, hsame, lint.
- No errors; checking warnings.
- Auto-fixing section-var lints via script (insert omit lines), removing unused simp args.
- Draft clean. Creating Tang/Unfreeze.lean; lake build; axioms.
- DONE 2026-11-29: Tang/Unfreeze.lean 658 lines; targeted build OK, warning-free; axioms standard.
  Deviations: unfreeze_forward drops hB' (B' skew unused); attach needs only [DecidableEq β]; gmutate lemmas need [DecidableEq α].
  Conclusion shape: ∃ ks' π', gmutateSeq (ks'.map Sum.inl) B = grelabel (π'.sumCongr 1) B' (= MutEquivFix with α=Act, β=Fr).
  Extras: att, triBlock, vTri, good_attach, inc_attach, mulVec_grelabel, zero_of_ker_attach, IsOF, TriShape, TriInv, triSet,
  oldBlock, oldA, oldBlock_gmutateSeq, exists_first, gmutate_attach, gmutateSeq_attach, grelabel_attach.
