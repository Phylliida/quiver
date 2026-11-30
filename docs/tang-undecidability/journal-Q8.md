# Journal: milestone Q8 (Tang/PingPong.lean, Tang/Words.lean)

## 2026-11-29 start
- Plan: PingPong: Gen (inductive), idx, gmat, adj2, genSL, phi, NZ action, ping-pong sets X/Y, phi_injective, phi_mem_gamma4.
  Words: GWord, substW, invW, commW, allGens, TW, gList, mT, wmat, vT, bridge lemmas (mk substW = subst, mk invW = inv,
  wmat = phi), frameHyp_vT (F1-F4).
- Next: read WordProblem/Defs.lean header/names.
- Defs.lean: Word, IsTrivial, relSet, isTrivial_iff_mk, evalW, invWord (namespace WordProblem, imports Mathlib). Probing API names.
- Probe OK: invRev = (map flip).reverse, inv_mk, mul_mk, of = mk [(x,true)] rfl, coe_mul, intCast_eq_intCast_iff', smul_set_subset_iff, det_fin_two(_of). Writing PingPong draft.
- PingPong draft written; compiling.
- Several fixes needed; probing SL coercion lemmas (coe_inv/coe_mul rw failures).
- Finding: rw with SpecialLinearGroup.coe_mul/coe_inv fails (coercion form), but simp/exact work. Applying fixes.
- Root cause: with open Matrix, SpecialLinearGroup.coe_* resolves to _root_.SpecialLinearGroup (module version). Use Matrix.SpecialLinearGroup.* fully qualified.
- PingPong draft clean. Creating Tang/PingPong.lean and building.
- PingPong builds. Writing Words draft.
- Words fixes: nil cases, _root_.mul_inv_rev, Gen.x type, gList_head rfl, unfold vT instead of simp only.
- commutatorElement bracket is scoped: add 'open scoped commutatorElement'.
- Words compiles; check warnings.
- Creating Tang/Words.lean; targeted build of PingPong + Words; axioms + eval.
- DONE 2026-11-29: PingPong.lean 250 lines, Words.lean 193 lines; targeted build OK, warning-free; axioms standard; #eval works.
  Deviations: gmat takes ℤ; subst defined in Words (needed for mk_substW; blueprint had it in Q9).
  Pitfalls: open scoped commutatorElement for ⁅⁆; Matrix.SpecialLinearGroup.* must be fully qualified under open Matrix;
  `simp only [vT]` makes no progress -> `unfold vT`.
