# Journal: milestone Q9 (Tang/Membership.lean)

## 2026-11-29 start
- Plan: A theta, Tset, Nsub, Msub, swap invariance, eqLocus, Δ, mem_N_iff_mem_M; B coset-reversal T (private noncomputable,
  proof-only), actHom, swapB, χ, isTrivial_iff_mem_N (both dirs); C Lam/Smat identities (L1 mult, L2 conj-swap, L3, L4 refl=LamS),
  Λ̂, Ω argument, faithfulness cases A/B via 2x2 entry computations, mem_M_iff_refl; D isTrivial_iff_refl; E wmat_invW, LT inverses.
- Next: read Defs.lean IsTrivial/relSet.
- Coordinator: import Tang.Lam (provides Lam, LT); do not redefine. Reading it.
- Writing part A (theta, Tset, N, M, swap, mem_N_iff_mem_M).
- Part A fixes: induction_on case names (one/of/inv_of/mul), Nsub normal instance.
- Part A compiles. Writing part B (coset reversal, actHom, swapB, chi, isTrivial_iff_mem_N).
- Part B fixes: crep_eq via rightRel_apply.2, cT_mul restructure, map_mul actHom explicit, toPerm_one, h1 via conj, hgen calc, wOf without rels.
- chi_subst: rw ← map_mul refuses; switching to pointwise ext proof.
- Parts A,B compile cleanly. Writing parts C (Lam/Smat, Lhat, Omega, faithfulness A/B, mem_M_iff_refl), D, E.
- refl_vec2: do entrywise with first|ring|linear_combination hg; faithful_A via disjunctions. Writing rest of C, D, E.
- Fix: ring -> ring1 in first-combinator (ring doesn't fail); beta-reduce via show in refl_mem_of_Tset/Smat_mem.
- No errors. Checking warnings (and sorry absence).
- Clean. Creating Tang/Membership.lean; build; axioms.
- DONE 2026-11-29: Tang/Membership.lean 685 lines; targeted build OK, warning-free; axioms standard; no sorry.
  Private noncomputable proof-only defs: crep, cT, cTperm, chiGen, chi (choice of coset reps); no data affected.
  Deviations: theta has implicit k; wOf takes no rels; subst lives in Words (Q8); Lam/LT from Tang/Lam.lean (coordinator).
  Extra: vec2, Smat, Lhat, faithful_A/B, prod_mem_Omega, mem_closure_range_iff, LT_eq, actHom, swapB, Gp, ai.
