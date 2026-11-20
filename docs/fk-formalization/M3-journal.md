# M3 journal (Phase I: NZ duality by simultaneous induction, `FK/Duality.lean`)

## 2026-11-20 — start
- Read BLUEPRINT §3, §4 (M3, M4), PROGRESS (M1, M2 interfaces + advice for M3), FK/Defs,
  FK/RootNZ, FK/LeftEndGen.
- Plan: `FK/Duality.lean` imports `QuiverMutation.FK.LeftEndGen`.
  * Claim P d := ∀ R, IsSkew R → SCBoth R → ∀ q, q.length = d → (I) C(R,q) * oppC R q = 1 ∧
    ∀ k, (II) C(μ_k R, k::q) = leftE (sgnCol (oppC R q) k) k R * C(R,q).
  * Strong induction on d (Nat.strong_induction_on), with q = [] base, and for d+1:
    (I) peel first letter (q = k :: q', R = μ_k R'' with R'' := mutate k R), uses (I_d),(II_d) at mutate k R.
    (II) peel last letter (q = q' ++ [ℓ]): uses (I_d), (II_d) at (R,k,q'), and (II_d) at (-B_{q'}, ℓ, q'.reverse).
  * (I) at length d+1 needs only length d; (II) at length d+1 needs (I_d), (II_d) only. Good.
- Next: look up Seeds/Basic lemmas (seedOf_append_singleton, mutateSeq_cons/append, seedOf_B etc.).
- Lemma lookup done (seedOf_append_singleton in NZ, sgnCol_spec/one_add_rowE_sq/gmat_append_singleton
  in GMat, leftInv_unique/rowG_of_col/sgnCol_of_col in LeftEnd, rowE_neg/mutate_neg/mutateSeq_neg in
  NegPattern, mutateSeq_cons/append/reverse, mutate_mutate (simp) in Basic).
- File design (~200 lines expected):
  * `nzDual_nil` (base), `dualI_cons` (I step from (I_d),(II_d) at R0 := mutate k R),
    `oppC_append_singleton_of` ((II_d) at root -B_q, path q.reverse, read as oppC identity),
    `dualII_append` ((II) step via M2's `leftE_step`), `nz_duality_len` (induction on d, ∀ R),
    then `nz_duality`, `cmat_mul_oppC`, `oppC_mul_cmat`, `cmat_cons_mutate`, `oppC_append_singleton`,
    `gmat_transpose_eq_oppC`, `gmat_row_sign`.
- Next: write draft FK/Duality.lean and build.
- 11:00 wrote draft FK/Duality.lean (~210 lines); first build
- 11:00 build OK first try; lake env lean prints nothing. Next: acceptance (FK warnings grep, sorry grep, axioms via collectAxioms, closure)
- 11:01 acceptance: 0 FK lines in build log; no sorry/admit/native_decide/axiom; M3Check.lean: 4 forbidden modules absent, 40 QM modules, 14 decls all standard axioms. 196 lines. Next: scratch-test M4's gmat_cons_mutate from my interface (interface validation only), then PROGRESS.md
- 11:01 M4 probe (scratch M3M4Probe.lean): gmat_cons_mutate proves in 8 lines from cmat_cons_mutate + gmat_transpose_mul_cmat' + leftInv_unique. Next: write PROGRESS.md M3 section
- 11:02 PROGRESS.md M3 section written.
- 11:02 DONE. FK/Duality.lean 196 lines, 14 decls; no other Lean files touched; nothing committed.
