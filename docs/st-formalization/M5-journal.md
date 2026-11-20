# M5 journal (exceptional sequences, noncrossing families, the conditions)

## 2026-11-20 — start
- Read BLUEPRINT (status, §1, §2, §4, §5 M5–M7), PROGRESS (M1–M4 + advice), descent.md §2, §5,
  `ST/Prelim.lean`, `ST/Rep.lean` (SRep part), `ST/Mutation.lean` (helpers), [ST] main.tex
  §1.1 (def. of noncrossing: `Hom(X_i,X_j) = 0 = Ext^{-1}(X_i,X_j)` for `i ≠ j`), §1.2 (Thm 1.4),
  §8 (proof of "only if": "straightforward"), L 6.1 (positives first by commutation moves).

### Unwinding `IsNoncrossing` (shifts in {0,-1}; `ext A B r` has exponent `r - a + b`)
- same shift: r=0 → hom(Xa,Xb)=0; r=-1 → exponent -1, automatic.        (NC1/NC2)
- a=0, b=-1: r=0 → exponent -1; r=-1 → -2: both automatic.
- a=-1, b=0: r=0 → ext(Xa,Xb)=0; r=-1 → hom(Xa,Xb)=0.                     (NC3)

### Plan (file `ST/Noncrossing.lean`, maybe split `ST/LinExt.lean` for sorting)
1. Sorting: `exists_perm_lt_iff_of_injective` (via Mathlib `Tuple.sort` + monotone+injective),
   `exists_perm_of_acyclic` (key = #TransGen-predecessors * m + index), and
   `IsExcSeq.comp_perm_of_respects` (reorder respecting all nonzero Ext^• arrows).
2. Shift/sign: `SRep.cls_shift`, `cls_of_s_zero/neg_one`, `Rep.dimv_nonneg`,
   `SRep.cls_nonneg_or_nonpos`, `SRep.cls_ne_zero`.
3. Noncrossing API: NC1–NC3 named, `isNoncrossing_iff` (constructor), `comp_perm`,
   `nonneg_cls_iff`, `nonpos_cls_iff`, `sameSign_iff`.
4. `exists_posFirst` (stable partition by key `(sign, τ⁻¹ position)`), `baseNC`,
   `isNoncrossing_baseNC`, `gram_unitri`, `conditions`.
5. LI exports: `det_colMat_cls = ±1`, `linearIndependent`, `smul_add_smul_eq_zero`,
   `cls_ne`, `cls_ne_neg`, `add_smul_ne_self`, `add_smul_ne_neg`, `add_smul_ne_zero`.

## Progress
- Draft 1 of ST/Noncrossing.lean written (~560 lines); compiling with lake env lean.
- Draft compiles clean (lake env lean). Next: axioms + lake build.
- Added: `exists_isExcSeq_of_acyclic` (topological sort + IsExcSeq, for M6 step 1),
  `IsExcSeq.gram_dimv_unitri` (descent Lemma 6), ω helpers (`skew_eq_companion` copy,
  `bil_skew_eq`, `bil_skew_cls`), `hom_eq_zero_or_ext_eq_zero_of_pos_neg`, stable
  `exists_posFirst_of`, `sign_cls` (ε of cmut), `cls_injective`. All compile clean.
- Axioms (first pass, 53 decls): all `[propext, Classical.choice, Quot.sound]`, `acyclic_of_lt`
  none. Closure: no Literature/Weyl/NZ/TheoremA/Certificate/SeedOrder/IgusaSchiffler.
- Next: review file, final lake build + axioms, PROGRESS.md M5 section.
- PROGRESS.md M5 section appended. DONE (pending final report).
