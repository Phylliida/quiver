# M12b journal (descent: Lemmas 0, 2, 5, 6-application, Theorem 1, ncConnected)

## 2026-11-20 start
* Read descent.md (all), PROGRESS.md (M1–M6, M10, M12a), BLUEPRINT status + §5 acceptance.
* Plan: file `ST/Descent.lean` importing `ST.Reach`, `ST.Chain`, `ST.SignedSimple`.
  - `size V := ∑ a, ∑ j, ((V a).cls j).natAbs` (ℕ).
  - Lemma 0 (Hom-pair facts), Lemma 2, Lemma 5 (pos/neg), Lemma 6 application (H = ∅ ⇒ signed simple),
    descentIndex via `Finset.exists_min_image`, `ncMut_descent`, `ncConnected` via `ncConnected_of_measure`.
* Next: read Lean interfaces (Rep/Noncrossing/CanMutate/Reach/Chain/SignedSimple/Ext1 helpers).

## Interfaces read; design (before writing Descent.lean)
* Names free (grep): `size`, `Rep.totDim`, `IsHomPair`, `homPairSet`, `IsDescentIndex`, `descentIndex`.
* `size V := ∑ a, ∑ i, ((V a).cls i).natAbs`; `Rep.totDim X : ℤ := ∑ i, X.dimv i` (argmin over H,
  ℤ-valued OK for `Finset.exists_min_image`).
* `omega` handles `natAbs` and treats `h * x i` as an atom (tested in scratch T1.lean).
* Lemma 5 uses `lmutD_mod hp` / `rmutD_mod hp` (module form: IsExc, hom = ext = 0) instead of
  `lmutD_spec`; shift of new term from `(hV.ncMut k).s_eq j`, class from `cls_ncMut_of_ne_pos/neg`.
* Strictness: generic `sum_natAbs_lt` (sign-coherent u, v, |u| ≤ |v|, u ≠ ±v) + `add_smul_ne_self/neg`.

## Part 1 compiles (size, totDim, sum_natAbs_lt, Hom-pairs, H, descent index, Lemma 0, Lemma 6 appl.)
* `ST/Descent.lean` first part: no errors/warnings via `lake env lean`.
* Next: Lemma 2 (`s_ne_of_mem_passSet`), Lemma 5 pos/neg, Theorem 1, `ncMut_descent`, `ncConnected`.

## Whole file compiles (lake env lean), all lemmas done
* Lemma 2, Lemma 5 (pos/neg), Theorem 1 (`descent_strong`, `size_ncMut_lt`), `ncMut_descent`,
  `ncConnected` all compile; no gaps in descent.md.
* Pitfall: `omega` failed on `natAbs` goals with many atoms in context (did not split the `if`);
  fixed with tiny helpers `Descent.natAbs_le_of_nonneg/nonpos` + `linarith`.
* Next: `lake build QuiverMutation.ST.Descent`, `#print axioms` scratch, clash check, PROGRESS.md.

## Done
* `lake build QuiverMutation.ST.Descent` clean (no warnings from the file on forced rebuild);
  axioms check (17 decls) + clash check (all ST modules) + final-theorem check (axiom text verbatim,
  proved from `ncConnected`, standard axioms only) in scratch `M12bCheck.lean`, `M12bFinal.lean`.
* PROGRESS.md M12b section appended. No gap in descent.md.
