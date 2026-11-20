# M12a journal (chain lemma, no local minimum; optional Lemma 6)

## 2026-11-20 start
* Read descent.md §2, §3.3, §3.5, §5; PROGRESS.md (M1 Prelim names, M10 clash warning).
* `height` lives in `Checker.lean`, not in Prelim's import closure: use `∑ i, y 0 i` directly.
* Name check: `no_nonneg_chain`, `no_local_min` unused anywhere in `lean/`. Helpers go in
  namespace `QuiverMutation.ST.Chain`.
* Plan (Lemma 3): (a) `Int.induction_on` for `P m := root (y m) ∧ root (y (m+1)) ∧ pair = h`;
  (b) no `y m` simple (support argument + `bil = 2`); (c) ordinary induction on `N : ℕ` with
  `∑ i, y 0 i < N`, descent via `s_i` where `(S y0)_i ≥ 1`.
* Plan (Lemma 4): cases h = 1, 2, ≥ 3; two-sided sequence via `zpow` in `Equiv.Perm (Vec n × Vec n)`
  of `T (a,b) = (b, h•b - a)`; positivity by a forward lemma applied to `y` and `m ↦ y (-m)`.
* Plan (Lemma 6, if time): induction on `n` deleting vertex `Fin.last` and column `b0` via
  `succAbove`; `α = D⁻¹ e_last` over ℤ (`det D = ±1`), `α ≥ 0` by forward substitution.

## Lemmas 3/4 done
* `ST/Chain.lean` builds, no warnings from the file. Only fixes needed: `Pi.zero_apply` before
  `linarith`, and `push_neg` (deprecated) replaced by `simp only [not_exists, not_le]`.
* Paper proof formalized as written; no gaps. Two-sided sequence: `Chain.twoSided` via `zpow` of
  `Chain.shiftPerm : Equiv.Perm (Vec n × Vec n)`.
* Next: Lemma 6 (matrix lemma), in a separate file `ST/SignedSimple.lean`? Decide: same file is
  fine (imports only Prelim either way). Going with a separate file `ST/Gram.lean`-style name after
  a clash check.

## Lemma 6 done
* `ST/SignedSimple.lean` (178 lines) builds with no warnings: `exists_simple_of_gram`, core
  `SignedSimple.eq_simple_aux` (bil-form hypotheses). Proof as planned (det D unit, α = D⁻¹ e_last,
  forward substitution, delete last vertex / column b0 via castSucc / succAbove). No gaps.
* Next: `#print axioms` and clash check scratch file importing Chain, SignedSimple, Reach,
  CanMutate (+ all other ST modules).

## Wrap-up
* Axioms check and clash check passed (scratch `M12aCheck.lean` importing Chain, SignedSimple and
  all other ST modules). PROGRESS.md M12a section appended. Done.
