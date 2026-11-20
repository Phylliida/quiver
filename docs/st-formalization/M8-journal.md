# M8 journal — Hurwitz transitivity (`ST/Hurwitz*.lean`)

## 2026-11-20 start
* Read BLUEPRINT (status, §1, §4, §5 acceptance, M8, M9), PROGRESS (M1 Prelim names, M7 notes),
  `Prelim.lean`, `Roots/Reflections/Coxeter/Kac.lean`, IS §1 (main.tex l. 137–447).
* `Kac.lean` already has the word machinery: `Kac.r`, `Kac.prod` (word product, left to right),
  `prod_cons/append/concat`, `r_mul_r`, `r_mul_reflMat_mul_r`, `prod_isRealRoot`,
  `realRoot_sign`. Positivity in ST: `ST.realRoot_nonneg_or_nonpos`, `ST.reflSimple_nonneg_of_ne`.

## Convention translation (worked out on paper)
* IS: `s_{β_1} ⋯ s_{β_m} = C⁻¹ = s_n ⋯ s_1` (group product, composition), `C = s_1 ⋯ s_n`.
* Here: `reflProd S r = s_{r_0} ⋯ s_{r_{n-1}}` (matrix product left to right) `= coxeter = s_0 ⋯ s_{n-1} =: c`.
* So our `r` is IS's `β` after relabelling simples `s'_i = s_{n+1-i}` (then `C'⁻¹ = c`). Same
  order of factors; nothing else changes. Hurwitz moves of the blueprint:
  `σ_i : (x, y) ↦ (s_x y, x)`, `σ_i⁻¹ : (x, y) ↦ (y, s_y x)`, both preserve `s_x s_y`
  (`s_{s_x y} = s_x s_y s_x`, `s_x² = 1`). Inverse of `(b, i)` is `(!b, i)` (norm-2 entries).
* Projective roots (positive roots sent negative by `c`): `q_l = s_{n-1} ⋯ s_{l+1} e_l`
  (0-indexed). With `R := (finRange n).reverse = [n-1, …, 0]`: `q = prod(A) e_s` for
  `R = A ++ s :: B`. IS's greedy "minimal j" = our "earliest position in R".
* IS's final sequence `(p_1..p_n)` = our `canon = (q_{n-1}, q_{n-2}, …, q_0)`; product = `c`.

## Proof plan (IS §1.3–1.4 rephrased with words)
* Presentation of a root sequence: list `P` of `(w_t, j_t)` (word, letter); root `t` is
  `prod(w_1 j_1 ⋯ w_{t-1} j_{t-1} w_t) e_{j_t}`. `fullWord P = w_1 j_1 ⋯ w_m j_m`,
  `gaps P = w_1 ⋯ w_m`. **Lemma A**: `lprod(roots P) * prod(fullWord P) = prod(gaps P)`
  (conjugation `s_{g e_j} g = g s_j`). With `lprod = c`: `prod(gaps P) e_{j_m} = -c β_m`.
* Sign change along any word (no reduced words needed): positive root `v`, `prod(x) v` not `≥ 0`
  ⇒ `x = A ++ s :: B`, `prod(B) v = e_s`.
* Minimal length `m` among all factorizations of `c` ⇒ entries pairwise `≠ ±` (else move them
  adjacent and cancel: length `m-2`).
* Greedy projective prefix (IS L 1.8) as an induction on `m - k` with invariant: prefix
  presentation `Ppr` has `fullWord Ppr` a prefix of `R`, and for each `t < k` the orbit of
  `β.drop t` contains no `±q` at R-position `< pos(j_{t+1})`.
* Tail: choose a presentation `P*` of an orbit element that is "prefix-lex-minimal" (same first
  `p` entries ⇒ `|w_p|` not smaller). Sign lemma (all roots positive), then IS L 1.11–1.12
  give a contradiction unless the tail is empty. Then `prod((R.drop N).reverse) = prod(gaps)`,
  a nodup word ⇒ trivial ⇒ `Ppr = R.map ([], ·)`, `m = n`, `β = canon`.
* Final: `simple` and `r` are both minimal (length `n`) ⇒ both `∼ canon` ⇒ `simple ∼ r`.
* Uses of IS's "reduced expressions" replaced by chosen words (lex on word lengths, as the
  blueprint suggested). `UpperLabelled` is not needed (only skew for Kac positivity).

## Numerics (scratchpad `conv.py`, pure Python)
* rank 3 example: `lprod(canon) = c`; random Hurwitz moves preserve the product; Lemma A holds
  on 50 random presentations.

## Files plan
* `ST/HurwitzBasic.lean`: `hurwitz`, `hurwitzWord`, list versions `hurL`/`hwL`, bridge,
  `reflProd_hurwitzWord`, `SignEq`, relation `HR` (refl/trans/symm/cons/append-left/sign flip),
  `toFront`, `pullFront`.
* `ST/HurwitzWords.lean`: word lemmas (inverse words, conjugation, sign change, nodup ≠ 1),
  presentations and Lemma A.
* `ST/Hurwitz.lean`: main argument and `hurwitz_transitive`.

## build 1 (done): `ST/HurwitzBasic.lean` compiles, no warnings from it
* `hurwitz` (pointwise, as in blueprint), `hurwitzWord`, `hurL`/`hwL` (recursive on lists),
  `ofFn_hurwitz(Word)` bridge (via `hurL_eq_set`), `reflProd_hurwitzWord` (norm-2 entries only),
  `SignEq`, `HR` with refl/trans/symm/cons/append_left/length/lprod/norm2/realRoot,
  `HR.toFront`, `HR.pullFront`, `eq_or_eq_neg_of_reflMat_eq`, `lprod_cancel_left/right`.
* Pitfall: `rw [h, h]` fails when the first rewrite already rewrote both occurrences.
* Pitfall: `ST.IsRealRoot.reflMat_isW` is not found by dot notation on `QuiverMutation.IsRealRoot`.
* Next: `ST/HurwitzWords.lean` (word lemmas, presentations, Lemma A).

## build 2 (done): `ST/HurwitzWords.lean` compiles, no warnings
* `prod_mul_prod_reverse`, `prod_cancel_left/right`, `reflMat_prod_mul` (conjugation),
  `prod_ne_one_of_nodup`, `exists_signChange`, `flatten_eq_append_cons`, presentations
  (`fullWord`, `gaps`, `presRoots`, `presRoots_append/dropLast`, `gaps_eq_append_cons`,
  `fullWord_eq_append_cons`), **Lemma A** `lprod_presRoots`, `exists_presRoots`.

## Plan for `ST/Hurwitz.lean` (main argument; positions are list splits, not indices)
* defs: `cox S = prod(finRange n)`, `Rw n = (finRange n).reverse`, `IsFact`, `IsMinFact`,
  `IsProjAt S N x` (`±prod(A) e_s`, `Rw = A ++ s :: C`, `|A| < N`), `NoProj S N l`
  (no orbit element of `l` has such an entry), `canon`.
* helpers: `HR_drop_of_le`, `HR.of_lprod_eq` (IS L 1.5), `isProjAt_of_not_nonneg_cox`,
  `eq_canon` (IS Cor 1.9), `IsMinFact.pairwise`, `exists_prefix_min` (split form).
* `sign_of_split` (IS L 1.10 core), `lemma33` (IS L 1.12 core: new presentation, same product).
* `tail_empty` (IS proof of Thm 1.4 given the greedy prefix), `main_aux` (greedy prefix, IS L 1.8,
  induction on `m - k`), `minFact_hr_canon`, `hurwitz_transitive`.

## build 3 (done): `ST/Hurwitz.lean` parts 1–2 compile
* definitions, `HR_drop_of_le`, `exists_prefix_min`, `HR.of_lprod_eq` (IS L 1.5),
  `IsMinFact.pairwise`, `isProjAt_of_not_nonneg_cox`, `isProjAt_of_gap`, `eq_canon` (IS Cor 1.9),
  `sign_of_split` (IS L 1.10 core), `lemma33` (IS L 1.11–1.12 core; product identity via
  Lemma A on old and new presentation, cancelling `prod(w'' je)` and `prod(fw PP')`).
* Pitfall: `rw` with an un-instantiated `Kac.prod_append` rewrites the first instance only (all
  occurrences of *that* instance); pass explicit lists.
* Next: `tail_empty`, `main_aux`, final theorem.

## build 4 (done): `tail_empty` compiles
* As planned: set `T` of full presentations with fixed prefix `Ppr`, prefix-min element `PP`,
  last root positive via `sign_of_split` (cases: earlier root `= -x` ⇒ pairwise contradiction;
  gap in `Ppr` ⇒ `hinv` contradiction; gap in tail ⇒ `toFront` + new presentation ⇒ `key`
  contradiction), then `lemma33` + `HR.of_lprod_eq` ⇒ same two contradictions.
* Next: `main_aux` (greedy step via `Nat.find` on R-positions), `minFact_hr_canon`, final.

## build 5 (done): full `ST/Hurwitz.lean` compiles (851 lines; total 1703 with Basic/Words)
* `main_aux`, `finish_of_noProj`, `minFact_hr_canon`, `hurwitz_transitive` all proved.
* Next: `#print axioms` scratch, import-closure check, statement check vs blueprint, PROGRESS.

## checks (done)
* Scratch `M8Check.lean`: blueprint statements of `hurwitz_transitive` and
  `reflProd_hurwitzWord` typecheck by positional application; `#print axioms` on 16 declarations
  gives `[propext, Classical.choice, Quot.sound]`; trap modules not in the closure.
* Scratch `M8Clash.lean`: importing `ST.OnlyIf` + `ST.Hurwitz` together compiles.
* Added `hurwitzWord_nil/cons/append` for M9. Final sizes: Basic 567, Words 294, Hurwitz 851.
* PROGRESS.md M8 section written (gap in IS L 1.10 for `p ≤ k` recorded).
