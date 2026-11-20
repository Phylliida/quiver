# M9 journal — braid lifting and [ST, §8] "if"

## 2026-11-20 session start
* Read BLUEPRINT (§1, §2, §4, §5 M9/M10) and PROGRESS (M1–M8 interfaces, M8 notes for M9).
* Read [ST] main.tex l. 1151–1217 (§8) and §4.2 (L 4.1 is `onlyone`).

### Check of [ST, §8] "if" (paper level)
Given `v` with (1)–(3), `τ` positives-first with `reflProd (v ∘ τ) = c`.
* Hurwitz (M8) gives `w` with `hurwitzWord w simple a = ± v (τ a)`; braid `baseNC` by `w`
  (`braidAct`, M4 `lmut_adj`/`rmut_adj`) to an exceptional sequence `E` with
  `[E a] = hurwitzWord w simple a` exactly.
* Reshift: `V b := ⟨(E (τ⁻¹ b)).X, if Nonneg (v b) then 0 else -1⟩`. Since `dimv ≥ 0`, `≠ 0`,
  `dimv = ± v b` forces `cls (V b) = v b`.
* Noncrossing, pair `a ≠ b`:
  - same shift: `Ext^{-1} = 0` trivially; `hom(X_a, X_b) = 0`: WLOG (by position) `a` before `b`,
    then `hom(X_b,X_a) = ext(X_b,X_a) = 0`, so `(v a, v b) = hom(X_a,X_b) - ext(X_a,X_b) ≤ 0` by (2),
    and L 4.1 (`hom_eq_zero_or_ext_eq_zero`) kills `hom`. Other direction by exceptionality.
  - `a` positive, `b` negative: `Ext^{-1}`, `Ext^{-2}` of modules: trivially 0.
  - `a` negative, `b` positive: needs `hom(X_a,X_b) = ext(X_a,X_b) = 0`. **[ST] say "automatic"
    only for `E_i ∈ S, E_j ∈ S[-1]`, i < j**; the reverse pair is covered by exceptionality since
    positives precede negatives in `τ` (condition (3)'s ordering). Not a gap, just implicit.
* Conclusion: argument is correct.

### Plan
`ST/Braid.lean` importing `ST.Noncrossing` and `ST.Hurwitz`:
1. `braidAct` mirroring `hurwitz`'s definition; `IsExcSeq.braidAct` from `lmut_adj`/`rmut_adj`.
2. `cls_braidAct` one step; `cls_braidWord` by induction (generalizing `E`).
3. `exists_noncrossing_of_conditions` via `isNoncrossing_of` (M5).

## First draft written (`ST/Braid.lean`, ~270 lines)
* Sources: [HK] §1/§4 name the R-direction `σ_i`; ours `(true,i)` is L (matches M8's `hurwitz`).
  Naming only. [IS] Thm 4.1 (2)⇒(1) = Hurwitz + lifting; done here via M4's shifted mutations.
* Structure: `braidAct`/`braidWord`, `braidAct_true/false/of_not_lt`, `IsExcSeq.braidAct/braidWord`,
  `cls_braidAct`, `cls_braidWord`, `reshift`, `cls_reshift`, `IsExcSeq.isNoncrossing` ([ST] §8 core),
  `exists_noncrossing_of_conditions`.
* Next: `lake build QuiverMutation.ST.Braid`.

## Done
* First draft compiled with no errors/warnings. Refactored: `exists_isExcSeq_of_reflProd`
  ([IS] Thm 4.1 (2)⇒(1), exact classes) factored out of the main theorem.
* `lake build QuiverMutation.ST.Braid` OK; axioms standard (scratch
  `scratchpad/m9/Axioms.lean`); import closure clean; blueprint statements checked positionally.
* Checked example for the implicit step of [ST] §8: `A_2`, `(S_1[-1], S_2)` exceptional but not
  noncrossing — the positives-first ordering of (3) is what kills negative→positive `Hom`/`Ext¹`.
* PROGRESS.md M9 section appended.
