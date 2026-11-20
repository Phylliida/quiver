# M10 journal — reachability calculus (`ST/Reach.lean`)

## 2026-11-20 — start

Read: BLUEPRINT (status, §1, §2, §4, §5 M10/M12/M13), descent.md §1, §5, PROGRESS M5–M9, the
axiom text (`Axioms/Literature.lean` l. 40–48, read as text only), `ST/OnlyIf.lean`,
`ST/CanMutate.lean` (defs + classes), `ST/Noncrossing.lean` (signs, LI, base family).

Plan (file `lean/QuiverMutation/ST/Reach.lean`, imports `ST.OnlyIf` and `ST.Braid`):
1. `Reachable`, `IsSignedSimple`, `NCConnected` (with the real-root hypothesis, descent.md §5).
2. `bil_self_eq_zero` (skew), `cmut_cmut` (blueprint statement).
3. `Reachable.cmut` (no hypotheses beyond hskew/hup: `ks ++ [ℓ i]`, `cvec_seedOf_append`,
   `cmut_comp_perm`), `reachable_cmut_iff'` (class level, needs sign-coherence + `c i ≠ 0`),
   `reachable_cmut_iff` (blueprint, for noncrossing `V`; general field `k`),
   `reachable_foldl_ncMut_iff` (induction on the list generalizing `V`).
4. `reachable_of_signedSimple`: class level. Lemma `exists_seed_signed` : for a finset `S` with
   `∀ x ∈ S, ∀ l ∉ S, B0 x l ≤ 0` (no arrow from `S` to its complement) there is `ks` with
   `cvec = fun l => if l ∈ S then -simple l else simple l`. Induction `Finset.induction_on_min`
   (the minimum is mutated last; larger = sinks first). Then for signed-simple noncrossing `V`:
   vertex map `π` (choice) injective by `cls_ne`/`cls_ne_neg`, hence a permutation `ℓ`; `S` = vertices
   whose term is negative; the no-arrow condition from NC3 + `bil_companion_cls` (`χ(-e_x, e_l) = 0`).
5. `reachable_of_connected` (NCConnected + noncrossing + real roots ⇒ reachable),
   `reachable_of_conditions`, `speyerThomas_if_of_connected` (exact axiom shape).
6. Extras for M12b: `IsNoncrossing.foldl_ncMut`, `isRealRoot_foldl_ncMut`,
   `ncConnected_of_measure` (ℕ-valued descent measure ⇒ `NCConnected`).

## Build 1 (2026-11-20)

Draft `Reach.lean` written per plan; two fixes (beta-reduction of the `hks` function in
`reachable_of_signedSimple`, simp order `symm_apply_apply` vs `hℓ`). `lake build
QuiverMutation.ST.Reach` succeeds. Next: warnings check, `#print axioms` scratch file, type check
of `speyerThomas_if_of_connected` against the axiom text (copied as an `example`, no import of
`Axioms.Literature`), then PROGRESS.md.

## Done (2026-11-20)

* Scratch check (`scratchpad/M10Check.lean`, `lake env lean`): `#print axioms` on all 22
  declarations gives only the standard three (`nonneg_neg_iff`: `propext, Quot.sound`); the
  M13-shaped iff against the copied axiom text compiles; `with_reducible rfl` shape check of
  `speyerThomas_if_of_connected` passes; `NCConnected` = descent.md §5 statement by `rfl`; no
  forbidden module in the import closure.
* `lake build QuiverMutation.ST.Reach`: success, no warnings from `ST/Reach.lean`. 348 lines.
* PROGRESS.md: M10 section appended (statements, deviations, notes for M12a/M12b/M13).
