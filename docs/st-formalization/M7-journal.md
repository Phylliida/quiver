# M7 journal — the "only if" half (`ST/OnlyIf.lean`)

## 2026-11-20 start
* Read BLUEPRINT (status, §1, §2.4 C/D, §4, §5 acceptance, M7, M8–M10, M13), PROGRESS (M5, M6
  advice for M7), axiom text, NZ.lean, Seeds.lean, SeedOrder.lean `cvec_mutate_ne`.
* Plan for `ST/OnlyIf.lean` (imports `ST.CanMutate` only):
  1. copy `cvec_mutate_ne`, `cvec_mutate_self` (SeedOrder, not importable) into `ST`;
  2. `C = colMat cvec` (rfl) and `(Cᵀ B0 C) k j = c_k ⬝ᵥ (B0 *ᵥ c_j)` via
     `transpose_colMat_mul_mul_apply`;
  3. `cvec_mutate_eq_cmut`: case on `Nonneg (c i)`; if not, `Nonpos` from `hsign`.
     Observation: no `cls_ne_zero` needed — if `c_i = 0` then `Nonneg` holds and the `Nonneg`
     branch is taken anyway (and both sides add `_ • 0`).
  4. `exists_noncrossing_of_seed` for general `[Field k]` (base `baseNC`), induction by
     `List.reverseRecOn`, B-part as in NZ (`mutate_eq_transpose_mul_mul`, `mutate_C_eq_mul`),
     sign from `SRep.cls_nonneg_or_nonpos`.
  5. `speyerThomas_onlyIf` with `k := ℚ`: `conditions` on `V ∘ ℓ` (`comp_perm`).
  6. `cvec_signCoherent'`, `exchange_eq_cT_mul_mul_c'` (same statements as NZ's).
  7. scratch: type-equality vs `(speyerThomas B0 h1 h2 v).1`, `#print axioms`.

## build 1 (done)
* `ST/OnlyIf.lean` (170 lines) builds, no warnings from it. Fixes needed: the M6 pitfall
  (`IsNoncrossing.seed_mutate`'s signature resolves `ncMut` to the theorem → `ST.ncMut`), and
  `Seed.C_eq_colMat` inside `namespace ST` breaks dot notation → renamed `C_eq_colMat_cvec`.
* Added helper `IsNoncrossing.seed_mutate` (one-step version of the invariant; useful for M10).
* Next: scratch checks (type equality with the axiom's `.1`, NZ statements, `#print axioms`,
  import closure).

## checks (done)
* Scratch `M7Check.lean` (imports ST.OnlyIf, NZ, SeedOrder, hence the axiom): `type_of%` equality
  of `@ST.speyerThomas_onlyIf n` and `fun B0 h1 h2 v => (speyerThomas B0 h1 h2 v).1` holds by
  `rfl` **and by `with_reducible rfl`** (syntactic, up to binder names); the proof-term equality
  `@ST.speyerThomas_onlyIf = fun {n} B0 h1 h2 v => (speyerThomas B0 h1 h2 v).1` typechecks by `rfl`.
  Same `with_reducible rfl` type equality for `cvec_signCoherent'`/`exchange_eq_cT_mul_mul_c'`
  vs NZ and `ST.cvec_mutate_ne` vs SeedOrder.
* `#print axioms`: all 12 declarations give `[propext, Classical.choice, Quot.sound]` or a subset.
* Closure (`M7Closure.lean`, `getModuleIdx?`): Literature, Weyl, NZ, TheoremA, Certificate,
  SeedOrder, IgusaSchiffler all absent.
* Added M10 exports `cvec_seedOf_append`, `cmut_comp_perm`. Final: 191 lines.
* Next: PROGRESS.md M7 section. Then done.

## done
* PROGRESS.md: M7 section appended (statements, checks, deviations, notes for M8–M10, M13).
* Files touched: new `lean/QuiverMutation/ST/OnlyIf.lean` (191 lines); appended PROGRESS.md and
  this journal. Scratch: `scratchpad/M7Check.lean`, `scratchpad/M7Closure.lean`. No commits.
