# Helper FZFT2-POT: green potential

## Goal
`QuiverMutation.FiniteType.exists_green_potential` in `lean/QuiverMutation/FiniteType/Potential.lean`
(see task statement): a column-permutation-invariant `Φ : Mat n → ℕ` strictly decreasing along green mutations.

## Current state
DONE. `exists_green_potential` builds (`lake build QuiverMutation.FiniteType.Potential`, no warnings in the
file); `#print axioms` (CheckPotential.lean): propext, Classical.choice, Quot.sound.
Declarations: isIndec_of_isExc, indecOf, isAcyclic_of_upper, indecOf_iso, ncPath, ncPath_append,
ncPath_spec, negHom_of_ncMut, rootSet, rootSet_finite, mem_rootSet, greenPot, greenPot_perm, NegFree,
col_cond_iff, greenPot_eq_card, greenPot_lt, exists_green_potential (witness `greenPot Q`).

## Plan (Lean)
- `indecOf Q γ : ST.Rep ℚ Q` := choice of indecomposable with dimv γ, else `zeroRep`.
- `indecOf_iso`: for indecomposable `X`, `RepIso (indecOf Q X.dimv) X` (root_and_unique_B, needs SinkSeq from
  `exists_sinkSeq` with `IsAcyclic` via `⟨1, relabel_one⟩`, n>0).
- `isIndec_of_isExc`: via `isIndec_iff_idem`; HomSp X X 1-dim, idempotent = c•id, c²=c.
- `ncPath Q ks := ks.foldl ST.ncMut baseNC`; induction as in `exists_noncrossing_of_seed`.
- `rootSet` = `(finite_of_posDefOn univ (cartan Q) ...).toFinset` of `{x | Nonneg x ∧ bil x x = 2}`.
- `greenPot Q R C := (R.filter fun β => ∀ j, (∀ i, C i j ≤ 0) → homDim (indecOf Q (-col j)) (indecOf Q β) = 0).card`
- core lemma `negHom_ncMut`: (∀ j, (ncMut V k j).s = -1 → homDim (ncMut V k j).X M = 0) →
  ∀ j, (V j).s = -1 → homDim (V j).X M = 0, when (V k).s = 0.
- translation `greenPot_eq`: Φ C_t = card of filter (∀ j, (V j).s = -1 → homDim (V j).X (indecOf β) = 0).
- strictness at β = dimv X_k.

## Log
- 2026-12-07: read COMMON.md, ST/Rep, OnlyIf, CanMutate, Mutation (lmutD), LES (homDim_pre_B,
  homDim_le_of_surjective), Ext1 (univMapIn_mono_or_epi_of), Gabriel/Dynkin, Gabriel/Basic.
- 2026-12-07: part 1 (isIndec_of_isExc via HomSp.eq_smul_id + smul_left_injective; indecOf_iso via
  exists_sinkSeq + root_and_unique_B at ℚ) built; part 2 (ncPath_spec, negHom_of_ncMut) built first try;
  part 3 (rootSet via CKFin.finite_of_posDefOn, greenPot, col_cond_iff, greenPot_lt) built after adding
  `open Classical in` to the statement of greenPot_eq_card. Axioms checked.
