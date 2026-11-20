# M-A2 journal: `Comb/DualSign.lean` (Theorem F1)

## 2026-11-20 start
Read BLUEPRINT §3.1, §5, §6, §7; M-A1 journal; PROGRESS M-A1 section; Comb/Weyl.lean.
Plan:
1. Read SeedOrder.lean (`seedGram`, `seedOrder`), DualRoots.lean (`dvec`, `dvec_isRealRoot`,
   `reflSeq`), ST/Main.lean (`speyerThomas'`), GMat.lean (`gmat`, `dualBasis`, `dualBasis_spec`),
   and the import closures of each (must avoid the object layer).
2. Pin conventions (cvec, dvec, bil, chi0 order), check numerically with check_dual.py if unclear.
3. Write Comb/DualSign.lean: Neumann lemma, D = C G^{-T}, leftDual, (α), (β), (∗), (∗∗), row k.
4. Build, axioms, closure, PROGRESS append.

Step 1: reading the existing files.
* Read SeedOrder (seedGram: τ with χ₀(c_{τb}, c_{τa}) = 0 for a<b, no neg before pos; seedOrder adds
  Gram = companionAt, roots), DualRoots (reflSeq, dvec_isRealRoot via uniqueness of dual basis),
  GMat (gmat, dualBasis = U^{-T} G, dualBasis_spec DᵀUC = 1, gmat_transpose_mul_cmat GᵀC = 1,
  companion_transpose_mul_dualBasis UᵀD = G), FuKeller.lean (dvec = columns of dualBasis, gvec,
  companion_transpose_mulVec_dvec), ST/Main (speyerThomas'), Axioms/Literature (speyerThomas thm).
Step 1b: closure check of candidate imports DualRoots + Comb.Weyl (forbidden list + GenSection).
* Closure of DualRoots + Comb.Weyl: 44 QuiverMutation modules, no forbidden (incl. GenSection). OK.

## Proof design (step 2)
Simplification found: no Neumann series / block inverse needed in matrix form. Let `X` with
`G * X = 1` for upper unitriangular `G`. Downward induction on `a` with the row expansion
`X_ab = δ_ab − Σ_{c>a} G_ac X_cb` gives (i) `X_ab = 0` for `b < a`, (ii) `X_ab ≥ 0` whenever
`G_cd ≤ 0` for all `a ≤ c < d ≤ b` (interval form: covers both the final segment N and the initial
segment P, since intervals with endpoints in N (resp. P) stay in N (resp. P)). This is
`unitri_block_inv_nonneg`. Then `D_τ = C_τ X^T`, `E_τ = C_τ X` (uniqueness of the duals) give the
refined (α') `d_a ≤ c_a ≤ 0` and (β') `0 ≤ c_a ≤ e_a`; (β') is what (∗∗) needs.
Row k at a source: column k of U is e_k so `gmat k b = d_b(k)`; `(U⁻¹)_{jk} = δ_jk`.
Step 2b: pre-checks S1–S3, S5, S5', S6, S8 with check_dual.py, plus refined (α'), (β'), and
"row k = e_aᵀ" via a scratch script.
* Pre-checks: check_dual.py seed 11, 200 cases, len ≤ 12, ranks 3–5: S0–S9 all 0 failures
  (S1 806, S2 337, S3 469, S5 93, S5' 349, S6 200, S8 267 checks). Scratch refined.py (400 cases,
  ranks 2–5): (α') d_a ≤ c_a 557/0 fail, (β') c_a ≤ e_a 821/0, source rows: gmat k b = d_b(k) and
  row = e_aᵀ if d_a = [P_k] else ≤ 0: 512/0.

## Step 3: writing Comb/DualSign.lean
Layout: §Unitri (unitri_inv_expand, unitri_inv_lower, unitri_inv_diag, unitri_block_inv_nonneg),
§Duals (bil_colMat, bil_dvec_cvec, leftDual_neg_coxeter, cgram, IsGramOrder, dvec_eq_cmat_gram),
§Signs (gram_data packaging, (α'), (α), (β'), (β), (∗), (∗∗)), §Source rows.
First: Unitri section alone in a scratch file to test the induction scheme.
* Unitri section compiles first try (WellFoundedGT.induction on Fin n works). Next: Duals section.
* Duals section (bil_dvec_cvec, leftDual_neg_coxeter, uniqueness helpers) compiles. Next: write the
  full file lean/QuiverMutation/Comb/DualSign.lean (cgram, IsGramOrder, dvec_eq_cmat_gram, signs,
  source rows) and compile with lake env lean.
* Full file written; `lake env lean` errors: rw of `τ a = τ b` inside `ite` (motive; fixed with
  simp only [EmbeddingLike.apply_eq_iff_eq] / case split), one unused simp arg. Now clean.
Step 4: lake build QuiverMutation.Comb.DualSign, then axioms of every constant + closure.
* lake build OK (472 lines), no warnings in Comb/. Next: axioms of all module constants + closure.
* Axioms: 40 public constants of the module, all ⊆ [propext, Classical.choice, Quot.sound].
  Closure: 45 QuiverMutation modules, none forbidden (incl. GenSection). No sorry/admit/
  native_decide/axiom. Name clashes: none in lean/ (grep) nor root/Matrix/Finset (Lean env check).
Step 5: review file text; then PROGRESS.md append and journal result.
* Review for M-A3: leftEnd uses source form `∀ j, 0 ≤ B k j` (vs ours `∀ i, B0 i k ≤ 0`; skew
  converts). M-A3 will identify d-vectors of other seeds by duality -> adding a uniqueness lemma
  `eq_dvec_of_bil` (χ₀(x, c_b) = δ_ab ∀ b ⇒ x = d_a), via eq_of_transpose_mul_eq_one on columns.
* eq_dvec_of_bil added, compiles. Rebuild + axiom/closure re-check.
* Wrapped lines > 100 chars; rebuild OK, 493 lines.
Step 6: append M-A2 section to lean/PROGRESS.md; final axiom re-check; journal result.
* PROGRESS.md M-A2 section appended. Final axiom re-check: 41 public constants, all standard;
  closure 45 modules, none forbidden.
* Closure probe for M-A3: LeftEnd and NegPattern are clean; **PrefixFrame is NOT** (its closure
  contains ClusterCat, ClusterIndex, ClusterMut, ClusterRound, ClusterStab, PrefixRoot, FKChain,
  Axioms.FuKeller), so `prefix_gram` / `moveInv_prefix` must be copied, like `srcPrefix_inv`
  (ClusterRound) and the PrefixRoot relabelling lemmas.

## Result (2026-11-20)
`lean/QuiverMutation/Comb/DualSign.lean`, 493 lines, 41 public constants. `lake build
QuiverMutation.Comb.DualSign` succeeds, no warnings in Comb/; every constant's axioms ⊆ [propext,
Classical.choice, Quot.sound]; import closure 45 QuiverMutation modules, none forbidden (also no
GenSection); no sorry/admit/native_decide/axiom. Weyl.lean unchanged. No split needed (< 700).

**Gate G1: Theorem F1 is fully proved** ((α), (β), (∗), (∗∗), row-k sign-coherence and the
positivity criterion), hypotheses only `IsSkew B⁰`, `UpperLabelled B⁰` (+ source `∀ i, B⁰ i k ≤ 0`).
Cumulative M-A1 + M-A2 = 467 + 493 = 960 lines (stop rule 2.3k; blueprint estimate 650–1150).
No statement of §3.1 turned out false; no step failed in Lean.

### Deviations from the blueprint's M-A2 sketch
1. `unitri_block_inv_nonneg`: stated for an honest upper unitriangular `G` and any `X` with
   `G * X = 1`, in *interval* form: `(∀ c d, a ≤ c → c < d → d ≤ b → G c d ≤ 0) → 0 ≤ X a b`.
   The permutation is absorbed into `cgram B⁰ ks τ` (the Gram matrix in the order τ is genuinely
   unitriangular), and one interval lemma serves both the final segment N (for α) and the initial
   segment P (for β). No Neumann series: downward induction on the row expansion
   `X_ab = δ_ab − Σ_{c>a} G_ac X_cb` (`unitri_inv_expand`), which also yields `unitri_inv_lower` and
   `unitri_inv_diag`. Shorter than the block-matrix/Neumann route.
2. `dvec_eq_cmat_gram`: hypothesis `IsUnitri (cgram B0 ks τ)` (any τ with unitriangular Gram matrix;
   only invertibility is used), conclusion a conjunction of two `colMat` equalities with
   `(cgram B0 ks τ)⁻¹` (Mathlib `nonsing_inv`); column forms `dvec_perm_apply`,
   `leftDual_perm_apply`.
3. (α), (β) have the blueprint's meaning; added refined (α′) `d_a ≤ c_a` and (β′) `c_a ≤ e_a`
   (the latter is what (∗∗) uses). "e_a is the left dual" is the separate `leftDual_neg_coxeter`.
4. Argument order: section variables `(hskew) (hup) (ks)` first; for the source-row theorems
   `(hskew) (hup) (hk) (ks)`. Implicit `{a}`/`{k a}` where determined by hypotheses.
5. Additions: `IsGramOrder` (structure for seedGram's output), `exists_isGramOrder`, `cgram`,
   `cgram_apply`, `cgram_isUnitri`, `cgram_nonpos`, `bil_dvec_cvec`, `eq_dvec_of_bil` (uniqueness),
   `coxPow_neg_one_mulVec_leftDual`, `IsGramOrder.nonpos_of_le` / `nonneg_of_le`,
   `companion_apply_source`, `projClass_apply_source`, `gmat_apply_source`, `gmat_row_source_eq`,
   matrix helpers `transpose_colMat_mul_mul_colMat_apply`, `eq_of_transpose_mul_eq_one`,
   `eq_of_mul_eq_one`.
6. `companion_apply_source` re-proves the inline `hcol` of Weyl's `injClass_eq_simple_of_source`
   (small duplication; Weyl.lean left untouched).
7. Source convention `∀ i, B0 i k ≤ 0` (blueprint); `LeftEnd.leftEnd` uses `∀ j, 0 ≤ B k j`
   (equivalent by skew-symmetry).

### Advice for M-A3
* `leftEnd`'s `hrow` at the root `R_j`: M-A2 proves row sign-coherence only for an upper labelled
  root at a source. `leftEnd` takes an arbitrary `G : List (Fin n) → Mat n` with
  `(G ks)ᵀ (seedOf B (k :: ks)).C = 1`, so choose `G` as the un-relabelling of
  `gmat (relabel σ R_j) (…map σ.symm)` (σ = `Tuple.sort (rotKey j)`), get `hG` from
  `gmat_transpose_mul_cmat` + `seedOf_relabel`, and `hrow` from `gmat_row_signCoherent_source`
  at the relabelled root. No general `gmat_relabel` lemma is needed.
* `gmat_row_pos_iff_source` / `gmat_row_source_eq` give `ε_j` explicitly (ε = +1 iff `[P]` of the
  source is a `d`-vector of the relabelled seed). Translating that `d`-vector (dual for
  `U(relabel σ R_j)`) into B⁰ coordinates (S9) is the real work of M-A3(a).
* Use `eq_dvec_of_bil` to identify `d`-vectors of new seeds from duality (TS+ / TS).
* Import hygiene: LeftEnd and NegPattern are clean; PrefixFrame, PrefixRoot and ClusterRound are
  not — copy `prefix_gram`, `moveInv_prefix`, `srcPrefix_inv`, `mutateSeq_srcRound`,
  `dvec_srcRound`, `seedOf_relabel`, `relabel_*`, `upper_of_key`, `rotKey`, `upper_rot`,
  `source_rot`, `cvec_signCoherent_of_relabel`, `exchange_of_relabel` under new names.
* Avoid `rw` with `τ.injective.eq_iff` inside `if`; use `simp only [EmbeddingLike.apply_eq_iff_eq]`.
