# M-A1 journal: `Comb/Weyl.lean` (inversion set of Φ⁻¹)

## 2026-11-20 start
Plan:
1. Read Kac.lean and defs of IsRealRoot, cartan, reflMat, coxeter, coxPow, projClass, companionInv.
2. Pin down conventions (order of coxeter product, upper labelling, sign of companion), check
   numerically with check_dual.py if unclear.
3. Write Comb/Weyl.lean statements, prove, build, check axioms + closure.
4. Append M-A1 section to lean/PROGRESS.md.

Step 1: reading Kac.lean and grepping definitions.

## Conventions found (step 1-2)
* `companion B = 1 - strictUpper B` (`U_ab = -b_ab`, a<b); `companionInv B = Σ_{k<n} N^k`, `X U = 1`
  (`companionInv_mul`), `U X = 1` (`companion_mul_companionInv`, GenSection).
* `coxeter B = reflProd (cartan B) simple = s_0 * s_1 * ⋯ * s_{n-1}` (matrix product, list order),
  `U Φ = -Uᵀ` (`companion_mul_coxeter`, needs hskew hup).
* `coxPow hU (-1) = coxInv (U+Uᵀ) = s_{n-1} * ⋯ * s_0` (reversed list); relate to `cartan B` via
  `cartan_eq_companion_add hskew hup`.
* `projClass B i = Xᵀ e_i`; new `injClass B i = X e_i`. Φ projClass = -X Uᵀ Xᵀ e_i = -injClass. ✓
* `reflSimple_nonneg_of_ne` already exists (QuiverMutation.Weyl and ST/Prelim) = blueprint's
  `reflMat_simple_nonneg`.
* Weyl lemma (γ) for Φ⁻¹ = word [n-1,…,0]: inversion vectors are s_0⋯s_{m-1} e_m (s_{m-1} acts
  first). Proof of prefix lemma works for any unitri V: invariant
  `s_k ⋯ s_{m-1} e_m = trunc_{≥k} (V⁻¹ e_m)`, step uses `(V v)_k = 0` for k<m.
Plan: word lemma in "split" form (w = l₁ ++ i :: l₂, β = prod(l₂.reverse) e_i) + blueprint form.

Step 2b: computing import closures of candidate imports (Kac, CoxeterPow, Spectral, Trace, Weyl).
* Closure: GenSection is FORBIDDEN (pulls ClusterCat etc.) -> do not use `companion_mul_companionInv`;
  use `mul_eq_one_comm.1 (companionInv_mul B)`. Import Spectral + Kac + Sizes (`companionInv_lower`), all clean.
* Names injClass etc. unused in lean/ (only probe.lean, namespace AxRemProbe) -> no clash.

Step 2c: numeric check (python) of prefix_refl_simple and mirror `s_{n-1}⋯s_{m+1} e_m = projClass m`
and of (γ) on random positive roots.
* Numeric check (scratchpad num.py, 300 random upper-labelled B, ranks 2-6): prefix lemma, mirror
  `s_{n-1}⋯s_{m+1}e_m = projClass m`, Φ⁻¹ injClass = -projClass, Φ projClass = -injClass, and (γ) +
  mirror-(γ) on random positive roots: 0 failures.

Step 3: writing lean/QuiverMutation/Comb/Weyl.lean first draft:
  classes (apply/nonneg/source/sink), reflMat_simple_nonneg (wrapper of Weyl.reflSimple_nonneg_of_ne),
  isRealRoot_wordProd, eq_of_word_not_nonneg (split form, reverseRecOn), eq_inv_of_word_neg (blueprint
  form), prefix_aux (general unitri V) -> prefix_refl_simple, coxPow_neg_one_eq, coxeter_mulVec_projClass,
  coxPow_neg_one_mulVec_injClass, coxeter_inv_nonpos_iff; mirror suffix_aux -> suffix_refl_simple,
  coxeter_nonpos_iff.
Draft written (~400 lines). Step 4: first compile via lake env lean.
* First compile: errors = omega can't see `↑⟨k,_⟩ = k` (use `obtain ⟨kk, hkk⟩`), paren miscount in
  suffix statements, ambiguous `zpow_neg_one` (open Matrix), extra `simp` closing goals. Fixing.
* `lake env lean` clean (no errors/warnings). Next: remove spurious `hskew` from
  `projClass_eq_simple_of_sink`, review file, then `lake build`, axioms, closure.
* `lake build QuiverMutation.Comb.Weyl`: success, no warnings in Comb/Weyl. Axioms: all 31 decls
  [propext, Classical.choice, Quot.sound]. Closure (Lean env.header): 37 QuiverMutation modules, no
  forbidden ones. grep sorry/admit/native_decide/axiom: none. 445 lines.
Step 5: review file text, then PROGRESS.md append.
* Review OK. Adding two dichotomy corollaries for M-A2's (∗) step:
  `coxeter_inv_nonneg_or_eq_injClass` (Φ⁻¹β ≥ 0 ∨ β = [I_i]) and mirror
  `coxeter_nonneg_or_eq_projClass`; doc polish of header and word lemma.
* Dichotomies built, axioms standard. Found existing `ProjRoots.projClass_eq_projVec`
  (`[P_i] = s_{n-1}⋯s_{i+1}e_i` via a recursive `projVec`); `suffix_refl_simple` is the list form of
  the same fact, needed for the word lemma (noted as a small duplication).
Step 6: append M-A1 section to lean/PROGRESS.md (append only).

## Result (2026-11-20)
`lean/QuiverMutation/Comb/Weyl.lean`, 467 lines, 33 declarations. `lake build
QuiverMutation.Comb.Weyl` succeeds with no warnings in the file; every declaration's axioms are
[propext, Classical.choice, Quot.sound]; Lean-side import closure = 37 QuiverMutation modules, none
forbidden; no sorry/admit/native_decide/axiom. PROGRESS.md section appended.

### Deviations from the blueprint's M-A1 sketch
1. `reflMat_simple_nonneg`, `eq_inv_of_word_neg`: added `(hskew : IsSkew B)` (the blueprint omits
   it; Kac's sign lemma needs `cartan B` symmetric).
2. `eq_inv_of_word_neg`: dropped `(hβ0 : β ≠ 0)` (redundant: real roots are nonzero); the index is
   `j : Fin w.length` (the blueprint's `∃ j < w.length, … w.get j` does not typecheck). The workhorse
   is the new split form `eq_of_word_not_nonneg` (hypothesis `¬ Nonneg`, conclusion
   `w = l₁ ++ i :: l₂ ∧ β = prod (l₂.reverse) e_i`), which is easier to use.
3. `prefix_refl_simple`: "`s_0 ⋯ s_{m-1}`" is rendered as
   `(((List.finRange n).take m).map fun a => reflMat (cartan B) (simple a)).prod`.
4. `coxeter_inv_nonpos_iff`: exactly the blueprint form (`coxPow (companion_isUnitri B) (-1)`).
5. Additions beyond the sketch: mirror (inversion set of Φ: `suffix_refl_simple`,
   `coxeter_nonpos_iff`), dichotomies, `injClass_eq_simple_of_source`, `projClass_eq_simple_of_sink`,
   `injClass_isRealRoot`, `coxPow_neg_one_eq`, `coxPow_neg_one_mul_coxeter`, `coxeter_eq_coxPow_one`.
6. Not used: `GenSection.companion_mul_companionInv` (GenSection's closure contains the object
   layer); inline `mul_eq_one_comm.1 (companionInv_mul B)` instead.
7. `suffix_refl_simple` restates `ProjRoots.projClass_eq_projVec` in list form (small duplication).
