# M4 journal (mutation of exceptional pairs in shifted form)

## 2026-11-19 — start
- Read BLUEPRINT (status, §1, §2.4, §4, §5 M4–M7), PROGRESS (M1–M3), descent.md §2, §5,
  M3 probe `scratchpad/m3/M4probe.lean`, [ST] main.tex §4.1–4.2 and L 4.18 (`CanMutate`).

### Conventions checked against [ST] §4.1
- [ST] `μ_i (X_i, X_{i+1}) = (X_{i+1}, Y)`, triangle `Y → X_i → X_{i+1}[κ] ⊗ H^∨`: this is
  `R_{X_{i+1}} X_i` = blueprint `rmutD X_i X_{i+1}` (second term moves left, first changes).
  `μ_i^{-1} (X_i, X_{i+1}) = (Z, X_i)`, triangle `X_i[-κ] ⊗ H → X_{i+1} → Z`: `Z = L_{X_i} X_{i+1}`
  = blueprint `lmutD X_i X_{i+1}`.
- [ST] L 4.6 (`equiv`) is stated for `μ_1 μ_2` (C moves left: `R`); L 4.18 (`CanMutate`, case 3a)
  braids `V_i` to the RIGHT (`μ^{-1}`, `L`), so it needs the **L-version** (blueprint's
  `ext_lmutD_lmutD`), and case 3b needs the R-version. Both will be proved.
- [ST] L 4.7 (`vanishok`): `(A, C', B, D) = μ_2(A,B,C,D)` must be read as `μ_2^{-1}`
  (`C' = L_B C`). With triangle `B[-κ]^h → C → C'` the LES gives
  `Ext^r(A, C') ≤ Ext^r(A, C) + h Ext^{r+1-κ}(A, B)`: [ST]'s statement is only right for `κ = 1`,
  which is the only case L 4.18 uses (`J_2`: SRep-degree-1 Ext). Plan: general form with the degree
  hypothesis `∀ κ, A.ext B κ ≠ 0 → W.ext A (r+1-κ) = 0`, plus `κ = 1` corollaries in [ST]'s form.
  Positions of `W` play no role.

### Design
- `pairDeg X Y : ℤ` (0 if Hom ≠ 0, 1 if Ext ≠ 0, else 0), `pairMult X Y : ℕ`.
- `lmutD A B`: Hom case: `univMapIn` mono ⇒ `⟨coker, B.s⟩`, else `⟨ker, B.s + 1⟩`;
  Ext case ⇒ `⟨univExtRObj, B.s⟩`; else `B`.
  `lmutSrc A B := ⟨A.X.pow h, B.s - d⟩` (= `A[-κ]^h`), triangle `IsTri (lmutSrc A B) B (lmutD A B)`.
- `rmutD A B`: Hom case: `univMapOut` mono ⇒ `⟨coker, A.s - 1⟩`, else `⟨ker, A.s⟩`;
  Ext case ⇒ `⟨univExtLObj, A.s⟩`; else `A`. `rmutTgt A B := ⟨B.X.pow h, A.s + d⟩` (= `B[κ]^h`),
  triangle `IsTri (rmutD A B) A (rmutTgt A B)`.
- Trivial cases use SES `0 → B → B` / `A → A → 0` so the triangle lemma is uniform.
- Spec proofs: per module case, Euler additivity (`SES.euler_post/pre`) + M2 inequalities + omega;
  bijectivity of universal maps only for `Hom(A, ker) = 0` (L-epi) and `Hom(coker, B) = 0` (R-mono).
- L 4.6 both versions: from the uniform triangles; one term of the triangle has vanishing ext in all
  degrees, then the two inequalities give equality.

## Progress
- Part 1 compiles (`lake env lean`, ~6 s): vanishing helpers, `pairDeg`/`pairMult`/`SRep.deg`,
  L 4.1 degree form (`SRep.eq_deg_of_ext_ne_zero`, `deg_unique`), zero SESs, `lmutD`/`rmutD`/
  `lmutSrc`/`rmutTgt` + equation lemmas, ext formulas for `lmutSrc`/`rmutTgt`, shifts, both
  triangles, all six module cases (`lmono/lepi/lext/rmono/repi/rext_spec`), `bil_cartan_cls`,
  `cls_of_tri_left/right`.
- Next: SRep-level `lmutD_spec`/`rmutD_spec`, L 4.7 (general/κ=1/forall), self-ext lemmas,
  L 4.6 both directions, `lmut_adj`/`rmut_adj`, then maybe block versions for M6.
- Part 2 compiles: `lmutD_spec`/`rmutD_spec` (+ `_mod`, `_isExc`, `ext_*_eq_zero`, `_cls`,
  `_s_of_ext`), L 4.7 general / `_of_one` / `_of_forall` for both mutations and both arguments,
  `ext_lmutD_self_eq_zero`/`ext_rmutD_self_eq_zero`, L 4.6 both directions (`_of` forms need only
  the two exceptional pairs), `IsExcSeq.lmut_adj`/`rmut_adj` (if-form). ~1000 lines.
- Next: `lake build` warnings; axioms check; consider block versions for M6.
- Block versions `IsExcSeq.lmut_block`/`rmut_block` (pointwise-hypothesis form, induction on
  `q - p` via `lmut_adj`/`rmut_adj`), `IsExcSeq.of_X_eq`, `bil_companion_cls`. File 1147 lines.
- Axioms: 89 decls all `[propext, Classical.choice, Quot.sound]` (one `[propext, Quot.sound]`);
  closure free of Literature/Weyl/NZ/TheoremA/Certificate. `lake build` clean.
- Sanity check of [ST] L 4.7 (`scratchpad/m4/l47check.py`, type A3/A4): literal statement fails
  only for κ ≠ 1 (78/390 cases); general degree form never fails.
- PROGRESS.md M4 section appended. DONE.
