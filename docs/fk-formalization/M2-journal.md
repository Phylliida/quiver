# M2 journal (Phase I: left-end step for arbitrary k, `FK/LeftEndGen.lean`)

## 2026-11-20 — start
- Read BLUEPRINT §4 (M2, M3), PROGRESS (M1 interfaces + advice for M2), FK/Defs, FK/RootNZ,
  LeftEnd.lean.
- Plan: `FK/LeftEndGen.lean` imports `QuiverMutation.FK.RootNZ`; namespace QuiverMutation.FK.
  Lemmas: leftE_mul_apply', offRow_iff, sgnCol_leftE_mul, leftE_flip' (NZ identity route:
  leftE s * leftE (-s) = 1 + s R^{k•} up to sign convention; reduce to R^{k•} C = C Bt^{ℓ•}),
  rowB_of_rowG. Sign-coherence predicate: `(∀ i, 0 ≤ X i ℓ) ∨ (∀ i, X i ℓ ≤ 0)` (as RootSC /
  sgnCol_spec).
- Next: look up rowE/pos/sgnCol/sgnCol_spec/one_add_rowE_sq/mul_rowE_apply definitions.
- Math worked out (all by hand, nothing looks false):
  * leftE_mul_apply' holds WITHOUT hkk and hε (row k of rowE (-ε) is -2 at k, pos(-ε R k a) off k).
    Plan: drop both hypotheses (else unused-variable warnings); record in PROGRESS.
  * offRow_iff: contrapositive both ways via helper col_supp_of_mul_eq_one (D*C=1, col ℓ of C
    supported in row k ⇒ col k of D supported in row ℓ), with mul_eq_one_comm.
  * sgnCol_leftE_mul: needs hcohX, hcohY, hoff; no hε. Via general sgnCol_congr_off.
  * leftE_flip' (identity route): rowS s k R := row k of s•R. (1+rowE(-s) k R)(1+rowE s k R)
    = 1 + rowS (-s) k R (needs only R k k = 0). Key: C rowS(-s) ℓ Bt = rowS(-s) k R C from hcol,
    hrowB, s²=1. Then L₊ C F₋ = L₊ C F₋F₊F₊ = L₊ (1+rowS) C F₊ = L₊L₊L₋ C F₊ = L₋ C F₊.
  * rowB_of_rowG: row k of G*Bt = R*C.
  * Extra helpers for M3: cols_of_not_offRow (case 2 column forms of C and D, sign sgnCol C ℓ),
    col_one_add_rowE_mul_of_col (col becomes -s e_k), rowB_of_col', leftE_flip_seed (Case 2 at a
    root with RootSC), one_add_rowE_neg (1 + rowE ε k (-R) = leftE ε k R).
- Next: write FK/LeftEndGen.lean draft and build.
- 10:47 wrote draft FK/LeftEndGen.lean (all lemmas + helpers); first build
- fix1: one_add_rowE_mul_apply via pointwise split + sum_ite_eq'; col lemma via simp
- 10:48 build OK after fix1; lake env lean on file: no messages. Next: acceptance (warnings grep, sorry grep, #print axioms, closure)
- adding oppC_cons (right-end step at root -B_t read as oppC step; for M3 (I_{d+1})), then acceptance
- 10:49 build OK with oppC_cons. Running M2Check.lean (axioms + closure) from scratchpad
- 10:50 M2Check: forbidden modules absent (39 QM modules), all 21 non-internal decls standard axioms (rowS none). Next: review file, write PROGRESS
- adding leftE_step: abstract (II_{d+1}) step (case split Case1/Case2 inside) so that M3 is bookkeeping; validates M2 interface
- 10:51 leftE_step built first try. Re-running acceptance.
- acceptance re-run OK (20 theorems std axioms; rowS none; closure OK; 0 FK warnings; 327 lines). Next: PROGRESS.md M2 section
- 10:53 docstring updated, rebuild OK (329 lines). Writing PROGRESS.md M2 section
- PROGRESS.md M2 section written. Final: verify base-case sign claim in notes numerically/by Lean before reporting
- adding rowE_mutate + cmat_mutate_singleton (M3 base case) to avoid sign pitfalls
- base-case lemmas built; acceptance OK (22 theorems, 342 lines). Updating PROGRESS + file header
- 10:55 DONE. Final file 343 lines, 22 theorems + def rowS; PROGRESS M2 section complete. Nothing committed.
