# E1 journal

- 2026-11-29: start. Reading BLUEPRINT-E.md.
- Read blueprint. Now locating Mathlib Config.lean (ToPartrec).
- Read Config.lean Code section. Design: custom iter combinator (fix loop), cmpLoop for sub/le/eq, unpair walk loop. Checking scratch-E size probes for csize convention.
- Writing scratch-E1/T1.lean: fix_stop/fix_cont, iter, add/cmp loops (test with lake env lean).
- Compiling T1.lean.
- T1 OK (add 12, sub 28, le 28, eq 32). Writing T2: mul, divmod2, sqrt, pair, unpair.
- Compiling T2 (mul/divmod2/sqrt).
- T2 OK (mul 41, divmod2 36, div2 38, bodd 44, sqrt 38). Writing T3: pair, unpair.
- T3 OK (rsub 26, pair 99, unpair 92; unpairC register-preserving). Writing T4: Mathlib prec/rfind lemmas + fix machine lemma.
- prec_eval OK. Now rfind + generic fix/state-machine lemma; checking StateTransition namespace.
- T4 OK: prec_eval, rfind_eval_of, rfind_eval, fix_eval_machine (generic fix/StateTransition link for E3). Now assembling full TPLib.lean with E, compile, stackOp, caseN.
- Writing lean/QuiverMutation/Exec/TPLib.lean (full assembly).
- First full build of Exec.TPLib (lake build target).
- Build OK first try. Running #print axioms + csize evals in scratch-E1/Axioms.lean.
- Axioms OK (propext, Classical.choice, Quot.sound only). pair(fst x)(snd x) compiles to 311 nodes (unpair duplicated) -> adding sharing constructs E.let1/letU/letD (extension, cheap).
- let1/letU/letD added, build OK. Measuring sample sizes for E3 notes.
- Adding unpairC [n] corollary; final rebuild + line count.
- Doc wording fix + final lake build.

## E1 result (2026-11-29)

File: `lean/QuiverMutation/Exec/TPLib.lean` (namespace `Exec`, ~760 lines). `lake build QuiverMutation.Exec.TPLib`
succeeds with no warnings. No sorry/axiom/native_decide. `#print axioms` (scratch-E1/Axioms.lean) on compile_eval,
stackOp_eval, pairC/unpairC/sqrtC_eval, prec_eval, rfind_eval(_of), fix_eval_machine, caseN_eval and all arithmetic
eval lemmas: [propext, Classical.choice, Quot.sound].

Sizes (csize; checked by `rfl` in the file): addC 12, cmpLoop 18, subC 28, rsubC 26, leC 28, eqC 32, maLoop 25,
mulC 41, divmod2C 36, div2C 38, boddC 44, sqrtC 38, pairC 99, unpairC 92.
Samples: E.compile (pair (fst x) (snd x)) = 311; with letU = 222; decoder chain letD/letD/letU = 214.

Deviations from the blueprint (none weakens a statement):
- Arithmetic is built from counted `fix` loops (`iter s`, 11 + |s| nodes), not Mathlib's prec/rfind (62-node overhead).
  Standalone prec/rfind lemmas are still provided (prec_eval, rfind_eval, rfind_eval_of).
- sqrtC is a counting loop (state [2s-r, s, 2s]), not an rfind; unpairC does not use sqrt: it walks the Nat.pair order
  (shell phases), state p :: c :: a :: b :: v. pairC = (x,y) case split + multiply-accumulate loop.
- unpairC and divmod2C are register-preserving: (n :: v) ↦ (a :: b :: v); unpairC_eval_single gives [n] ↦ [a, b].
- leC/eqC return 1 for true, 0 for false (so `ifz (eq a b) t f` = if a ≠ b then t else f).
- E.eval has signature E → List ℕ → ℕ (the blueprint text says List ℕ → E → ℕ but its formulas use e.eval env).
  var i reads env.getD i 0.
- Extensions: E.sqrt, E.le, E.eq, sharing binders E.let1/letU/letD, `caseN` dispatch, `tails`,
  `fix_eval_machine` (fix body ≈ StateTransition.eval step, both halting and divergence), `iter_eval(_seq)`.

Notes for E3:
- Use `fix_eval_machine enc out step h_halt h_step` for the main loop: it gives
  (fix body).eval (enc s) = (StateTransition.eval step s).map out (Part.map, not <$>, because of universes).
- `Code.fix_eval` is a Mathlib simp lemma that unfolds `fix` into PFun.fix: pass `-fix_eval` to simp when rewriting with
  fix lemmas / loop eval lemmas.
- Avoid duplicating unpairC/divmod2C: use letU/letD (or `comp unpairC (stackOp 0 [.var i])` to push both halves).
- `caseN cs d (i :: v) = (cs.getD i d) v` for tag dispatch (the head is consumed).
- stackOp d es with es = [] is `tails d` (size 3 for d = 0, 2d-1 otherwise); each pushed E is compiled separately.
