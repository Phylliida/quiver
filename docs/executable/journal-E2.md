# E2 journal

- 2026-11-29: start E2 (PCMachine). Reading Mathlib PartrecCode.lean (Code, eval, encodeCode).
- Design: machine over Nat.Partrec.Code (encode in E3); prec frame stores countdown d (exit test = zero test), rfind frame stores s=j+m (no addition), rfind' eval step passes n itself (pair a m = n). Proof plan: denotation Cfg.den invariant under step (soundness) + code_ok/cont_ok by induction (completeness), no fixInduction needed. Writing lean/QuiverMutation/Exec/PCMachine.lean draft.
- Draft written; compiling with lake env lean for errors.
- Errors: simp normal form is Part.bind (need Part.bind_assoc etc.), precFwd rw, PFun pure. Checking Part lemma names.
- PCMachine compiles clean. Running lake build + #print axioms (scratch-E2/Axioms.lean).

## E2 result (2026-11-29)

File `lean/QuiverMutation/Exec/PCMachine.lean` (namespace `Exec.PC`, 445 lines, imports only Mathlib).
`lake build QuiverMutation.Exec.PCMachine` OK, no warnings. `#print axioms` of eval_step_eval, eval_step_eval_halt,
eval_step_eq_den, eval_step_ret: [propext, Classical.choice, Quot.sound]. `step` is computable (#eval sanity check).

Statements: eval_step_eval : StateTransition.eval step (.eval c n k) = Cfg.halt <$> (c.eval n >>= k.eval);
eval_step_eval_halt : StateTransition.eval step (.eval c n .halt) = Cfg.halt <$> c.eval n (no universe issue: Cfg : Type).
General: eval_step_eq_den s : StateTransition.eval step s = s.den.

Deviations: prec frame stores the remaining count d (not top t): exit test is a zero test and all states are meaningful
(with `y = t`, states y > t would loop and Den-invariance would fail). rfind frame stores s = j + m (no addition).
eval (rfind' cf) n k ↦ eval cf n (rfind cf a m k) (pair a m = n, no pairing). Blueprint statement written without
`Cfg.halt <$>` is a type mismatch (Part Cfg vs Part ℕ); stated with `Cfg.halt <$>` as in Config.lean.
Proof method differs from Config.lean (no fixInduction): denotation invariance (soundness) + induction on codes /
continuations with witness-driven loop lemmas (completeness).

Notes for E3: see report (ser layout with serK halt = [], tags; per-step arithmetic; fix_eval_machine).
