# E4 journal

- 2026-11-29: start E4 (Supports). Reading WordProblem/Universal.lean.
- Read Universal.lean. Now Mathlib defs: codeSupp, TM2to1.trSupp, TM1.stmts, TM1to0.trStmts, DecidableEq instances.
- Read Mathlib TM2to1/TM1/TM1to0/PartrecToTM2 support defs. Checking scratch-E/Size2,Size5 probes for list versions.
- Plan: generic UΛ c (type synonym w/ Inhabited := trNormal c halt), M₂ c, M₁ c, M₀ c; list supports via list twins of trStmts₁/codeSupp'/contSupp (5 explicit read branches), TM2to1.trStmts₁, TM1.stmts₁; Fintype K' under a distinct instance name (avoid clash with Universal's deriving). First: scratch size test of S₀L univCodeE.
- No-dedup lists inflate ~4.7x vs codeSupp (addC 293 vs 63, pairC 2182 vs 464) -> nQ x4.7 -> tangN x~500. Need cheap dedup at S2 level. Measuring univCodeE counts and dedup cost.
- List.dedup on univCodeE TM2 labels: 16817 -> 4352 in ~46 s interpreted. Decision: S₂L := (codeSuppL c halt).dedup (5x smaller nQ, Λ' comparisons only; no TM1.Stmt comparisons anywhere in the size path). Writing Supports.lean.
- Supports.lean draft written. Compiling.
- Errors: reorderings (tauto), dedup lemma, codegen lacks TM2.Stmt.rec/TM1.Stmt.rec -> use compile_inductive% for both; DecidableEq Γ₁ instance needed (Γ' is a def).
- Compiles. lake build + eval tests (scratch-E4/Eval.lean).
- Small tests OK (S₂L addC = 63 = codeSupp card; S₀L Code.id = 171, addC = 6241). DecidableEq on Λ₀ works but is very slow (20 idxOf on 171-list ~3.5 min) -> E5 note. Now timing #eval (S₀L univCodeE).length.
- (S₀L univCodeE).length = 416006 (S₂L 4352, S₁L 16586, TM1 stmts 83200); one #eval ~45 s (dedup dominates).

## E4 result (2026-11-29)

File `lean/QuiverMutation/Exec/Supports.lean` (namespace `Exec`, imports Mathlib only). Build OK, no warnings.
Axioms of mem_S₀L, M₀_supportsL, mem_S₁L, mem_stmtsL: [propext, Classical.choice, Quot.sound].
Deviations: S₂L is deduplicated (List.dedup on Λ', ~45 s for univCodeE, 5x smaller nQ); Fintype K' is a named
instance `Exec.fintypeK'` (no `deriving`, to avoid a name clash with Universal.lean until E6 deletes its line);
`compile_inductive%` for TM2.Stmt and TM1.Stmt (needed for computable structural DecidableEq).
E5 notes: DecidableEq (Λ₀ c) is computable but very slow (Code.id: 20 idxOf on a 171-list took ~3.5 min), so
evaluating δℕ via idxOf is infeasible interpreted; only nQ = (S₀L c).length is cheap.
