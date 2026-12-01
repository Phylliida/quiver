# KLR port journal

## 2026-11-30T16:47:38-08:00 Phase A start
- Plan: copy GroupUndecidability/** -> lean/QuiverMutation/KLR/** (imports GroupUndecidability.X -> QuiverMutation.KLR.X,
  root GroupUndecidability.lean -> KLR/Main.lean), headers with source + MIT notice, set_option autoImplicit true per file.
- Checking clashes (namespace Undecidability, QuiverMutation/KLR existence).
- no clashes found (all under namespace Undecidability). Copying files with python (headers, import rewrite, autoImplicit)
- copied 89 files + LICENSE. Locating exists_threeNineHost; first targeted build of its module
- building QuiverMutation.KLR.Host.Existence (first pass, background, log to scratch)
- build1: 2 failing modules (FixedTuringMachine:187 div2, HNNModel:72). Inspecting
- fixes: FixedTuringMachine div2 (rw Nat.div2_val; omega); HNNModel cyclicFour_generator (try rfl). Rebuild
- build2: only Sparsity.lean fails (220, 239 rewrite). Inspecting
- fix Sparsity: beta_reduce at hlength (x2). Rebuild
- Host.Existence builds. Now building full QuiverMutation.KLR.Main (incl. AdianRabin)
- build4: LeftNormalForm (MillerTancer) 180, 204 fail. Inspecting
- fix LeftNormalForm (MT): zpow rw; try rw. Rebuild Main
- full KLR library (89 modules) BUILDS after 6 fixes in 4 files. Axiom check (scratch-KLR/AxiomsA1.lean) + sorry grep
## A1 DONE (2026-11-30)
- 89 files in lean/QuiverMutation/KLR (+ LICENSE); root module QuiverMutation.KLR.Main; all build (`lake build QuiverMutation.KLR.Main`, 1307 jobs).
- Edits (version drift), 6 in 4 files:
  * Machine/FixedTuringMachine.lean: `(n+1).div2 < n+1` via `rw [Nat.div2_val]; omega` (old `Nat.div_lt_self` didn't unify with div2).
  * Borisov/Model/HNNModel.lean `cyclicFour_generator`: `try rfl` after simp (residual `x = x` with differing instances).
  * Borisov/Mod5/Sparsity.lean (×2): `beta_reduce at hlength` (congrArg with lambda not beta-reduced in our Lean).
  * AdianRabin/MillerTancer/LeftNormalForm.lean: `rw [zpow_neg, zpow_two, mul_inv_rev]`; `try rw`/`try simp only` (simp only already rewrote).
  * every file: header (source URL, commit, path, MIT © 2026 Qiuyu Ren) + `set_option autoImplicit true`; imports renamed GroupUndecidability.* → QuiverMutation.KLR.*.
- Axioms (scratch-KLR/AxiomsA1.lean): all three headline theorems, Host.wordProblem_unsolvable, Thue.exists_standingDatum: [propext, Classical.choice, Quot.sound].

## A2 start
- Reading Tang/Computability.lean, ComputabilityS.lean, MainS.lean to model SC2 computability
- writing Tang/ComputabilitySC2.lean (primrec u ↦ quiverOfSC2 ρ rels (YTP ρ rels u)); checking needed names
- build Tang.ComputabilitySC2 first try
- fix: mul_add before ih
- ComputabilitySC2 builds. Writing KLR/Bridge.lean
- KLR/Bridge builds first try. Axiom check A2
## A2 DONE
- New Tang/ComputabilitySC2.lean (primrec_quiverOfSC2_YTP, any letter rep), new KLR/Bridge.lean:
  wordProblem_iff_isTrivial, klr_isTrivial_undecidable, tgtQSC2two_computable, undecidable_quiver_of_rels,
  klr_undecidable_quiver : ∃ B₀ : Mat 244, IsSkew B₀ ∧ ¬ ComputablePred (MutEquiv B₀ ·). Axioms standard (scratch-KLR/AxiomsA2.lean).

## Phase B start
- Reading their machine pipeline (FixedTuringMachine rest, SupportedTM1Thue, TM1BinaryAdapter, FiniteReindex) to locate choice/noncomputability
