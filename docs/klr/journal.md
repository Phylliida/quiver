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
- univCodeE spec: eval [m] = pure <$> U m, U m = (ofNat Code m.unpair.1).eval m.unpair.2 (differs from their fixedUniversalEval; need generalized halting lemma). Reading SupportedTM1Thue, FiniteReindex
- inventory of noncomputable/choice points in the seed chain
- choice points: (1) universal code ∃, (2) TM1BinaryAdapter.canonicalCode = Classical.choice, (3) Fintype.equivFin (alphabet, rule set), (4) TM1BinaryAdapter.support / oneTapeSupport noncomputable, (5) Fintype.ofFinite. Checking our Exec/Table+Supports infrastructure for reuse
- Exec/Supports has M₁ = TM2to1.tr PartrecToTM2.tr, S₁L computable (mem_S₁L), Γ₁ = their TapeSymbol, encΓ. Reading TM1BinaryAdapter (Code, support), TM0PostAdapter, PostMachine.system defs
- chain: TM1(Γ₁) → TM1to1 (code B) → TM1to0 → finite restriction → TM0PostAdapter → PostMachine.system. Reading PostMachine.system and TM0PostAdapter defs
- PostMachine rules: per (q,a): halt+4 erase if M q a = none, else 3 move rules; need explicit Q list. Reading FiniteReindex fully
- checking Matiyasevich compression defs computability & how datum is assembled (encodedDatum, bridges)
### Phase B plan (files lean/QuiverMutation/KLR/Explicit/*.lean)
- B1 Code.lean: explicit binary code for Γ₁ (width 11, from Exec.encΓ/decΓ); univCodeE halting undecidable;
  generalized post/oneTape/thue halting lemmas with hypothesis ¬ComputablePred (fun n => (c.eval [n]).Dom).
- B2 Support.lean: computable lists for TM1to1.trSupp, TM1to0.trStmts (binary program), State list (attach),
  alphabet list (dedup), alphaEquiv via List.Nodup.getEquivOfForallMemList, computable Primcodable.
- B3 Rules.lean: explicit rule list of PostMachine.system (finiteMachine) over stateL × Bool, set equality.
- B4 Seed.lean: explicit FiniteFixedTargetSeed (identity rule prepended, mapped by alphaEquiv.symm), undecidable.
- B5 Datum.lean: U₃ := Compression.U₃ F E, V₃, P₀ := fullEncode F E P (embeddingOfBridge + priorityBridge_of_contextual
  contextualReplacement); klrRels := relsOfFP (Host.presentation (encodedF U₃) (encodedE V₃) (eta P₀));
  klrSource := srcQSC2two klrRels; ¬ComputablePred results via encodedDatum + Host.wordProblem_unsolvable.
- B6 lengths: estimate (support ~|S₁|·2^11 states; #eval infeasible).
- reading Mathlib TM1to1 (trSupp, writes, readAux) in our Mathlib
- B1: reading their postInput/post_eval_dom_iff and Exec decΓ lemmas
- B1: writing KLR/Explicit/Code.lean (codeΓ₁, univCodeE undecidable halting, generalized halting/thue lemmas)
- build B1 Code.lean
- B1 fixes round 1
## B1 DONE: KLR/Explicit/Code.lean builds (univ_halting_not_computable, postHalting/oneTapeHalting for any code
   with undecidable halting, toBits/ofBits, explicit 11-bit codeΓ₁ : TM1BinaryAdapter.Code Γ₁).
### Detailed plan for B2–B5 (handoff-quality)
- Key insight: only DATA must be choice-free: universal code (univCodeE ✓), binary code (codeΓ₁ ✓), the rule LIST,
  and the alphabet equivalence e : Alphabet ≃ Fin n. Primcodable instances inside undecidability PROOFS may stay
  noncomputable (their FixedMachine instances), since they only appear in Props.
- B2 (Explicit/Support.lean): writesL (list of TM1to1.writes), trSuppL, stmts list for program codeΓ₁ M₁ via
  Exec.stmts₁L, supportL : List (TM1to0.Λ' (program codeΓ₁ M₁)) with mem ↔ TM1BinaryAdapter.support; Γ₁ list
  (List.range 1250).map decΓ; DecidableEq for TM1.Stmt Bool _ (Option Γ') (copy Exec.decEqTM1Stmt) and TM1to1.Λ';
  stateL := supportL.dedup.pmap Subtype.mk; symL (4 + 2|stateL|), nodup, complete;
  alphaEquiv := List.Nodup.getEquivOfForallMemList.
- B3 (Explicit/Rules.lean): finiteMachineC (computable liftState via list membership) = their finiteMachine
  (funext), postMachineC := TM0PostAdapter.machine finiteMachineC; rulesL over phases × Bool (5 halting rules or
  3 move rules), mem ↔ PostMachine.Rule; set equality with PostMachine.system (their postMachine).
- B4 (Explicit/Seed.lean): rulesL' := ([],[]) :: rulesL; F i, E i := mapWord alphaEquiv.symm; P := mapWord _ target;
  undecidable via start_computable + thue_iff_eval_dom + oneTapeHalting_not_computable univCodeE + insert_identity_iff
  + alphabetEmbedding.target_undecidable.
- B5 (Explicit/Datum.lean): U₃ := Compression.U₃ F E, V₃ := Compression.V₃ F E, P₀ := Compression.fullEncode F E P
  (embeddingOfBridge F E (priorityBridge_of_contextual contextualReplacement F E)); datum := encodedDatum ...;
  klrRels := relsOfFP (Host.presentation (encodedF U₃) (encodedE V₃) (eta P₀)) (computable def);
  klr_isTrivial_undecidable_explicit, klrSource := srcQSC2two klrRels : Mat 244 (via NSC2_twoGen), undecidable.
- B2: writing KLR/Explicit/Support.lean
- build B2 Support.lean first try
- B2 fixes: generic supportLG (avoid unfolding), own StateE subtype (computable), instOT reducible
- B2 fix round 2 (manual mem proof; maxRecDepth probe)
- debugging stateL whnf timeout in scratch-KLR/DebugB2.lean
- diagnosis: concrete univCodeE/abbrevs make elaborator unfold huge terms (max recursion). Redesign: all of B2–B4 generic in Γ Λ σ B M S (c abstract), instantiate only at the end.
- rewrote Support.lean generically
- B2 builds (generic stateLG/symLG/alphaEquivG). Writing B3 Rules.lean (generic rule list + computable finite machine)
- B3: reading PostMachineThue / TM0PostAdapter / FiniteRestriction / SupportedTM1Thue / FiniteReindex defs
- B3: writing KLR/Explicit/Rules.lean (generic rulesAt/rulesOf/mem_rulesOf, liftStateC, finiteMachineC_eq, postMachineC_eq)
- build B3 Rules.lean
- B3 fix: stateInhabitedC computable, rule proof w/o simp
- B4: writing KLR/Explicit/Seed.lean (generic seed FG/EG/PG + undecidability + generic datum relsG)
- build B4 Seed.lean
- B4 generic Seed.lean builds. B5: writing KLR/Explicit/Datum.lean (concrete instantiation)
- build B5 Datum.lean
- B5 fix: computable S₁F := S₁L.toFinset (oneTapeSupport is noncomputable data arg); namespaces
- B5 Datum.lean BUILDS (klrRels, klrRels_undecidable, klrSource : Mat 244, klrSource_undecidable). Next: axioms check scratch-KLR/AxiomsB.lean
- axioms standard for klrRels/klrSource(+_undecidable). B6: size evaluation in scratch-KLR/SizesB.lean (S₁L, trSuppL, supportLG lengths)
- #eval: |S₁L| = 16586 (TM1 labels list), |G₁L| = 1250, |trSuppL| = 7,611,586 binary labels (pre-dedup), 1m42s. Next: read Compression defs for |U₃| formula
- B6 analysis so far: |leftLong| = 5(n+5)·t, |rightLong| = 6(n+5)·t (their leftLong_length; sideBound = 4 for Post
  rules so p = 5, q = 6), t = 2^⌈log₂(r+n+1)⌉, n = 4 + 2|S₀|, r = 1 + 12|S₀| + 4h (h = halting state-letter pairs).
  U₃ = rho₂(leftLong) with a↦1, b↦10. Relator 6 = 106 + |pos η U₃| + |pos η V₃|, pos η: 0↦32, 1↦47 host letters.
  ⇒ quadratic in |S₀| (binary TM0 states). Pre-dedup supportLG is exponential (nested read trees) ⇒ #eval infeasible.
  Next: #eval constructor classification of the 83,200 source TM1 statement positions (scratch-KLR/SizesB2.lean).
- #eval: 83,200 source TM1 stmt positions = move 18392, write 6076, load 5136, branch 18505, goto 35090, halt 1. encΓ∘decΓ = id on 0..1249. Estimating |S₀| ~ 10^8–10^9.
- exact: relator6 = 106 + (869n+3289)·t (n alphabet, t = 2^clog2(n+r+1)); writing sampled read-tree count scratch-KLR/SizesB3.lean to estimate |S₀|
## B1–B5 DONE (all build; standard axioms). Files under lean/QuiverMutation/KLR/Explicit/:
- Code.lean (B1), Support.lean (B2, generic lists/decEq/alphabet equiv), Rules.lean (B3, Post rule list,
  computable liftState/finiteMachine/postMachine), Seed.lean (B4, generic seed FG/EG/PG, compression U₃G/V₃G/P₀G,
  relsG, relsG_undecidable), Datum.lean (B5: S₁F, klrRels, klrRels_length, klrRels_undecidable, NSC2_klr,
  klrSource : Mat 244, klrSource_undecidable).
- AxiomsB.lean: klrRels, klrSource, klrRels_undecidable, klrSource_undecidable: [propext, Classical.choice, Quot.sound];
  data defs compile (no `noncomputable`); choice only inside proofs.
- Lesson: instantiate concrete univCodeE only at the very end (generic statements otherwise blow up the
  elaborator: max recursion); oneTapeSupport is noncomputable data, replaced by S₁L.toFinset.
- B6 running: scratch-KLR/SizesB3.lean (sampled distinct read-tree node counts, every 400th source stmt).
- DebugB2.lean retired to scratch-KLR/old/.
### B6 size formulas (from their definitions; unreduced host-word lengths)
- n = |symLG| = 4 + 2|S₀| (S₀ = binary TM0 states = 5·(1 + #distinct binary stmts)); r = 1 + 12|S₀| + 4h.
- t = 2^⌈log₂(n + r + 1)⌉; rows: p = 5, q = 6 letters (sideBound 4), each letter n+5 bits with 3 a's (rho₁Letter).
- U₃: #1 = 5(n+5)t, #0 = 5(n+2)t; V₃: #1 = 6(n+5)t, #0 = 6(n+2)t (rho₂: a↦1, b↦10).
- pos∘η: 0 ↦ 32, 1 ↦ 47 host letters (s₂ = y⁻¹S⁻¹y has 15 letters).
- relator i ∈ {1,2,3} (paper's 4–6) = 10 + 32i + |pos η Fᵢ| + |pos η Eᵢ| (checks: i=1 gives 343).
- ⇒ long relator = 106 + (395n+1495)t + (474n+1794)t = 106 + (869n + 3289)·t.
- relator 8 ≈ 2·|pos η P₀| + O(1) ≈ 1264·n (P₀ ≈ rho₂ of 8 rho₁-letters + u e's).
- write labels: per source write node 2504 write + 1255 move-right + 11 move-left = 3770 binary stmts (exact suffix count).
- SizesB3 (k=400) killed after 26 min (too slow in interpreter); rerun with tiny per-kind samples SizesB4.lean
- SizesB4 (6m30s): distinct binary stmts of one source node's read tree (sampled): branch 33,93,65,65,65,203;
  load 33,199,33,333,145,33; goto 33×6; write 5009,5661,5661 (leaf stmts themselves not counted: +classes).
  ⇒ #binary stmts ≈ goto 1.2M + branch 1.6M + load 0.7M + write ~39.5M + moves 0.2M + write labels 22.9M ≈ 6.6e7
  (positions, no cross-node dedup; range 3e7–7e7). |S₀| ≈ 3.3e8, n ≈ 6.6e8, r ≈ 4e9, t = 2^33.
  long relator ≈ 106 + (869n+3289)t ≈ 4.9e21 (range ~5e20–5e21); relator 8 ≈ 1264n ≈ 8e11; others 7,77,12,343,343,8,30.
## MILESTONE B DONE (2026-11-30). No lakefile change needed (globs .andSubmodules picks up KLR/Explicit/*).
No sorry/axiom/native_decide in KLR/Explicit, KLR/Bridge.lean, Tang/ComputabilitySC2.lean. Nothing committed.
Scratch: scratch-KLR/AxiomsB.lean, SizesB.lean, SizesB2.lean, SizesB3.lean (too slow, killed), SizesB4.lean/.out.
