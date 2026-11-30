# E3 journal

- 2026-11-29: start E3 (UnivCode). Reading WordProblem/Universal.lean for U and univCode_eval.
- U is noncomputable def in WordProblem.Universal: fun m => (Denumerable.ofNat Nat.Partrec.Code m.unpair.1).eval m.unpair.2; univCode_eval (m) : univCode.eval [m] = pure <$> U m. UnivCode must NOT import Universal.lean (E6 makes Universal import UnivCode) -> define identical Exec.U, defeq. Design: body = caseN [evalB, retB] zero'; head-only pushes (compileH/pushOp) to save nodes; divmod4C loop for decode. Writing UnivCode.lean draft.
- Draft defs written (no simulation proof yet). Compiling + measuring csize univCodeE.
- Draft compiles. Building target + measuring sizes.
- First measurement: csize univCodeE = 1450 (body 1354: evalB 606, retB 743; 4 pairC copies in ret mode). Optimizing: eval layout 0::n::enc c::serK (so every pair-producing ret branch puts the pair at index 2) + shared POST pair step (sel flag) -> pair copies 4 -> 2.
- 1298 with shared post. Next: post as a fix loop (selector = number of pending pairings, RPN operand stack) -> single pairC copy in the whole body.
- 1199 nodes with post loop (one pairC in body; unpairC x2 in eval mode + 1 in init). Considered double-unpair loop: ~no saving, skipped. Now writing simulation proofs.
- body_step / body_halt proved (all 17 cases by simp). Adding fix loop, init, U, univCodeE_eval.
- univCodeE_eval proved. lake build + axioms + csize + E6 swap check (scratch-E3/Swap.lean).
- Build OK, axioms standard, csize univCodeE = 1199, E6 swap example typechecks (defeq U). Polishing header + rfl size check.

## E3 result (2026-11-29)

File `lean/QuiverMutation/Exec/UnivCode.lean` (namespace `Exec`, 432 lines; imports TPLib + PCMachine only).
`lake build QuiverMutation.Exec.UnivCode` OK, no warnings. `#print axioms Exec.univCodeE_eval`:
[propext, Classical.choice, Quot.sound]. `csize univCodeE = 1199` (rfl-checked; blueprint estimate 2,000-6,000).
Size history: 1450 (naive, 4 pairC) -> 1298 (shared post) -> 1199 (post as pairing loop, 1 pairC).
scratch-E3/Swap.lean: `example (m) : Exec.univCodeE.eval [m] = pure <$> WordProblem.Universal.U m := Exec.univCodeE_eval m`
typechecks (defeq of U), with Universal.lean imported.

Deviations: eval-mode layout is 0 :: n :: enc c :: serK k (input before code) so that all pair-producing ret
branches put the pair at index 2 (shared post loop); init [m] = [0, m.unpair.2, m.unpair.1]; no `final` code
(fix already returns [x]); decoder is a code pipeline (caseNs on tags 0..3, then divmod4C + unpairC,
register-preserving) rather than an E-term with letD/letU (smaller); pushes use head-only compilation
(`compileH`/`pushOp`, new in this file, since TPLib is frozen) instead of TPLib's `stackOp`.
`Exec.U` is a copy of `WordProblem.Universal.U` (UnivCode must not import Universal.lean: E6 makes Universal
import UnivCode).
