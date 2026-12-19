import QuiverMutation.Paper.TimeD.Step6
import QuiverMutation.Paper.TimeD.Eval

/-!
# Index of Paper/TimeD — Theorem 8.3, step 6 (bit cost of Algorithm 5.2) and Remark 8.4 (good run, cap) — PAPG

Paper: "Recognizing mutation-acyclic quivers in polynomial time" (draft 4), proof of Theorem 8.3 (`thm:time`),
paragraph *Step 6*, and Remark 8.4 (`rem:cost`). Cost model: the `Costed` monad (`DecideCost.lean`), schoolbook
arithmetic; the charging rules are stated in the docstring of `Paper/TimeD/Defs.lean`. Every multiplication and
division of the descent is charged through one bill `mb` (`mulBill a b = a · b` for Theorem 8.3); the general
lemma `descentG_cost_le` holds for every monotone bill (`MonoBill`).
-/

open QuiverMutation.Paper

-- the costed algorithm: Algorithm 5.2 on the kept state (vectors, heights, contact matrix); fuel never exhausted
#check @mulBill
#check @descentG
#check @descentC
#check @descentVC
#check @descentCapC
#check @descentCB
#check @descentCapCB
-- Definition 5.1 (the crossing), step 2 and one move compute those of the relation `Step`
#check @crossC_val
#check @pickPair_none
#check @pickPair_chosen
#check @moveC_rel
-- the run: simulation, fuel `Ω + 1` rounds of at most `n` moves never exhausted (Theorem 5.8)
#check @sweepC_sim
#check @loopC_sim
#check @descentG_sim
-- values
#check @descentC_val
#check @descentVC_val
#check @descentCapC_sound
#check @descentCapC_val
-- costs: one crossing, one move, a round; the general lemma (vectors and contacts of `≤ K` bits)
#check @cost_crossUVC_le
#check @cost_moveC_le
#check @cost_sweepC_le
#check @cost_loopC_le
#check @descentG_cost_le
-- Theorem 8.3, step 6: one descent costs `≤ 70000 n⁹Z⁴ + 1700 n⁵Z²(s+1)` (`Z = bl(h̄)`, `s = bl(ū)`)
#check @descentC_cost
-- Remark 8.4: the abandoning variant, on every input `≤ 700 n⁵(Z + bl(K₀) + bl(n) + 3)³ + 6n²(s+1)`
#check @descentCapC_cost
-- Algorithm 8.1 step 6: the check on `V` (shortcut `|V_ij| ≥ 3`, otherwise elimination), value and cost
#check @checkC
#check @checkC_val
#check @checkC_val_output
#check @checkC_cost
-- Remark 8.4: the good run costs `≤ 17000 n⁵ Z³` (`Z = Z63 n β`), and the cap `2^{2Z}` does not abandon it
#check @rem_8_4_cost
-- step 6 for one trial row: descent, then check
#check @runCheckC
#check @runCheckC_val
#check @runCheckC_cost
