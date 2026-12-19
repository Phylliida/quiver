import QuiverMutation.Paper.TimeFast.Step6

/-!
# Index of Paper/TimeFast — Remark 8.4, last claim (fast multiplication) — agent PAPH

Paper: "Recognizing mutation-acyclic quivers in polynomial time" (draft 4), Remark 8.4 (`rem:cost`), last sentence:
"Fast integer multiplication lowers the bound for the algorithm as stated to `Õ(n²³λ³)`."
Cost model: PAPG's costed Algorithm 5.2 (`Paper/TimeD/`) with every multiplication and division charged by
`fastBill a b = (a + b)(⌊log₂(a + b)⌋ + 1)` (Harvey–van der Hoeven, Ann. of Math. 193 (2021)) instead of the
schoolbook `mulBill a b = a b`. `Õ(X)` means `C · X · (⌊log₂(nλ)⌋ + 1)^k` with explicit `C`, `k` (here `k = 1`).
Phase 1 (descent and step 6) below; Phase 2 (all of Algorithm 8.1, leaf runs) PENDING on PAPF's `Paper/Time/`.
-/

open QuiverMutation.Paper

-- the bill: definition, monotone (so PAPG's general lemma `descentG_cost_le` applies), comparison with schoolbook
#check @fastBill
#check @monoBill_fastBill
#check @fastBill_le_mulBill
-- one run of Algorithm 5.2: what the general lemma gives (`Y = s + 1 + 50n⁴Z²`), and the closed form
-- `900000 n⁹Z³(⌊log₂(nZ)⌋+1) + 1700 n⁵Z(s+1)(⌊log₂(s+1)⌋+1)` (`Z = bl(h̄)`, `s = bl(ū)`), on every input
#check @descentFast_cost_Y
#check @fastDescentBound
#check @descentFast_cost
-- step 6 for one row with any bill (descent, then the check on `V = WᵀUW` read off the contacts)
#check @descentVCB
#check @runCheckCB
#check @runCheckCB_mulBill
#check @descentVCB_val
#check @runCheckCB_val
#check @runCheckFast_cost
-- step 6 for the `n + 1` trial rows: `(n+1)(fastDescentBound + checkBound)`; with `Z ≤ 29n⁴λ`, `s ≤ λ`:
-- `≤ 5·10¹¹ n²² λ³ (⌊log₂(nλ)⌋ + 1)`
#check @step6Fast_cost
#check @step6Fast_lam
