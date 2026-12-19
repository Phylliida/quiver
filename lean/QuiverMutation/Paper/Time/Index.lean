import QuiverMutation.Paper.Time.Thm83
import QuiverMutation.Paper.Time.CapCost

/-!
# Index of Paper/Time — Theorem 8.3 (bit operations of Algorithm 8.1), the bit bound of Theorem 1.1, and the
capped variant of Remark 8.4 — PAPF, PAPF2

Paper: "Recognizing mutation-acyclic quivers in polynomial time", §8.3 (`thm:time`, `rem:cost`). Cost model: the
`Costed` monad (`DecideCost.lean`); every multiplication/division is charged through one monotone bill `mb`
(`MonoBill`), schoolbook `mulBill a b = a·b` for Theorem 8.3; additions/comparisons cost their bit lengths
(`Paper/Time/Bill.lean`, PAPG's `Paper/TimeD/Defs.lean`). `λ = lam n β = size (n(β + 2))`.
Axiom check: `Paper/Time/CheckAxioms.lean`.
-/

open QuiverMutation.Paper

/-! ### The costed algorithm and its correctness (every bill) -/
#check @runCB
#check @algCB
#check @componentsCB
#check @algMainCB
#check @algMainC
#check @algC
#check @runV_sound
#check @runV_complete
#check @algV_iff
#check @algMainV_iff
#check @runCB_val
#check @algMainCB_val
#check @algMainC_val
#check @algC_val
#check @algC_eq_alg81

/-! ### Coefficient and size bounds used by the cost proof -/
#check @abs_fList_le
#check @Subres.subres_bound
#check @LPoly.pprs_chain_bound
#check @trial_natAbs_le
#check @lam
#check @size_beta_le_lam
#check @Zrow_le
#check @Z63_le

/-! ### Costs for every monotone bill (steps 1–5, step 2 and the leaf driver, the component split) -/
#check @sturmSeqC_cost
#check @rootLoC_cost
#check @ndBill
#check @runCB_cost
#check @abs_le_two_of_psd
#check @betaB_leaf
#check @algCB_cost
#check @algCB_cost_indef
#check @componentsCB_cost
#check @ndBill_mono_bill
#check @psdBill_mono_bill

/-! ### Theorem 8.3 (schoolbook bill) -/
-- steps other than the descents: `O(n¹⁵λ³)` per run
#check @ndBill_le
-- one row of step 6 (descent `O(n⁹Z⁴) = O(n²⁵λ⁴)` and the check `O(n¹⁴λ²)`)
#check @rowBound_le
#check @checkPart_le
#check @runC_cost
#check @runC_cost_le
-- step 2: test `O(n⁵λ²)`; leaf quivers `β = 3`, `λ' ≤ λ + 2`
#check @psdBill_le
#check @lam_leaf_le
-- a connected input: `O(n²⁶λ⁴)` when `S` is indefinite, `O(n²⁷λ⁴)` in general
#check @algC_cost_indef
#check @algC_cost
-- every input (components): `O(n²⁷λ⁴)`, hence `O(N^{17.5})`
#check @algMainC_cost
#check @inputBits
#check @algMainC_cost_N
#check @thm_8_3
-- Theorem 1.1 with its bit bound
#check @thm_1_1_time

/-! ### Remark 8.4: the capped variant (abandoning runs whose numbers exceed `2^{2Z}`) -/
#check @betaB_companionAt
#check @capK
#check @rowCapC
#check @rowCapC_sound
#check @rowCapC_of_cap
#check @rowCapC_cost
#check @runCap_complete
#check @algCapC
#check @rem_8_4_capped
#check @capRowBound_le
#check @runCap_cost_le
#check @algCapConn_cost_indef
#check @algCapConn_cost
#check @algCapC_cost
#check @rem_8_4_capped_time
