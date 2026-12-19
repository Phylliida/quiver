import QuiverMutation.Paper.TimeFast.FastAlg

/-!
# Index of Paper/TimeFast — Remark 8.4, last claim (fast multiplication) — agent PAPH

Paper: "Recognizing mutation-acyclic quivers in polynomial time" (draft 4), Remark 8.4 (`rem:cost`), last sentence:
"Fast integer multiplication lowers the bound for the algorithm as stated to `Õ(n²³λ³)`."
Cost model: PAPG's costed Algorithm 5.2 (`Paper/TimeD/`) with every multiplication and division charged by
`fastBill a b = (a + b)(⌊log₂(a + b)⌋ + 1)` (Harvey–van der Hoeven, Ann. of Math. 193 (2021)) instead of the
schoolbook `mulBill a b = a b`. `Õ(X)` means `C · X · (⌊log₂(nλ)⌋ + 1)^k` with explicit `C`, `k` (here `k = 1`),
`λ = lam n β = size (n(β + 2))`. The whole algorithm is PAPF's `algMainCB fastBill` (`Paper/Time/`).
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
-- steps 1–5 and step 2's test: transfer of PAPF's schoolbook bills, `X(fastBill) ≤ φ(X(mulBill))`,
-- `φ(t) = 2t(⌊log₂ t⌋ + 2)`; hence `ndBill fastBill ≤ 2.32·10¹⁴ n¹⁵λ³G`, `psdBill fastBill ≤ 12544 n⁵λ²G`
-- (`G = ⌊log₂(nλ)⌋ + 1`)
#check @phiB
#check @tr_fastBill
#check @tr_ndBill
#check @tr_psdBill
#check @ndFast_le
#check @psdFast_le
-- one row of step 6 (rows of `Zrow ≤ 29n⁴λ` bits): `≤ 2.472·10¹¹ n²¹λ³G`
#check @rowF
#check @rowF_le
#check @runCheckFast_cost_le
-- a run `≤ 2.33·10¹⁴ n²²λ³G`; Algorithm 8.1 on a connected quiver: `S` indefinite `≤ 2.34·10¹⁴ n²²λ³G`,
-- every connected quiver (leaf runs of step 2) `≤ 2.4·10²² n²³λ³G`; every quiver `≤ 2.5·10²² n²³λ³G`
#check @runF_cost
#check @runF_cost_le
#check @algF_cost_indef
#check @algF_cost
#check @algMainF_cost
-- Remark 8.4, last claim: `Õ(n²³λ³)` (and `Õ(n²²λ³)` for connected input with `S` indefinite)
#check @rem_8_4_fast
