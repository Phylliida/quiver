import QuiverMutation.SimpleDesc.PhaseLinCall
import QuiverMutation.SimpleDesc.PhaseLinTotal

/-!
# LPB: axiom check (`LPB-PROOF.md`, Theorem LPB and Corollary LPB-L)

Headlines:
* `descendPh_phases_le` (**Theorem LPB**): for `Valid U h₀ P`, `U` with unit diagonal, `|h₀ j| < 2^Z`, `1 ≤ Z`,
  inner fuels `FuelOK F n` and `96 n² < F.corr` (any `F.phases`, any outer fuel):
  `descendPhCnt F U h₀ fuel ≤ 2^25 · n³ · Z`.
* `descendPhL_valid` (**Corollary LPB-L**, valid inputs): `descendPhL F U h₀ fuel (2^25 n³ Z) = descendPh F U h₀ fuel`;
  `descendPhL_cnt_le` (every input): the limited run evaluates `Ctx.phase` at most `N` times.

Only `propext`, `Classical.choice`, `Quot.sound` may appear below.
-/

open QuiverMutation.SimpleDesc.Phase

-- headlines
#print axioms descendPh_phases_le
#print axioms descendPhL_valid
#print axioms descendPhL_cnt_le

-- main pieces
#print axioms descendPhLRun_eq
#print axioms descendPhL_eq
#print axioms endpoint_bound
#print axioms fire_flip
#print axioms aff_flip
#print axioms elemT_lin
#print axioms call_trace_ok
#print axioms call_trace_oof
#print axioms valid_pe
#print axioms valid_imag_int
#print axioms score_add
#print axioms tall_ghost
#print axioms reset_deficit
#print axioms keep_deficit
#print axioms flip_deficit
#print axioms trace_deficit
#print axioms end_deficit
#print axioms witness_comp
#print axioms loopCnt_le_Rs
#print axioms ResetW.payment_label
#print axioms dyadic_le
#print axioms overlap_le
#print axioms anchor_causal
#print axioms depth0
#print axioms propagate
#print axioms regular_bound
#print axioms grp_card
#print axioms anchor_ratio
#print axioms exists_wdata
#print axioms good_card
#print axioms rs_bound
