import QuiverMutation.Paper.Descent.Example
import QuiverMutation.Paper.Descent.Complete

/-!
# Index: paper §5 (draft 4), in paper order

"Recognizing mutation-acyclic quivers in polynomial time", §5 The integer descent. Namespace
`QuiverMutation.Paper`. Axiom check: `Paper/Descent/CheckAxioms.lean`.

Standing assumptions of §5 (the problem setting): `U` upper unitriangular (`IsUnitri U`), `w` an integer row with
no zero entry (`∀ ℓ, w ℓ ≠ 0`).
-/

namespace QuiverMutation.Paper

/-! ### §5.1 The procedure -/
-- states, heights `ht`, contacts `con`, bit length `bitLen`, priority `LowerPrio`, partners
#check @DState
#check @LowerPrio
#check @IsPartner
-- Definition 5.1 (crossing): `crossU`/`crossV`, the test `gapOK` (5.1), `IsDiv`, `eta`, `crossCand`
#check @crossing
-- a crossing (or an interchange at contact 0) is exchanges, divisions (Lemma 2.4) and sign changes
#check @dstep_crossCand
#check @dstep_swap0
-- Algorithm 5.2 (no step counter, no size cap, no repeated-pair guard): one move `moveRes`, the chosen pair
-- `Chosen`, the small-step relation `Step` on configurations `Cfg`, the run `Reach`, `Outputs`, `Fails`
#check @moveRes
#check @Chosen
#check @Step
#check @Outputs
#check @Fails
-- the algorithm is deterministic and always chooses a pair when some label has a partner
#check @step_det
#check @exists_chosen
-- Example 5.3 (every `m ≥ 1`, both choices of `y`)
#check @ex_5_3

/-! ### §5.2 Soundness and running time on every input -/
-- Proposition 5.4
#check @prop_5_4
-- Lemma 5.5 (crossing table)
#check @lemma_5_5
-- Lemma 5.6 (anatomy of a sweep); its hypotheses (positive heights, `(v, v) = 2`) hold along every run
#check @lemma_5_6
#check @reach_inv
-- Lemma 5.7 (no repeated pair), on every input
#check @lemma_5_7
-- Theorem 5.8 (running time: termination, `Ω` sweeps, `≤ n-1` moves each, entry/contact bounds)
#check @thm_5_8
#check @terminates
-- Remark: replacing `w` by `-w` changes nothing
#check @neg_w

/-! ### §5.3 Success when the heights are positive on a frame -/
-- Hypothesis (H)
#check @HypH
-- (5.2) validity along the run: `ι(v_ℓ) = L v_ℓ` positive real roots, `h_ℓ = ψ(ι v_ℓ)`, contacts are pairings
#check @valid_of_reach
#check @ht_eq_ev
#check @pair_L
-- Lemma 5.9 (gap)
#check @lemma_5_9
-- Lemma 5.10 (route)
#check @lemma_5_10
-- Theorem 5.11 (completeness)
#check @thm_5_11
-- Proposition 5.12 (endpoint), for `w = ψL`; and for `w = -ψL` (then `LW = -P`)
#check @prop_5_12
#check @prop_5_12_neg

end QuiverMutation.Paper
