import QuiverMutation.Paper.Cert.Intro
import QuiverMutation.Paper.Cert.Example
import QuiverMutation.Paper.Cert.DescentFrame
import QuiverMutation.Paper.Descent.Example

/-!
# Index: paper §1.2 and §2 (draft 4), in paper order

"Recognizing mutation-acyclic quivers in polynomial time". Namespace `QuiverMutation.Paper`.
Axiom check: `Paper/Cert/CheckAxioms.lean`.
-/

namespace QuiverMutation.Paper

/-! ### §1.2 The certificate in the example `Q_m` (every integer `m`; the table for every `m ≥ 1`) -/
-- `U_m` is the companion of `Q_m`, `B = U_mᵀ - U_m`
#check @sec_1_2_companion
-- `E` is the companion of the acyclic quiver `1 --2--> 2 --2--> 3`
#check @sec_1_2_E
-- (1.2) `W_mᵀ U_m W_m = E`
#check @sec_1_2_eq_1_2
-- (1.3) `det W_m = 1`
#check @sec_1_2_eq_1_3
-- (1.4) the heights are `(1,1,1) W_m⁻¹`, and `w W_m = (1,1,1)`
#check @sec_1_2_heights
-- the three-step table, and the final basis = columns of `W_m` (via Example 5.3)
#check @sec_1_2_table
-- the characteristic polynomial `(t+1)(t²-6t+1)`
#check @sec_1_2_charpoly

/-! ### §2.1 Companions and exchanges -/
-- Definition 2.1 (`companion`, `IsObtuse`, `IsEuler`)
#check @def_2_1
#check @companion_obtuse_iff
#check @isEuler_iff
-- Lemma 2.2
#check @lemma_2_2
-- Proposition 2.3 (exchanges `Exch`, sign changes; basis property `basis_of_unitri`)
#check @prop_2_3
#check @basis_of_unitri
-- Lemma 2.4 (division, `divFam`, `Moves`)
#check @lemma_2_4

/-! ### §2.2 Real roots and frames -/
-- real roots of an Euler matrix are positive or negative
#check @realRoot_sign
-- Definition 2.5 (`IsFrame`, `SignCond`)
#check @IsFrame
#check @SignCond
-- `det U = det E = 1`, so `L ∈ GL_n(ℤ)`
#check @IsFrame.det_unit
-- (2.6) `c_U = L⁻¹ Φ L`; the reflections in the columns multiply to `Φ`; `±Φ^k L` is a frame
#check @frame_cox
#check @frame_reflProd
#check @frame_coxPow
-- Proposition 2.6 (the certificate, an iff)
#check @prop_2_6
-- Theorem 2.7 (Speyer–Thomas), derived from `speyerThomas'`
#check @thm_2_7
-- Example 2.8 (every `m ≥ 1`)
#check @ex_2_8

/-! ### §2.3 -/
-- Lemma 2.9 (`DStep`: exchanges, divisions, sign changes)
#check @lemma_2_9

end QuiverMutation.Paper
