import QuiverMutation.Paper.Heights.Setting
import QuiverMutation.Paper.Heights.Text
import QuiverMutation.Paper.Heights.ExampleDescent

/-!
# Index of Paper §6 ("Computing heights"), draft 4

Paper order. Setting: `Setting6 U Q L` (`U` the companion, `(E, L)` a frame with `E = companion Q` connected and
`G_E` indefinite); `β` bounds the off-diagonal entries of `U` (equivalently, for `U = U(B, o)`, the entries of `B`);
`ρ` the largest real root of `f = f_U`; `PerronData Q ρ η ξ` the data of Proposition 3.1 (`a = ηᵀE`, `b = ξᵀE`).
Hypothesis (H) is PAPA's `Paper.HypH` (`Paper/Descent/Complete.lean`).
-/

open QuiverMutation.Paper

-- §6 opening paragraph: the standing assumptions give a frame with `E` connected, `G_E` indefinite, and
-- `ρ` = largest real root of `f = f_U = f_E`
#check @Setting6
#check @text_6_0
-- §6.1 (6.1): `K(U) = -Uᵀ adj(U + ρUᵀ) U`, the rows `x`, `y`
#check @KU
#check @xRow
#check @yRow
-- Lemma 6.1 (lem:rows): (6.2) with `κ ≠ 0`, `q > 0`; `K(U)₁₁ ≠ 0`; entries of `x` nonzero; `x c_U = ρx`
#check @lemma_6_1
-- (proof of Lemma 6.1: `K(U)_ij = -α(aL)_i(bL)_j`, `α > 0`; the explicit `κ`, `q`)
#check @KU_formula
#check @rows_explicit
-- §6.1 after Lemma 6.1: `x - ty = κ h_{tq}` transported; at most `n` walls for `t ∈ (1, ρ²)`
#check @text_6_1
-- §6.2: `D = n!(β+2)ⁿ + 1`, `𝓗 = (nD)^{2n²}`, both `O(n³ log(nβ))` bits
#check @Dn
#check @Hn
#check @text_6_2_bits
-- Lemma 6.2 (lem:sizes) (a), (b), (c)
#check @lemma_6_2_a
#check @IsSmallExpr
#check @lemma_6_2_b
#check @lemma_6_2_c
#check @lemma_6_2_c_frame
-- §6.2 after Lemma 6.2: exact signs from an approximation within `𝓗^{1-n}/3`
#check @text_6_2_sign
-- (the remark on bisection/Sturm sequences and polynomial time is a cost claim; see §8)
-- §6.3: `ρ̂`, `δ̂`, `t_j`, `𝓜 = 𝓗^{4n+4}`; disjoint trial intervals in `(1, ρ²)`, `ρ² - 1 ≥ 2(ρ - 1) ≥ 2𝓗^{1-n}`,
-- `ρ² - ρ̂² ≤ 𝓗^{-n}`, `δ̂ ≥ 𝓗^{-n}`
#check @dhat
#check @tj
#check @Mn
#check @text_6_3
-- §6.3 (6.3): rounding a good rational approximation gives `w_j`
#check @text_6_3_round
-- Theorem 6.3 (thm:heights): some `w_j` satisfies (H); `|w_j| ≤ 3𝓗^{4n+6}`; `O(n⁴ log(nβ))` bits
#check @thm_6_3
#check @thm_6_3_bits
#check @thm_6_3_input
-- (proof of Theorem 6.3: pigeonhole over the trial intervals; a wall-free interval gives (H))
#check @exists_free
#check @hypH_of_free
-- Example 6.4 (ex:heights), every `m`; the four trial rows for `m = 2` (scale `𝓜 = 1`), and for `m = 2` each of
-- them satisfies (H) and leads the descent (Algorithm 5.2) to a frame
#check @ex_6_4
#check @ex_6_4_rows
#check @ex_6_4_descent
