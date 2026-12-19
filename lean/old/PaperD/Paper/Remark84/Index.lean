import QuiverMutation.Paper.Remark84.Rem84
import QuiverMutation.Paper.Remark84.Elem

/-!
# Index of Paper Remark 8.4 (rem:cost), draft 4 — agent PAPE

Setting of `rem_8_4`: that of Theorem 6.3 (`thm_6_3`: `Setting6 U Q L`, `β` bounds the off-diagonal entries of `U`,
`ρ` the largest real root of `f_U`, `ρ̂` its approximation, `w_j` rows with (6.3)). Algorithm 5.2 is PAPA's
small-step relation (`Reach U w c`, states `c.state`, crossing candidates `crossCand`). `hbar w = max_ℓ |w_ℓ|`.
The cost claims of the remark (`O(n⁵Z³)` per run, `O(n¹⁸λ³)`, `O(n¹⁹λ³)`, `Õ(n²³λ³)`) are bit-operation counts:
PENDING with Theorem 8.3 (cost model).
-/

open QuiverMutation.Paper

-- The frame `(E', L')` of the proof of Theorem 6.3, with its bounds: simple-root heights `ψ_i ≥ 𝓗^{2n+3}`,
-- entries of `L'⁻¹` at most `𝓗^{2n+3}`, entries of `E'` at most `D` (new files in `Paper/Heights/`)
#check @hypH_of_free_frame
#check @thm_6_3_frame
-- (5.2) with heights along the run (`L v` positive real root, `ψ(Lv) = h ≤ h̄`); crossing candidates are reached
#check @hypH_pos
#check @run_valid
#check @cand_reached
-- Remark 8.4: in the good run, `L'v` is a positive real root of `E'` of height `≤ |w_j| ≤ 3𝓗^{4n+6}`, entries
-- `≤ 3n𝓗^{4n+6}`, contacts `≤ 18D𝓗^{4n+6}`, all with at most `2Z` bits (`Z = Z63 n β`, Theorem 6.3)
#check @Z63
#check @rem_8_4
-- the argument gives entries `≤ 3𝓗^{4n+6}`
#check @rem_8_4_entry_sharp
-- elementary variant under (H) for any frame: `ψ` integer `≥ 1`, columns of `L` of height `|w_ℓ|`,
-- `c(x, y) ≤ 2 h_x h_y`, entries `≤ n! h̄ⁿ`
#check @psi_eq_int
#check @one_le_psi
#check @col_sum_le
#check @pair_le_two_sum
#check @rem_8_4_elem_frame
#check @rem_8_4_elem
