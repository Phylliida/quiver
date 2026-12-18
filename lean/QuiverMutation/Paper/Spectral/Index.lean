import QuiverMutation.Paper.Spectral.Example35
import QuiverMutation.Paper.Spectral.Text

/-!
# Index of Paper §3 ("The Coxeter transformation of an indefinite acyclic quiver"), draft 4

Paper order. `E = companion Q` (Euler matrix, `Q` skew and upper labelled); standing hypotheses
`Paper.Standing Q` (connected, `G_E` indefinite); `Paper.PerronData Q ρ η ξ` (the data of Prop 3.1).
-/

open QuiverMutation.Paper

-- §3.1 (3.1): `f_U = det(U + tUᵀ)` is the characteristic polynomial of `c_U`
#check @eq_3_1_charpoly
-- §3.1 (3.1): `f_U = f_E` for a frame `(E, L)` of `U`
#check @eq_3_1_frame
-- Proposition 3.1 (prop:perron)
#check @prop_3_1
-- §3.1 after Prop 3.1: `(E + ρEᵀ)η = 0 ⟺ Φη = ρ⁻¹η`, `ξᵀ(E + ρEᵀ) = 0 ⟺ Φξ = ρξ`
#check @pen_null_iff
#check @pen_left_null_iff
-- §3.1 after Prop 3.1: `η`, `ξ` span the eigenlines of `Φ` for `ρ⁻¹`, `ρ`
#check @text_3_eigenlines
-- §3.1 (3.2): `aΦ = ρa`, `bΦ = ρ⁻¹b`
#check @text_3_eigenrows
-- Lemma 3.2 (lem:arrows), both inequalities strict
#check @lemma_3_2
-- §3.2 (3.5): `h_u(Φᵏv) = ρᵏav - uρ⁻ᵏbv`
#check @eq_3_5
-- §3.2 reflection at a sink/source (the reflected Gram matrix, inverse move, sign-coherence of real
-- roots in a simple basis, the positive roots of two neighbouring simple bases differ only in `±f_i`)
#check @text_3_reflect
-- §3.2 before (3.6): standard dual basis, `aD_i = -ρ⁻¹η_i`, `bD_i = -ρξ_i`, `r_i = ρ⁻²θ_i`
#check @text_3_rstd
-- Lemma 3.3 (lem:sinkmove)
#check @lemma_3_3
-- §3.2 after Lemma 3.3: largest `r_i` is a sink, smallest a source
#check @text_3_extreme
-- Theorem 3.4 (thm:walls) (a), (b), (c)
#check @thm_3_4_a
#check @thm_3_4_b
#check @thm_3_4_c
-- Example 3.5 (ex:walls)
#check @ex_3_5
