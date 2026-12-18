import QuiverMutation.Paper.Order.Example49

/-!
# Index of Paper §4 ("Finding the order of the vertices"), draft 4

Paper order. `B : Mat (m + 1)` skew and connected (the standing hypothesis of §4); an order is a
permutation `o` (position `a` holds vertex `o a`); `companionAt B o` is the companion in positions,
`ulab B o` the companion indexed by labels.
-/

open QuiverMutation QuiverMutation.Paper

-- Definition 4.1 (def:compatible): periods, compatible orders; equal to the library's `Λ(B)`
#check @Compatible
#check @pPeriod
#check @def_4_1
-- §4.1 after Def 4.1: the period is the winding number of [FN, Def 2.10]
#check @pPeriod_kOrd
-- §4.1: seed orders; Proposition 4.2 (prop:compatible)
#check @IsSeedOrder
#check @prop_4_2
-- §4.2 (4.1): the matrix `M(t)`; for an order `M(t) = U + tUᵀ`; conjugation by `D(t)` shifts `k`
#check @pencilM
#check @text_4_order
#check @text_4_gauge
-- Lemma 4.3 (lem:tree): computable `k_ij`, `|k_ij| ≤ n - 2`, the gauge identity (4.2)
#check @lemma_4_3
-- §4.2 after Lemma 4.3: `S = M(1)` symmetric, `2` on the diagonal, `|S_ij| = |b_ij|`
#check @text_4_S
-- §4.2 after Lemma 4.3: `f = f_U` for every compatible order
#check @text_4_f
-- §4.2 after Lemma 4.3: with a frame, `S ≅ G_U = LᵀG_EL`, same inertia, `f = f_U = f_E = charpoly c_E`
#check @text_4_congr
-- Example 4.4 (ex:pencil), every `m ≥ 1`
#check @ex_4_4
-- Definition 4.5 (def:signtest) (and independence of the choice of `λ`)
#check @PassesSignTest
#check @def_4_5_any
-- Proposition 4.6 (prop:pass)
#check @prop_4_6
-- Proposition 4.7 (prop:select), formula (4.3)
#check @prop_4_7
-- §4.3 after Prop 4.7: the relation of `U_*`, extensions, reorderings
#check @text_4_7
-- Theorem 4.8 (thm:select) (a), (b), (c)
#check @thm_4_8
-- Example 4.9 (ex:select), every `m ≥ 1`
#check @ex_4_9
-- Remark 4.10 (rem:signtest-not-enough): no statement ("we do not know whether ...").
