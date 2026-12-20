import QuiverMutation.Paper.Cert.Index
import QuiverMutation.Paper.Spectral.Index
import QuiverMutation.Paper.Order.Index
import QuiverMutation.Paper.Descent.Index
import QuiverMutation.Paper.Heights.Index
import QuiverMutation.Paper.Leaf.Index
import QuiverMutation.Paper.Main.Intro
import QuiverMutation.Paper.Main.Thm82
import QuiverMutation.Paper.Remark84.Index
import QuiverMutation.Paper.Time.Index
import QuiverMutation.Paper.TimeFast.Index

/-!
# Global index: "Recognizing mutation-acyclic quivers in polynomial time" (2026-12-18)

Every numbered statement and every claim of the text, in paper order, with its Lean name (namespace
`QuiverMutation.Paper`). Axiom check: `Paper/Main/CheckAxioms.lean` (only `propext`, `Classical.choice`,
`Quot.sound`). Per-section indices:
`Paper/{Cert,Spectral,Order,Descent,Heights,Leaf,Remark84,Time,TimeD,TimeFast}/Index.lean`.

Bit operations (Theorem 8.3, the bit bound of Theorem 1.1, the capped variant of Remark 8.4): `Paper/Time/Index.lean`
(cost model: the `Costed` monad, schoolbook bill `mulBill`); the fast-multiplication bound `Õ(n²³λ³)` of Remark 8.4:
`Paper/TimeFast/Index.lean` (fast bill `fastBill`). Statements without mathematical content:
Remark 7.4 (an alternative proof of Lemma 7.2), §8.4 (what has been checked by computer).
-/

open QuiverMutation QuiverMutation.Paper

/-! ## §1 Introduction -/

/-! ### §1.1 A triangle that takes long to open -/
-- `μ₃(Q_m)` is `Q_{m-1}` after exchanging the labels `2`, `3` (every `m ≥ 0`)
#check @sec_1_1_mutate
-- `m` such steps make `Q_m` acyclic (one edge disappears)
#check @sec_1_1_open
-- no shorter route exists
#check @sec_1_1_no_shorter
-- the triangle claim: `2 ≤ a ≤ b < c`, mutating opposite `a` or `b` gives `bc - a` or `ac - b > c`, oriented
#check @sec_1_1_triangle
-- the largest multiplicity keeps growing unless the last mutation is undone
#check @sec_1_1_growth
-- Theorem 1.1 (thm:main), correctness part
#check @thm_1_1
#check @thm_1_1_canon
-- Theorem 1.1 (polynomial time) with the bit bound stated after it and in Remark 8.4 (`algMainC` decides mutation-acyclicity in `≤ 6·10²¹·n²⁷λ⁴` bit operations)
#check @thm_1_1_time

/-! ### §1.2 The certificate in the example -/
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

/-! ## §2 Ordered bases and the certificate -/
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

/-! ## §3 The Coxeter transformation of an indefinite acyclic quiver -/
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

/-! ## §4 Finding the order of the vertices -/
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

/-! ## §5 The integer descent -/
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
-- Algorithm 5.2 (no step counter, no size cap, no repeated-pair guard; a sweep is never interrupted): one
-- move `moveRes`, the chosen pair `Chosen`, the small-step relation `Step` on configurations `Cfg`, the run
-- `Reach`, `Outputs`, `Fails`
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
-- Lemma 5.6 (anatomy of a sweep; (c) until a bit length drops, (d) for an unmarked sweep); its hypotheses
-- (positive heights, `(v, v) = 2`) hold along every run
#check @lemma_5_6
#check @reach_inv
-- Lemma 5.7 (no repeated pair between two marked sweeps), on every input
#check @lemma_5_7
-- Theorem 5.8 (running time: termination, `Ω = (1 + Σ(bl(w_ℓ)-1))(C(n,2)+1)` sweeps, `≤ n-1` moves each,
-- entry/contact bounds); `Ω ≤ (1 + Σ bl(w_ℓ))(C(n,2)+1)`
#check @thm_5_8
#check @terminates
#check @omega_le_old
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
-- Lemma 5.10 (route), (b) two negative contacts in a row, (c) three-root lemma
#check @lemma_5_10
#check @lemma_5_10_b
#check @lemma_5_10_c
-- the invariant (6) of a sweep, along the run
#check @inv6_of_reach
-- Theorem 5.11 (completeness)
#check @thm_5_11
-- Proposition 5.12 (endpoint), for `w = ψL`; and for `w = -ψL` (then `LW = -P`)
#check @prop_5_12
#check @prop_5_12_neg

/-! ## §6 Computing heights -/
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

/-! ## §7 The positive semidefinite case -/
-- §7 Notation: the quiver `B̂_v` (new vertex `w = 0`, three arrows `w → v`)
#check @leaf
-- Lemma 7.1(a): `B̂_v` mutation-acyclic ⇒ `B` mutation-acyclic
#check @lemma_7_1_a
-- Lemma 7.1(b): a sequence avoiding `v` that makes `B` acyclic ⇒ `B̂_v` mutation-acyclic
#check @lemma_7_1_b
-- Lemma 7.1(c): `S(B̂_v)` indefinite; `B̂_v` connected if `B` is
#check @lemma_7_1_c
-- Lemma 7.2 (leaf form): connected, mutation-acyclic, `S` psd ⇒ some `B̂_v` mutation-acyclic;
-- `S` positive definite ⇒ every `B̂_v` mutation-acyclic
#check @lemma_7_2
-- Corollary 7.3
#check @cor_7_3
-- Remark 7.4 (rem:leafrow): an alternative proof of Lemma 7.2 (no separate statement)

/-! ## §8 The algorithm -/

/-! ### §8.1 Components -/
#check @text_8_1_local
#check @text_8_1_acyclic
#check @text_8_1_reach
#check @text_8_1
-- a quiver is mutation-acyclic iff each connected component is
#check @text_8_1_components
#check @text_8_1_components'
-- the recursion over components and its correctness (library)
#check @Dyadic.decideCompD
#check @Dyadic.decideCompD_iff

/-! ### §8.2 Statement -/
-- Algorithm 8.1 (alg:main): the implementation choices (`Choices`, one instance `Choices.canon`), the data of
-- the steps, steps 1 and 3–6 (`runCore`), the algorithm with step 2 (`alg81`), canonical (`alg_8_1`)
#check @Choices
#check @Choices.canon
-- step 4: an acyclic relation has a linear extension (so "choose a linear order extending it" is possible)
#check @exists_linExt
#check @FIsPoly
#check @betaB
#check @trialRow
#check @Step5
#check @Step6
#check @GoodV
#check @runCore
#check @alg81
#check @alg_8_1
#check @runCore_eq_true
-- Theorem 8.2 (thm:correct): yes answers are correct; mutation-acyclic inputs get the answer yes
#check @runCore_sound
#check @runCore_complete
#check @thm_8_2
#check @thm_8_2_canon
-- the algorithm on each connected component (used by Theorem 1.1)
#check @algMain

/-! ### §8.3 Running time -/
-- Theorem 8.3 (thm:time: polynomial; draft 9) and the count of Remark 8.4, schoolbook bill, `λ = size (n(β + 2))`: every input `≤ 6·10²¹·n²⁷λ⁴` (hence
-- `cost² ≤ (96·10²¹)²·N³⁵`, `O(N^{17.5})`); connected with `S` indefinite `≤ 5·10¹²·n²⁶λ⁴`; per run the steps other
-- than the descents `≤ 2·10¹²·n¹⁵λ³`, each row of step 6 `≤ 10¹²·n²⁵λ⁴`
#check @thm_8_3
#check @algMainC_cost
#check @algC_cost_indef
#check @ndBill_le
#check @rowBound_le
-- the cost lemmas for every monotone multiplication bill (steps 1–5, step 2 and the leaf runs, the components)
#check @runCB_cost
#check @algCB_cost
#check @componentsCB_cost
-- Remark 8.4 (rem:cost), cost of the good run `O(n⁵Z³)` (`17000 n⁵Z³`, PAPG)
#check @rem_8_4_cost
-- Remark 8.4, the capped variant (abandon a descent once a number exceeds `2^{2Z}`): decides mutation-acyclicity;
-- `≤ 8·10¹⁸·n¹⁹λ³` in general, `≤ 4·10¹²·n¹⁸λ³` on a connected input with `S` indefinite
#check @algCapC
#check @rem_8_4_capped
#check @rem_8_4_capped_time
-- Remark 8.4, last claim: with fast multiplication (`fastBill a b = (a+b)(⌊log₂(a+b)⌋+1)`, Harvey–van der Hoeven)
-- Algorithm 8.1 as stated (`algMainCB fastBill`, no cap) uses `≤ 2.5·10²²·n²³λ³(⌊log₂(nλ)⌋+1)` bit operations
-- (`Õ(n²³λ³)`), `≤ 2.34·10¹⁴·n²²λ³(⌊log₂(nλ)⌋+1)` on a connected input with `S` indefinite (PAPH)
#check @fastBill
#check @rem_8_4_fast
-- Remark 8.4, entry bound of the good run: the frame `(E', L')` of the proof of Theorem 6.3 (simple-root heights
-- `≥ 𝓗^{2n+3}`, entries of `L'⁻¹` `≤ 𝓗^{2n+3}`); every vector `v` of the run (crossing candidates included) has
-- `L'v` a positive real root of `E'` of height `≤ |w_j| ≤ 3𝓗^{4n+6}`, entries `≤ 3n𝓗^{4n+6}`, contacts
-- `≤ 18D𝓗^{4n+6}`, both with `≤ 2Z` bits (`Z63`, the bound of Theorem 6.3)
#check @thm_6_3_frame
#check @Z63
#check @rem_8_4
-- (the argument gives entries `≤ 3𝓗^{4n+6}`)
#check @rem_8_4_entry_sharp
-- elementary variant under (H) for any frame: `c(x, y) ≤ 2 h_x h_y`, entries `≤ n! h̄ⁿ`
#check @rem_8_4_elem

/-! ### §8.4 What has been checked by computer: no mathematical statement -/
