# Descent algorithms zoo

Algorithms that make progress by lowering a height, degree or potential, together with the lower bounds that limit
them. Status tags: **[Lean]** machine-checked, **[num]** exact check, **[paper]** unrefereed sketch,
**[classical]**. Lean names are in `lean/QuiverMutation/`. Background for the decidability side: `docs/RESULTS.md`
and `writeup/*.tex`.

## 1. Kernel-vector (grading) descents

| algorithm | what descends | decides / does | status |
|---|---|---|---|
| **Tang normalization** (Lemma 4.1) | the transported kernel vector v ≥ 0 under weak budgets | every mutation word has a representative along which v never decreases; strict budgets give strictly increasing | [Lean] `normalize`, `normalize_strict` (`Tang/Normalize.lean`) |
| **Greedy kernel descent** (KDesc) | v, by mutating at any k with S_k(B,v) < 2v_k | any greedy order returns to the unique strict source, and every greedy run has the same length. Decides mutation equivalence on classes containing a corank-1 strict source | [Lean] `KDesc.kdDecide_iff`, `kdSource_unique`; frozen rows: `kdMemFr_iff` |
| **Weak-source bounded search** (corank 1) | v; strict steps are bounded by Σu − Σv (u = the target's kernel generator), and flat orbits between them are finite | decides B ~ B* for any B* when B is a corank-1 weak source | [Lean] decider `wkDecide_iff` (descent + flat orbit; `KDescWeak/`); strict-step bound `exists_nonDec_strictCount_le` |
| **Shortest-word flatness** (any corank) | a shortest word is nondecreasing in both directions, so it's flat | decides B ~ B* when B* is "universally nondecreasing" (an LP condition) | [Lean] `flat_of_mutEquiv`, `flatDecide_iff` (`KDescWeak/`) |
| **Flat-orbit enumeration** | nothing descends: flat steps keep v fixed | finite orbit, \|b′_ij\| ≤ max(\|b_ij\|, C) + nC²; with v = 𝟏, flat directed cycles of length ≥ 5 have Lucas-number orbits | [Lean] `flat_entry_bound`, `mem_flatOrbit` (`KDescWeak/Orbit.lean`); Lucas-number orbits checked in `KDescWeak/Tests.lean` |
| **Metric extraction** (length-preserving normalization) | word length never increases through normalization, pair extraction and frame syllables | turns a mutation word of length d between SC2 endpoints into a reflection word of length ≤ d/4 | [Lean] `refl_len_of_mutateSeq` (`Tang/MetricSC2.lean`) |
| **BBH rank-3 descent** (Vieta jumping) | the triangle weights, c ↦ ab − c | unique minimal representative of a mutation-cyclic triangle | [Lean] `bbh_thm_1_2_5`, `bbh_mutationCyclic_iff` (`BBH/`); it's the n = 3 case of KDesc |

**Cost.** Greedy kernel descent can take Θ(max entry) steps, which is exponential in bit size (5-vertex example:
entries < 2¹⁵ after 3000 steps; `PROVER-PROMPT-DECIDE.md` D3). A polynomial version needs Euclid-style
acceleration; it's an open target (OPEN-PROBLEMS).

## 2. Height descents for small gadgets

| algorithm | potential | use | status |
|---|---|---|---|
| **Active height** h = Σ\|P_ij\| on a 3-vertex block | at most one mutation lowers h; plateaus are classified | the proof that a 3-vertex gadget can't shift G_fg | [Lean] `GadgetMin/Height.lean`, `cyc_nonMarkov_zero` |
| **Markov plateau potential** Φ = 2h + ψ | the extra bit ψ encodes the tree shape of plateaus | the Markov case of gadget minimality | [Lean] `GadgetMin/Markov.lean`, `markov_zero` |
| **Acyclic energy** | source-move energy on acyclic 3-blocks | the acyclic case | [Lean] `GadgetMin/Acyclic.lean`, `acyclic_zero` |
| **Markov-register anchor search** | the height of one nonzero frozen row | decides simultaneous frozen-row reachability on a Markov triangle (the stabilizer is cyclic or trivial) | [paper] |

## 3. Descents for mutation-acyclicity (from the decision-problem project)

| algorithm | what descends | decides / does | status |
|---|---|---|---|
| **Coxeter-axis greedy height descent** | height toward the Coxeter axis (the two dominant eigenvectors of the unipotent companion's Coxeter matrix) | mutation-acyclicity, with a Speyer–Thomas certificate. Bounded variant: (n(1+β))^{8n⁵}, improved to (n(1+β))^{6n⁴} | [Lean] (decidability and Theorem M form); `writeup/acyclicity.tex` |
| **Accelerated root descent** (ACCEL-R) | root heights, by pair and reduction macro-steps with closed-form affine jumps | wild branch of the polynomial-time decider | [Lean] (`decidePW'`) |
| **Batched bin-epoch descent** | heights in bins from low to high, batched witnessed folding, Euclid moves | 3·10⁷·n⁵·(X+1) macro-steps, where X = log₂(H₀/h_min) | [Lean] `linN_main` (`LinN/FinalN.lean`); R28 version 10¹³n¹⁷(X+1) in `Lin28/Final.lean` |
| **Adjacent descent** (the user's first-found program) | adjacent heights with loop-detection rules | halts on every input (`adjFull_halts`); YES answers sound; correct at the best order class | [Lean] `UserImpl/TermFinal.lean`, `TermCorrect.lean` |
| **Simple-basis search rule** | the set of surviving candidates (N, S) shrinks | a constant-free stopping rule that alone makes the adjacent program halt correctly | [Lean] `UserImpl/Search*.lean` |
| **One-vertex extension** | — | finite/affine type in 64(n+2)⁹(s+1) steps | [Lean] `decideUnitC` |
| **Polynomial real-root test** (R14) | phases of folding PSD components, log potential | replaces the exponential descent in the checker | [Lean] `rootTestC_iff` |
| **Overall** | — | **mutation-acyclicity in polynomial time**, cost ≤ (n+s+3)^272 | [Lean] `mutationAcyclic_in_P` |

Non-descent deciders for comparison: frames modulo the Coxeter shift (`framesYesAll_iff`), readable acyclic models
(`readableYesAll_iff`), and box search plus a Speyer–Thomas certificate (`writeup/simple-decidability.tex`).

## 3b. Stabilizer computations

| algorithm | idea | status |
|---|---|---|
| selector-stabilizer graph | for a rational hidden covector q, stabilizing words have bounded intermediate covectors (Morse lemma in the hyperbolic hidden space, or a uniform escape condition). A finite graph then recognizes them, and a finite generating set of the labelled stabilizer is computable | [paper]; **[num]** for the 23-vertex quiver: core with 8 states, 3 loops and 1 cycle, giving C₂*C₂*C₂*ℤ (`selector_graph_check.py`). Prover certificates [paper]: the 35-vertex shared-cycle selector has 20 states, 840 symbolic escape inequalities (s > 3401/162) and stabilizer (∗₉C₂)*F₄; the 43-vertex one has 28 states and (∗₁₃C₂)*F₆ |
| rank-2 subgroup membership | Stallings folding on the graph of states and panels | [paper] |

## 4. Lower bounds on descent

| bound | statement | status |
|---|---|---|
| Kronecker | a rank-3 quiver needs about M/2 single moves, so acceleration is unavoidable on affine pieces | [paper] (RESULTS) |
| U_k family | U_k = [[1,−(k+2),k],[0,1,−2],[0,0,1]] needs k/2 + 1 moves under any move rule, so no move-by-move algorithm is polynomial in log M | [paper] (RESULTS) |
| Local charging | a forced rank-3 reduction of L firings lowers Ψ by < 4^{−L} | [paper] |
| Kernel descent | Θ(max entry) steps can be needed (5-vertex example above) | [num] |
| **No computable bound in general** | from an undecidable class, mutation distance isn't bounded by any computable function of the target | [Lean] `klr_mutation_distance_not_computably_bounded` |
| **van Kampen corridors (Lean)** | genus ≥ 0 for rotation systems (`Qv_nonpos`), van Kampen and its converse with face tokens (`bouquet_tok`, `converse_tok`), cutting along a corridor, and the corridor lemma `pinch_linear` (an innermost corridor splits a derivation into two with disjoint face tokens) | [Lean] `SmallCancel/Corridor/` |
| Collatz distance | every path from the Collatz source to target(n) has length ≥ 8·T(n) − 4 (388-vertex family) | **[Lean]** `collatz_distance_lower` (`Collatz/DistanceMain.lean`): for every mutation word ks and relabelling π with `mutateSeq ks src5 = relabel π (tgt5 n)`, `8 * collatzStop n ≤ ks.length + 4`. The proof chains metric extraction (4ℓ ≤ d), a discrepancy bound (ℓ ≥ \|b_n\|_H), quantitative Britton (\|b_n\|_H ≥ 2δ + 1) and δ ≥ T − 1 |
