# A counterexample to the Gekhtman–Nakanishi asymptotic sign coherence conjecture (2026-11-30)

**Status:** paper-level proof. Every step has been checked numerically, and the key structural input
(`KDesc.descent_theorem`) is proved in Lean. Please have Scott Neville / Amanda Burcroff check it before anything
public.

## UPDATE: counterexample to the mutable-part version (external prover, verified 2026-11-30)
Source: `prover-prompt-esc-response.txt`, answering `PROVER-PROMPT-ESC.md`. Checks: `esc_counterexample_check.py`.

**Construction.**
- 16 mutable vertices (P, i, σ, ε) with P ∈ {L, R}, i ∈ {1, 2} and σ, ε = ±1.
- Within a panel, b = εη·E_{iσ,jτ}, with E = [[0,H],[−H,0]] and H = [[8,4],[4,8]].
- Across panels, b_{(L,i,σ,ε),(R,j,τ,η)} = στ·X_{ij} with X = 4I.
- Frozen rows: a (equal to σ on the left panel, 0 on the right) and −a.
- Sequence: ((L,1)(L,2)(R,1)(R,2))^∞, where each block letter mutates the 4 vertices of that block.

**Mechanism.**
- A block letter maps checkpoints to checkpoints, acting by X ↦ R_iX (left panel) or X ↦ XR_iᵀ (right panel), with
  R₁ = [[−1,0],[4,1]] and R₂ = [[1,4],[0,−1]]. After N periods the coupling is X_N = 4Cᴺ(Cᵀ)ᴺ with C = R₂R₁, so
  **the mutable part moves off to infinity**.
- The frozen rows a and −a evolve linearly (the ε-pairs cancel the nonlinearity), so they are exact nonzero negatives at
  every block endpoint.

**Monotone on the mutable part (proof, which I checked).**
1. (𝟏) is a strict source: corank 4, every budget 20 > 2, entries ≡ 0 (mod 4) and v odd, so there are no flat steps.
2. The shortest word from the source is all-ascending (Tang-style normalization). Distinct decreases at a positive
   state are nonadjacent, and reachable states stay positive (`KDesc.run_ge`, Lean).
3. At a checkpoint, kernel vectors are constant on blocks and budgets are equal within a block. So the reverse word can
   be gathered into whole block letters without changing its length.
4. Hence a shortest word has the form X ↦ 4gh with g ∈ G = ⟨R₁, R₂⟩ and h ∈ Gᵀ. Since G ∩ Gᵀ = {I} (the forms
   [[2,4],[4,2]] and its inverse, diagonal mod 4, and C^m ≠ −I since tr C = 14), we get g = Cᴺ and h = (Cᵀ)ᴺ.
5. That needs ≥ 2N + 2N block letters, i.e. 16N mutations, which equals the length of the walk.

**Numerical checks, all exact** (`esc_counterexample_check.py`):
- all-ones in the kernel, budgets 20, entries ≡ 0 (mod 4), corank 4 at the source and at the 3-period checkpoint;
- every block endpoint has the checkpoint form, with X evolving exactly as predicted (3 periods), and
  X = 4C³(Cᵀ)³;
- a and −a are exact nonzero negatives at every block endpoint;
- every mutation is a strict ascent.

**Bonus.**
- The principal C-matrix has no zero entries from period 2 on, with min |entry| = 1.3·10⁸, then 3.1·10²¹, then
  2.6·10³⁹.
- So the example appears to meet even GN's Remark 2.4(3) condition ("all C-entries → ∞"), numerically.

**Verdict.** (ESC) is false: reduced, balanced and monotone on the mutable part, rank 16. This also refutes GN Conj. 2.3
and BN Conj. 7.2 in their mutable-part reading. Still open: the smallest rank of a counterexample (B–N's rank-3 theorem
and GN's rank 2 are untouched), and a Lean formalization (our pair-extraction machinery is close).

## The conjecture (Gekhtman–Nakanishi, arXiv:1904.00971, Conjecture 2.3)
Setup:
- B is irreducible (N × N), and a ∈ ℤᴺ is a frozen row appended to B.
- μ = (μ_{k_j}) is **monotone**: dist(B̂_pr, μ⁽ⁿ⁺¹⁾B̂_pr) > dist(B̂_pr, μ⁽ⁿ⁾B̂_pr), the distance in the exchange graph
  of labelled seeds with principal coefficients.
- μ is **balanced**: every direction has positive lower frequency.

Claim: there are strict sign vectors σ_reg⁽ⁿ⁾ such that every nonzero a has sgn(a⁽ⁿ⁾) = σ_reg⁽ⁿ⁾ for all n > T(a).

Burcroff–Neville (arXiv:2605.12865) prove that it holds with probability 1 for random sequences, and in full for
mutation-abundant rank 3. They also state an "eventual" version (their Conj. 7.2) and claim it is equivalent.

## The counterexample
- B = C₄, the directed 4-cycle 1 → 2 → 3 → 4 → 1 with every weight 4. It is irreducible.
- μ = (1, 3, 2, 4)^∞: mutate the opposite vertices 1 and 3, then 2 and 4, and repeat. It is balanced, with every
  frequency 1/4.
- Frozen rows a = (1, 2, 1, 2) and −a.

**Claim.** μ is monotone, and after every even number of mutations a⁽ⁿ⁾ = −(−a)⁽ⁿ⁾ ≠ 0. So no single σ_reg can
work for both a and −a, and the conjecture fails.

## Proof
1. **Opposite-column pairs.** C₄ = E ⊗ [[1,−1],[−1,1]] with E = [[0,4],[−4,0]], and the pairs are {1,3} and {2,4}.
   - Write a frozen row on pair i as (x_i + y_i, x_i − y_i). Mutating both members of the pair gives
     x_i ↦ −x_i, x_j ↦ x_j + |E_ij|x_i, and y_j ↦ y_j + E_ij·Φ(x_i, y_i), with Φ(x, 0) = 0. This is the pair formula,
     checked exactly in `docs/collatz/checks/relu_gate_check.py`.
   - So pair-constant rows (y = 0) evolve **linearly**. Hence the rows a and −a stay exact negatives after every
     pair move, and they stay nonzero because the map is invertible.
2. **Grading.** v₀ = 𝟏 is in ker C₄, and (C₄, 𝟏) is a strict source in the sense of `KDesc.IsStrictSource`: even,
   positive, every budget 4 > 2·1. Graded states ⟨B, v⟩ evolve by Tang's transport.
3. **Height.** By **Theorem A** (`KDesc.descent_theorem`, Lean, any corank), every graded state reachable from
   (C₄, 𝟏) has a well-defined length h of maximal descent runs, and h = 0 exactly at the source.
4. **No flat steps.**
   - Entries stay ≡ 0 (mod 4), because mutation adds xy or 0 with x, y ≡ 0 (mod 4).
   - Hence v′_k = −v_k + budget_k ≡ −v_k (mod 4), so every v_k stays odd.
   - The budget is ≡ 0 (mod 4), while 2v_k ≡ 2 (mod 4). So budget_k ≠ 2v_k always.
5. **Height changes by ±1.**
   - μ_k leaves budget_k unchanged (because Bv = 0), so it swaps ascents and descents at k.
   - With no flat steps, Theorem A gives h(μ_k s) = h(s) ± 1 on every edge.
   - Hence graded distance from the source is at least h.
6. **The walk climbs.** Along μ, v stays pair-constant (α, β, α, β). Both members of a pair see the same budget, and
   the coordinates follow x_{t+1} = 4x_t − x_{t−1} starting from (1, 1). Every step is a strict ascent (4x_t > 2x_{t−1}
   since the sequence increases), so h(W_k) = k.
7. **Lift to the exchange graph.** Take any labelled word w reaching W_k's principal seed, and transport v along w.
   - **Charge conservation:** for each frozen row r and the transported v, r·v is invariant (direct computation with
     the mutation congruence). So C_{W_k}·v_w = v₀ = C_{W_k}·v_walk, writing C_{W_k} for the C-matrix at W_k with
     rows indexed by frozen vertices.
   - C_{W_k} is block-diagonal with 2×2 blocks of determinant 1, e.g. [[15,−4],[4,−1]] and [[209,−56],[56,−15]].
     So v_w = v_walk.
   - Hence |w| ≥ graded distance ≥ h(W_k) = k. So dist(W_k) = k for every k, and μ is monotone.
   - This step needs no sign coherence: invertibility is only used at the walk's own seeds.

**Eventual version (Burcroff–Neville, Conj. 7.2) also fails.**
- Take Q′ = C₄ framed by the principal rows together with the rows a and −a. It is connected, and μ is reduced and
  balanced.
- Q′'s mutation graph is the principal exchange graph, because the extra rows are functions of the principal seed. So
  μ is monotone for Q′.
- Q′ is not sign-coherent after any even number of mutations: every vertex where a⁽ⁿ⁾ ≠ 0 sees a⁽ⁿ⁾ and −a⁽ⁿ⁾.
- This also shows the direction "eventual ⇒ asymptotic" of their equivalence proposition needs care. That proof applies
  the eventual conjecture to R = (Q, rows a, b), but monotonicity for the principal framing does not imply monotonicity
  for R. Here R = (C₄, a, −a) only has numerical evidence of monotonicity, through radius 10.

## Numerical checks (all exact)
- `paircycle_monotone.py`: the walk is a geodesic in the principal exchange graph.
  - Weight 2: through step 12 (600,173 seeds). Weight 3: through step 9.
  - In R = (C₄ with weight 2 or 3, rows a, −a): through step 10.
  - a and −a stay negatives for 40 pair moves.
- `gn_counterexample_check.py` (weight 4, radius 9, 22,605 seeds, 30,596 edges):
  - the grading map v = C⁻¹v₀ commutes with mutation on every edge;
  - no flat steps;
  - |Δh| = 1 on every edge, and h ≤ dist;
  - h(W_k) = dist(W_k) = k;
  - a and −a are exact negatives after each of 40 pair moves.
- `unlabelled_check.py`: GN define monotonicity with *labelled* seeds (exact framed-matrix distance), which is what
  the other checks compute. As a stricter test, with seeds identified up to simultaneous relabelling (B ↦ σBσ⁻¹,
  C ↦ Cσ), the walk is still a geodesic through step 10 (67,223 seed classes).
  - The proof extends to this case. Height is relabelling-invariant, and charge conservation gives v_w = σ⁻¹v_walk for
    a path ending at the σ-relabelled seed.
- `dense_pair_check.py`: an 8-vertex opposite-pair quiver (a weight-4 tournament E) behaves the same way: strict
  ascents for 80 steps, and a and −a stay negatives.

## Limits
- **Monotone on the mutable part (the version the experts care about): not refuted.**
  - The mutable part along μ goes B → μ₁B → −B → μ₂(−B) → B, so μ is not even simple in the mutable mutation graph.
  - Opposite-column pair moves only visit finitely many labelled mutable quivers, so the mechanism can never satisfy
    mutable-part monotonicity.
  - What the example shows is that the formulations *as written* (GN Conj. 2.3 and BN Conj. 7.2, with monotonicity in
    the framed exchange graph) are too weak, and should require monotonicity on the mutable part.
- GN's Remark 2.4(3) suggests replacing the hypotheses by "every C-matrix entry tends to infinity". This example does
  **not** satisfy that:
  - C stays block-diagonal (entries exactly 0) in both the 4-vertex and 8-vertex examples.
  - So that stronger variant is untouched.
- The sequence is a mutation loop iterated (1324 restores C₄). It is "monotone" formally but not random in spirit.
  GN's own remark says both conditions are proxies for randomness.
- Burcroff–Neville's probability-1 and rank-3 results are unaffected: this example has rank 4 and a measure-zero
  sequence.

## Mutable-part version: evidence (`mutable_monotone_test.py`)
Certified mutable-monotone ascent rays from the regular 5-tournament strict source (weight 4):
- balanced least-recently-mutated rule: 360/360 frozen pairs (including a, −a) coherent at the end;
- the unbalanced "smallest surplus" rule: often incoherent, because it gets stuck on a proper subset of vertices.

Prover prompt: `PROVER-PROMPT-ESC.md`.

## Lean route (not started)
Steps 2–7 are elementary on top of Theorem A:
- charge conservation;
- budget invariance;
- the mod-4 parity lemma;
- the walk recurrence;
- explicit 2×2 blocks of C.

A formal statement would be ¬(GN conjecture for C₄): define monotone via `mutateSeq` on framed matrices, then exhibit
μ, a and −a.
