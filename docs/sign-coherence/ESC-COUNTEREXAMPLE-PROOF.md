# A counterexample to eventual sign coherence along mutable-part-monotone sequences

Construction by an external AI prover (in response to `PROVER-PROMPT-ESC.md`; raw answer in
`prover-prompt-esc-response.txt`). The proof below was checked by hand, and every concrete claim was checked in exact
arithmetic by `esc_counterexample_check.py` (2026-11-30). Not yet formalized.

## The statement being refuted

**Eventual sign coherence (mutable-part version).** Let Q be a connected quiver with at least one frozen vertex, and let
M = m₁m₂⋯ be a mutation sequence that is
- reduced (m_t ≠ m_{t+1});
- weakly balanced (every mutable vertex occurs infinitely often);
- monotone on the mutable part: d(B, B^(t)) = t for every t, where d is distance in the labelled mutation graph of
  n × n skew matrices.

Then Q^(t) is sign-coherent for all large t. Here a mutable vertex i is sign-coherent if its entries in the frozen rows
are all ≥ 0 or all ≤ 0, and not all zero.

This is Burcroff–Neville's Conjecture 7.2 / Gekhtman–Nakanishi's Conjecture 2.3, with monotonicity read on the
mutable part. The example below is rank 16. It is reduced, **balanced** (every vertex has frequency 1/16), monotone on
the mutable part, and never sign-coherent at infinitely many times.

## The example

Convention: b_ij > 0 means b_ij arrows i → j.

Mutable part (vertices 1–16):
```
[[0,0,0,0,8,-8,4,-4,4,4,-4,-4,0,0,0,0],[0,0,0,0,-8,8,-4,4,4,4,-4,-4,0,0,0,0],[0,0,0,0,4,-4,8,-8,-4,-4,4,4,0,0,0,0],[0,0,0,0,-4,4,-8,8,-4,-4,4,4,0,0,0,0],[-8,8,-4,4,0,0,0,0,0,0,0,0,4,4,-4,-4],[8,-8,4,-4,0,0,0,0,0,0,0,0,4,4,-4,-4],[-4,4,-8,8,0,0,0,0,0,0,0,0,-4,-4,4,4],[4,-4,8,-8,0,0,0,0,0,0,0,0,-4,-4,4,4],[-4,-4,4,4,0,0,0,0,0,0,0,0,8,-8,4,-4],[-4,-4,4,4,0,0,0,0,0,0,0,0,-8,8,-4,4],[4,4,-4,-4,0,0,0,0,0,0,0,0,4,-4,8,-8],[4,4,-4,-4,0,0,0,0,0,0,0,0,-4,4,-8,8],[0,0,0,0,-4,-4,4,4,-8,8,-4,4,0,0,0,0],[0,0,0,0,-4,-4,4,4,8,-8,4,-4,0,0,0,0],[0,0,0,0,4,4,-4,-4,-4,4,-8,8,0,0,0,0],[0,0,0,0,4,4,-4,-4,4,-4,8,-8,0,0,0,0]]
```

Frozen rows (rows 17 and 18 of the extended matrix):
```
[1,1,-1,-1,1,1,-1,-1,0,0,0,0,0,0,0,0]
[-1,-1,1,1,-1,-1,1,1,0,0,0,0,0,0,0,0]
```

Mutation sequence (one period, repeated forever):
```
[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
```

### Structured description
Vertex labels:
- Write vertex t as (P, i, σ, ε) with P ∈ {L, R}, i ∈ {1, 2} and σ, ε ∈ {±1}.
- In order: 1–4 = L1, 5–8 = L2, 9–12 = R1, 13–16 = R2. Within each block, (σ, ε) runs through (+,+), (+,−), (−,+),
  (−,−).
- Call {(P,i,σ,ε) : σ, ε} a **block** and {(P,i,σ,ε) : ε} a **site**.

Let H = [[8,4],[4,8]] (indexed by σ, τ), and let E be the 4 × 4 matrix on sites (1+, 1−, 2+, 2−) with
E_{1σ,2τ} = H_{στ}, E_{2τ,1σ} = −H_{στ}, and zero inside a block. The entries are:
- **within a panel:** b_{(P,i,σ,ε),(P,j,τ,η)} = εη·E_{iσ,jτ};
- **between panels:** b_{(L,i,σ,ε),(R,j,τ,η)} = στ·X_{ij} with X = 4I, plus skew-symmetry;
- **frozen rows:** a_{(L,i,σ,ε)} = σ, a_{(R,·)} = 0, and the second row is −a.

A **block letter** (P, i) mutates the four vertices of block (P, i). The sequence is ((L,1)(L,2)(R,1)(R,2))^∞.

A **checkpoint** is a matrix of the displayed form in which X is any invertible integer 2 × 2 matrix and E is replaced
by E^P = D_P E D_P, for D_P a diagonal sign matrix on sites (one for each panel).

Notation: mutation at k replaces b_xy (x, y ≠ k) by b_xy + h(b_xk, b_ky), where h(p,q) = (|p|q + p|q|)/2, and
negates row and column k. Three identities are used throughout:

  h(−p, −q) = −h(p, q),  h(p, q) + h(p, −q) = p|q|,  h(p, q) + h(−p, q) = |p|q.

## Step 1. Block letters map checkpoints to checkpoints

**Claim.** At a checkpoint, the block letter (L, i) gives a checkpoint with X ↦ R_i·X, and (R, i) gives X ↦ X·R_iᵀ,
where

  R₁ = [[−1,0],[4,1]],  R₂ = [[1,4],[0,−1]].

*Proof.* The four vertices of a block are pairwise non-adjacent (E vanishes inside a block). So mutating one of them
doesn't change any entry incident to another, and the four corrections to an outside entry b_xy are computed from the
original entries and add up. Fire block (L, i). Let j be the other left block, and write
x = (P_x, j_x, τ_x, η_x) and y = (P_y, j_y, τ_y, η_y).

- *x, y both in the left panel, outside block i.* The vertices (L,i,σ,+) and (L,i,σ,−) contribute h(εp, εq) for
  ε = ±1, which cancel by the first identity.
- *x, y both in the right panel.* b_{x,(L,i,σ,ε)} = −στ_x·X_{i j_x} and b_{(L,i,σ,ε),y} = στ_y·X_{i j_y} don't depend
  on ε. The terms with σ = ±1 are h(−p, q) and h(p, −q), whose sum is 0.
- *x = (L, j, τ_x, η_x) and y in the right panel.* Here b_{x,(L,i,σ,ε)} = η_x ε·E^L_{jτ_x, iσ}, while
  b_{(L,i,σ,ε),y} = στ_y·X_{i j_y} doesn't depend on ε.
  - Summing over ε (third identity) gives Σ_σ |E_{jτ_x,iσ}|·στ_y·X_{i j_y}.
  - Since |E_{jτ,iσ}| is 8 for σ = τ and 4 otherwise, Σ_σ σ|E_{jτ,iσ}| = 4τ.
  - So Δb_xy = 4·τ_xτ_y·X_{i j_y}. In terms of X: row j of X gains 4 × row i.
- *Entries at the fired vertices* are negated. Between panels this negates row i of X. Within the left panel it flips
  the sign D_L at the two sites of block i, so the within-panel form is kept.

So X ↦ R_i·X (negate row i, then add 4 × row i to row j), and the result is a checkpoint. The right panel is the same
with the roles of rows and columns exchanged, which gives X ↦ X·R_iᵀ. ∎

Along the sequence, after N periods,

  X_N = 4·Cᴺ(Cᵀ)ᴺ,  C = R₂R₁ = [[15,4],[−4,−1]] (det 1, trace 14).

C has infinite order, so the mutable parts B^(16N) are pairwise distinct.

## Step 2. The two frozen rows are exact negatives at every block endpoint

**Claim.** Let r be a frozen row with entries r_{(L,j,τ,η)} = τ·y_j and r_{(R,·)} = 0, for some y ∈ ℤ². After the
block letter (L, i), r has the same form with y replaced by R_i·y. After a right block letter, r is unchanged.

*Proof.*
- *(L, i).* The fired entries are negated, so y_i ↦ −y_i.
  - For a left vertex z = (L, j, τ, η) with j ≠ i, the correction is Σ_{σ,ε} h(σy_i, εη·E_{iσ,jτ}). Summing over ε
    (second identity) gives Σ_σ σy_i·|E_{iσ,jτ}| = 4τ·y_i. So y_j ↦ y_j + 4y_i.
  - For a right vertex z, the correction is Σ_{σ,ε} h(σy_i, στ_z·X_{i j_z}). This vanishes, because the σ = ±1 terms
    cancel by the first identity.
- *Right block letter.* r is 0 at every fired vertex, and h(0, ·) = 0, so nothing changes. ∎

So y evolves **linearly**, by the matrices R_i. The rows a and −a start with y = (1,1) and y = (−1,−1), so at every
block endpoint they are still exact negatives, y^(t) and −y^(t). Moreover y^(t) ≠ 0, since each R_i is invertible.
Take a left vertex whose block value y_j^(t) is nonzero: it sees a positive and a negative entry, so it is not
sign-coherent. So **Q^(t) is not sign-coherent at any block endpoint t ∈ 4ℕ.**

(With only the frozen row a this already fails: the right-panel entries of a are 0 at every block endpoint, so those
eight vertices are never adjacent to the frozen vertex.)

The other hypotheses:
- reduced: consecutive letters are distinct vertices;
- balanced: each vertex occurs once in every 16 steps;
- connected: the mutable part is connected and both frozen rows are nonzero.

## Step 3. The sequence is monotone on the mutable part

We show that every mutation word w taking B₀ to the labelled matrix B^(16N) has |w| ≥ 16N, which is the length of our
walk. Then every prefix is a geodesic as well: a shorter word to any intermediate matrix, followed by the rest of the
walk, would reach B^(16N) in fewer than 16N steps. So d(B₀, B^(t)) = t for all t.

Throughout, a word w is equipped with a **transported kernel vector**: start from v = 𝟏 and, at each mutation k, set
v_k ↦ −v_k + S_k, where S_k = Σ_x [b_xk]₊ v_x is the budget. Since Bv = 0, also S_k = Σ_x [b_kx]₊ v_x, and Bv = 0 is
preserved. A step at k is an **ascent** if S_k > 2v_k and a **descent** if S_k < 2v_k. Mutation at k leaves S_k
unchanged (because Bv = 0), so it turns an ascent at k into a descent at k and vice versa.

**(a) Kernel vectors at a checkpoint are constant on blocks, and so are budgets.**
- Fix a site (P, i, σ). Subtract the kernel equations at its two vertices ε = ±1.
  - The cross-panel terms don't depend on ε, so they cancel.
  - The within-panel terms give 2·Σ_{j,τ} E^P_{iσ,jτ}·w_{jτ}, where w_{jτ} = v_{(P,j,τ,+)} − v_{(P,j,τ,−)}.
  - So E^P·w = 0. E^P is invertible (det E^P = det(H)² = 48²), so w = 0: v is constant on every site.
- With v constant on sites, the within-panel terms vanish. The remaining left-panel equations read
  σ·Σ_j X_ij·2(v_{(R,j,+)} − v_{(R,j,−)}) = 0. X is invertible, so v is constant on each right block.
- The right-panel equations, using Xᵀ, give the same for the left blocks.

Conversely, every block-constant vector lies in the kernel: each row sums to zero against it because the factor η or τ
sums to zero. So at every checkpoint the kernel consists exactly of the block-constant vectors, and has dimension 4.

For a block-constant v, the budget of a vertex in left block i is

  S = 12·v_{L,j} + Σ_{j′} 2|X_{ij′}|·v_{R,j′}   (j the other left block),

independent of σ and ε, and similarly in the right panel. At B₀ with v = 𝟏, every budget is 12 + 8 = 20 > 2. So
(B₀, 𝟏) is a **strict source**: v > 0, Bv = 0, B even, and every vertex is an ascent.

**(b) No step is neutral.**
- Mutation adds 0 or a product of two entries, so entries ≡ 0 (mod 4) stay ≡ 0 (mod 4).
- Then S_k ≡ 0 (mod 4), so v_k ↦ S_k − v_k keeps every coordinate odd.
- So S_k ≡ 0 ≢ 2 ≡ 2v_k (mod 4), and S_k ≠ 2v_k always: every step is a strict ascent or a strict descent.

**(c) Positivity.** Along any word starting from a strict source, the transported v satisfies v ≥ 𝟏 coordinatewise.
This is `KDesc.run_ge` (Lean, any corank). It is Tang's normalization: every word can be replaced by a nondecreasing one
with the same endpoint state.

**(d) Distinct descents are non-adjacent.** Suppose j ≠ k are both descents at a positive state and b_jk ≠ 0, so
|b_jk| ≥ 4 by (b). Since both sides of each budget are equal, S_k ≥ |b_jk|·v_j ≥ 4v_j and S_j ≥ 4v_k. Then
2v_k > S_k ≥ 4v_j and 2v_j > S_j ≥ 4v_k, which is a contradiction.

**(e) A shortest word consists of ascents only.** Let w be a shortest word from B₀ to some B, and suppose its first
descent is the letter d, at position p.
1. The letter k′ at position p − 1 was an ascent, so at the state before d it is a descent.
2. If d = k′, then μ_d μ_{k′} = id, so w can be shortened. That contradicts minimality.
3. Otherwise, by (d), b_{k′d} = 0. So μ_d and μ_{k′} commute (on the matrix and on v), and d is still a descent one
   step earlier: its budget and v_d don't involve vertex k′.
4. Repeating moves d further back. Either it meets an equal letter and cancels, contradicting minimality, or it reaches
   B₀, where there are no descents.

So w consists of strict ascents. Equivalently, read backwards, w is a chain of strict descents through positive states.

**(f) A shortest word to a checkpoint can be regrouped into block letters without changing its length.** Let w be a
shortest word from B₀ to a checkpoint B, and read it backwards: by (e), this is a chain of descents. Let k be its
first letter.
1. By (a), the transported v at B is block-constant and all budgets in k's block are equal. So all four vertices of
   k's block are descents at B, and they are pairwise non-adjacent.
2. A not-yet-fired companion j stays a descent as the backward word proceeds. Each letter fired before j is a descent
   at the same state as j, so by (d) it isn't adjacent to j, and neither S_j nor v_j changes.
3. j must eventually occur, because otherwise it would be a descent at B₀, which has none.
4. Since every intermediate letter had zero incidence with j, j commutes back to the front. Swapping commuting letters
   keeps every step's type, and the states it passes through are still reachable from B₀, so positive by (c).
5. Doing this for all three companions makes the backward word start with a whole block letter. By Step 1 this leads
   to a checkpoint again, with a block-constant transported vector, and the rest is still a chain of descents to B₀.
6. Iterating rewrites w as a sequence of block letters, with the same length.

**(g) Counting block letters.** By (f), a shortest word to B^(16N) can be taken to consist of block letters. Left
letters and right letters commute in their effect on X (left versus right multiplication). So by Step 1 the final
coupling is X = 4·g·h, with g ∈ G = ⟨R₁, R₂⟩ the product of the left letters and h ∈ Gᵀ the product of the transposed
right letters. Equating with X_N = 4·Cᴺ(Cᵀ)ᴺ gives

  C⁻ᴺ·g = (Cᵀ)ᴺ·h⁻¹ ∈ G ∩ Gᵀ.

*Claim: G ∩ Gᵀ = {I}.*
- By direct multiplication, R_iᵀ·F·R_i = F for F = [[2,4],[4,2]], so every x ∈ G satisfies xᵀFx = F.
- If x = yᵀ ∈ Gᵀ, then yᵀFy = F gives xᵀF⁻¹x = F⁻¹. So x also preserves adj(F) = det(F)·F⁻¹ = [[2,−4],[−4,2]].
- An element of G ∩ Gᵀ therefore preserves F + adj(F) = 4I, i.e. xᵀx = I. So it is an integral orthogonal matrix: a
  signed permutation.
- The generators R_i are ≡ diagonal (mod 4), hence so is all of G. A signed permutation that is diagonal mod 4 is
  diagonal, i.e. diag(±1, ±1). Preserving the off-diagonal entry 4 of F forces ±I.
- Every determinant-1 element of G is an even word in the involutions R₁, R₂, hence a power of C. Since tr C = 14, no
  power of C equals −I. ∎

Hence g = Cᴺ and h = (Cᵀ)ᴺ. C has infinite order, so G ≅ C₂ * C₂ is freely generated by R₁ and R₂, and the unique
reduced word for Cᴺ = (R₂R₁)ᴺ has length 2N. So at least 2N left letters and 2N right letters are needed: at least
4N block letters, i.e. 16N mutations. Therefore d(B₀, B^(16N)) = 16N, and by the prefix argument M is monotone on the
mutable part. ∎

## Conclusion
- The quiver above with the sequence (1, 2, …, 16)^∞ is reduced, balanced and monotone on the mutable part.
- The frozen configuration is not sign-coherent at any block endpoint.
- So eventual sign coherence fails in its mutable-part form. Since mutable-part monotonicity implies monotonicity in the
  principal-coefficient exchange graph, it also fails as literally stated by Gekhtman–Nakanishi (Conj. 2.3) and
  Burcroff–Neville (Conj. 7.2).

## Checks and status
- `esc_counterexample_check.py`, exact integer arithmetic over three periods (48 mutations):
  - the all-ones vector is in the kernel; budgets are 20; entries are ≡ 0 (mod 4);
  - corank 4 at the source and at the 3-period checkpoint;
  - every block endpoint has the checkpoint form, and X follows R_i·X and X·R_iᵀ exactly, giving X = 4C³(Cᵀ)³;
  - a and −a are exact nonzero negatives at every block endpoint;
  - every single mutation is a strict ascent.
- The same script shows that the principal C-matrix has no zero entries from the second period on, and its minimum
  |entry| grows: 1.3·10⁸, then 3.1·10²¹, then 2.6·10³⁹. So the example appears to satisfy even GN's Remark 2.4(3)
  condition ("every C-entry → ∞"). This is numerical only; no proof is known.
- In Lean: only (c) (`KDesc.run_ge`). The rest is elementary and close to the existing pair-extraction development, so a
  formalization looks feasible.
- Open: the smallest rank of a counterexample. GN prove rank 2 and Burcroff–Neville prove rank 3 (mutation-abundant);
  ranks 4–15 are open.
