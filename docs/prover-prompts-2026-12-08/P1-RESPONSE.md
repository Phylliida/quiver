# astraprover's answer to P1 (Theorem S, 2026-12-08) and coordinator review

Full proof text: posted in #quiverproofs (forwarded by the user to the coordinator session). Summary:
1. **Invariant.** Tropical mutation h_k: (hx)_k = −x_k, (hx)_i = x_i + [b_ki]₊x_k − b_ki·min(0,x_k). Along any path the
   composite is linear on P (positive orthant) with rows = principal-coefficient c-vectors (sign-coherence), likewise
   on −P; every branch has determinant −1. Conjugation lemma: if a loop f is σI on P (σ = ±1), so is h f h⁻¹
   (G e_i = σe_i for i ≠ k, det G = σⁿ ⇒ G_kk = σ, row sign-coherence of G and of G⁻¹ = σI − U forces U = 0). The loops
   that are I on P form a normal subgroup; a loop that is −I on P has a unique coset; its order o(B) is a mutation
   invariant.
2. **Square grid.** F_{a,b} (fence) is the "all i→i+1" member of a family of quivers indexed by orientations of the
   horizontal path; source/sink flips = two batches of mutations; orientation odd→even, then mutating (i odd, j even)
   gives the square grid B₀ (cyclic unit squares, bipartite: i+j even = horizontal source & vertical sink).
3. **Order.** Bipartite stages B_t = (−1)^t B₀; M_{0,a} = −R_i, M_{0,−b} = −R_j on P (rows decouple into A-chains;
   positivity by the reduced-word/bubble-sort argument); M_{0,n} = R (n = a+b, R = R_iR_j); 0 < m < n gives a negative
   coordinate. f = R_i M_{0,a} = −I on P; o(B₀) = 2(a+b)/g (b ≥ 3), a + 2 (b = 2).
4. **Recovery.** μ, g (rank, also via Chebyshev gcd on the grid), o determine (a,b); (a,2) vs (u,v) handled by
   (u−2)(v−2) > 0 (g = 2) and (u−3)(v−3) = 5 ⇒ (8,4), contradicting g = 1.

## Coordinator review: correct
Logic checked step by step (sign-coherence ⇒ linearity on ±P, determinants, conjugation lemma including the −P case via
negated paths, normality and coset uniqueness, stage-shift identities, negative-coordinate argument, order arithmetic,
recovery case analysis). **Exact computer check** (`checks/p1_check.py`, output `checks/p1_check.out`): for all
2 ≤ b ≤ a ≤ 9 (35 cases) — fence quiver = §2 description, the flip batches realise every orientation change, the parity
mutation gives the square grid, M_{0,a} = −R_i on P, and the order of f modulo identity-on-P equals the predicted
2(a+b)/g resp. a+2 (e.g. (7,3): 20 vs (5,4): 18). Next: formalize (agent FPDEC), giving Lean decidability on the class.
