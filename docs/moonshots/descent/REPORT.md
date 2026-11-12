# Descent length at seed orders — report (2026-11-11)

(Written by the descent moonshot agent; saved by the parent session because the agent could not create the file.)

## Question
How many steps does the greedy `Descent` take at a seed order σ with a generic axis value s? Is the count polynomial in (n, log β), in (n, β), or in the mutation distance? The only proven bound so far is N_* = n(1+R_*)^n from Lemma caps(a), where log R_* ≤ 5n⁴ log(n(1+β)).

## Findings

1. **Theorem H′ — depth potential (PROVED).** Put D(Γ) = Σ_i dp(Lγ_i), the total Brink–Howlett depth of the transported basis, taken with respect to the chamber of φ.
   - Every greedy step lowers D by at least 1.
   - Hence steps ≤ Σ_a (dp(w_a) − 1), where w_a are the c-vectors, made φ-positive.
   - The right-hand side can be read off the output. Since depth is at most height, it is also at most ‖G_out⁻¹‖₁ − n.
   - Only the setting of Prop descent is used (transport, Lemma tits, Dyer's theorem). Theorem M is not used.
   - Tightness: steps/(D₀ − n) has maximum 1.00 and mean 0.75 over 17,217 steps.

2. **Corollary for Theorem D (PROVED, under the same hypotheses as Theorem explicit, including Theorem M through R_*).**
   - In Lemma caps(a), N_* can be replaced by N′_* = n²R_* − n.
   - Then the operation bound becomes T(B) ≤ (n(1+β))^{6n⁴}, instead of (n(1+β))^{8n⁵}.

3. **Theorem L — lower bound (PROVED; the closed forms were computed with sympy).**
   - Family: cyclic triangle with weights (2, k, k+2), k even. So β = k+2. The mutation distance to an acyclic quiver is k/2 (checked by BFS for k ≤ 14).
   - At a seed order, for every generic s > 1, which covers the solver's whole grid s_1..s_2n, `Descent` takes at least k/2 = (β−2)/2 steps.
   - Hence no bound polynomial in (n, log β) holds for `Descent`.
   - Exact counts: k/2+1 steps at s_1..s_3 and k/2+3 at the other grid points, checked for k ≤ 640.

4. **Accelerated descent, `code/acc.py`.**
   - Method: detect a periodic run whose period matrix E satisfies (E−I)² = 0, and apply E^m in one step ("Euclid with division").
   - PROVED:
     - every macro-step is a chain of admissible moves, so soundness (Theorem A) is kept;
     - the run still ends at the simple system of the axis chamber at seed orders;
     - the number of iterations is at most D₀ − n.
   - COMPUTED: 6–20 iterations on every affine family tried, for k up to 640. On random inputs the iteration count grows roughly like log β.
   - CONJECTURED: the iteration count is poly(n, log β).

5. **Growth laws for plain `Descent` (COMPUTED).**
   - steps ≈ 0.75·(D₀ − n).
   - The minimum over the s-grid is close to L, the length of the random mutation path that produced the input: the difference lies in [−15, 11].
   - The spread within one axis period is at most (n−1)².
   - Steps grow linearly in β only along affine ("cusp") directions.
   - CONJECTURED: steps ≤ poly(n)·(1+β).

6. **Non-seed orders (rule PROVED; hard cases COMPUTED in exact arithmetic).**
   - N′_* is a valid a priori cap.
   - Rejection rule: if n+1 grid values with distinct s² each give an outcome impossible at a seed order, the order is not a seed order. Impossible outcomes are: stuck; obtuse but not triangular; walk without certificate. The rule uses Lemma nostuck and Lemma transport(c), which says at most n values of s² are non-generic.
   - **c9 = (−2,1,0,−1,1,2,−1,2,1,1)**, undecided in the writeup's §7: each of its 5 Λ(B)-classes has at least 6 stuck grid values, found in under 0.7 s per class. So c9 is **not mutation-acyclic**. This uses Lemma nostuck and Corollary 7.4, not Theorem M.
   - **c4**: 5 of 7 classes are rejected on the grid, and the other 2 after 12 extra rational values of s. So c4 is NO, which agrees with the writeup.

## Proofs

**Setting.**
- σ is a seed order with transport L, and φ is generic with finite Inv.
- P = P_φ and Π = Π_φ, as in Prop descent. We write γ_i for Lγ_i; all of them lie in P.
- Depth: for β ∈ P, dp(β) = min{ℓ(w) : w(β) ∉ P}. So dp(π) = 1 for π ∈ Π.
- A move with α = (γ_i, γ_j) > 0 replaces γ_i by ε(γ_i − αγ_j), which lies in P.
- Case 1 means ε = +1; case 2 means ε = −1.

**Lemma F (folding).** If x, y ∈ P and (x, y) < 0, then dp(x) < dp(s_y x).

*Proof.*
- Put z = s_y x. Then z ∈ P, because φ(z) = φ(x) + |(x,y)|·φ(y) > 0.
- Take w with ℓ(w) = m = dp(z) and w(z) ∉ P. Since w(z) = w(x) + |(x,y)|·w(y), at least one of w(x), w(y) is not in P.
- (i) Suppose w(x) ∉ P.
  - Write w = s_π w″ with ℓ(w″) = m−1. By minimality w″(z) ∈ P, so w″(z) = π.
  - If w″(x) were in P, the same argument would give w″(x) = π, so x = z. That contradicts (x, y) ≠ 0.
  - Hence w″(x) ∉ P and dp(x) ≤ m−1.
- (ii) Suppose w(y) ∉ P.
  - Write w = s_{π_1}⋯s_{π_m} and put y_r = s_{π_{r+1}}⋯s_{π_m}(y). Let t be the largest index with y_{t−1} ∉ P.
  - Then y_t ∈ P, which forces y_t = π_t.
  - With v = s_{π_{t+1}}⋯s_{π_m} we get s_{π_t} = v s_y v⁻¹. So w s_y equals the word for w with s_{π_t} deleted, which has length ≤ m−1.
  - Moreover (w s_y)(x) = w(z) ∉ P, so dp(x) ≤ m−1. ∎

**Lemma R (dihedral rays).** Let x, y ∈ P with α = (x, y) ≥ 2. Suppose x′ = αy − x ∈ P and φ(x′) < φ(x). Then dp(x′) < dp(x), and also ht_Π(x′) < ht_Π(x).

*Proof.*
- **Setup.**
  - W′ = ⟨s_x, s_y⟩ is infinite dihedral: on span(x, y), the product s_x s_y has trace α²−2 ≥ 2 and is not the identity.
  - Dyer's theorem gives canonical roots β_1, β_2 ∈ P with c = −(β_1, β_2) ≥ 2.
  - Define u_0 = 0, u_1 = 1, u_{k+1} = c·u_k − u_{k−1}. This sequence is strictly increasing. Cassini's identity u_{k+1}² − u_k u_{k+2} = 1 shows that u_{k+1}/u_k is strictly decreasing.
  - Put a_k = u_{k+1}β_1 + u_kβ_2 and b_k = u_kβ_1 + u_{k+1}β_2 (the two "rays").
  - Then s_{β_1} b_k = a_{k+1}, s_{β_2} a_k = b_{k+1}, and Δ(W′) ∩ P = {a_k, b_k}.
- **(D1)** (a_k, b_l) = u_{k+l} − u_{k+l+2} < 0.
  - Proof: apply s_{β_1} or s_{β_2} to reduce one index to 0.
  - Consequence: roots with positive pairing lie on one ray. Since (x, y) > 0 and (x′, x) = α²−2 > 0, the roots x, y, x′ lie on one ray.
- **(D2)** Consecutive differences along a ray have positive β-coefficients. So both φ and ht increase strictly along each ray.
- **(D3)** For any w ∈ W, the set of roots in Δ(W′) ∩ P that w sends out of P is an initial segment of a single ray.
  - Proof: ψ = φ∘w is monotone in sign along each ray, by the monotonicity of u_{k+1}/u_k, and N(ψ) is finite.
  - Take w minimal for a_{k+1}. The "last letter" argument from Lemma F then gives dp(a_k) < dp(a_{k+1}).
- **Conclusion.** By (D2), x′ has the smaller index on the common ray. Then (D3) and (D2) give both claims. ∎

**Proof of Theorem H′.**
- Case 1: γ_i = s_{γ_j}(new γ_i), with (new γ_i, γ_j) = −α < 0. Lemma F applies.
- Case 2 with α ≥ 2: Lemma R applies.
- Case 2 with α = 1: the greedy rule never chooses this move. Here h_i < h_j < 2h_i, where h is the φ-height. The reverse move (j, i) lowers the height by h_i, which is more than the 2h_i − h_j of move (i, j).
- At the end Γ = Π and D = n. ∎

**Proof of the Corollary.**
- By the proof of Lemma caps(a), every Π-coordinate of every w_a is at most R_*. So D₀ ≤ n²R_*.
- In the counting of Theorem explicit, log N′_* ≤ 5n⁴L + O(log n) and log m_* ≤ 4n⁴L, where L = log(n(1+β)).
- Hence log T ≤ 6n⁴L.

**Proof of Theorem L.**
- **Data.** Take b₀₁ = k+2, b₀₂ = −k, b₁₂ = 2 and σ = (0,1,2). Then:
  - U = [[1, −k−2, k], [0, 1, −2], [0, 0, 1]].
  - The Coxeter polynomial is (x+1)(x²−6x+1), so ρ = 3+2√2.
- **Normalisation.**
  - `Spectral` takes rows of the adjugate. These equal (12+8√2)·l^±, where l^± are the left eigenvectors normalised by l(e₀) = 1.
  - The sign rule then flips λ_−, so φ_s ∝ s·l⁺ − s⁻¹·l⁻.
- **Exact ratios** (sympy), with δ = e₁+e₂:
  - l⁺(e₁)/l⁺(δ) = k/2 + 2 + √2 and l⁻(e₁)/l⁻(δ) = k/2 + 2 − √2.
  - l⁺(e₁), l⁺(δ) > 0 > l⁻(e₁), l⁻(δ).
- **Consequences for every s > 0:**
  - φ_s(e₁) > 0 and φ_s(δ) > 0.
  - φ_s(e₀) ∝ s − 1/s.
  - r(s) = φ_s(e₁)/φ_s(δ) lies in [k/2 + 0.58, k/2 + 3.42].
- **Pairings.** δ is isotropic and orthogonal to e₁ and e₂. Also (e₀, e₁) = −(k+2) and (e₀, δ) = −2.
- **Trajectory for s > 1.**
  - Put x_j = e₁ − jδ. The initial basis is (e₀, x₀, x₁).
  - Before step t the basis is (e₀, x_{t−1}, x_t).
  - (x_{t−1}, x_t) = 2, and (e₀, x_j) = −(k+2) + 2j ≤ 0 as long as j ≤ k/2 + 1.
  - So the only admissible move is x_{t−1} ↦ |x_{t+1}|, and the greedy step is forced.
  - This phase lasts min(⌊r⌋, k/2 + 1) ≥ k/2 steps.
- **Seed order for all k.** Put K = k/2 + 1 and G = [[1,0,0], [0, K, K+1], [0, 1−K, −K]].
  - G is reached by moves, and det G = −1.
  - Its Gram matrix is [[1,−2,0], [0,1,0], [0,−2,1]], which is unitriangular with nonpositive entries after reordering.
  - G⁻¹ = G is sign-coherent and satisfies StOk.
  - So by Theorem A, σ is a seed order for every k. ∎

## Experiments
- **Method.** Seed orders come from tracked c-vectors (`dlib.seed_order`).
- **Exactness.** The float mirror `dlib.descent_f` gives the same bases and step counts as the exact `M.descent` on the samples checked.
- **Grid.** s₀ = 1 gives exact zero heights and is skipped.

| Script → data | Result |
|---|---|
| `e3_random.py` → `e3_a.jsonl` (1039 wild inputs, 9818 descents, n = 3..6, L ≤ 15) | All descents obtuse and triangular; 0 violations of the bound. |
| ″ | Max steps 14 / 21 / 27 / 47 and means 3.6 / 6.2 / 9.2 / 13.1, for n = 3 / 4 / 5 / 6. |
| ″ | Mean of the minimum over s, for L = 0..15: 0.6, 1.2, 2.1, 2.7, 3.5, 4.4, 6.0, 7.8, 9.2, 10.5, 14.3. |
| ″ | Spread over one period ≤ 4 / 9 / 16 / 23 for n = 3 / 4 / 5 / 6. |
| `dlib.dp_profile` (17,217 steps) | D decreases strictly at every step. The height version has mean ratio 0.27. |
| `lemmaF_check.py` | 11,563 random tests of Lemmas F and R, no failures. |
| `e11_bign.py` → `e11.jsonl` | n = 7: max 32 steps, mean 11.6. n = 8: max 44, mean 15.6. |
| `fam.py`, `e2_affine.py` | (2,k,k+2): k/2+1 or k/2+3 steps. |
| ″ | K2+1: 2k−2 to 2k steps; β = 4k−3; BFS distance 2k−2. |
| ″ | Ã₂+1: about 3k steps; BFS distance 3, 5, 7, 8 for k = 2..5. |
| ″ | Ã₃+1: about 4k steps. All families are linear in β. |
| `e7_acc.py` → `e7_a.jsonl` | Mixed families (affine translation, then random mutations): greedy up to 1286 steps, accelerated ≤ 20 iterations. |
| ″ | Random inputs: same end basis as greedy; accelerated mean 8 → 21 iterations as log₁₀β goes 0 → 50. |
| `e9_theta.py` | Taking s² = geometric mean of the walls −λ_−(e_a)/λ_+(e_a) gives about the grid minimum. For n = 6: 6.2 steps, against min 5.9, mean 12.9, max 20.1. |
| `e6_nonseed.py` → `e6_a.jsonl` (135 YES inputs) | Certifying orders: ≤ 22 steps. |
| ″ | Non-certifying orders: max 118 steps, none reaches the 3000 cap. 32 runs got stuck, all at orders where sym(U) has two negative eigenvalues. |
| `e8_hard.py`, `e10_exact_hard.py`, `e10b.py` → `e8_hard.out`, `e10_c9.out`, `e10_c4.out` | c9 and c4 decided NO as in Finding 6. |

Side remark (COMPUTED): in the descent chamber at a seed order, the smallest certifying |m| can be 2.
- Example: B = (−1,0,0,−1,2,−1), σ = (2,1,0,3), s = s₈.
- `decide` still returns m = 0 for this B, at a different order.

## What is needed next
1. **An a priori bound on D₀**, either poly(n)·(1+β) or poly(n)·(d+1) for a good choice of s, where d is the mutation distance.
   - The data suggest D₀ ≈ 1.3·L at the best s.
   - Depth relative to the initial acyclic seed grows much faster, about 25·log₁₀ max|C| (`e4_cdepth.py`). So the argument must use the axis chamber next to the seed.
2. **A poly(n, log β) bound for the accelerated descent.** This needs a "thick–thin" argument with two parts, both open:
   - outside affine parabolic subsystems, log-heights shrink geometrically;
   - inside them, runs are periodic with bounded period and (E−I)² = 0.
3. **Changes to `mutation_acyclic.py`** (not made here, as the rules require):
   - the n+1 rejection rule;
   - the geometric-mean starting value of s;
   - the accelerated descent;
   - the cap N′_*.
