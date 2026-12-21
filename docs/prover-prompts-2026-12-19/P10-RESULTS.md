# P10 results: totally linearly proper (TLP) orders (2026-12-19)

Prompt: `P10-TLP-ORDERS.md`. The prover (counter-machine-quiver, #quiverproofs) sent two answers, quoted verbatim at
the end. Status tags: **[checked]** = every step verified by hand and by an exact computation; **[gap]** = needs a
missing argument; **[open]**.

## Results

1. **[checked] Tearings of topological orders are TLP (acyclic B).** Let ≺ be a topological order of an acyclic B and
   cut it into a prefix P and a suffix Q. Start from the acyclic seed B′ = B with all arrows between P and Q reversed
   (topological order Q, P) and mutate the vertices of P as sinks, in reverse order of ≺. Each mutated column of C is
   still e_k, so C ends as diag(−1 on P, +1 on Q), the quiver is B, and the Gram order is (Q, P). So (Q, P) is a seed
   order, and seed orders are TLP: [NT, Thm 5.2] gives linear properness at every seed, and the seed order of μ_k(t)
   is μ_k^{s}(order of t) with s = the sign of c_k (exact check: 410/410 steps, `checks/p10_seedmove_check.py`).
2. **[checked] Counterexample to [NT, Cor 1.31], exponential.** For the star with k incoming leaves and one outgoing
   leaf (any weights; weight 2 makes it wild), the linearly proper classes are the 2^k classes with the outgoing leaf
   after the centre (any subset of incoming leaves after it) and the one class with all leaves before the centre.
   All of them are tearings of topological orders, so the star has exactly 2^k + 1 = 2^{n−2} + 1 TLP classes. For
   k = 2 no cyclic ordering has all five among its tearings.
3. **[checked] Theorem L2.** Every TLP class contains a tearing of a vertex-proper cyclic ordering with
   the totally proper windings. Proof: the winding inequality 2w(C) + b(C) ≥ 1 for every nonempty closed walk, then the
   graph G′ (class orientation plus z ≺ x for every 2-path x → y → z with exactly one backward arrow) is acyclic.
   Exact check: 2,012 (n = 5) and 526 (n = 6) classes, 0 failures (`checks/p10_check.py l2`).
   The input "a TLP class has the prescribed windings" needs the cyclic closure of a TLP order to be totally proper
   ([NT, Prop 1.27] states only "B TLP ⇒ B totally proper", without proof). **[checked]** Proved in `P10-PROOF.md`,
   §"The cyclic class": linear μ_i^± closes to FN's proper mutation, two representatives proper at k give the same
   cyclic wiggle class after mutation (degrees differ by a potential; FN Thm 2.14), so every class in the proper
   mutation class is the closure of a TLP realization.
4. **[checked] Acyclic B: TLP classes = tearings of topological orders** (`P10-PROOF.md`, Proposition), equivalently
   d(i → j) = h_j − h_i with h ∈ {0, 1} on each component (d = 1 on arrows going backward). Necessity: windings 0, so
   d integrates to a potential h; if its range is ≥ 2, a shortest path from level m to level m + 2 is an induced path
   whose end arrows are cut along the traversal; TLP restricts to induced subquivers; the forced μ^+ at the second
   vertex shortens the obstruction; length 2 violates linear properness. Hand-checked; exact data: 40/40 (n = 4,
   depth 5) and 15/15 (n = 5, depth 4) acyclic quivers with TLP(d) equal to the tearings (`checks/p10_acyc*.txt`).
   This also gives a linear-time test for acyclic B.
5. **Question Q** (general mutation-acyclic B). "Prescribed windings and no consecutive backward arrows" is not
   sufficient (tree 3 → 1 ⇒ 2 ⇒ 0, order 0 ≺ 1 ≺ 2 ≺ 3).
   * **[checked] Difference polytope** (`P10-PROOF.md`, "A difference-inequality description"): fix a reference order
     in the totally proper cyclic class with degrees g; every order of the class has degrees g_ij + p_j − p_i, and
     the TLP classes are exactly the integral p with p_i − p_j ≤ D_ij, where D_ij = min over words of the shortest-
     path bounds of a difference-constraint system along the word; at most n(n − 1) words suffice. Hand-checked;
     consequence "TLP classes closed under pointwise min/max of potentials" held on 40 random inputs, 18,540 pairs
     (`checks/p10_lattice_check.py`). So the TLP classes form a distributive lattice.
   * **[open]** Computing the table D (bounding the lengths of the n(n − 1) words) in polynomial time.
   * **[checked] Test words can be exponentially long** (`P10-PROOF.md`, last section; hand-checked: the central
     formula D(t; p, q) → D(t; tp − q, p) gives B_m → B_{m−1}, the complete-support region invariant, the support
     classification within m moves, and linear properness of every class with the prescribed windings on those
     supports): a →(2) b, b →(m+1) x →(m) a,
     b →(m+3) y →(m+2) a. The class of x ≺ a ≺ b ≺ y is not TLP, mutation-acyclic witness (ab)^… then y; exact:
     the first failing depth is exactly m + 1 for m = 1, …, 6 (alternating a, b lowers m by one per step). So listing
     test words cannot give a polynomial algorithm; an accelerated (Euclid-type) computation of D would be needed.
   * **[checked] Seed orders are not enough.** A: 0 → 1 → 2, 0 → 2 (weights 2), B = μ_0μ_1A: 0 →(2) 1 →(10) 2 →(6) 0.
     The class of 1, 2, 0 is TLP but is not the noncrossing order of any seed reached from an acyclic initial seed
     (`P10-PROOF.md`, last section: unique reduced path from acyclic seeds, sign dominance (p, q, −r) along source
     steps). Exact: TLP up to depth 12 = 3 classes, seed orders (words ≤ 10) = 2 classes, missing exactly 1, 2, 0.
     Random n = 4: seed orders ⊊ TLP for 4 of 30 inputs, persisting to TLP depth 11 (`checks/p10_seedorders_all.py`).
   * **[data] Free transport overshoots.** Transporting the tearings of an acyclic A along a word to B with every legal
     sign choice gives a superset of TLP(B), strictly larger for 16 of 40 random n = 4 inputs, never smaller
     (`checks/p10_transport_check.py`).


6. **[checked] Words on two indices, all ranks** (`P10-PROOF.md`, "Acceleration for words on two indices";
   `checks/p10_alternating.py`, `all_two_index_words`): polynomial bit time. Independent brute force over all words in
   {f, s}^L, L ≤ 9: 204/204 classes agree (`checks/p10_twoindex_compare.py`).
7. **[checked] Rank four is solved** (`P10-PROOF.md`, "Full recognition on at most four vertices"; `tlp_rank4`): on at
   most four vertices, TLP ⇔ prescribed windings and every two-index word passes; equivalently all frozen-pair bounds
   C_ij ≥ 0 in the order's own gauge. Hand-checked (covariance, extension across one mutation including sources and
   sinks, triangle inequalities). Width lemma drop rules checked numerically on 1,003 lines incl. 1,828 0,−,0 blocks
   and 296 r = 1 lines (`checks/p10_width_check.py`); direct table check: width ≥ 1, triangle inequalities, and
   "TLP ⇔ all C_ij ≥ 0" agreeing with `tlp_rank4` on 1,708/1,708 classes (`checks/p10_ctable_check.py`); `tlp_rank4`
   against brute-force TLP(d): 1,912/1,912 (`checks/p10_rank4_compare.py`).
8. **[checked] Rank five breaks both rank-four ingredients.** (a) Two-index words are not enough: B =
   [[0,-13,0,-111,6],[13,0,6,-3,-2],[0,-6,0,-56,3],[111,3,56,0,-19],[-6,2,-3,19,0]], order (0,4,3,1,2) passes every
   two-index word (prover's function and brute force to depth 10) but (4,1,3) fails. (b) Frozen-pair widths can be 0:
   triangles 1→0→3→1 (3,3,1), 2→3→4→2 (8,22,3), cuts 0→3, 2→3; freezing 1, 2 gives p₁ − p₂ ∈ [−1,0] at the start and
   [0,1] after μ₀, μ₄ (exact; mutation-acyclic by `mutation_acyclic.decide`). (c) The frozen-pair table violates
   the triangle inequality on the same quiver: C₂₁ ≤ 0 by (b); C₁₄ ≤ 0 from the directed path 4 →(2) 3 → 1 after μ₂
   (formal degree 1); C₂₄ = 1 because the edge 4 → 2 can never vanish under mutations at {0, 1, 3} (row gcds over
   {0, 1, 3} are 8 and 22, invariant, and b₄₂ = 3 changes by multiples of 176) and every two-path interval contains
   the edge interval. Checked by hand; exact: C₁₄ computation, and C₂₄ = 1 over all words on {0, 1, 3} of length ≤ 7
   with induced path tests of length ≤ 3. So frozen-pair bounds are not the exact TLP table for n ≥ 5.
   (d) Even their shortest-path closure is not enough (`P10-PROOF.md`, "The shortest-path closure …"):
   B = [[0,0,0,2,3],[0,0,1,1,−2],[0,−1,0,0,1],[−2,−1,0,0,2],[−3,2,−1,−2,0]], order (0,2,3,4,1). For every pair other
   than {1,2} the order's potential difference equals that of a seed order (acyclic initial seeds μ₁₂B and
   μ_{0,3,1,2,4}B), so it passes that pair's tests; for {1,2} the edge persists (mod 2: row 1 on {0,3,4} is supported
   on 3, row 2 on {0,4}, the only odd edge inside is 0–4, so b₁₂ stays odd). Yet the word (3,1,3,0) is forced
   (+,−,−,+) and ends with the successive cuts 1 → 4 → 2. Hand-checked; exact: mutation-acyclic, windings, both seeds
   (acyclic, c-vector matrices and seed-order cut sets as stated), the forced cut sets, lookahead TLP false at depth 4,
   and no frozen-pair violation over all complement words of length ≤ 6.
9. **[checked] Lookahead TLP ≠ online TLP from n = 5** (`P10-PROOF.md`, last section; hand-checked: the row formula
   b_ij = m_i (c_j)₃ along P-prefixes, the sign rule keeping 2 last / 4 first, the rejoin at the first 2 or 4, and the
   endpoint argument χ(c₄, c₂) = −3 + 8w₃ < 0, w₀² + w₁² − 3w₀w₁ = 0 ⇒ w = 0; exact: both acyclic seeds, their
   c-vectors and the seed-order cut sets {2 → 3}, {3 → 4} at Y). NT's definition lets the
   realization depend on the whole word ("lookahead"); the stronger "online" version must choose each sign before
   seeing the rest. Y = μ₁(bow tie): 0 →(3) 1 →(1) 3, 2 →(8) 3 →(22) 4 →(3) 2 (mutation-acyclic), order 0,1,2,3,4
   (only 4 → 2 cut). Exact: both proper moves at 1 exist; one fails on the continuation (2), the other on (0, 4);
   online TLP fails at depth 3, lookahead TLP holds at depths 1–5 (`checks/tlp_orders.good` vs `checks/tlp2.tlp2`).
   Argument: realize each word by the c-signs of one of two acyclic seeds, chosen by whether 2 or 4 is mutated
   first. In rank ≤ 4 and for acyclic B the two notions coincide (the proofs above are online).
10. **[checked] Exact forward update for the set of all lifts of a prefix** (`P10-PROOF.md`, "A bounded table for the
   set of lifts of a prefix"; `checks/p10_projection.py`): a reachable reference plus a normalized table of tight
   difference bounds in [0, n − 1]; one letter costs O(n²) operations (append one variable to a difference system and
   project), a letter stalls exactly when some a → k → b has both arrows cut in every lift, and a linearly proper
   endpoint is a shortest-path feasibility test. Hand-checked; independent comparison with brute-force reachable-state
   sets on random words with backtracking: 2,542/2,542 steps agree in the set of classes, stalls and endpoint test
   (n = 4: 1,759 steps; n = 5: 783 steps; `checks/p10_projection_compare.py`). So the prefix state is (matrix, table)
   with a table from a finite set; what remains is quantifying over all words (the matrices are unbounded).
11. **[checked] Weight-one pentagon comparison** (`P10-PROOF.md`, "Comparing the two routes through a
   weight-one pentagon"): for a → b of weight 1, the routes (a, b) and (b, a, b) + exchange of a, b reach the same
   matrix, and if both have lifts their endpoint sets M, N intersect, with M ∩ N = M ∩ {h₃ ≤ h₀ + 1} = N ∩ {h₂ ≥ h₁}.
   Independent brute force (`checks/p10_pentagon_check.py`): same matrix in all 1,200 cases (n = 3, 4, 5), and
   M ∩ N ≠ ∅ in all 1,131 cases where both routes have lifts; neither set contains the other in general (M ⊋ N in 136
   cases, N ⊋ M in 334). Height formulas (signs s = 0 plus, 1 minus): short route (h₀ + s₁, h₁ + s₂), long route
   (h₁ − 1 + s₁ + s₃, h₀ + s₂). Independent sign-tracked brute force written from the statement
   (`checks/p10_pentagon_heights.py`), 1,144 cases with lifts on both routes (n = 3, 4, 5): heights → labelled endpoint
   class is well defined and injective on both routes jointly, M ∩ N ≠ ∅, and both identities hold, with no failure. In the item 8(d) example the short route (1, 3) has two endpoint classes and the long route
   (3, 1, 3) one; only the extra short-route class continues at 0 to a linearly proper endpoint (exact). So route
   choice matters for lookahead TLP even between pentagon-equivalent words.
12. **[checked] Pentagon common continuation** (`P10-PROOF.md`, "Placing a sink last", "Common continuations"): if both
   routes of a weight-one pentagon realize a fixed suffix to a linearly proper endpoint, one common endpoint (in M ∩ N)
   does. Ingredients: (i) sink lemma: every sink b of a mutation-acyclic matrix is last in some TLP seed order (re-root
   at initial sinks; while c_b > 0 the right Euler dual d is nonnegative and moves by s_k, and one round acts by
   −E⁻¹Eᵀ, giving d = −f ≤ 0, a contradiction; so c_b turns negative); (ii) in the only bad case, short pair (1,2) and
   long pair (0,1), b is a sink (an out-arrow b → u would close a directed triangle u → b → a → u with all arrows
   forward before the last short move); (iii) the suffix-realizing classes form a difference polytope, so (1,1) passes
   all bounds once the sink-last order witnesses central difference 0. Hand-checked. Numerical: common continuation on
   every random suffix (n = 4, length ≤ 4: 51,005/51,005; n = 5, length ≤ 3: 9,273/9,273;
   `checks/p10_pentagon_suffix.py`); sink-last seed order found for 160/160 sinks (n = 4, 5;
   `checks/p10_sink_last_check.py`).
   **[checked] The fixed starting order is essential** (`P10-PROOF.md`, "A prefix can require different lifts"):
   B = [[0,5,−3,3,1],[−5,0,2,0,−2],[3,−2,0,−1,1],[−3,0,1,0,0],[−1,2,−1,0,0]], order (2,0,4,1,3), prefix (4) (two
   lifts), pentagon on a = 3, b = 2, suffix (4,1): the short route succeeds only after the minus prefix, the long route
   only after the plus prefix, and no common endpoint class succeeds. Exact: mutation-acyclic ((4,3,2,3,4,3,2,3,1,3)
   gives the stated acyclic quiver), windings, all cut sets of the table, success/failure of each class.
13. **[checked] Type A in all ranks** (`P10-PROOF.md`, "All ranks of type A"; `checks/p10_polygon.py`, `tlp_type_a`):
   label the quiver by the diagonals of a triangulated (n+3)-gon, reference degrees g = 1 only on bc → ab in each face
   a < b < c, heights p from the order (d = g + Δp), lifts T(a,b) = (b, a+N) with p(Tx) = p(x) + 1. Then TLP ⇔ p is
   weakly increasing for the coordinatewise order on all lifts, i.e. p(e) − p(f) ≤ min{r : e ≤ Tʳf} with r ∈ {0,1,2};
   O(n³) including reconstruction; a passing order has an online strategy; a failure has a witness word of length
   ≤ 3(n − 2). Hand-checked (necessity: common end, disjoint ab/cd ⇒ 0 ≤ Δ ≤ 2, nested ad/bc ⇒ |Δ| ≤ 1, via the
   face chain ab ≤ ac ≤ bc ≤ T(ab); sufficiency: p̂(y) = max of p over lifts below y, flips ac ≤ bd ≤ T(ac) give legal
   signs, linear properness across faces is the face condition after the flip). Numerical: my criterion test written
   from the statement (`checks/p10_typeA_check.py`) agrees with brute-force TLP on 511/511 classes (N = 5–8, up to
   rank 5); the prover's implementation including reconstruction agrees on 954/954 classes of random relabelled type A
   quivers of rank 3–5 (`checks/p10_polygon_compare.py`).
14. **[checked] Type D in all ranks** (`P10-PROOF.md`, "All ranks of type D"; `checks/p10_punctured.py`,
   `tlp_type_d`): punctured n-gon, peripheral arcs (a,b) with 2 ≤ b − a < n, radii (a, a+n) (two tags, incomparable at
   equal coordinates), T(i,j) = (i+n, j+n), p(Tu) = p(u) + 1; every face x → y → z → x satisfies x ≤ y ≤ z ≤ Tx, and
   TLP ⇔ p(u) − p(v) ≤ min{s : u ≤ Tˢv} for all pairs (s ∈ {0,1,2}); online strategy when it passes; reconstruction
   O(n⁶). Hand-checked: the face chains (interval faces, ab → r_a → r_b → ab, the two-spoke 4-cycle and the folded
   flip with x ≤ Tz ≤ Tx), necessity for two spokes (directed two-path through a sector base), two tags
   (|Δ| ≤ 1), arcs via folding at a chosen vertex (disjoint ab, cd: fold at a gives p(ab) ≤ p(cd), fold at c gives
   p(cd) ≤ p(ab) + 1), and sufficiency by the monotone periodic extension as in type A. Numerical: the prover's
   implementation including reconstruction agrees with brute-force TLP on 662/662 classes of random relabelled type D
   quivers (rank 4: 316, depth 7; rank 5: 346, depth 6; `checks/p10_punctured_compare.py`).
15. **[checked] Affine type A in all ranks** (`P10-PROOF.md`, "All ranks of affine type A"; `checks/p10_affine_a.py`,
   `tlp_affine_a`): annulus model with a cyclic list of bridges (core, reference degree 0) and triangulated sectors on
   the two boundaries (peripheral labels). With heights from the order, TLP ⇔ consistency and (1) spread ≤ 1,
   (2) every peripheral height ≤ every bridge height, (3) equal peripheral heights on each boundary of size ≥ 4; online
   strategy when it passes; O(n⁶) with reconstruction. Hand-checked: necessity (core is acyclic, so spread ≤ 1 by
   restriction and item 4; h_A ≤ h_z ≤ h_A + 1 by merges; disjoint arcs on one boundary equal because 1 + h_A′ − h_B ≥ 2
   would cut B → x → A′ in every lift; nested arcs for p ≥ 4 by the four cases and the reflection h ↦ 1 − h, −h;
   p ≤ 3 by the face rule) and sufficiency (case split by whether some peripheral height is 1). Numerical: the prover's
   implementation including reconstruction agrees with brute-force TLP on 1,136/1,136 classes of random relabelled
   mutations of Ã cycles (rank 3: 180, rank 4: 464, depth 7; rank 5: 492, depth 6; `checks/p10_affine_compare.py`).
16. **[computed; proof read, not line by line] Affine type D in all ranks** (`P10-PROOF.md`, "All ranks of affine type
   D"; `checks/p10_affine_d.py`, `tlp_affine_d`): three model forms (two, one or zero links; zero-link form = spine
   with two caps), test as in affine A: (1) spread ≤ 1, (2) every link or outer height ≤ every core height, (3) equal
   outer heights when p = n − 3 ≥ 4; online strategy when it passes; recovery from the primitive radical vector of the
   symmetric companion. Proof read for structure and the key inequalities (necessity via induced unmarked core paths
   and the acyclic theorem, link bounds at chain starts/ends, outer comparisons in the two-link form as for one
   boundary of affine A; sufficiency move by move). Numerical: the prover's implementation including recovery agrees
   with brute-force TLP on 2,314/2,314 classes of random relabelled mutations of D̃ trees (rank 5: 654 + 874 with the
   tightened input checks, depth 6; rank 6: 786, depth 5; `checks/p10_affine_d_compare.py`), never raising.
17. **[checked, modulo three literature inputs] Binary heights in the wild case** (`P11-HEIGHTS.md`, prover, toward
   P11): for B connected and mutation equivalent to a wild acyclic quiver, and either Perron order g (the order class
   whose companion U has an all-one-sign kernel vector of U + tUᵀ at t = ρ or ρ⁻¹), every TLP order has heights
   p (d = g + Δp) of spread ≤ 1; each pair x, y is forced by one word avoiding both (completion, then a source sweep
   of the negative block). A necessary polynomial test, not a full criterion. Hand-checked: H_ij = D_iᵀED_j is
   preserved off the mutated index; the sweep entries r_i = V_xi from V = W + VL; one positive column ⇒ H_xy > 0
   from F_y = Σ c_i H_iy; two positive columns ⇒ a common j with V_xj, V_yj > 0 via a minimal tilting
   coresolution 0 → P_i → T⁰ → T¹ → 0 (u = fa + bf makes the supports disjoint; otherwise P_i splits). Inputs used
   as cited, not checked here: (a) all right dual columns negative ⇒ −D_j are the summands of a tilting module, so
   H ≥ 0 (Lemma D + hereditary tilting); (b) Bongartz completion with all other c-vectors positive (Cao–Gyoda–
   Yurikusa, Def 4.8, Thm 4.14; sign conversion via a sink round and negation); (c) connectedness of seeds containing
   given variables (Cao–Li); plus our selection theorem for the reference seed with D < 0 < F. Numerical
   (`checks/p11_heights_check.py`): Perron order unique for each t and itself TLP; spread ≤ 1 in all checks: n = 4
   exact TLP (`tlp_rank4`), 80 wild inputs, 758 class × g checks; n = 5 depth-5 TLP, 30 inputs, 388 checks.
**Correction (2026-12-20): online vs lookahead in the numerical checks.** All rank-≥5 comparisons in items 13–18 were
first run against `tlp_orders.tlp_classes`, which tests *online* TLP to the given depth; NT's TLP is the lookahead
version (item 9), and online depth-d TLP is not a superset of TLP. Every such comparison was rerun on the same inputs
against lookahead depth-d TLP (`tlp2.tlp2_classes`, 5th argument `lookahead` of the compare scripts; outputs
`checks/la_*.txt`, `checks/p11_*_lookahead.txt`), with identical agreement: type A N = 8 176/176, type A rank 5
560/560, type D rank 5 346/346, affine A rank 5 492/492, affine D rank 5 874/874 and rank 6 786/786, item 17
(n = 5) 394/394 checks over 197 lookahead classes (3 more than online), item 18 (n = 5) 1,220 classes, no wrong
verdict. Rank ≤ 4 checks are unaffected (online = lookahead there).

18. **[computed; proof read for structure, forcing step not verified line by line] Transjective comparisons in the
   wild case** (`P11-TRANSJECTIVE.md`, `checks/p11_transjective.py`, `comparisons`): with T the labels where the two
   Perron kernel vectors have opposite signs (transjective) and R the rest (regular), heights relative to the
   preprojective Perron order g: every TLP order has (1) p ∈ {0,1}, (2) p_r ≤ p_x for r ∈ R, x ∈ T, (3) p_x ≤ p_y for
   x, y ∈ T whenever (cˢU⁻ᵀ)_yx > 0 for some 0 ≤ s < n (Y leads to X in the transjective component); conversely, if
   p is constant on R, (1)–(3) suffice (the class is a section seed order), and the listed comparisons are exactly
   the forced ones involving T. So TLP is decided in polynomial time when |R| ≤ 1; orders with unequal regular
   heights stay undecided (verdict None). Read: (1)–(2) from item 17 applied to both Perron orders via the section
   formula g_Σ = g + Δq_Σ (sink rerooting, exception exactly at X = P_k), the path criterion via χ(Y, τˢX) and
   Cayley–Hamilton, the converse via section seed orders. The forcing of (3) (support-tilting completion on supp X,
   block inversion (4), sweep to z → x) uses derived-category/AR facts, support tilting and Cao–Li, and was not
   checked line by line. Numerical (`checks/p11_transjective_compare.py`), no wrong verdict: n = 4 against exact TLP,
   60 wild inputs, 940 classes (251 True, all TLP; 655 False, none TLP; 34 None, all TLP); n = 5 against depth-5 TLP,
   25 inputs, 1,220 classes (164 True, 1,045 False, 11 None; no True outside depth-TLP, no False inside it).
19. **[computed; proof read] Regular variables along a fixed word** (`P11-REGULAR.md`, `checks/p11_regular.py`,
   `word_test`): for wild inputs with transjective heights 1 and binary regular heights, a fixed word admits a lift
   ending linearly proper iff the graph on regular-variable occurrences (precedence arcs on every edge at every time,
   endpoint two-path arcs) has no path from an initial height-1 occurrence to an initial height-0 one. A per-word
   test only: the quantifier over all words (a polynomial TLP test for mixed regular heights) is OPEN. Read: lift
   construction, the bit rule p′_k = p_k + s − s_g, the regular-to-regular exchange via a surviving neighbour (common
   early section, negative dual columns). Numerical (`checks/p11_regular_compare.py`, brute-force lookahead lifts on
   random words): n = 4, 5,328/5,328 (60 wild inputs, words of length ≤ 7) incl. 1,680/1,680 on the 28 verdict-None
   orders; n = 5, 2,904/2,904 (25 inputs, length ≤ 6) incl. 720/720 on the 12 verdict-None orders. *Quadratic
   lower bound* (P11-REGULAR, "A quadratic lower bound for summaries of specified prefixes"; proof read): on 8k + 2
   vertices (acyclic, unit arrows) 2^(k²) prefixes of length 2k + 4k² reach the same labelled matrix and are separated
   by length-8 suffixes, so exact prefix summaries for the specified-word problem need Ω(n²) bits, matching the
   (n+2)² upper bound below; not a bound for deciding TLP (linear on acyclic inputs). Instance check
   (`checks/p11_prefix.py`, run under python -I, output `p11_prefix_out.txt`): k = 1 (n = 10, 2 prefixes, 2
   queries) and k = 2 (n = 18, 16 prefixes, 64 queries) OK; at k = 2 one representative per legal sign suffices
   because the successor class does not depend on it (Lean `mutPlus_lwEquiv`/`mutMinus_lwEquiv`), and the
   constraint-based representative exists whenever a legal one does. *Within the mixed regular case* (P11-REGULAR,
   "Directed reachability in the mixed regular case"; proof read): for every DAG G on m vertices a connected wild
   mutation-acyclic input on 3m + 7 labels (all 3m + 5 inside labels regular, r, s transjective, binary heights)
   realizes every reachability relation of a subgraph S ⊆ E(G) by prefixes to one common matrix and 8-letter
   queries; K_{k,k} gives 2^(k²) summaries on 6k + 7 labels, so the Ω(n²) bound holds inside the open (mixed regular)
   case. Also: witnessing paths can be forced to change time direction arbitrarily often (chain graphs). Instance check
   (`checks/p11_dag.py`, python -I, output `p11_dag_out.txt`): m = 2 (n = 13, 11 regular, 8 queries, 5 stalls) and
   m = 3 (n = 16, 14 regular, 72 queries, 37 stalls, 7 distinct reachability signatures), one common matrix, OK.
   *Rank reduction* (P11-REGULAR, "Passing to a smaller hereditary category"; proof read): for Hom(Y, X) = 0 a stall
   witness avoiding X exists iff, in 𝒜 = ⊥X (rank n − 1), a path of compatible nonzero maps leads from Y to an
   exceptional Z with χ(X, Z) < 0; shortest distance + 1 = shortest comparison length in G_X (last module M ↦
   ker(M → X^b), back by universal extension). Example (`checks/p11_perp_example_check.py`): Y, C, B, Z = A − X =
   (3,0,0,6,1) have χ(X, −) = 1, 1, 0, −1, χ(−, X) = 0 and Euler norm 1.
   *Target module and tests in ⊥X* (P11-REGULAR, "Representing the target in the perpendicular category" and the three
   following subsections; proof read): with K = ker(τX → X^h) and the universal extension 0 → X^e → R → K → 0
   (e = dim Ext¹(τX, X)), R ∈ ⊥X and max(0, −f(U)) = dim Hom(U, R) for exceptional U ∈ ⊥X (any h, e). For Y
   transjective in a representation-infinite component of ⊥X (rank d), only the first d + 1 slices from Y need to be
   tested (complete). For Y regular in a wild component, with L = lim ρ⁻ᵏ f(Ψ⁻ᵏ y) = P(ρ)/D′(ρ) (polynomial-time sign):
   L ≥ 0 ⇒ no stall witness; L < 0 ⇒ a witness exists if some reachable regular exceptional W has Hom(W, σ²W) = 0
   (AR sequences through W are rigid). *Reaching the quasi-top* (P11-REGULAR, same name; proof read; Kerner,
   Colloq. Math. 97 (2003) 207–220, §1 and Lemma 2.1): a regular exceptional Y of quasi-length ≥ 2 reaches its
   quasi-top W through compatible epimorphisms, and Hom(W, σ²W) = 0 (norm of [2]W is 1 − χ(W, σ²W) = 1, and
   Ext¹(W, σ²W) ≅ D Hom(σW, W) = 0), so L < 0 gives a witness for such Y. **Gap** (narrowed): quasi-simple Y all of
   whose reachable regular exceptionals are quasi-simple with χ(·, σ²·) > 0, in a **wild** component (the Dynkin and
   affine components are settled, below). L < 0 alone does NOT give a
   witness (prover's example, checked in `checks/p11_Lneg_counterexample_check.py`): root l→x, l→y, x→r, y→r, l→r
   (unit), X = S_x, Y = S_y; in ⊥X = (l→y→r, l⇒r) f(Ψ⁻ᵏY) = 0, −1, −6, −35, −204, … (u_{k+2} = 6u_{k+1} − u_k) and
   χ_A(Y, σ²Y) = 2, yet B = μ_{x,y}Q has 5 TLP classes = 5 LP classes (exact), including both mixed ones. Also needed for an algorithm: a
   hereditary quiver presentation of ⊥X. *Presentation of ⊥X* (P11-REGULAR, "Computing the hereditary presentation
   from the input"; read for structure, not line by line): polynomial construction **no longer using CP draft 6.1**.
   An integer descent with its own proof in the section (gap identity, route lemma, sweep count), a choice of n + 1
   scales t for the height row A + tF so that one hidden heart is strictly positive, the endpoint lemma (Lean
   `Paper.Descent.perm_of_nonneg`) and the arrow inequality θ_i < θ_j < ρ²θ_i (flow proof, as in the Lean
   `ArrowIneq`); then X moved first (w_i = e_i − V_ix e_x) and a second descent inside ⊥X. Instance check
   (`checks/p11_perp_check.py`, python -I, `p11_perp_check_out.txt`): both contractions OK and 369 seeded
   perpendicular computations at ranks 4–9 OK (rerun by me). *Slice index in polynomial bit time* (P11-REGULAR,
   "Recovering the slice index in polynomial bit time"; proof read): wild: ρ^a = |χ(v⁺, y)/χ(v⁺, P_j)| with
   |χ(v⁺, P_j)| ≥ H^(1−d), so a·log ρ ≤ d log H, and ρ − 1 ≥ (D+1)^(1−d); affine: Ψ^q = I + δλ with q | lcm(1,…,2d²)
   (φ(m) ≥ √(m/2)), a = mq + r with m ≤ max yᵢ; powers bounded via unitary triangularization
   (‖M^k‖ ≤ r^k Σ_{i<d} C(k,i)(2‖M‖)^i). So the transjective slice test is polynomial from (B, x, y).
   *Finite and affine components* (P11-REGULAR, same name; proof read; Ringel LNM 1099 §3): Dynkin: test f on all
   AR-successors of Y (O(d²) roots). Affine, regular Y in a tube of rank r: a negative vertex is reachable iff
   f(δ) < 0 or (r ≥ 3 and some mouth class of Y's tube has f < 0). Preinjective growth lemma: a preinjective summand of
   R forces f(σ^b I_i) → −∞ linearly, i.e. f(δ) < 0; conversely f(δ) < 0 gives a compatible step Y → σ^b I_i at b
   with z_b > 0 = z_{b+1} (z_b = (Ψ⁻ᵇy)_i, δ_i = 1); tubes of rank ≥ 3 are traversed by compatible wing steps; mouth
   classes found among the O(d²) defect-zero roots below δ.
   Implementation `checks/p11_fixed.py` (`fixed_witness(B, x, y)`: True / False / None = the open wild quasi-simple
   case). `checks/p11_fixed_check.py` (rerun by me, `p11_fixed_check_out.txt`) is a regression suite against
   expected values, not a brute-force comparison: generalized Kronecker slice levels up to 2^64 (16), affine tubes
   (56), and three pairs (the 5-vertex stall → True, pairing 0; the lookahead quiver Y with (x, y) = (2, 4) → False;
   the layered L < 0 example → None, pairing 2). Brute-force comparison (`checks/p11_fixed_compare.py`, rerun by me,
   `p11_fixed_compare_out.txt`; BFS with `tlp_orders.moves` over all initial classes with p_x > p_y, all legal lifts
   kept, words avoiding x): rank 4 (seed 131, depth 6, 236 pairs): True 117 (all trivially empty: comparison forced
   at the start), False 80 (all survive), None 39 (all survive); rank 5 (seed 132, depth 5, 356 pairs): True 167 (all
   empty), False 128 (all survive), None 61 (1 empty, 8 stall at lengths 1–4, 52 survive). The open case is common
   (100/592 pairs) and contains real witnesses. Nontrivial True only in the 16-member weight family of the 5-vertex
   example (all stall at (3,1,3,0,4)). Nontrivial True sample (`checks/p11_fixed_sample.py`, rerun, `p11_fixed_sample_out.txt`; seeds 451
   rank 5, 452 rank 6): 15/15 and 12/12 pairs with a common stall, shortest length ≤ 7. *Anatomy of the open case*
   (P11-REGULAR, "Compatible maps between distinct regular components"; `checks/p11_fixed_paths.py`, rerun,
   `p11_fixed_paths_out.txt`): the 9 rank-5 None pairs with witnesses all reach f < 0 in ⊥X through quasi-simple
   regular modules (8 single steps, 1 two-step path Y → W → Z with f = 1, 0, −1), every step between distinct AR
   components (different q(V) = χ(V, σ²V)), Hom 1–3 and both Ext¹ = 0 (ranks certified by minors mod 1009). So the
   missing ingredient is a test for compatible maps from Y into other wild regular components. Small supports do not
   suffice (prover's example, checked in `checks/p11_three_vertex_check.py`, `p11_three_vertex_out.txt`): root
   with unit arrows 01, 02, 03, 13, 14, 23, B = μ₂μ₁, x = 1, y = 2: 2 initial classes with p_x > p_y, shortest stall
   avoiding x is (4, 0, 3) (brute force), `fixed_witness` returns None; in the contraction (0→4 once, 0⇒3 three
   times) the signs need r < l < u + r on (0, 4, 3), impossible with support ≤ 2, and k = (3, 3, 1) is exceptional
   (Euler norm 1, scalar endomorphisms) with both signs strict. *Support ≤ 2 test* (P11-REGULAR, "Testing supports of size at most two";
   `checks/p11_support.py`, `support_witness`; proof read for structure): complete for exceptional solutions of
   support ≤ 2 in H = ⊥X ∩ Y^⊥ via the Kronecker recurrence, plus initial compatible Hom paths. Checker
   (`p11_support_check.py`, rerun, `p11_support_check_out.txt`): certifies exactly the 9 witnessed pairs and none of the
   other open pairs at seed 132 (52); on the three-vertex example it returns no certificate (rerun in
   `p11_three_vertex_out.txt`), so it is a sound partial test. *Unbounded support* (prover, argument read): on the path
   0→1→…→m+3 with three extra arrows 0→m+3, X = S₁, Y = S_{m+2}, the unique solution in H is the interval K = [1, m],
   with m support vertices in every section. So no bounded-support test can close the open case. *Large dimension
   vectors* (prover; checked by hand): with m − 2 direct arrows 0→3 in the pendant diamond, H has m arrows 0→3 and one
   0→4; on (0, 4, 3) the signs need r < l < u + r, indecomposability u ≤ l, r ≥ 1, and Euler norm 1 gives
   l² + r² − mlr ≥ 1, so l > (m − 1)r; k = (m, m, 1) attains the bound. So a = l − r ≥ m − 1: minimal solutions can be
   exponential in the binary input size (polynomial bit size is not excluded). *Binary certificates* (P11-REGULAR, "Binary certificates for exceptional
   vectors and rigid sums"; proof read): for an acyclic quiver (d vertices, t arrows) with binary data, "k is an
   exceptional dimension vector", "k₁,…,k_s are dimensions of exceptionals with rigid sum" and "a rigid module of
   given total dimension exists" are in NP. Certificate: an exceptional-ordered L with column sums ≤
   h + d(1+t)^d(1+th²) (Bongartz completion by the universal extension of Λ); verifier: V = LᵀEL upper unitriangular
   and nonnegative, integer descent with row 1ᵀL, LP a permutation. Soundness by reversing signed exceptional
   mutations plus Happel–Ringel; completeness by the positive-height lemma. **Still open for the two-sign problem:** a
   polynomial bit bound on some feasible k (would give NP), and a search or direct feasibility test (for P). *Schofield
   decompositions of a smallest solution* (P11-REGULAR, same name; proof read): for a minimal K with
   0 → V^b → K → U^a → 0 (orthogonal exceptional pair, m = dim Ext¹(U, V)), the signs of (F, G) on (U, V) are
   (p, −u), (−v, q) or (−u, 0), (0, −v); if p, q > 0 then U is injective or V projective in H (else the joint
   surjection gives m ≥ pv + qu > a/b + b/a = m + 1/(ab)); otherwise (a, b) ∈ {(1, m), (m, 1)}; always
   max(a, b) ≤ 2m²C. The bound still depends on the factors (m, C), so no polynomial bit bound yet. *Simultaneous bit bound in pattern 1*
   (P11-REGULAR, "A simultaneous bit bound in pattern 1"; proof read, steps checked by hand): if every Schofield
   sequence of the minimum K has pattern 1 (p, q may vanish), then ‖k‖∞ ≤ H(1+D)^(d−1) with N = max‖E^(∓T)‖,
   H = 2N·max(1, ‖F‖, ‖G‖), D = H²Σ|E_ij|, polynomial bit length (uniform via N ≤ d(1+t)^d). Proof: Bongartz summands
   B_i = (ma−b)U + aV and dual summands C_i = mK − B_i; identity (S) E^(−T)hᵀ = h(k)k − Σ h(B_i)T_i; Δ_i = AG(B_i) −
   BF(B_i) ≥ A on I = {G(B_i) ≠ 0} (minimality excludes the smaller B_i or C_i); then a unitriangular system for the
   G(B_i). A ≥ B by duality (opposite category). Instance check (`checks/p11_schofield_check.py`, rerun,
   `p11_schofield_check_out.txt`): pendant diamond m = 3, 4, 5, 10, 64, 1024, 2^100, all OK. *Pattern 2* (P11-REGULAR,
   "A simultaneous bit bound in pattern 2"; proof read, algebra checked by hand): if every Schofield sequence has
   pattern 2, ‖k‖∞ ≤ dH(1+D)^(d−1), via the dual identity (S′) E⁻¹hᵀ = h(k)k − Σ h(C_i)S_i with
   (BF − AG)(C_i) = −u_iv_i (all one sign), k = −E⁻¹Fᵀ/A + Σ (b_i/a_i)S_i, and a unitriangular solve for the b_i > 1
   terms. Example: path 0→…→5 with weights 1, m, m, 1, 1 plus 0 ⇒(3) 5, X = S₁, Y = S₄; both minimizers (1, m),
   (m, 1) on support (2, 3), Δ = −m; checker rerun OK for m = 2, 3, 10, 2^100. *Mixed case, structure* (P11-REGULAR,
   "Order and duality for mixed Schofield sequences"; proof read): P = {G(B_i) < 0} is predecessor closed and
   Q = {F(C_i) < 0} successor closed in the quiver of K^⊥ (Happel–Ringel on the exceptional pairs (B_i, Y), (X, C_i)
   plus heredity), and P ∩ Q = pattern 2, so pattern 2 is convex. For predecessor-closed I,
   {C_i}_{i∈I} ∪ {K} ∪ {B_j}_{j∉I} is tilting; its duals at K are D(I) = k − Σ_{i∈I} m_iT_i and
   D*(I) = −ΦD(I) = k − Σ_{j∉I} m_jS_j (I checked both against the defining pairings), signed exceptional by moving K
   to the end with exceptional-pair mutations. Adding pattern-2 indices raises F(D(I)) and lowers G(D*(I)) weakly.
   *Pattern 2 is a chain* (P11-REGULAR, "The pattern-2 submodules form a chain"; proof read, each step checked by
   hand): the submodules L_i = V_i^(b_i) ⊂ K (i pattern 2) are totally ordered; with r_i = b_i/a_i, the quiver of K^⊥
   restricted to pattern 2 is a directed chain in order of decreasing L_i, with r_i/r_j arrows between consecutive
   indices and r_i/r_j paths between any two (from χ(V_i, U_j) = 0, i.e. b_ia_j − a_ib_jχ(B_i, B_j) = 0).
   *Divisibility and signs along the chain* (P11-REGULAR, same name; proof read, conventions checked): for
   L_i ⊊ L_j, χ(V_i, V_j) = b_i/b_j and χ(U_i, U_j) = a_j/a_i, so b increases and a decreases along the chain (b = 1 on a
   prefix, a = 1 on a suffix). With n_ji = dim Ext¹(T_j, T_i) = dim Ext¹(S_j, S_i) = #arrows j → i (earlier, larger L_j
   to later L_i): G(T_j) < 0 < G(T_i) ⇒ n_ji ≥ −G(T_j)G(T_i), since the coevaluation T_i → Y^p is epic (monic would
   make T_i projective on the support, contradicting Hom(T_i, K) = 0); dually for F(S). On the chain this leaves one
   adjacent negative-then-positive pair at most, so G(D(I)) and F(D*(I)) are monotone along pattern 2 or rise once and
   then fall once. *Hereditary path on the successive quotients* (P11-REGULAR, same name; proof read, every step
   checked by hand): with L_0 = K, L_(t+1) = 0, every interval L_i/L_j is rigid and equals W^(b_ia_j) for one
   exceptional W (interior norm from χ(C_i, C_j) = 0 for i < j, giving χ(L_i, L_j) = b_i²(1 − a_j²)); the layers
   L_i/L_(i+1) = Z_i^(b_ia_(i+1)) are pairwise Hom-orthogonal (lifting through Ext¹(L_j, L_(i+1)) = 0 in one direction,
   nilpotent filtration ideal in End = M_n(k) in the other), with Ext only between consecutive layers,
   e_i = (a_i/a_(i+1))(b_i/b_(i−1)) arrows Z_(i−1) → Z_i. So K lies in a hereditary path category on Z_0 → ⋯ → Z_t
   with class (b_ia_(i+1))_i, F nonzero only at Z_0 (= −A/a_1), G only at Z_t (= −B/b_t).
   *Mixed examples* (`checks/p11_mixed_check.py`, rerun, `p11_mixed_check_out.txt`: 22 cases, 102 cuts, 102 intervals OK;
   the Schofield sequences are entered by hand): (m, 1, 1, 1) on a ⇒ b → c ← d (m arrows a → b), F = −x_a, G = −x_d;
   an interior interval of norm 4 (weights 1, 2, 1); a pattern-1 → pattern-2 arrow on a → b → c plus m arrows a → c.
   My independent check (`p11_mixed_indep_check.py`, generic End over GF(1000003)): (m, 1, 1, 1) is exceptional and
   every smaller vector with q = 1, x_a, x_d ≥ 1 has generic End > 1, for m = 2..7 (so it is the minimum in the given
   support category). *Ambient realizations* (P11-REGULAR, "Mixed minima and the end terms of the chain"; proof read):
   wild acyclic roots with a triple arrow s → z, X = S_x, Y = S_y at regular interior simples (invariant cone
   {v ≥ 0, v_s ≥ v_z}); padding arrows of weight W = pq + q + 2 (resp. m + 3) force the outer coordinates to vanish below
   size W. I checked: the sign conditions from ⊥S_x ∩ S_y^⊥, minimality (Kronecker rigidity k_a + k_b ≥ m + 1; the
   (1, 2) case leaves only (1, 1, 2, 1), (1, 2, 1, 1), both of norm 0; the crossing family excludes (m, 1, 1) of norm
   1 − m), the Schofield tables and patterns, and the end-term identity −E^(−T)Gᵀ/B = [Z_t]/b_t + Σ_(h∉M)(…) by
   telescoping. Second independent check (`p11_mixed_indep_check2.py`): (2, 2, 1, 1) on a → b ⇒ c ← d and (m + 1, 1, 1)
   in the crossing family (m = 2..7) are exceptional with no smaller q = 1 candidate.
   *One-sided reduction for mixed minima* (P11-REGULAR, "Projecting from one side of a mixed minimum"; proof read,
   every step checked by hand): with L ⊇ … predecessor closed (F(C_h) ≥ 0), R successor closed (G(B_h) ≥ 0), e.g.
   L = Qᶜ, R = Q∖M: **if ‖S_h‖∞ ≤ W on R (or ‖T_h‖∞ ≤ W on L), then ‖k‖₁ ≤ U_W(1 + J_E U_W²)**, where
   J_E = Σ|E_ij|, P_W = (1 + dJ_EW²)^(d+1), D_W = H(P_W N J_E)^(d+1), U_W = d²D_W². Proof: Π_R(v) = v − Σ_R χ(v, S_h)B_h
   kills the R columns, fixes the layers, keeps L columns ≥ 0, ‖Π_R‖ ≤ P_W; Π_R(−E⁻¹Fᵀ) ≥ Z_0; Π_RΦZ_i ≥ e_(i+1)Z_(i+1)
   up to the end c of the b = 1 prefix (Φ_path Z_i = e I_(i+1) − I_i, checked numerically on 888 random weighted
   paths, `checks/p11_path_phi_check.py`); hence a_1 = e_1⋯e_c ≤ D_W and the layers through c have size ≤ U_W; past c,
   K = U + mV with mU + V also a two-sign solution, so |V| ≤ |U| and m ≤ J_E U_W². So the mixed case reduces to a
   polynomial bit bound on the outside columns of one side. Columns with G(B_h) > 0 on R (resp. F(C_h) > 0 on L) are
   already bounded (B_h projective, resp. C_h injective, on the support: the evaluation/coevaluation with Y resp. X
   is epi/mono). *Sign test at the two ends* (P11-REGULAR, same name; proof read, algebra checked by hand):
   Ẑ_0 = Z_0 − Σ_R χ(B_h, Z_0)S_h and Ẑ_t = Z_t − Σ_L χ(Z_t, C_h)T_h are signed exceptional classes (Z_0 = U_1 mutated left
   across the exceptional sequence B_R: Hom(Z_0, B_h) = 0, χ(Z_0, B_h) = −b_1p_(h1) = 0), and
   −E⁻¹Fᵀ = (A/a_1)Ẑ_0 + Σ_L F(C_h)S_h + Σ_R (−F(B_h))S_h, with −F(B_h) = av − (ma−b)p > 0 for every pattern-1 index
   (from ap < bv) (via Σ_M r_iS_i = r_1B_1 − r_1Σ_R p_(1h)S_h: paths from 1 leave the chain once); dually for G.
   So **Ẑ_0 ≥ 0 bounds S_R by H/2, and Ẑ_t ≥ 0 bounds T_L by H/2**, and either gives the polynomial bit bound for
   the minimum. Checker extended (`p11_mixed_check.py`, rerun: 22 cases, 102 cuts, 102 intervals, 34 admissible L/R
   splits, both expansions asserted exactly; end signs ++ 22, +− 6, −+ 6, −− 0). This is no evidence about the −− case:
   every example has a single outside index, so one of L, R is empty and the corresponding Ẑ equals Z_0 or Z_t ≥ 0.
   *Two-sided example* (prover; checked by hand and `checks/p11_twosided_indep_check.py`): a ← b → c ← d with m arrows
   b → a, one b → c, n arrows d → c (m, n ≥ 2), F = −x_a, G = −x_d, k = (m, 1, 1, n): exceptional and minimal (no smaller
   exceptional two-sign vector, m, n = 2..4). Cuts ab, bc, dc give (a, b) = (1, m), (1, 1), (n, 1), patterns 1, 2, 1;
   index 1 is forced into R (F(C_1) = −(m² − 1) < 0) with G(B_1) = G(S_a) = 0, and index 3 into L with F(C_3) = F(S_d) = 0,
   so both hard cases occur at once. Still Ẑ_0 = e_b, Ẑ_t = e_c (++): both identities check by hand against
   I_a = (1, m, 0, 0) and P_d = (0, 0, n, 1). Ambient realization now in P11-REGULAR ("A mixed minimum forcing both
   outside blocks"; read for structure: padding W = m + n + 2, X = S_x, Y = S_y regular by the cone argument).
   *The (−−) case occurs* (prover; checked numerically, `checks/p11_negneg_indep_check.py`): arrows 0 → 1, 2 ⇒ 1, 0 → 4,
   3 → 4, 3 ⇒ 5, F = k_0 − k_1, G = k_4 − k_3, minimum k = (1, 4, 2, 4, 1, 2) (exceptional; none of the 184 smaller
   two-sign vectors with q = 1 is exceptional). Unique split R = {1}, L = {5}, B_1 = S_1 = (0, 2, 1, 0, 0, 0),
   C_5 = T_5 = (0, 0, 0, 2, 0, 1), Z_0 = (0, 3, 2, 0, 0, 0); Ẑ_0 = −e_1, Ẑ_t = −e_3, and both end identities hold exactly
   (−E⁻¹Fᵀ = (0, 1, 2, 0, 0, 0) = −3e_1 + 2B_1, −E⁻ᵀGᵀ = (0, 0, 0, 1, 0, 2) = −3e_3 + 2C_5). So **the sign test alone does
   not close the mixed case**. Full proof in P11-REGULAR ("Both end projections can be negative"; proof read):
   ambient quiver with padding 14, contractions 0 → x → 1 and 3 → y → 4 give F, G; minimality by the half-quiver
   equation (b − c)² = 1 + a(b − a) (each half needs ≥ 7, checked by hand); the five Schofield rows, m = 2, 1, 1, 1, 2,
   Δ = (6, −9, −9, −9, 6), F(C_1) = G(B_5) = −4, G(B_1) = F(C_5) = 0 and both signed end roots checked by
   `checks/p11_negneg_table_check.py` (OK).
   *One-sign lemma and bridge test* (P11-REGULAR, "One strict inequality with prescribed support and the bridge test";
   proof read, every step checked by hand): (i) on any connected full subquiver of infinite type all preprojective
   rows Ψ^(−b)[P_i] are strictly positive for b ≥ 4d² + d (affine: Ψ^(−h)[P_i] = [P_i] + cδ with c > 0, h ≤ 4d²;
   then adjoin arrows (H' = H + H(D + zDᵀ)H') and vertices (Schur complement J = (1 − (vHu − z))⁻¹), threshold +1 per
   vertex); numerically the first all-sincere slice is ≤ 5 on 191 random non-Dynkin quivers, d = 3..7
   (`checks/p11_sincere_slice_check.py`); (ii) D Ext¹(X, −) is represented by R with R_i = D Ext¹(X, P_i), and for
   exceptional U ∈ H, F(U) < 0 ⇔ Hom(U, R) ≠ 0 (Happel–Ringel on the pair (X, U)); a nonzero map to a summand V of R
   either puts U among the early preprojectives or gives Hom(σ^(−b₀)P_i, V) ≠ 0 with σ^(−b₀)P_i sincere. Hence an
   exceptional U with F(U) < 0, positive on a prescribed set, exists iff one occurs among σ^(−b)P_i, b ≤ 4d² + d
   (Dynkin: finite list), all of total dimension ≤ D_0 = dN_0((1+T)N_0)^(4d²+d). (iii) **Bridge criterion**: if the
   vertices split into A, D with F = 0 on D, G = 0 on A and the only crossing arrows join one pair b, c, then a two-sign
   solution exists iff both one-sign tests succeed (restrictions of a solution are rigid by projection of the orbit;
   summands avoiding b split off), and then U + qV (q = m·U_b·V_c, Kronecker root (1, q)) is a solution, so the
   minimum has total dimension ≤ D_0(1 + TD_0²). This decides the split case in polynomial time and covers the (−−)
   example. *Several crossings* (P11-REGULAR, "Active supports and several crossing arrows"; proof read, every step
   checked by hand): (i) **boundary lemma**: the F-active set is successor closed and inactive neighbours have F > 0
   (dually for G); (ii) under the multiplicity hypothesis **(C)** m_ij ≥ [F_i]₊[−F_j]₊ + [−G_i]₊[G_j]₊ (automatic in the
   contraction presentation when X = S_x, Y = S_y are simple), a positive inactive vertex forces a unique negative u with
   F_u = −1, W_u = 1 for all negative W, exactly F_h arrows h → u from each positive h, and a Dynkin active component
   with u of mark one; (iii) **several-crossing test**: for a cut A → D with G|_A = F|_D = 0, no zero coefficients on
   either side and (C) on both sides, a two-sign solution exists iff some crossing arrow joins an F-active vertex to a
   G-active vertex (then [U] + q[V] works, total dimension ≤ D_0(1 + TD_0²)); the converse ends in Euler norm ≤ 0 via the
   injective outgoing map at u and surjective incoming map at v. Polynomial. **Scope:** (C) can fail in every section:
   on 0 → 1 → … → 5 with three arrows 0 → 5, X = [1, 2], Y = S_4, the identity χ(S_1, w) − χ(w, S_1) = −χ(w, X) makes
   the transported S_1 an isolated simple of every H with F = 1 while F(S_3) = −1 (checked by hand; regularity
   numerics `checks/p11_nonsimple_regular_check.py`). *Wing removal* (P11-REGULAR, "Removing a wing of a nonsimple regular
   endpoint", with the wing step of "Reaching the quasi-top"; proof read, every step checked by hand): if X = [l]W has
   quasi-length l ≥ 2, the wing quotients [i]W are exceptional; with a_j = χ(W, τ^j W), a_0 = 1, a_1 = −1, a_j ≥ 0 for
   j ≥ 2 (Kerner 2.1) and 1 = χ(X, X) = 1 − Σ_{j=2}^{l} a_j, so Q_i = τ^i W (i < l) form a hereditary path 0 → … → l − 1
   with X the projective-injective interval. Then ⊥X = L × B with L = ⟨Q_0, …, Q_{l−2}⟩ of type A_{l−1} (F = coordinate
   0 ≥ 0 there) and B = ⊥(Q_0, …, Q_{l−1}); the two-sign problem has no solution if Y ∈ L, and otherwise is the same
   problem (same feasible objects) for the endpoints (Q_{l−1}, Y) in D = ⊥L, of rank n − (l − 1). Dually at Y. So both
   endpoints may be assumed quasi-simple. In the scope example τS_1 = S_2 (numerically), X = [2]S_1, L = ⟨S_1⟩.
   *(C) fails even for quasi-simple endpoints* (P11-REGULAR, "A connected obstruction to (C) with quasi-simple
   endpoints"; checked numerically, `checks/p11_second_obstruction_check.py`, `checks/p11_third_obstruction_check.py`,
   bounds by hand): on 0 → 1 → 2 → 3 plus 2 × (0 → 3) with X = (3,3,3,1), Y = S_1, H is the 5-Kronecker with
   F E_H⁻¹ Fᵀ = −17 < −15 (a YES instance, solution (1,0,0,2)); on 01(2), 03, 12(3), 13 with X = (0,1,0,1),
   Y = (0,3,1,0), H is the 19-Kronecker, (C) would need ≥ 21 arrows, and the instance is NO (q > 3p and q < 2p).
   *Transjective test* (P11-REGULAR, "Simultaneous strict inequalities on transjective modules"; proof read; the
   decision argument checked by hand, the coordinate lower bound ⌊(b − d)/4d²⌋ and the cutoff (T) read for
   structure): on any connected full subquiver a transjective two-sign exceptional can be found or excluded in
   polynomial bit time, rows may overlap. Ingredients: Hom(U, R) / Hom(L, U) represent F < 0 / G < 0; |L| =
   Σ max(0, −G(I_i)); slices with a G-negative member form a final interval starting at the least preprojective index
   a of a summand of L; slices with an F-negative member form an initial interval; all members of slice a + 4d² + d are
   G-negative, so slices a … a + 4d² + d suffice; a ≤ d + 4d²(ℓ + 1), found by doubling with an entry cutoff and
   binary search. **Consequence:** if some preprojective has G < 0 or some preinjective has F < 0, the test decides
   feasibility among *all* exceptionals (a regular solution forces an F-negative member in every slice). The
   remaining regime: L has no preprojective and R no preinjective summand, and solutions are regular modules U with
   Hom(L_reg, U) ≠ 0 ≠ Hom(U, R_reg).
   *Two examples in that regime* (proofs read): (a) "Solutions outside the components of both representing modules":
   H = 0 ⇒ 1 ⇒ 2 ⇒ 3 plus 3 × (0 → 3), F = 2k_0 − k_1, G = 2k_3 − k_2, R = S_1, L = S_2 regular quasi-simple with
   χ(S, τ²S) = 9, so only the mouths are exceptional in their components, and these have F ≥ 0 forward, G ≥ 0
   backward; the minimum solutions (0,1,2,0), (0,2,1,0) and the family (0, j, j + 1, 0), (0, j + 1, j, 0) lie in
   infinitely many other quasi-simple components (χ(k, τ²k) = 52j² + 52j + 9) (`checks/p11_sandwich_check.py`).
   (b) "A solution requiring the full support and regular type": the six-vertex (−−) core as H; every solution is
   sincere and regular (R = (0,1,2,0,0,0), L = (0,0,0,1,0,2) regular, by the factor-3 recurrence from the
   characteristic polynomial z^d − 5z^{d−1} + 4Σ_{i=2}^{d−2} z^i − 5z + 1; polynomial and growth table rechecked in
   ranks 6 and 8, `checks/p11_sincere_regular_check.py`), so no full-subquiver transjective search finds it.
   *Cut-vertex test* (P11-REGULAR, "Gluing at a cut vertex"; proof read, every step checked by hand, the two Ringel
   facts (B ↪ K^N; (B, K) exceptional pair) rederived independently since Ringel's paper is not in docs/papers):
   (i) **dimension-one lemma**: for any functional f and vertex v, if some f-negative exceptional meets v, one has
   dim at v equal to 1 (minimise r = dim K_v, then total; in each Schofield sequence the negative factor misses v and
   the extreme class [U] + m[V] (resp. m[U] + [V]) stays negative since b/a ≤ m (resp. a/b ≤ m), forcing a = 1
   (resp. b = 1) and v-dimension r; every Bongartz-complement summand lies in the integral span of a Schofield pair
   (rank-two closure of (B, K)); the projective case uses the other projectives; unimodularity of the tilting basis
   then forces r = 1). (ii) **criterion**: for a partition A ∪ {v} ∪ D with no arrows A–D and G|_A = F|_D = 0 (any
   values at v), a solution exists iff A ∪ {v} has an F-negative exceptional meeting v and D ∪ {v} a G-negative one;
   both are one-sign tests (polynomial); on success, glue dimension-one witnesses along v (End = scalars,
   χ(K, K) = 1 + 1 − 1). Gluing for general vertex dimensions: 0 → End K → End U ⊕ End V → Hom(U_v, V_v) → Ext¹(K, K)
   → Ext¹(U, U) ⊕ Ext¹(V, V) → 0. Examples: the rank-five glued example (identify 0 and 4 of the six-vertex core;
   F and G overlap at 0; R, L regular in ranks 5 and 7; unique minimum (1,4,2,4,2) up to entries ≤ 5,
   `checks/p11_glued_check.py`) is exactly this gluing; the cut-vertex dimension in a minimum is unbounded
   (z → a → b ⇒^m c → d, F = −k_z, G = −k_d, unique minimum (1,1,1,m,m) for m = 2..5, `checks/p11_cutdim_check.py`;
   uniqueness proof read for structure), but a dimension-one witness (m,m,m,1) exists; random test of the
   dimension-one lemma, 40 instances, no counterexample (`checks/p11_dimone_witness_check.py`, one bound artefact).
   *Marked sets and larger separators* (P11-REGULAR, same title; proofs read, every step checked by hand):
   (i) **marked-set lemma**: for a vertex set S and any functional f, if an f-negative exceptional meets S, one has
   Σ_{v∈S} dim = 1 (cut-vertex proof with h = Σ_S in place of the v-coordinate; h is primitive on the support
   lattice). (ii) **two prescribed marks can force a large gcd**: v → z ← w with m arrows each,
   f = 2m(m²−1)(v + w) − (2m² − 1)z; the unique f-negative exceptional meeting both v and w is (m, m, 2m² − 1)
   (reflection at z, t = 1 from t² − 1 ≤ t(t − 1)); full list for m = 2, 3 is S_z, (1,0,m), (0,1,m), (m,m,2m² − 1)
   (`checks/p11_twomark_check.py`). (iii) **gluing over a full subquiver** S separating A from D: 0 → End K →
   End U ⊕ End V → End W → Ext¹(K,K) → Ext¹(U,U) ⊕ Ext¹(V,V) → Ext¹(W,W) → 0, so K is exceptional iff both sides
   are rigid and End U ⊕ End V → End W is onto with scalar kernel; W is rigid, hence determined by its dimension
   vector (dense orbit). (iv) **different supports on a two-vertex separator**: a → b ⇒ c → e ← d ← a, F = k_a − k_b,
   G = k_e − d, S = {c, d}: no pair of negative indecomposables with the same marked support, yet (1,4,2,1,0) is a
   solution (unique two-sign exceptional of total ≤ 8), with D ∪ S restriction S_c² ⊕ S_d; ambient regularity of
   S_x, S_y: Coxeter polynomial z⁷ − 3z⁶ − 3z⁵ − 5z⁴ − 5z³ − 3z² − 3z + 1 and the minima table reproduced exactly,
   nonnegative to 30 steps (`checks/p11_separator2_inline_out.txt`).
   *Large boundary dimensions and cone-blind gluing* (prover examples, checked): on the independent separator {v, w}
   of v → a → w, v → d → w (m arrows each), exceptionals with v, w > 0 have max(v, w) ≥ m (proof checked by hand;
   `checks/p11_bigboundary_check.py`, m = 2, 3, 4), so boundary vectors cannot be enumerated (but have polynomial bit
   length); and gluing is not determined by boundary cones: K_n = (1, n, n, n, 0) on the five-vertex quiver of
   `checks/p11_gluecone_check.py` has rigid sides for n = 3, 4 but q = 1 only at n = 4 (−2 at n = 3).
   *Collapsing a prescribed boundary category* (P11-REGULAR, same title; proof read, every step checked by hand;
   statement: for rigid ⊕W_j on S with wide closure D of rank h (simples Z_i, z_si = dim (Z_i)_s), representations
   with restriction in D ≅ representations of the quiver with S replaced by u_1..u_h, Ext¹_D(Z_i, Z_j) arrows
   u_i → u_j, Σ_s m_bs z_si arrows b → u_i (and dually), rows f'_{u_i} = Σ_s f_s z_si; Hom, Ext¹ and rows preserved;
   boundary ⊕W_j^{t_j} ⇔ new dimensions Σ t_j w_j; rank changes by h − |S|): evaluation at s is exact hence
   P ⊗_Λ − with P projective, multiplicities z_si; extension closure from exactness of restriction; rigid
   restrictions are rigid, rigid ⇒ dense orbit ⇒ boundary fixed by its dimension vector. **Cycle lemma:** the
   support of a rigid module induces an acyclic subquiver (deform a supported simple cycle by A_i + t e_{i+1}λ_i,
   λ_i(e_i) = 1; the trace of the composite has t^r-coefficient 1, a nonconstant invariant, contradicting the dense
   orbit). **Consequence:** for one exceptional boundary type W with acyclic collapse, the cut-vertex test at u_1
   decides two-sign solutions with restriction W^t (t = 1 possible) in polynomial time; for Dynkin S all O(|S|²)
   types can be tried; for h = 2 the internal multiplicity is |χ(W_1, W_2) − χ(W_2, W_1)|.
   *Implementation of the transjective test* (prover: `checks/p11_slices.py`, `simultaneous`; its
   `checks/p11_slices_check.py` passes 56 Kronecker level cases up to index 2^130 + 317, 392 Dynkin comparisons and
   7 regular/exclusion cases). Coordinator: code read; independent `checks/p11_slices_indep_check.py`: on the 3- and
   4-Kronecker (all exceptionals transjective) the verdict agrees with the full exceptional list for 100 pairs of
   Euler-functional rows (25 answer None = no transjective solution, correctly no solution); on 150 random quivers
   with random rows every positive verdict returns a genuine exceptional with both signs (68 cases).
   *Transjective bounds and transport on a side with an inactive mark* (P11-REGULAR, same title; read, key steps
   checked by hand): on a component Q with a negative summand and an inactive mark, every F-negative summand is
   σ^{-a}P_i with a < s = 4d² + d, preprojective summands have level < 2s, preinjective < s (deletion rule
   Ext¹(N, σ^{-a}P_i) = Hom(P_i, σ^{a+1}N) = (dim σ^{a+1}N)_i, checked); F-positive summands are injective in Q
   (mono-or-epi argument, read for structure). Common translation σ^{p+1}: preprojective types E_j ↦ Z_j[−1],
   Z_j = σ^{p−b_j}I_{i_j}, the rest ↦ N′ ∈ ⊥Z rigid (⊥Z hereditary of rank d − #types), marked spaces
   Hom(J_v, Z) ⊕ Ext¹(J_v, N′), J_v = σ^p I_v, with the side endomorphisms acting by (h, η) ↦ (p_Z h, p_N η + h*ξ)
   (identities checked). Examples: two neutral filler types can be necessary (`checks/p11_twofiller_check.py`), the
   filler set is not unique (`checks/p11_early_nonunique_check.py`), and the branch family is a threshold: any
   subset with Σ m_j² ≥ 2 works, and with an arbitrary target T, Σ m_j² ≥ 4 always works via large preprojectives
   (`checks/p11_threshold_check.py`, which also tests the regularity monotonicity lemma: a regular simple stays
   regular after adding arrows or vertices, 212 random cases; identity h′ − h = H′(D(h − u) + zDᵀh) checked by
   hand); for two unit branches w ≤ 2qe is sharp (`checks/p11_twobranch_bound_check.py`). Proofs now written in
   P11-REGULAR "Branches at an independent separator": threshold construction (norm 1 checked by hand) and the
   lone-unit-branch converse (a < v ≤ e, t_1 → w forced to be an isomorphism, rank-one endomorphism into the common
   kernel; checked by hand); the non-uniqueness case analysis, the two-filler necessity (n² − 1 identity) and the
   2qe bound proof read for structure.
   *Optimizing fillings of a fixed exterior module* (P11-REGULAR, same title; proof read; (W) and additivity checked
   independently, the type D sign analysis read for structure): for an exceptional exterior V with F(V) < 0, F = 0
   on the blocks and Dynkin blocks attached one way, the optimum of G over solutions restricting to V^t is
   G(V) + Σ_B min_{x ∈ X_B(r)} g·x, attained at t = 1 (additivity: cut vertex at the collapsed mark; numerically
   10 = 2 × 5 glued exceptionals, `checks/p11_additivity_check.py`); (W) X_B(r) = {P(PᵀEP)⁻¹Pᵀr : P the simples of
   a wide subcategory} (a pair (U, φ: U → I) glues to an exceptional iff U is rigid and f ↦ φf is an isomorphism
   End U → Hom(U, I); derived independently from the two-term complex; brute force agrees on 15 blocks of types
   A_3, A_4, D_4 in several orientations, with 14 / 42 / 50 wide subcategories, `checks/p11_wide_formula_check.py`);
   (N) X_B(r) = {(1 − w)C⁻¹r : w ∈ [1, c]}; optimization by an O(d³) noncrossing-partition interval DP in type A, 4m
   such runs in type D (O(d⁴)), enumeration in type E (833 / 4160 / 25080 elements). Prover's
   `checks/p11_dynkin_check.py` passes (3,712 signed-permutation tests, 308 reflection comparisons, type E counts,
   stars); coordinator's `checks/p11_dynkin_indep_check.py`: `optimum` equals the brute-force minimum, with a
   brute-force-attaining vector, on 24 random Dynkin blocks. Growth (prover post, not yet written up, checked by
   hand): an infinite-type F-neutral block attached one way to V with a nonzero crossing and G·p_B < 0 always gives
   a solution V + N·U.
   *Dynkin blocks with both directions of attachment* (P11-REGULAR, same title; proof read; the splitting U = L ⊕ R
   with Hom(R, L) = 0 checked by hand; completion/sufficiency and the type D reduction read for structure): with
   λ = C⁻¹l, μ = C⁻¹r, the exceptional fillings (x, 1) are exactly x = (1 − a⁻¹)λ + (1 − b)μ over length-additive
   abd = c with return count lᵀ(1 − ab)μ = 0 (M); optimized by a tripled-disk interval DP (cubic in type A), type D
   by reduction to type A through a reflection t meeting the negative singleton (O(n⁴)), type E by enumeration;
   cyclic collapses allowed. Prover's checker passes (D₄/D₅: 336 / 2,079 factorizations per orientation, 256 mixed D
   comparisons). Coordinator checks: splitting on 19 random mixed A₃ blocks (`checks/p11_mixed_split_check.py`); (M)
   equals brute force on 17 mixed A₃ blocks (`checks/p11_mixed_weyl_check.py`, Coxeter convention calibrated on
   (W)); `optimum_mixed` equals the brute-force minimum with an attaining vector on 53 random mixed A₃/A₄/D₄ blocks,
   47 with an oriented cycle through the mark (`checks/p11_dynkin_mixed_indep_check.py`). Hence for a fixed
   exceptional exterior V (F(V) < 0, F = 0 on the blocks) every Dynkin block configuration is decided in polynomial
   time.
   *Exterior and support choices in the two-sign test* (P11-REGULAR, same title; read): (i) fixed exterior V on the
   complement of a set B with F|_B = 0, restriction required to be V^t: if the collapse is acyclic, the two-sign test
   is the one-sign test for G at the mark with positive mark dimension (polynomial in the input and bl[V]); a cyclic
   collapse is decided by choosing a maximal induced acyclic subquiver containing u (exact by the cycle lemma, but
   the number of such choices can be exponential), a choice eliminated by (M) when every component of B is Dynkin;
   (ii) growth test for a given connected infinite-type B (polynomial, sufficient only); (iii) general crossed sides:
   an exact existential criterion (preprojective types on levels < 2s with multiplicities, a rigid N′ ∈ ⊥Z,
   identifications at the marks, generic maximal rank of the gluing difference map) whose subset, multiplicity and
   N′ choices remain quantified. So the polynomial parts are: fixed V with acyclic collapse or with all-Dynkin
   blocks, and the growth test; the exponential/open parts are the choice of V, cyclic collapses with an
   infinite-type block, and the quantified choices of (iii).
   *A capacity bound and the fixed exterior decision with cycles* (P11-REGULAR, same title; proof read and checked
   by hand step by step): capacity lemma (T predecessor-closed and proper in supp K: End U ↪ Hom(U, I_r), the
   inequality Hn ≤ Pᵀr, an LP whose optimal vertex reduces to a (W) filling, so g(k|_T) ≥ Σ_j k_j gDr^(j) and a
   G-negative K yields a G-negative exceptional on T plus one outside vertex of dimension one); coevaluation lemma
   ((V, Y) exceptional with dim Hom = p = G(V) > 0, the coevaluation V → Y^p is epic when u has an outgoing arrow,
   so Ext¹(W, V) ↠ Ext¹(W, Y^p) and each G-negative vertex has ≥ p(−G_i) arrows into u); after deleting the
   bidirectional neighbours of u and failing the sink test, at most one negative vertex r (G_r = −1, exactly p
   arrows to u when p > 0) on a Dynkin tree T with highest-root coordinate 1 at r; then O(n²) one-sign calls on
   explicit acyclic induced subquivers decide the cyclic fixed-exterior problem in polynomial time (completeness by
   the case split "some b ∈ J ∩ O → T′" / "T′ predecessor-closed in J" plus capacity). Implementation
   `checks/p11_cyclic.py` (prover); coordinator's `checks/p11_cyclic_indep_check.py`: 400 random cyclic collapses
   (inherited G: m_ij ≥ [−G_i]₊[G_j]₊), 203 YES with valid exceptional witnesses, 197 NO uncontradicted by brute
   force, plus a deep pass of 260 NO answers (174 cyclic with G(u) > 0) uncontradicted up to entries 7. So the
   fixed-exterior test is polynomial for every block configuration, cyclic collapses included.
   *Absorbing neutral regions and reflecting two endpoints* (P11-REGULAR, same title; proof read and checked by
   hand): (i) absorption: any union R of neutral regions whose only outside neighbours lie on the exterior can be
   added to the exterior at the level of existence (collapse, mark-dimension-one solution, restriction to R ∪ {u} is
   rigid with every summand meeting u, hence exceptional; F unchanged); (ii) normalization from "Structure on one
   side": if each row support has an inactive vertex for its own row, F has a single negative vertex u with
   F_u = −1 and F_i = m_iu on its positive support, dually G at v; (iii) two reflections: if u is a sink, v a source
   and u, v are nonadjacent, reflecting at both gives F = k′_u − Σ_{i∈C_u} m_iu k′_i and G = k′_v − Σ_{j∈C_v} m_vj k′_j
   (C_u = in-neighbours of u off supp F, C_v = out-neighbours of v off supp G), so a connected component of the
   quiver minus {u, v} meeting both C_u and C_v gives a solution (sincere exceptional there, reflected back), and
   this component test is exact for solutions with k′_u = k′_v = 0. Hand example: a → u, n → u, v → b, v → n with
   F = k_a − k_u, G = k_b − k_v; component {n} gives the solution (u, n, v) = (1, 1, 1) on the path v → n → u.
   *Tests after the two reflections* (P11-REGULAR, same title; proof read and checked by hand): with u a source and
   v a sink after reflection, F′ = x − rᵀk_T, G′ = y − sᵀk_W (T, W the components of Q − {u, v} meeting C_u, C_v; N
   the rest). Test A (an exceptional on T ∪ {u} meeting u with F′ < 0) is polynomial: x = 1 by the marked-set lemma,
   components of T add at u, an infinite component always succeeds ([S_u] + q[H], H a late sincere preprojective
   with rᵀ[H] ≥ 2), Dynkin components via the Dynkin optimizer with objective −rᵀ; A ⟺ total gain > 1. Dual test
   D on W ∪ {v}. Rules: A plus some W–u adjacency gives a solution (rank-two root across u → W), dually D plus T–v;
   if T has no edge to v every solution needs A, dually for W; if both cross attachments are absent, a solution
   exists iff A, D and some component of N is adjacent to both u and v (gluing x copies of the A-witness at u and y
   copies of the D-witness at v to a sincere exceptional on N_c ∪ {u, v}). So the case is decided unless both cross
   attachments (T–v and W–u) occur and both A and D fail, in which case T and W are single Dynkin trees with r, s a
   single unit at a vertex of highest-root coefficient 1.
   *Completing the two-reflection test* (P11-REGULAR, same title; proof read and checked by hand step by step,
   constructions also checked numerically): in that last case u → t and w → v are the only arrows from u to T and
   from W to v. Rule 1: if the T-path from t to a v-neighbour omits a vertex of T (dually for W), accept (contract
   the path, keep one extra neighbour h; explicit dimension vectors with norm 1 + x² − x(p+q+r) resp.
   1 + x² − x(p+q) = 1). Otherwise both trees are paths u → t — … — i ⇒^p v and u ⇒^q j — … — w → v, and the rule
   is: YES iff (the T path has an edge pointing toward u and (q ≥ 2 or u has a neutral neighbour)) or (dually for W
   with p and v). Positive cases by explicit constructions (extension i = Y^p, t = X ⊕ Y^p; Kronecker (b, 1) for a
   connector; the quotient construction for a neutral arm u ⇒^d z with y = p+1, x = y + d²). Negative cases: full
   rank of every arrow map, the plateau/injectivity lemma, neutral components contribute ≤ 0 (End injects into the
   crossing spaces); both arms forward ⇒ monotone dimensions, squares covered by products, norm ≤ 0; both backward
   with p = q = 1 and no neutral at the ends ⇒ cycle norm = ½Σ jumps² ≥ 2; T backward, W forward, q = 1, no neutral
   at u ⇒ interval decomposition of the T arm with a formal end Y^p: proper prefixes are excluded (a shortest one
   gives a rank-one endomorphism at u that extends along the W chain of surjections with zero at v), so all x
   intervals at u are full, End ≤ x² + (P−x)² + x(P−x) (one Hom direction between a full interval and a suffix),
   and the T-arm contribution is ≤ −xP < −x², contradicting norm 1. Coordinator checks:
   `checks/p11_residual_trees_check.py` (rule-1 constructions, 24 cases), `p11_residual_full_rule_check.py` (arm
   constructions; the rule vs brute force on 64 instances with neutral arms/connectors, all consistent, two box
   artifacts resolved by explicit witnesses), `p11_inward_outward_no_check.py` (48 NO instances, bounded),
   `p11_neutral_arm_out.txt`, `p11_residual_rule_check.py`. So the normalized sink/source two-reflection case is
   decided in polynomial time, neutral regions included.
   If u and v are adjacent (m arrows, either direction) the vector with k_u = 1, k_v = m and zero elsewhere is a
   Kronecker root (projective or injective), with F = −1 and G = −m: immediate solution (checked).
   *Euler exclusion for mixed orientations* (P11-REGULAR, same title; proof checked by hand): if the in-neighbours of
   u are exactly A = supp F⁺ (1 ≤ m_iu ≤ F_i), the out-neighbours of v exactly D = supp G⁺ (1 ≤ m_vj ≤ G_j), u and v
   are nonadjacent and neither has a neutral neighbour, there is no solution (all other arrows arbitrary): x > p
   makes the outgoing map at u injective, y > q the incoming map at v surjective, so those arrows pay x² + y²; the
   prescribed arrows pay Σ_A k_i² + Σ_D k_j² since k_i ≤ p < x, k_j ≤ q < y; neutral components pay for themselves
   through their unused crossings; norm ≤ 0. Examples: i → u → j ← v ← i (NO; also brute force, entries ≤ 8,
   `checks/p11_mixed_orientation_no_out.txt`); adding a neutral path u → n → v gives the solution (1,1,1) on it.
   Bounded random test of the hypotheses: 150 instances, none (`checks/p11_euler_exclusion_check.py`). This is the
   case complementary to the sink/source theorem.
   *Bypassing a vertex with both kinds of incidence* (P11-REGULAR, same title; proof checked by hand): normalized
   disjoint rows, u, v nonadjacent, neutral vertices allowed. If u has an out-arrow and the set I of in-neighbours of
   u outside supp F⁺ is nonempty, a solution exists iff the bypass at u (delete u, one shortcut per two-path through
   it) has a G-negative exceptional meeting I (at most n one-sign calls). Sufficiency: the bypass is the full exact
   extension-closed subcategory where the combined incoming map at u is an isomorphism, on which
   F = −Σ_I m_iu k_i. Necessity: if every i ∈ I is G-inactive on the bypass, all out-neighbours of u are inactive
   (predecessor closure), all in-neighbours too (dual structure theorem: an inactive positive vertex touches the
   active set only at v), so the active region T avoids u and its neighbours and is predecessor closed in the
   original quiver; the capacity lemma on T ∩ supp K gives a G-negative witness on T plus one exterior j ≠ u, which
   lives unchanged on the bypass, a contradiction. Dual test at v. With both extra sets nonempty, the double bypass
   gives a direct construction (any component meeting both extra sets), which always succeeds without neutral
   neighbours when u has an out-arrow or v an in-arrow. Example (needs the extra out-arrow u → c): v → a → u,
   v → b → u, v → c, u → c, F = a − u, G = b + c − v, solution (u,v,a,b,c) = (2,3,1,1,1); deleting c leaves no
   solution; partial reflection at u fails on it (`checks/p11_partial_reflection_out.txt`); ambient realization via
   regular simples (read for structure). Checks: `checks/p11_mixed_contraction_check.py` (double-bypass construction,
   120 random instances), `checks/p11_bypass_check.py` (bypass test vs brute force: 80 instances, 42 bypass witnesses
   lifted, 37 with neither, 1 box artifact resolved with a larger box, no contradiction).
   *Composing through an endpoint with prescribed inputs* (P11-REGULAR, same title; proof checked by hand): if
   G_u = 0 and F = p − k_u with p the full weighted in-sum at u (every arrow into u prescribed), then solutions on Q
   with rows (F, G) correspond to solutions on the bypass at u with rows (F′ = p − o, G), o the weighted out-sum (lift:
   combined outgoing map an isomorphism; converse: L and R injective, the composite is rigid by a dominance argument,
   every summand has F′ < 0 by the idempotent-lifting argument, one has G < 0). (C) is inherited. So the remaining
   endpoint cases reduce the rank by one, at the price of possibly overlapping rows.
   *Polynomial decision with disjoint positive supports* (P11-REGULAR, same title; consolidated theorem; proof read
   step by step and checked by hand except where noted): for an acyclic Q with integer rows F, G satisfying (C) and
   I ∩ J = ∅ (I = F⁺, J = G⁺), existence of an exceptional K with F(K), G(K) < 0 is decidable in polynomial bit
   time, with arbitrary neutral vertices, all orientations and either or both opposite-sign overlaps (I ∩ B, A ∩ J).
   (C)-rows are realized by contracting two nonadjacent inserted simples (checked: (C) gives arrows I → A and B → J,
   so x can be inserted after I and before A, and y after B and before J, independently; this needs only A ∩ B = ∅,
   which the initial test handles, and works with common positives too: B → h → A for h ∈ I ∩ J. Correction of the
   first version of this entry, which said the realization uses I ∩ J = ∅; that hypothesis is used elsewhere, in
   the structure theorem on Q − J and in the invariant "no common positives"). Moves: initial tests (A ∩ B; both overlap
   directions ⇒ the recorded rank test for simple endpoints; deletion tests on Q − J and Q − I); disjoint rows ⇒
   all-or-none activity of I and J (structure theorem + boundary lemma); exactly one side active ⇒ reject (checked:
   the G-negative summand of K|Q−I lies in W, which has no edges to I, so it splits off); both active ⇒ accept by a
   chain of rank-two gluings along a minimal path (preferred endpoints, capacity lemma; read for structure); both
   inactive ⇒ normalized: adjacency, two-reflection theorem, bypass test or prescribed-input composition. One
   overlap direction I ∩ B ≠ ∅: structure theorem gives A = {u}, m_iu = F_i; u with an out-arrow: composition, or
   accept if there is an extra input (checked: failure would give B = {r} with exactly G_z arrows r → z, but (C) plus
   the shortcut r → u → z give more); u a sink: reflect (F′ = k_u − Σ (m_iu − [F_i]₊) k_i, checked), then the test on
   Q − u, the cut-vertex criterion, or B = {v} with u → v, then an extra-output bypass (reject on failure via dual
   capacity, checked) or a prescribed-output deletion that keeps u ∈ I ∩ B. Measure 2|Q₀| (2|Q₀| − 1 pending after a
   reflection): every nonterminal move deletes a vertex, so ≤ 2n moves; entries ≤ B₀(1 + M)ⁿ (B₀ = max of M, input
   multiplicities and absolute row entries, M = max(1, positive row coefficients)), squared once in a terminal
   bypass. No end-to-end numerical test (no implementation); the component checks recorded above
   (`p11_bypass_check.py`, `p11_mixed_contraction_check.py`, `p11_euler_exclusion_check.py`, residual-rule checks)
   cover its terminal subroutines. Example with both overlap directions: a → u → b, a → v → b, F = a − u, G = b − v
   (rows a − b, b − a after both bypasses; NO, brute force ≤ 8, `checks/p11_two_direction_overlap_out.txt`).
   *Polynomial decision under (C) with arbitrary overlaps* (P11-REGULAR, same title; proof read and checked by hand):
   the same holds for all rows satisfying (C), common positives included. After the initial tests, either the
   one-direction structure argument or, with no opposite overlaps, the activity of h ∈ I ∩ J on T + h and W + h
   gives A = {u}, F_u = −1, G_u = 0 (up to duality), or both activity tests pass and dimension-one witnesses at h glue
   (checked: no arrows between T and W, norm 1 + 1 − 1, End scalar, F(K) = F(U) since F|_W = 0, G(K) = G(V)). Then with
   d_i = m_iu − [F_i]₊ ≥ 0 and D = supp d: D = ∅ ⇒ composition through u (reject if u is a sink); u a sink ⇒ reflect
   (F′ = k_u − Σ d_i k_i, positive supports now disjoint, (C) inherited; checked) and hand over to the
   disjoint-positive theorem; u with an out-arrow ⇒ bypass and one G-negative test meeting D, terminal (necessity by
   the shortcut contradiction and the capacity lemma, checked). At most n deletions and one extra reflection; same
   entry bound. So choice point (a) is closed for all rows satisfying (C).
   Implementation and tests: the prover's `checks/p11_condition_c.py` (decide(euler, F, G, trace)) against exhaustive
   search, by my harnesses. Random (C)-instances (`checks/p11_condition_c_indep_check.py`, 300 instances, n = 3–5):
   249 YES and 48 NO agree, 3 YES first outside the box then confirmed by explicit witnesses, 0 refutations; random
   inputs mostly stop in the initial tests. Targeted deep branches (`checks/p11_condition_c_deep_indep_check.py` on
   the prover's deep_cases(), 32 cases, n ≤ 7, 14 branches including the extra-input test, the pending reflection
   and its dual, gluing at a shared positive and the two-reflection terminal): every case visits its branch and
   agrees with brute force; 2 six-vertex two-path YES cases needed the explicit witness (9,4,4,1,3,4) (norm 1,
   End 1, F = −1, G = −3, checked). Bounded evidence for the NO answers. Scope (prover): wing removal, the transjective tests and separator transport
   do not in general produce rows satisfying (C); instances violating (C), such as the recorded 19-Kronecker NO
   instance, are outside this theorem.
   **Open (scope, P11-REGULAR "Scope of item 19"):** under (C), checked in the given presentation or componentwise,
   the two-sign problem is now decided in polynomial time with no enumeration of side data. What remains is
   components failing (C) (regular solutions after the transjective search and wing removal; the recorded 5- and
   19-Kronecker examples fail (C) under every section change and are decided individually). There the crossed-side
   criterion still quantifies over side data.
   *Non-(C) samples* (prover's `checks/p11_nonC_classify.py`, rerun by me; computed): all 122 sampled inherited pairs
   failing (C) (ambient ranks 4, 5, 6) are decided by one of three certificates: linear infeasibility on
   D = supp F⁻ ∪ supp G⁻ (28); the Euler exclusion (32): on the cone {x ≥ 0 on D, F_D x ≤ 0, G_D x ≤ 0}, whose
   extreme rays have support ≤ 3, all symmetric Euler products of rays, diagonal included, are ≤ 0, so q ≤ 0 on the
   cone, while a solution K restricts to a rigid K|_D with F, G < 0 and q = dim End ≥ 1 (sound; checked by hand,
   using restriction of rigid modules to full subquivers from the rank test); or an exceptional witness with support
   ≤ 3 (62). My K₃ example (F = 2a − 3b, G = 2b − 3a) is caught by the Euler exclusion. Independent check of the
   hardest sample (rank 5, tag 34: arrows 01(4), 02(1), 12(4), F = (1,1,−1), G = (−2,−1,1)): real roots in the
   wedge up to 40 are (4,1,8), (12,2,17), (13,2,17), (15,4,31), (17,4,32), of which only (4,1,8) and (15,4,31) are
   exceptional (`checks/p11_nonC_group4_out.txt`); so real roots in the wedge need not be exceptional. This is
   evidence, not a decision procedure: completeness of the three certificates outside (C), and a bound on the
   witness entries, are open. Extended samples (ranks 7 and 8, seeds 415, 416; rerun by me,
   `checks/p11_nonC_classify_out.txt`): 333 pairs in total = 40 linear + 55 Euler + 118/112/8 witnesses of support
   1/2/3, none undecided. Support is not bounded in general, though: the long-path family
   (`checks/p11_long_path_check.py`; L → s (3), s → t₁ (2), s → r (3), t₁ → … → t_k → r, F = 2L − 4s − t₁,
   G = r − t_k) has every solution containing all of t₁, …, t_k (bounded check k = 4, 5). It is still decided: the
   only (C) violations sit at the localized source L, and the (C) decision on Q − L answers YES (extension by zero).
   Known NO instances outside (C): the 19-arrow example in both endpoint orders, and K₃ with F = 2a − 3b,
   G = 2b − 3a. The 5-arrow example is YES ((1,0,0,2)). Open: solutions that must use the localized sources and
   sinks S (after decide(Q − S) answers NO). This case is frequent: in 69 of the 238 YES samples decide(Q − S)
   answers NO (ranks 5–8: 5, 18, 21, 25; deleting all positive-F sources and positive-G sinks instead loses 84),
   reproduced by me (`checks/p11_nonC_classify_out.txt`). S is identified by F_i|X| > |U_i| (epic evaluation) and
   G_j|Y| > |U_j| (monic coevaluation), using the mono-or-epi dichotomy and Hom(U_i, X) = 0 = Hom(Y, U_j).
   *Structure at a used localized source* (prover; checked by hand): if K is exceptional and i is a source with
   dim K_i = a, then 0 → N → K → U_i^a → 0 with N = K|_{Q−i}; for N ≠ 0 the map K_i → O = ⊕_j N_j^{m_ij} is
   injective (a kernel vector splits off U_i); N is rigid (restriction), so with r = dim O the Euler norm gives
   a(r − a) = dim End N − 1 (at most two a for given N), and End K is the stabilizer in End N of the a-plane, so K
   is exceptional iff some a-plane has scalar stabilizer. F(K) = F(N) + aF_i, G(K) = G(N) + aG_i. Example
   (5,34,4,2): a = 4, N = P₁ ⊕ P₂⁴, r = 12, a(r − a) = 32 = 33 − 1. Since N is the generic rigid module of its
   dimension vector, this restates "(a, n) is a real Schur root"; it does not bound the search over n. Observed
   (prover's 69 samples): 56 witnesses use one localized vertex, 13 use two; used sources have G < 0 and used
   sinks F < 0; localized dimensions range up to 80. In all 82 uses the restriction N lives on one vertex (70,
   simple powers) or on one two-vertex bundle j → l of multiplicity m (12, dimension (p,q) with q ≥ mp, splitting
   as P_j^p ⊕ S_l^{q−mp}, or dually); so t ≤ 2 summand types (74 with t = 1, 8 with t = 2) and every witness in the
   open case has support ≤ 3 (prover's tabulation, not rerun by me). Conjecture (S3): if decide(Q − S) is NO and a
   solution exists, one exists on a localized vertex plus at most two further vertices. REFUTED (prover's
   construction, bounded check by me, `checks/p11_S3_check_out.txt`): reduced quiver a ⇒ b, t₁ ⇒ t₂ → t₃ → b,
   F = 2a − b, G = b − a − t₃, with b a localized sink (ambient realization still being checked by the prover).
   Deleting b leaves no F-negative vertex, so b is mandatory. Exceptional solutions with entries ≤ 6: (0,1,2,4,4),
   (0,1,6,4,4), (0,2,3,6,6), (0,3,2,4,4), (0,3,6,4,4), (0,4,3,6,6), all with support {b, t₁, t₂, t₃}. The vector
   (0,1,1,2,2) first proposed has Euler norm 0 and is not a solution. The family extends to any path length k
   (a ⇒ b, t₁ ⇒ t₂ → … → t_k → b, rows 2a − b, b − a − t_k): (0,1,2,4,…,4) has norm 1, End 1, F = −1, G = −3 for
   k = 3, 4, 5, 6, 8 (checked); the prover's (0,1,1,2,…,2) has norm 0 for every k. Necessity of all k + 1 vertices:
   prover's flag argument (read for structure). The corrected witness is exceptional for every k (checked by hand:
   t₁ = k², the later path spaces k² ⊕ k² via the two inclusions and identities, t_k → b by (x, y) ↦ x₁ + y₂; an
   endomorphism is diag(M, M) on the path and compatibility at b forces both rows of M to be scalar). The family is
   still decided by existing tests: deleting a (extension by zero keeps both signs) leaves F = −b, G = b − t_k,
   where the marked one-sign test at b answers YES. Regularity of the ambient endpoints for every k (prover: ΦX is I_b
   on the path t₁ ⇒ t₂ → … → t_k → b, ΦY = S₂ a defect-zero regular simple of an affine triangle, both preserved on
   enlargement by the one-sided arrow-addition identity): read for structure, not checked.
   *Localization* (P11-REGULAR "Where the multiplicity bound can fail"; proof checked by hand): for inherited rows
   on H = ⊥X ∩ Y^⊥ with X, Y orthogonal in both directions, a violation of (C) at (i, j) forces F_i > 0 with the
   evaluation X^{F_i} → U_i epic (then U_i is injective in H, i a source) or G_j > 0 with U_j → Y^{G_j} monic
   (U_j projective, j a sink). Otherwise restriction and pushout give a surjection
   Ext¹(U_i, U_j) → Ext¹(X^p, U_j) ⊕ Ext¹(U_i, Y^q) (checked: lift the first-component correction through
   Ext¹(X^p, J), using Ext¹(X, Y) = 0, then through Ext¹(U_i, J) by heredity), which is (C) at (i, j). So deleting
   those sources and sinks leaves a full subquiver satisfying (C). Remaining quantifiers: (c) the quantified choices (preprojective types, multiplicities,
   regular N′ ∈ ⊥Z) in the general crossed criterion. Earlier formulation of the open crossed case: on an
   independent separator with h = |S| (no rank drop): F-witnesses mark only u_1,
   G-witnesses only u_2, sides need neutral rigid fillers (as in (1,4,2,1,0)); boundary types with h ≥ 2 in
   general; non-Dynkin S (infinitely many boundary types); neutral vertices.
   Occurrence
   elimination (section "Eliminating occurrences as they end"): the graph summary of a prefix takes ≤ (n+2)² bits
   (checked: elimination with transitive closure preserves reachability among surviving and future occurrences);
   the rerun with the eliminating `word_test` reproduces both counts (`p11_regular_n4_elim.txt`,
   `p11_regular_n5_elim.txt`). The exchange matrices along a word remain unbounded.
   *Fixed-variable lemma* (section "Keeping one regular variable fixed"; read, relies on Cao–Li link connectedness
   and Hom(B, A) from the tilting description): for compatible regular X, Y, some word avoiding X stalls every
   initial class with p_X > p_Y iff Y is reachable from X in G_X (arcs A → B when X, A, B share a cluster and
   Hom(B, A) ≠ 0); symmetric with Y fixed; terminal comparisons handled. G_X ranges over infinitely many regular
   variables, so this is not yet a decision procedure. Example checked by brute force
   (`checks/p11_stall_example_check.py`): on the 8(d) matrix with order (0,2,3,4,1), (3,1,3,0) has no LP endpoint and
   (3,1,3,0,4) stalls; among the totally proper classes, all 3 with p₂ − p₁ equal to the given order's stall, and
   4 of the 5 with p₂ − p₁ one lower have a lift ending linearly proper. *No confinement to the endpoint
   components* (prover, numbers checked in `checks/p11_quasisimple_check.py`): in that example X = e₂ and Y = e₁ + e₂
   are quasi-simple (Coxeter polynomial t⁵ − 25t⁴ − 15t³ − 15t² − 25t + 1; χ(U, τᵐV) > 0 for 2 ≤ m < 25 and all
   U, V ∈ {X, Y}; Euler norms of quasi-length 1, 2, 3, … are 1, 0, −15, … resp. 1, 0, −60, …, so only the mouth is
   rigid), hence G_X meets their components only in X, Y, and the path X → A → B → C → Y must leave them. The
   written proof (P11-REGULAR, "The two endpoint components do not contain a witnessing path") is checked: positivity
   of a_m for all m ≥ 2 from the reciprocal recurrence (a₅ > a₄, a₆ > a₅, then 25a_{m+4} − a_m > a_{m+4}); regularity
   of the five witness modules from Pv ≥ 0 and the monotone start P²v ≥ v, Pv, P³v ≥ P²v, P⁴v ≥ P³v for P = Φ^{±1}
   (minima 1, 1, 22, 579 and 3, 3, 77, 1960, reproduced); X, Y quasi-length one from Φe₁ = (7,2,2,2,1),
   Φe₂ = (5,1,0,1,1) (reproduced, zero-based labels); incompatibility of other translates from χ < 0. A polynomial
   bound across components is open. *Two arcs in one cluster* (P11-REGULAR, "Two Hom comparisons in a common
   cluster"; proof read: Happel–Ringel mono-or-epi, mutation of exceptional sequences, perpendicular categories):
   for compatible regular X, Y with Hom(Y, X) = 0, a variable M with X → M → Y in a common cluster exists iff
   Hom(X, Y) = 0 and some exceptional K in ⊥X ∩ Y⊥ (hereditary of rank n − 2) has χ(X, K) = −b < 0, χ(K, Y) = −a < 0;
   then [M] = a[Y] + [K] + b[X]. Both examples, (a, b) = (3, 2) and (3, 22), checked (`checks/p11_twohom_check.py`:
   class identity, Euler matrix on (X, K, Y), χ(M, M) = 1). Deciding whether such K exists is open in general;
   *projectives, injectives and their translates do not suffice* (prover, read): for 0→1→2→3→4 plus 0⇒4 (3),
   X = S₁, Y = S₃, the category ⊥X ∩ Y⊥ is the contracted quiver 0→2→4, 0⇒4 (3), and the unique K is S₂ (nonzero
   maps S₂ → K → S₂ when k₂ > k₀, k₄, then Happel–Ringel), which is regular there; regularity of S₁, S₂, S₃ and of the
   contracted S₂ checked numerically (`checks/p11_K_example_check.py`). Longer G_X paths cannot be shortened to
   one-cluster two-arc paths (the five-vertex stall: Hom(X, Y) ≠ 0). *Special case Y = τ²X* (prover, proof read):
   for compatible Hom-orthogonal regular X, Y with Y = τ²X the unique K is τX (a = b = 1): τX ∈ ⊥X ∩ Y⊥ by the AR
   formula and compatibility; any K has Hom(X, K) = Hom(K, Y) = 0, so Ext(K, τX) = Ext(τX, K) = 0 while
   χ(K, τX) = −χ(X, K) > 0 and χ(τX, K) = −χ(K, Y) > 0, and Happel–Ringel gives K ≅ τX. Test in the preprojective
   reference: H_xy = H_yx = 0 and c²U⁻ᵀe_x = U⁻ᵀe_y. *Support obstruction* (prover, #quiverproofs 2026-12-20, proof
   read): for simple Hom-orthogonal X = S_x, Y = S_y with out(x) ⊆ out(y) and in(y) ⊆ in(x), no K exists, even when
   the two linear sign conditions are strictly feasible. In the contracted (perpendicular) quiver the arrows from
   B = in(y) to A = out(x) number ≥ i_r a_s + b_r j_s, so the Tits form of K restricted to B ∪ A is negative
   (using Σ_B k² ≤ (i_B·k)², Σ_A k² ≤ (j_A·k)², a·k > i·k, b·k > j·k); restriction to a full subquiver preserves
   rigidity (Ext¹ surjects), contradiction. So a test for K must use more than the sign conditions. *Rank test for
   simple endpoints* (P11-REGULAR, "A rank test for simple endpoints"; proof read): for nonadjacent regular simples
   X = S_x, Y = S_y with a common predecessor (I ∩ B ≠ ∅) and a common successor (A ∩ J ≠ ∅), a one-cluster middle
   term M exists iff A \ J ≠ ∅ or B \ I ≠ ∅ (linear scan); necessity is the support obstruction, sufficiency an
   explicit exceptional K on {r, u, s} with scalar endomorphisms (I checked the Tits-form identity, the two signs and
   the arrow structure by hand). Numerical (`checks/p11_ranktest_check.py`): the witness has Tits form 1 and both
   strict signs in 3,000/3,000 random instances; the diamond 01(1), 02(2), 13(2), 23(1) has Coxeter polynomial
   (z² − 7z + 1)(z² + z + 1) and regular S₁, S₂. *Common sign for compatible summands* (P11-REGULAR, "A common sign
   for compatible summands"; proof read, including the rigidity of the composite representation via R ↦ R + U·L⁻):
   in the no-case A ⊆ J, B ⊆ I, all summands of a rigid W ⊕ X ⊕ Y meeting D = B ∪ A have defect
   δ = Σ_A k − Σ_B k of one nonzero sign; a nonzero N → X forces δ > 0 (then R is an isomorphism, so
   a·k = dim N_x > i·k) and Y → N forces δ < 0. Hence no Hom path X → … → Y inside one cluster, and, if D covers
   every vertex other than x, y, no word retaining both X and Y forces p_X ≤ p_Y (including endpoint properness away
   from the pair).
20. **[checked] Linear properness suffices on a wild layered family** (`P11-LAYERS.md`, `checks/p11_layers.py`,
   prover): Q with nonempty layers L, P, R (L, R acyclic inside, P independent), complete cross incidences l → u,
   u → r, l → r with direct multiplicities ≥ 2; for B = μ_P(Q), LP ⇔ TLP, every passing order has an online
   strategy, and both recognition of the family and the test take O(n³) operations. Hand-checked: triangles force
   rotations and span the cycle space (a chordless cycle meeting all three layers is a triangle; otherwise cone to a
   vertex of a missing layer), so d = g + Δh with h_u ≤ h_l ≤ h_r ≤ h_u + 1, binary heights; constant middle heights
   via an explicit acyclic seed; mixed middle heights via the cluster of simples S_u (regular by an invariant cone)
   and a global height assignment (r > l ⇒ 1) checked against every Hom comparison with the restriction/contraction
   lemmas of P11-REGULAR (l² + r² > 2lr + ia excludes l ≥ r), then the occurrence-graph proposition. Numerical, my
   own scripts: `checks/p11_layer_lp_check.py`, 40 random members (n = 4 exact TLP, n = 5 lookahead depth 5,
   internal arrows in 60%), 1,956 classes: 247 LP, all TLP, no non-LP class TLP (`p11_layer_lp.txt`);
   `checks/p11_layer_check.py`: the transjective test's 76 None verdicts on 1,968 classes are all TLP, no wrong
   verdict (`p11_layer_n45.txt`). *Extended to direct multiplicities ≥ 1* (same file, proof read): on a rigid
   representation the combined direct map ⊕L → ⊕R has full rank (change-of-basis variations send its kernel into its
   image), so compatible summands of opposite defect cannot coexist; a neutral (l = r) variable never shares a
   cluster with a middle simple (l² + r² > lr + ia ≥ 2lr); at the first neutral occurrence the surviving regular
   variables share a height e and the strategy switches to the distinguished seed g (e = 1) or g + Δ1_T (e = 0).
   Numerical (`p11_layer_lp_check.py … 1`, wild inputs only): 50 members, 2,592 classes, 307 LP, all TLP, no
   non-LP class TLP (`p11_layer_lp_dmin1.txt`). *The direct arrows cannot be dropped* (prover, checked by brute
   force in `checks/p11_layer_nodirect_check.py`): Q with L = (0,1,2,6), P = (3,4), R = (5), unit L → P → R,
   internal 0→2, 1→2, 2→6 and no L → R arrows; B = μ_P(Q) is wild, the order (4,0,1,2,6,5,3) is LP (transjective
   verdict None), and the word (5,0,5,4,5,0,1,4,1,2,4,2,0,5,0,4,5,0,6,1) has 1 or 2 reachable classes through step 19
   and none at the final letter 1 (every sign and wiggle retained); `word_test` also rejects it. The cut-set table in
   P11-LAYERS ("An obstruction with missing direct arrows") has the same number of reachable classes as my brute
   force at every step. *Missing direct arrows in general* (P11-LAYERS, last two sections; read for structure, not
   line by line): a trace invariant tr(D⁻¹BA) restricts supports of modules with N ⊕ S_u rigid; an induced copy of
   the 7-vertex configuration forces equal heights on its two middle vertices; if the graph of such forced pairs on
   P is connected, TLP reduces to the constant-middle-height potential test (O(n⁷) to find the selections).
   Instance check reproduced (`checks/p11_layer_connected.py`, output `p11_layer_connected_out.txt`): n = 8, same L, R
   and P = (3,4,7) with complete forced graph; all 40,320 orders, 17,304 wiggle classes, 13 LP; the 6 mixed-height
   LP classes each fail a length-21 word (every sign and wiggle retained; 12 failures among 78 class–word pairs,
   exactly the high-first/low-second pairs), and the 7 constant-height classes are certified seed orders (explicit
   acyclic root, principal-coefficient mutation, Gram order), hence TLP by `seedOrder_tlp`.
21. **[open]** Polynomial recognition of TLP for n ≥ 5 in general (remaining: wild inputs with unequal regular
   heights; non-wild classes beyond types A, D, Ã, D̃) (done: rank ≤ 4, types A, D, affine A, affine D
   pending a line-by-line review). Self-contained prompt for a parallel run: `P11-TLP-GENERAL.md`.

Note: an earlier breadth-first search (`checks/seed_orders.py`) used only the initial seed E = B and so missed the
class (∅ | l1 l2 l3) of the star; seed orders depend on the choice of the acyclic initial seed.

## Prover answers (verbatim)

**Answer 1 (L2):**

For P10, L2 follows from the winding inequality 2w(C)+b(C)≥1 for every nonempty closed graph walk, with b the number of
edges traversed against their arrows. It holds on chordless cycles by the prescribed windings and on backtracks.
Splitting at a repeated vertex is additive, and splitting at a chord increases b by exactly one with w additive. Take a
TLP class and write d=1 on backward arrows, 0 otherwise. LP excludes consecutive backward arrows. In its order
orientation add the constraints z≺x for every path x→y→z with d(xy)+d(yz)=1. A directed cycle in the enlarged graph
would expand to a walk with 2w+b≤0. Ordinary forward steps contribute zero, reversed backward edges −1, extra steps
traversed along the reversed two-path contribute 0. A linear extension makes every vertex proper at once. The same
proof works for any class with the prescribed windings and no consecutive backward arrows.

**Answer 2 (L1 and counting):**

For L1 and counting, every tear of a topological order of an acyclic B is TLP by NT5.2. Given prefix P, suffix Q,
start in the acyclic quiver with all edges between P,Q reversed. Mutate P as sinks in reverse prefix order. Each sink is
still positive so its c-mutation negates just that column. The resulting C at B is diagonal negative on P and positive
on Q, and its Gram order is Q,P. For the continuation take the c-sign at each move. NT5.2 gives linear properness, the
sign rule excludes minus if a positive index has a backward incoming arrow, plus is automatic if no such arrow, and
dually for negatives. Direct Gram conjugation by the c-update gives the proper mutation order. For k incoming leaves and
one outgoing, every subset of incoming leaves can occupy the right side, plus one order with all leaves on the left. All
other classes fail LP at the center.
