## REPORT
(Forks moonshot, 2026-11-12. Labels: PROVED, COMPUTED, CONJECTURED, FALSE. Code in `code/`, outputs in `out/`.
Throughout, W(Q) = Σ_{i<j}|b_ij| and M(Q) = max|b_ij|.)

### Question
Can Warkentin's forks give a combinatorial decision procedure for mutation-acyclicity, as follows?
1. Unfork by mutating at points of return.
2. Decide inside the forkless part.

Four sub-questions:
- (a) exact literature statements;
- (b) does unforking decrease the weight, within about n²β steps?
- (c) the structure of forkless parts of mutation-acyclic classes, short paths, greedy rules, humps;
- (d) is the resulting algorithm poly(n, β) or provably faster, and how does it compare with the spectral solver?

### (a) Literature (numbers checked in the PDFs)
**Warkentin, thesis (TU Chemnitz 2014).**
- Def 2.1: fork, point of return (por).
- Rem 2.2: every vertex of a mutation-acyclic quiver satisfies (F2). The proof uses [BMR08, Cor 5.3]: full subquivers of mutation-acyclic quivers are mutation-acyclic.
- Lemma 2.3: (a) Q−{r} is acyclic; (c) every 3-cycle is i→r→j→i with q_ji > q_ir, q_rj; (d) every vertex has both in- and out-neighbours; (e) the por is unique.
- Lemma 2.4: heredity of forks.
- Lemma 2.5: for k ≠ r, μ_k(fork) is a fork with por k and more arrows. The proof shows that no |q_ij| decreases.
- Lemma 2.8 (Tree Lemma); Thm 3.2 (mutation-infinite ⟺ mutation-equivalent to a fork); Cor 3.10 (a fork is reached within n³/3 mutations).
- Cor 4.4: if q_ir q_rj − q_ji > q_ir, q_rj for all i, j, the exchange graph is a tree.
- Cor 4.5: the forkless part is convex and determines Γ.
- Thm 5.1: distance to a fork is at most D(n). Thm 9.4: abundant acyclic. Thms 10.1 and 10.3: rank 3.

**Ervin, arXiv:2306.07502.**
- Lemma 2.15: an abundant acyclic class contains exactly n non-forks, forming the source-mutation n-cycle.
- Thm 3.5 (= Thm 1.1): a finite forkless part is hereditary, with bound max{M, m}. Cors 3.6 and 3.7.
- Text after Cor 3.7: no upper bound on the size of a finite forkless part for n = 4 (a 14-element example); the path i=2⇒j=2⇒k=2⇒l is mutation-acyclic with an infinite forkless part.
- Pre-forks: Def 4.5 (pre-fork, = Warkentin Def 3.7), Def 4.14 (wing); Lemma 4.23 and Cor 4.25 (pre-fork tree structure); Cor 5.3 (keys: pre-forkless part has 4(n−2) or 10(n−2) elements); Thm 5.4 (bound max{M, 10m−20}).

**Fomin–Neville, arXiv:2304.11505.**
- Lemma 3.6: a large-weight cyclic triangle has at most one descent, opposite the maximum weight; descent ⟺ 2c > ab.
- Defs 6.2 (vortex) and 6.3 (global descent).
- Rem 6.4: with large weights and vortex-free, a global descent increases no weight.
- Lemma 6.8, Cor 6.9, Def 6.10 (exit), Lemma 6.11 (complete (n−1)-ary tree), Prop 6.13.
- Rem 6.1: these are loose counterparts of Warkentin's Lemmas 2.5, 2.8 and 3.5.

**Ervin–Neville, arXiv:2504.06573.** Def 2.32 (fork); Lemma 3.8 (reduced reddening sequences of non-forks avoid forks).

**Armstrong-Williams–Hirst–Jackson–Lee, arXiv:2411.04209, Thm 2.9.** Rank 4 with weights ≤ 2 is decidable (computer-assisted).

**Gap.** I found nothing in these sources that bounds the size of finite forkless parts (Ervin: no such bound exists for n = 4), and nothing that bounds the distance from a non-fork to an acyclic quiver.

### (b) Unforking

**Prop U.** Let F be a fork with por r and F′ = μ_r F.

- **(U1) PROVED (Warkentin 2.5, 2.8).** Exactly one of the following holds:
  - F′ is a non-fork;
  - F′ is a fork with por r′ ≠ r;
  - F′ is a fork with por r ("center"). Then the Tree Lemma, applied on both sides, shows that every quiver in the class is a fork, so the answer is NO.
- **(U2) PROVED.** In the case r′ ≠ r:
  - |b_ij(F′)| ≤ |b_ij(F)| for all i, j;
  - every pair in In_{F′}(r)×Out_{F′}(r) drops by at least 2;
  - hence W(F) − W(F′) ≥ 2(n−2).

  *Proof.* Apply Lemma 2.5 to (F′, k = r); we compare F′ with F = μ_r F′, so "grows" below means from F′ to F. Take a pair i→r→j in F′ with a = b_ir and b = b_rj.
  - If the triangle is acyclic, the pair grows by ab ≥ 4.
  - If the triangle is cyclic, then by Lemma 2.3(c) r′ ∈ {i, j}, and the edge opposite r′ is the strict maximum, say a > b, c. The pair goes from c to ab − c, a change of ab − 2c ≥ 2(a − c) ≥ 2.
  - Finally |In|·|Out| ≥ n−2 by Lemma 2.3(d). ∎
- **(U3) PROVED.** Unless a center occurs, the chain reaches a non-fork after t ≤ 1 + (W(F) − n(n−1))/(2(n−2)) ≤ 1 + n(n−1)(β−2)/(4(n−2)) steps. The proof uses that the last fork is abundant, so its W is at least n(n−1).
- **(U4) Triangle lemma (PROVED).** Let a, b ≥ 2, c > max(a, b), and C = a²+b²+c²−abc > 4. Then ab < 2c, so |c − ab| < c.

  *Proof.* Let f(x) = x² − abx + a² + b² − 4, and take a ≤ b. Then f(b) = (2−a)(b²−a−2) ≤ 0 < f(c) and c > b. So c lies beyond the larger root, which is at least ab/2. ∎

  *Consequence (PROVED).* If F has no cyclic triangle with C ≤ 4, every step, including the last, is entrywise non-increasing and strictly lowers W. This holds in every mutation-acyclic class, by BMR08 Cor 5.3 and BBH. Equivalently, such forks have FN global descent at r and are vortex-free, so this is FN Rem 6.4 plus that observation.
- **(U5) PROVED.** If an unforking step increases any entry, F contains a mutation-cyclic triangle, so the answer is NO.

**FALSE as stated:** "μ_r always decreases W".
- The (3,4,5)-cycle is a center.
- q = (−3,3,10,−8,−11,2) is a fork with W = 37. Its μ_r is a non-fork with W = 38. Both are NO instances (Rust).

**Tightness (PROVED by hand).** The cyclic triangle (2, k, k+2) unforks in exactly k/2 = (β−2)/2 steps, through (2, k+2−2j, k−2j), and k/2 is its distance to an acyclic quiver (descent report). So a plain path certificate needs Ω(β) mutations, and (U3) is within a factor of 2 for this family.

**COMPUTED.**
- `t1_unfork.py`: 12,000 random forks (n = 3..6), 0 violations of (U2) or (U3).
- `e5_macro.py`: 540 forks in mutation-acyclic classes, with n = 4, 5, 6 and M up to 10^160.
  - Unforking takes at most 132 steps.
  - Counting each run k,l,k,l,… with |b_kl| = 2 as one macro-step, there are at most 0.68·log₂M macro-steps.
- CONJECTURED: compressed unforking takes O(poly(n)·log β) macro-steps.

### (c) Forkless parts of mutation-acyclic classes

**PROVED.**
- **Abundant acyclic classes.** The forkless part is exactly the n acyclic quivers (Ervin 2.15). So unforking alone decides the class, with an entrywise non-increasing path.
- **Rank 3, complete.** Unfork (by U1–U5, this is monotone or ends in NO). Then look at the root X:
  - X acyclic: YES.
  - X cyclic and abundant: a non-fork has a repeated maximum, and then C − 4 = (a−2)(a+2−b²) ≤ 0. So NO by BBH.
  - X cyclic with weights (1, b, c), b ≤ c: mutate at the vertex opposite c. This gives the acyclic quiver (1, b, c−b).

  Hence every rank-3 non-fork in a mutation-acyclic class is within distance 1 of an acyclic quiver. Also, Conjecture MH below holds in rank 3, with an entrywise non-increasing path. This is equivalent to BBH; no novelty is claimed.
- **Prop C (from Warkentin Cor 4.5).** The forkless part is connected and convex. So if the forkless component of the root is finite and contains no acyclic quiver, the answer is NO.

**COMPUTED (sizes).**
- Rank 3 (`e1`, 294 seeds with entries ≤ 6): finite forkless parts, of sizes in {3, 4, 10, 12, 14, 36}.
- Rank 4 box |b| ≤ 3 (`e12`): 1773 of 1828 YES quivers have an infinite forkless part (more than 3000 non-forks). The finite parts are of two kinds:
  - abundant acyclic, size 4;
  - mutation-finite, sizes 50, 54, 120, 144.
- CONJECTURED (FL4): a mutation-infinite, mutation-acyclic rank-4 class has a finite forkless part iff it contains an abundant acyclic quiver.
- `e10`, families with one or two entries equal to 0 or 1 (key0/1, far0/1, two0, path0; n = 4, 5; w = 2..8): the forkless part is always infinite. But {non-forks with M ≤ w} is exactly the set of acyclic quivers (5–10 of them), and {M ≤ 8w} has at most 94 elements.
- `e11`, Ervin's large finite forkless parts (a sink attached to a deep fork) have size 2·depth+4 and contain no acyclic quiver. They are trivially NO, since In(sink) is a 3-cycle (Warkentin Rem 2.2).

**Greedy rules.**
- **FALSE (PROVED):** greedy descent in W, Σb², (M, W), or any potential that is strictly monotone in the sorted |b_ij|.
  - Counterexample: the oriented unit 4-cycle, which is mutation-acyclic (type D₄). All four neighbours have magnitudes {1,1,1,1,1,0}, against {1,1,1,1,0,0}.
  - So it is a W-hump: every path to an acyclic quiver first raises W from 4 to 5.
- **COMPUTED** (`e14`, the 1329 non-acyclic YES quivers in the rank-4 box |b| ≤ 4): traps for every potential tried.

  | Potential | Traps |
  |---|---|
  | W | 43 |
  | M (plateaus) | 765 |
  | Σb² | 19 |
  | (M, W) | 29 |
  | sorted magnitudes | 19 |
  | (cyc3, W) | 84 |
  | (M, cyc3, W) | 51 |

**Humps.**
- W-humps are common, with excess ≤ 3: rank 4, R = 3: 558 of 2666 classes; rank 5, R = 1: 134 of 267 classes, excess ≤ 2.
- M-humps: none found.

**CONJECTURE MH.** Every quiver X in a mutation-acyclic class reaches an acyclic quiver through quivers Y with M(Y) ≤ M(X). By the Tree Lemma, the path can be taken through non-forks. Evidence, all COMPUTED with 0 counterexamples:
- `e7_box.py`, exhaustive rank-4 boxes |b| ≤ 2, 3, 4, 5 (381 / 2650 / 11590 / 38025 quivers up to S₄ and reversal): every input left unresolved by the search ("NO*") was checked by Rust, and all are NO. So MH holds for every rank-4 quiver with |b| ≤ 5.
- `e2b`, rank 5: every class of an acyclic seed with entries ≤ 1, 21.4 M nodes with an exact minimax pass. Also rank 4 with seeds ≤ 3.
- `e9`, rank 5 with |b| ≤ 2 (5304 random quivers; run stopped): of the 479 NO* from the search, 459 are Rust NO, and the 20 Rust timeouts (60 s) were all proved NO by `e8`.
- `e3` (a–d): 1485 random-walk and forkless-walk YES inputs, n = 4..7.
- Affine families (`e4`).

### (d) The algorithm `code/fdecide.py`
**Steps:**
1. Proved NO filters:
   - bad triangle (BBH, with BMR08 Cor 5.3);
   - cyclic In/Out (Warkentin Rem 2.2);
   - no proper cyclic order in the sense of FN COQ (def. "wiggle class proper"). This is necessary by Neville ATP Thm 1.1. An earlier, stronger "naive" version was unsound in principle; see the correction above. No answer changed.
2. Unfork (U1–U5).
3. Best-first or breadth-first search in the plateau {non-forks Y : M(Y) ≤ M(root)}.
4. `beyond()`: an uncapped forkless search for a filter failure (at non-forks and their fork neighbours), or for exhaustion (Prop C).

**Status of the answers:**
- YES always carries a mutation path, re-checked.
- NO is proved.
- NO* is NO conditional on MH.

**Bounds:**
- Unforking: (U3).
- The plateau has at most (2β+1)^{n(n−1)/2} elements.
- **Under MH (CONJECTURED):** a complete algorithm in time poly(n)·(2β+1)^{n(n−1)/2}, which is far below the spectral bound (n(1+β))^{8n⁵}. It is not proved.

**Not poly(n, β) (COMPUTED, `e13`/`e13b`).** Plateau search is exponential in n, even inside M ≤ 1 classes, although YES paths stay short (at most 22 mutations):
- breadth-first: median 66k nodes for Ã₁₁ and 339k for Ã₁₂;
- best-first: about 5–15× fewer nodes, but still 125k for Ã₁₄.

Along affine directions the cost is also linear in β (`e4`). Since a path certificate needs Ω(β) steps, getting poly(n, log β) would need compressed paths.

**Comparison with the Rust spectral solver (COMPUTED; 0 disagreements anywhere):**

| Set | comb answers | comb time | Rust time |
|---|---|---|---|
| walk5 (120 YES) | all YES | median 2.2 ms, max 36 ms | median 62 ms, max 24 s |
| rand5 (300) | 130 YES, 167 NO, 3 NO* | total 2.6 s | total 1644 s; 15 timeouts at 40 s |
| cases_r5 (20) | 12 YES, 8 NO, all proved | under 10 ms in total | up to 45 s |

- In rand5, all 15 of Rust's timeouts are proved NO by comb.
- rand4 (300): 202 YES, 84 NO, 14 NO*.
- rank-5 sample `e9` (5304 quivers): 2303 YES, 2977 NO, 24 NO*. Every NO* is NO by Rust or by a certificate.
- Unconditional coverage of NO answers with `beyond()`:

  | Set | NO answers proved | Left as NO* |
  |---|---|---|
  | rank-4 box \|b\| ≤ 4 | 3694 of 4406 | 712 |
  | rank-5 sample | 455 of 477 former NO* upgraded | 22 |
  | r4b2 | 114 of 133 | 19 |
  | r4b3 | 59 of 70 | 11 |

- The 19 r4b2 NO* have no filter failure in the full depth-10 mutation ball, forks included.

**Verdict.** "Unfork, then decide in the forkless part" works as a fast, certifying YES procedure. Its NO side is complete only under MH.
- Unforking is provably polynomial in β, and monotone in mutation-acyclic classes.
- The forkless part is the wrong finite object: it is usually infinite for YES classes. The right object is the plateau {M ≤ m}, and its search is exponential in n.

### What is needed next
1. **Prove MH, or any explicit bound on the minimax pass.** The rank-4 journal data on sublevel connectivity, P₄(R) ≈ 2R², concern a stronger property. MH would make the algorithm complete, with a much better bound than the spectral one.
2. **A plateau rule** to replace search, for example via the "fat vertex / Kronecker fibre" structure from the journal, or via c-vectors.
3. **Pre-fork pruning** (Ervin Lemma 4.23 / Cor 4.25) as a second-level Prop C. Key classes have finite pre-forkless parts. A proof of entrywise monotonicity along pre-fork trees would be needed.
4. **A proof of compressed unforking** in O(poly(n)·log β) macro-steps. Rank 3 looks routine.
5. **Combination with the window moonshot's Markov-invariant candidates** (Neville) as a NO filter for the residual NO* inputs.
