# Kernel-vector descent: an algorithm suggested by Tang's Lemma 4.1 (2026-11-29, idea stage)

**Claim (proof sketch below; numerics in `kdesc.py`).** Let B be an even skew-symmetric integer matrix with a
positive integer kernel vector v and strict budgets: Σ_j [b_kj]_+ v_j > 2 v_k for every k ("strict source").
Track v under mutation by kernel transport v_k ↦ Σ_j [b_kj]_+ v_j − v_k. Then from every (T, w) reachable
from (B, v), greedy descent (mutate at any k with budget_k < 2 w_k) returns exactly to (B, v), and every
greedy run has the same length L. Hence each such mutation class has a unique strict source. If ker B is
1-dimensional (n odd), w is determined by T (primitive positive kernel vector × gcd(v); gcd is transport-
invariant), so mutation equivalence on this class is decidable: descend both, compare up to permutation.

**Proof sketch (all ingredients are formalized in lean/QuiverMutation/Tang/{GMat,Normalize}.lean).**
1. `normalize_strict` (Tang Lemma 4.1): T is reached from S by a strictly increasing path; reversed, a
   strictly decreasing path of length L from T to S; coordinates ≥ v_S along it.
2. `crit_pair`: two descents k, j cannot be adjacent (|b_kj| ≥ 2 forces 2v_j ≤ S_k < 2v_k ≤ S_j < 2v_j).
3. Non-adjacent mutations commute with transport (`gmutate_comm`, `transport_comm`) and a descent at j
   persists after mutating k (`budget_gmutate_transport_of_zero`).
4. Exchange argument by induction on L: for every descent j at T, T·j has a strictly decreasing path of
   length L−1 to S (S has no descents). So any greedy run reaches S in exactly L steps.

**Relation to known results / to Tang.** Rank 3: the cyclic triangle (2a, 2c, 2b) has kernel vector
(c, b, a); transport is Vieta jumping c ↦ 2ab − c; strict budgets = ab > c, bc > a, ca > b — the classical
unique-minimal-element descent for mutation-cyclic triangles (ABBS, BBH), here for even weights in all ranks.
Connected acyclic quivers have no positive kernel vector, so these classes are mutation-cyclic: complementary
to the mutation-acyclic algorithms (ours; Tang 2611.00163). Tang's undecidable instances avoid the claim
exactly: the active block has a multi-dimensional kernel (one direction per mate pair), so the transported
vector is not determined by the endpoint and secretly carries the group element; frozen rows have v = 0.
With a 1-dimensional active kernel, frozen rows would just ride along and the problem is decidable.

**Numerics (sanity only, not proof):** 300 random strict sources (n = 3, 5, 7, entries in 2·[−3,3]), 5 random
words each (length ≤ 14): transported vector = primitive positive kernel vector in all cases; greedy descent
returned exactly to (B, v) in 1500/1500 runs.

**Open:** literature check (higher-rank Vieta/Markov descent may be known); running time (L can be exponential
in bit size; Euclid-style acceleration?); strict class with kernel dimension ≥ 2 — decidable or not?
Lean: a few hundred lines on top of Q0/Q1 would give a verified decision procedure for the class.

## Literature check (2026-11-29, preliminary, web search only)
- The transported kernel vector is exactly a **grading** in the sense of Grabowski, *Graded cluster algebras*
  (arXiv 1309.6170; with Launois, arXiv 1301.2133, Proc. LMS 2014): degrees of initial cluster variables with
  B·deg = 0, extended by mutation, deg x'_k = Σ_i [b_ik]_+ deg x_i − deg x_k. So greedy descent = lowering the
  degree of a cluster variable; a strict source = a seed where every exchange raises the degree.
- Rank 3: Beineke–Brüstle–Hille (arXiv math/0612213) unique minimal element of mutation-cyclic classes;
  Felikson–Shapiro–Tumarkin (arXiv 0811.1703) cite it; Felikson–Tumarkin (arXiv 1609.08828) geometric realization.
- Closest prior work found: Booker-Price, PhD thesis (Lancaster 2017), *Applications of graded methods to cluster
  variables in arbitrary types* (eprints.lancs.ac.uk/88866): mutation-cyclic matrices give gradings with all
  degrees positive and finitely many cluster variables per degree (mostly rank 3?). TO READ before claiming novelty.
- No higher-rank "unique minimal-degree seed / greedy descent" statement found yet.

## Correction (BLUEPRINT-K, 2026-11-29)
(A) holds for any kernel dimension; (B) holds per (matrix, vector) state; at the matrix level uniqueness of the strict
source needs dim ker = 1. Counterexample (rank 2): S = (0,6,−6,0 / −6,0,4,2 / 6,−4,0,−2 / 0,−2,2,0), v = (5,6,6,3);
T = μ₄S (b₂₃: 4 → 8) is a strict source with kernel vector (7,6,6,3) (checked by hand and by `decide`). (C) holds.
Lean plan: BLUEPRINT-K.md (K1–K5 core ≈ 1.5k lines, ≈ 330 already in lean/scratch-K/KDescKit.lean; K7 frozen rows).
