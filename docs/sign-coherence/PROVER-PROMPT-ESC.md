# Eventual sign coherence along sequences that are monotone on the mutable part

## 0. The task, and what counts as an answer

Settle Conjecture (ESC) of Section 2: whether every sequence that is reduced, weakly balanced and monotone **on the
mutable part** eventually makes every frozen configuration sign-coherent.

An answer is exactly one of the following.

- **(P) A complete proof** of (ESC) for every connected quiver of every rank.
- **(C) An explicit counterexample.** It must contain all of:
  - a connected quiver Q with frozen vertices;
  - an infinite mutation sequence given by a finite description (e.g. a periodic word or an explicit recursive rule);
  - complete proofs that the sequence is reduced, weakly balanced and monotone on the mutable part (Section 1.4);
  - a proof that Q^(t) fails to be sign-coherent for infinitely many t.

Not wanted:
- probabilistic statements;
- numerical evidence alone;
- special classes (rank 3 abundant is already done; see Section 3);
- counterexamples that are monotone only in the principal-coefficient exchange graph (Section 4.1 already gives one).

If a step is open, keep working on it.

## 1. Definitions and conventions

### 1.1 Quivers and matrices
- A quiver Q has mutable vertices [n] and frozen vertices u₁, …, u_m. Its extended exchange matrix B̂ is (n + m) × n:
  - the top n × n block B = B_Q is skew-symmetric (the mutable part);
  - the bottom rows a^(u) ∈ ℤⁿ are the frozen rows, with a^(u)_i = #(i → u) − #(u → i).
- Arrows between frozen vertices are ignored. Q is **connected** if B is connected (irreducible) and every frozen row
  is nonzero.

### 1.2 Mutation
μ_k (k ∈ [n]) acts on all rows of B̂:

  b'_{ij} = −b_{ij} if i = k or j = k, and otherwise b'_{ij} = b_{ij} + (|b_{ik}| b_{kj} + b_{ik} |b_{kj}|)/2.

So a frozen row a ↦ a′ with a′_k = −a_k and a′_j = a_j + (|a_k| b_{kj} + a_k |b_{kj}|)/2. This is linear on each half
space {a_k ≥ 0} and {a_k ≤ 0}: a′ = a·S_k^{+} or a′ = a·S_k^{−}, where S_k^{±} are the two "tropical" matrices
(identity except row k). Rows evolve independently of each other.

### 1.3 Sign coherence
- A mutable vertex i is **green** (resp. **red**) if every frozen entry a^(u)_i is ≥ 0 (resp. ≤ 0) and at least one is
  nonzero.
- Q is **sign-coherent** if every mutable vertex is red or green.
- With one frozen row a, this means a_i ≠ 0 for all i. With two rows a and b, it means a_i b_i ≥ 0 and
  (a_i, b_i) ≠ (0, 0) for all i.

### 1.4 Sequences
A sequence M = m₁m₂⋯ (m_j ∈ [n]) gives Q^(0) = Q and Q^(t) = μ_{m_t}(Q^(t−1)). It is:
- **reduced** if m_t ≠ m_{t+1};
- **weakly balanced** if every k ∈ [n] occurs infinitely often;
- **monotone on the mutable part** if d(B, B^(t)) = t for every t. Here d is distance in the **labelled mutation graph
  of the mutable part**: vertices are n × n skew matrices, and B ~ μ_k(B). There is no relabelling and no frozen data.
  So the walk B^(0), B^(1), … is a geodesic ray in that graph.

An infinite monotone sequence exists only when the mutable part is mutation-infinite (the graph is otherwise finite).
Not every finite monotone path extends to an infinite one.

## 2. The conjecture

**(ESC)** Let Q be connected, with at least one frozen vertex, and let M be reduced, weakly balanced and monotone on the
mutable part. Then there is T with Q^(t) sign-coherent for all t > T.

**Equivalent form (Gekhtman–Nakanishi style).** Fix B. Monotonicity on the mutable part doesn't depend on frozen data,
so (ESC) is equivalent to the following: for all nonzero a, b ∈ ℤⁿ, the rows a^(t) and b^(t) evolved along M are
eventually coherent (a_i b_i ≥ 0 and (a_i, b_i) ≠ (0, 0) for every i). Applying it to pairs of rows gives the
multi-row statement.

## 3. Known results

1. **Sign coherence theorem** (Derksen–Weyman–Zelevinsky 2010; Gross–Hacking–Keel–Kontsevich 2018). Suppose that at
   some seed every frozen row lies in the closed positive orthant (all vertices green), e.g. the principal framing.
   Then every quiver reached from it is sign-coherent.
   - Consequence: nonnegative combinations of principal rows evolve linearly, a ↦ a·C_t, where C_t is the C-matrix.
   - Consequence: if at some time every frozen row lies in the closed positive orthant (or every row in the closed
     negative orthant), then afterwards no vertex ever sees opposite signs, along any sequence. A vertex can still see
     only zeros: for example a = b = e₁ gives a^(t) = row 1 of C_t, which may have zero entries.
2. **Gekhtman–Nakanishi** (Exp. Math. 2022, arXiv:1904.00971).
   - The statement holds in rank 2 (every infinite type).
   - It holds for the Markov quiver along (123)^∞, via the golden-ratio irrationality of the limiting direction.
   - Weak balance is necessary: for Markov along (12)^∞ and a = (1, −1, c), the signs alternate forever.
   - T can't be uniform in the rows: for Markov, the pattern (+, −, +) persists arbitrarily long before flipping.
3. **Warkentin forks.**
   - Definition: a fork is an abundant (≥ 2 arrows between every pair), non-acyclic quiver with a point of return r
     such that b_{ij} > b_{ri} and b_{ij} > b_{jr} for all i ∈ F⁺(r) and j ∈ F⁻(r), and F^±(r) induce acyclic
     subquivers.
   - **Tree lemma:** deleting the edge Q — μ_r(Q) leaves an infinite complete (n − 1)-ary tree of forks rooted at Q.
   - Forks cover most of the mutation graph of a mutation-infinite class.
4. **Burcroff–Neville** (arXiv:2605.12865).
   - *Ice fork:* each Q|_{[n] ∪ u} is a fork, all with a common point of return r.
   - *Ice fork theorem:* if M is reduced, m₁ ≠ r, and every vertex appears among m₁, …, m_i, then Q^(j) is
     sign-coherent for all j > i.
   - *Main theorem:* if the mutable part is mutation-infinite and the m_i are i.i.d. uniform, the sequence is
     eventually sign-coherent with probability 1.
   - *Rank 3:* the conjecture holds in full for mutation-abundant rank-3 quivers (acyclic with ≥ 2 arrows everywhere,
     or no acyclic quiver in the class). This uses "brog" 4-colourings, which are eventually coherent along
     cycle-preserving sequences that mutate every vertex.
   - Some rank-3 quivers have balanced monotone sequences that never reach an ice fork.
5. **Ervin**, as summarized by Burcroff–Neville. If a fork is sign-coherent and satisfies some mild conditions, then
   any mutation sequence starting at it visits only sign-coherent quivers. **Grant:** certain c-vectors stabilize. **Ishibashi–Kano:** sign stability of mutation loops.

## 4. Further facts (with proofs)

### 4.1 Why "on the mutable part" is essential
- **The example.** B = directed 4-cycle 1 → 2 → 3 → 4 → 1 with all weights 4, M = (1,3,2,4)^∞, and frozen rows
  a = (1,2,1,2) and −a.
- **Why the rows never cohere.**
  - Vertices 1, 3 (and 2, 4) have opposite columns, b_{1·} = −b_{3·}.
  - On rows of the form (x₁, x₂, x₁, x₂), the composite μ₃μ₁ acts **linearly**: (x₁, x₂) ↦ (−x₁, x₂ + 4x₁). Likewise
    for μ₄μ₂.
  - So a^(t) = −(−a)^(t) ≠ 0 at every even t, and coherence fails forever.
- **Monotone only in the framed graph.**
  - M is a geodesic ray in the exchange graph of labelled seeds with principal coefficients. Proof via §4.3: the
    grading v = 𝟏, no flat steps (entries ≡ 0 mod 4, v odd), every step an ascent, and charge conservation with
    invertible C-matrices along the walk.
  - But the mutable part runs B → μ₁B → −B → μ₂(−B) → B, so M is not monotone on the mutable part.
- **Lesson.** The tropical action can have invariant subspaces on which it is linear (here, from opposite-column
  pairs). On those, a and −a stay opposite. A proof of (ESC) must use mutable-part monotonicity to rule out such
  linear regimes recurring forever.

### 4.2 Charge conservation
- Let v ∈ ker B and transport it along M by v'_k = −v_k + Σ_i [b_{ik}]₊ v_i, which equals Σ_i [b_{ki}]₊ v_i because
  Bv = 0; other coordinates are unchanged. Then B^(t) v^(t) = 0, and **a^(t) · v^(t) = a · v for every frozen row
  and every t**.
- Proof: mutation of the full skew matrix is a congruence B̃′ = SᵀB̃S with S = J_k + F, where F is supported on row k
  and S² = I. Apply it to (v, 0).

### 4.3 Gradings and certified monotone sequences
**Strict source.** (B, v) with B even and skew, v ∈ ker B, v > 0, and budget_k = Σ_i [b_{ik}]₊ v_i > 2v_k for every
k. Graded states ⟨B, v⟩ evolve by mutation plus the transport above.
- k is a **descent** if budget_k < 2v_k and an **ascent** if budget_k > 2v_k.
- μ_k fixes budget_k (because Bv = 0), so it swaps ascents and descents at k.

**Theorem A** (machine-checked in Lean 4, any corank). For a strict source and any reachable state s, every maximal
descent path from s has the same length h(s) and ends at the source.
- So when no step is flat, h changes by exactly ±1 under every mutation. Then h = distance to the source in the graph
  of graded states.

**No flat steps.** If every entry of B is ≡ 0 (mod 4) and v is odd, this persists (mutation adds xy or 0), and
budget ≡ 0 ≢ 2v (mod 4). So no step is ever flat.

**Corank 1.** v^(t) is determined by B^(t) (it is the positive kernel generator times gcd(v)). So the graph of graded
states *is* the labelled mutation graph of the mutable part. With no flat steps:
- **every ascent sequence from the source is monotone on the mutable part**;
- every mutable-monotone sequence from the source is an ascent sequence.

**Example.** The regular tournament on 5 vertices (i → i+1, i+2 mod 5) with all weights 4, and v = 𝟏 (every budget
8 > 2). Combined with §4.2: in these classes, along a monotone sequence from the source, v^(t) grows coordinatewise
(v^(t) ≥ v^(0)) while every frozen row keeps its charge a·v.

### 4.4 Tropical picture
- Frozen rows are tropical points; the sign vector of a^(t) is the orthant of a in seed t's tropical chart.
- (ESC) says: along a mutable-monotone ray, for any two nonzero integer points, eventually no seed's chart separates
  them.
- In rank 2 (b ≥ 3), the charts converge to a limit ray of irrational slope, which no integer point lies on. That is
  why rank 2 works.

## 5. Numerical evidence
Exact integer computations on the 5-vertex tournament class of §4.3 (weight 4, v = 𝟏). Every sequence below starts
at the strict source and uses only ascents, so it is certified monotone on the mutable part. The frozen rows are pairs
(a, −a) and (a, b), with entries random in [−9, 9].

| ascent rule | steps | coherence required on | every vertex in the window? | coherent pairs |
|---|---|---|---|---|
| least-recently-mutated ascent | 32 | last 12 steps | yes, all runs | **240/240** |
| least-recently-mutated ascent | 40 | last 15 steps | yes, all runs | **120/120** (entries up to 2.8·10⁵ bits) |
| uniformly random ascent | 18 | last 6 steps | not checked | 336/360 |
| smallest budget surplus | 400 | last 100 steps | **no**: every run gets stuck on a proper subset of vertices | 28/120 |

- The last rule shows that incoherence can persist along mutable-monotone sequences that stop mutating some vertex.
  That is consistent with weak balance being necessary.
- Under that rule entries grow only linearly. Along balanced ascent sequences they grow doubly exponentially (log-sizes
  add up, as along forks).

## 6. Barriers
- **No uniform T** (Markov), so any proof must be row-dependent.
- **Framed-graph monotonicity is not enough** (§4.1). Arguments that only use growth of C-matrices, or geodesicity in
  the exchange graph, can't work as they stand.
- **Ice forks needn't appear** along balanced monotone sequences (rank 3 examples), so B–N's fork route alone doesn't
  cover all monotone sequences.
- **Weak balance is necessary** (Markov (12)^∞).
- **Row evolution is only piecewise linear**, with linearity exactly on the half-spaces {a_k ≥ 0} and {a_k ≤ 0} at the
  mutated k. Absence of opposite signs is preserved for rows in a common orthant ±(positive orthant) (sign coherence
  theorem), but not for rows in a common mixed orthant.
- **Mutable-monotone sequences are rigid.** Many quivers admit finite monotone paths with no infinite extension. A
  counterexample must come with a proof of monotonicity for the whole infinite sequence; §4.3 gives one certification
  method.
