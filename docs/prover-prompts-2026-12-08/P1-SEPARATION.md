# Prover prompt: an elementary proof that the morsification quivers of x^a + y^b have pairwise distinct mutation classes

This prompt is self-contained.
* **[cited]** marks a published theorem you may use as stated.
* **[proved]** marks a statement whose proof is complete (machine-checked); use it freely, do not re-derive it.

## 0. The task

**Prove Theorem S (§2).**

**Only a complete proof is wanted.** It must cover every pair (a, b), (a′, b′) with a ≥ b ≥ 2 and a′ ≥ b′ ≥ 2.
The proof must be **elementary**: combinatorics and linear algebra over ℤ, ℚ and ℤ[t, t⁻¹] applied to the quivers
themselves. It may not use, as proof steps: quivers with potential, non-degenerate potentials, Ginzburg algebras,
cluster or derived categories, or the topology of links, Milnor fibres or monodromy. (Those may motivate; the
reason for the restriction is that the proof will be machine-checked in a library that has none of them.)

**Not wanted:**
* proofs for special families only (fixed b, gcd(a,b) = 1 only, small a, finitely many cases);
* numerical evidence;
* a proof that cites Casals' theorem (§3.4) or non-degeneracy/uniqueness of potentials;
* reformulations, or descriptions of where an argument stops.

If an approach leaves a case open, keep working on that case, then write up the complete argument.

## 1. Definitions

**1.1 Quivers and mutation.** A quiver on vertex set V (finite, no loops, no oriented 2-cycles) is encoded by its
exchange matrix B ∈ ℤ^{V×V}, skew-symmetric, b_ij = #(arrows i→j) − #(arrows j→i). Mutation at k:
b′_ij = −b_ij if k ∈ {i, j}, and b′_ij = b_ij + [b_ik]₊[b_kj]₊ − [−b_ik]₊[−b_kj]₊ otherwise ([x]₊ = max(x,0)).
Two quivers are **mutation equivalent** if a finite sequence of mutations followed by a relabelling of vertices
transforms one into the other.

**1.2 Fence quivers of positive braid words.** Let w = σ_{l_1} σ_{l_2} ⋯ σ_{l_m} be a word in the Artin generators
σ_1, …, σ_{b−1} (positions 1, …, m; letter at position x has *level* l_x). For a position f, let prv(f) be the
largest position x < f with l_x = l_f, if it exists. The vertices of the fence quiver F(w) are the positions f for
which prv(f) exists (one vertex for each pair of consecutive occurrences of a letter; think of the open interval
(prv f, f) on level l_f). Arrows:
* (same level) if l_e = l_f and prv(f) = e (so e itself is a vertex), one arrow e → f;
* (adjacent levels) if l_f = l_e + 1 and the intervals interleave, prv(f) < prv(e) < f < e, one arrow e → f;
  if prv(e) < prv(f) < e < f, one arrow f → e; nested or disjoint intervals give no arrow;
* no other arrows.

**1.3 The quivers F_{a,b}.** For b ≥ 2 let P_0 = ∏_{l even} σ_l and P_1 = ∏_{l odd} σ_l (product over
1 ≤ l ≤ b−1; the factors commute). For a ≥ b ≥ 2 set **F_{a,b} := F((P_0 P_1)^a)**, a quiver on (a−1)(b−1)
vertices. (Reordering commuting letters only relabels F(w) [proved].)

**1.4 Cyclically ordered quivers (Fomin–Neville).** A COQ is a quiver with a cyclic ordering σ of its vertices. A
two-arrow path i → j → k makes a *right turn* at j if σ = (…, i, …, j, …, k, …). A vertex j is *proper* if every
two-arrow path through j makes a right turn at j; the COQ is *proper* if all vertices are. *Wiggle*: swap two
cyclically adjacent vertices joined by no arrow. A *proper mutation* is a mutation at a proper vertex j, after which j
is moved clockwise past all vertices of Out(j) = {k : j → k} without passing any vertex of In(j) = {i : i → j}
(canonical up to wiggles). A COQ is *totally proper* if every COQ obtained from it by proper mutations is proper.
For a linear order cutting σ, the *unipotent companion* U is the upper unitriangular matrix with U − Uᵀ = −B; the
*Alexander polynomial* is Δ_{(Q,σ)}(t) = det(tUᵀ − U) (independent of the cut up to sign).

## 2. Theorem S

**Theorem S.** Let a ≥ b ≥ 2 and a′ ≥ b′ ≥ 2. If F_{a,b} and F_{a′,b′} are mutation equivalent, then (a, b) = (a′, b′).

## 3. What is known

**3.1 Easy invariants.** F_{a,b} has μ = (a−1)(b−1) vertices, and rank B = μ − gcd(a,b) + 1 [cited: FPST, r = n − rank B + 1
with r = gcd(a,b) branches]. Rank and size are mutation invariants [proved], so Theorem S is open exactly for pairs with equal μ and equal gcd. The smallest open pair is
(7,3) versus (5,4) (μ = 12, gcd 1). (The case b = 2, i.e. type A_{a−1}, is separated from all others by the
finite-type classification [proved].)

**3.2 Barrier: congruence-class invariants of B are useless.** For gcd(a,b) = 1, B(F_{a,b}) is unimodular
(det B = Δ_{a,b}(1) = ±1, by §3.6 at t = 1), and all unimodular skew-symmetric integer forms of a given size are congruent over ℤ. So any invariant of
the integral congruence class of B (Smith form, determinant, …) only sees μ. Mutation is an integral congruence
(B′ = FᵀBF with F² = I) [proved], so any successful invariant must use more than the congruence class of B.

**3.3 [proved] Graded Euler matrix.** Let d : arrows → ℤ be a grading, A_ij(t) = Σ_{arrows α: i→j} t^{d(α)},
Ā(t) = A(t⁻¹), and E(t) = (1−t)I − A(t)ᵀ + t·Ā(t). *Left graded pre-mutation at k* (k without loops): every arrow
k → i of degree e becomes i → k of degree −e; every arrow j → k of degree e becomes k → j of degree 1 − e; every
two-arrow path i → k → j of degrees e, e′ adds an arrow i → j of degree e + e′; then remove *balanced pairs*
(x : i → j, y : j → i with d(x) + d(y) = 1) as long as any exist. If (Q′, d′) arises from (Q, d) this way, then
E′ = M_k^† E M_k, where M_k is the identity with row k replaced by (Ā_kj)_{j≠k} and −1 at (k,k), and
M^† = M(t⁻¹)ᵀ; hence det E and the ℤ[t^{±1}]-module coker E are unchanged. (Also for right pre-mutation.)
For the *descent grading* of a linear order (d = 0 on arrows going up, 1 on arrows going down), E(t) = Uᵀ − tU.
**Gap on this route:** an ordinary mutation of Q need not be a graded pre-mutation for gradings of the right kind; one
needs a rule assigning to every quiver Q′ mutation equivalent to F_{a,b} a grading d(Q′), well defined up to vertex
gauge (d(α) ↦ d(α) + c_{head α} − c_{tail α}), such that every mutation is a graded pre-mutation between them, and
with det E_{d(F_{a,b})}(t) = Δ_{a,b}(t) (§3.5). No such rule is known elementarily.

**3.4 [cited, not to be used] Casals (2026).** For quivers mutation equivalent to fence quivers, Casals proves that
coker E(t) for a canonical grading is a mutation invariant, using uniqueness of non-degenerate potentials and of
"dilation classes" of graded quivers with potential; det E(t) = Δ_{a,b}(t) for F_{a,b}. This implies Theorem S, but by
non-elementary means.

**3.5 [cited] The polynomial.** Let L = lcm(a,b), g = gcd(a,b) and
Δ_{a,b}(t) = (t^L − 1)^g (t − 1) / ((t^a − 1)(t^b − 1)), a polynomial of degree μ. **[proved] Δ_{a,b} determines (a,b)**
for a ≥ b ≥ 2. So any elementary mutation invariant that equals Δ_{a,b} on F_{a,b} proves Theorem S.

**3.6 [cited / proved] Proper COQs.** (Fomin–Neville) Proper mutations preserve the integral congruence class of U,
hence Δ_{(Q,σ)}. In a totally proper COQ every mutation is proper, and a quiver has at most one totally proper cyclic
ordering up to wiggles; hence if some quiver of a mutation class has a totally proper ordering, its Alexander
polynomial is an invariant of the whole mutation class. Known totally proper: every mutation-acyclic quiver
(Neville); 2-finite quivers. A *vortex* (complete 4-vertex quiver containing an oriented 3-cycle but no oriented
4-cycle) has no proper ordering, so a totally proper class contains no quiver with a vortex as a full subquiver.
(Fomin–Neville) The A'Campo–Gusein-Zade quiver of a divide carries a natural proper cyclic ordering (colour nodes 0
and regions ±1 in checkerboard fashion; order colour −1 < 0 < 1), and its Alexander polynomial equals that of the
divide link; for the Lissajous divides of x^a + y^b (whose quivers are mutation equivalent to F_{a,b} [proved]) this
is Δ_{a,b}. **Gap on this route:** total properness of these COQs is not known for the classes that are not
mutation-acyclic, and the c-vector argument behind Neville's theorem needs an acyclic seed.

**3.7 [proved] Available tools.** Sign-coherence of c-vectors for every skew-symmetric exchange matrix; the
Nakanishi–Zelevinsky dualities (Gᵀ C = I); the Laurent phenomenon; F-polynomials have constant term 1; g-vectors
with respect to any seed. Mutations of F(w) realise braid relations σ_lσ_{l+1}σ_l = σ_{l+1}σ_lσ_{l+1} (one mutation
plus relabelling), commutations (relabelling) and cyclic shifts of w (mutation equivalence); deleting a letter that
is the only one on its level only relabels.

## 4. Data
* μ = 12: (7,3), (5,4) (gcd 1) and (13,2) = A₁₂. μ = 20: (11,3), (6,5) (gcd 1) and (21,2) = A₂₀.
* (a,2), (3,3), (4,3), (5,3) are of finite type A_{a−1}, D₄, E₆, E₈ (mutation-acyclic).
