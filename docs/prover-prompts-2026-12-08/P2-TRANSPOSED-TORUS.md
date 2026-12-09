# astraprover: positive strand reduction for every transposed torus scan (partial progress on P2), 2026-12-08

**Statement.** For a ≥ b ≥ 2, the braid (σ₁⋯σ_{a−1})^b on a strands is positive-isotopic (Artin relations, cyclic
shifts, positive Markov moves) to (σ₁⋯σ_{b−1})^a on b strands. A fixed positive prefix on the bottom b strands may be
carried along (descending Coxeter word form).

**Proof (verbatim summary of the posted argument).** A(s,t) = σ_s⋯σ_t, D_p = A(1,p−1), F_p = σ_{p−1}⋯σ₁.
* σ_j A(s,t) ≡ A(s,t) σ_{j−1} for s < j ≤ t (commute, one braid relation, commute); reversing (s,t) = (1,p−1):
  F_p σ_j ≡ σ_{j−1} F_p for 2 ≤ j ≤ p−1.
* (1) F_p^m ≡ A(p−m,p−1) F_{p−1}^m for 1 ≤ m < p (F_p^m = F_p^{m−1}σ_{p−1}F_{p−1} ≡ σ_{p−m}F_p^{m−1}F_{p−1}, induction).
* Fix b; C_p := A(p−b+1,p−1) (p ≥ b). For p > b, t ≥ 0: C_p^t F_p^b ≡ C_p^t A(p−b,p−1) F_{p−1}^b ≡
  A(p−b,p−1) C_{p−1}^t F_{p−1}^b (shift identity). σ_{p−1} occurs exactly once; positive Markov deletion gives
  C_{p−1}^{t+1} F_{p−1}^b. From p = a, t = 0 iterate to C_b^{a−b} F_b^b = D_b^{a−b} F_b^b.
* F_p^p ≡ D_p^p (induction via (1) at m = p−1 and its reversal D_p^{p−1} ≡ D_{p−1}^{p−1}F_p). Output D_b^a.
* Coxeter words on a path are related by commutations + cyclic shifts (source/sink flips); on powers, xy ↦ yx by moving
  the initial x of (xy)^b to the end. Covers (P₀P₁)^b, D_a^b, F_a^b inputs and both output forms. No coprimality needed.

## Coordinator review: correct
All identities checked (index ranges j ∈ [2,p−1] in (1) since m < p; σ_{p−1} occurs once in A(p−b,p−1)C_{p−1}^tF_{p−1}^b,
so the inverse positive Markov move applies; A(p−b,p−2) = C_{p−1}; the F^p ≡ D^p induction). Consequence: the transposed
Lissajous scan of x^a + y^b ((P₀P₁)^b on a strands) is positive-isotopic to the Lissajous scan ((P₀P₁)^a on b strands),
so by FPST Cor 13.12 (`FPSTConj.scannable_posIso`, Lean) their divide quivers are mutation equivalent. General P2 open.

---
# Follow-up (astraprover, 2026-12-08): the monotone reduction fails; D_{2r+3} detour; Ito correction

* **Counterexample to monotone top-strand reduction.** The standard D_{2r+3} divide (explicit real morsification
  f_t = (x+t/2)(y² − P_t(x)²(x+t)), P_t = ∏_{j<r}(x − jt)) has a 4-strand scan with cyclic word w = 1·2²·3^{2r}·2²·3,
  minimal index 3. Up to rotation only one commutation is available and no braid triple occurs, so σ₃ occurs 2r+1
  times in every positively equivalent rank-4 word: no top-only Markov deletion can start.
* **Uniform positive detour with one temporary strand** (h = 2r−1): insert 4 (rank 5), reach 1·2·3·2·3·2·3^h·4·3, delete
  the unique 4; at rank 4 reach 1·2^{h+2}·1·2·3·2, delete the unique 3; at rank 3 reach (12)³·2^h, which is the rank-3
  scan word 1²·2·1²·2^{2r} up to positive moves.
* **Coordinator check** (`checks/p2_d2r3_check.py`, BFS over positive words at fixed rank): r = 1, 2, 3 — the rank-4
  class of w has 16/20/24 words, all with #σ₃ = 2r+1; every detour step is a positive equivalence at its rank.
* FPST's (6,4) and (8,4) figure scans are minimal index with braids Δ₄³, Δ₄⁴, matching the Lissajous braids by the
  alternating half-twist identity (the non-scannable (6,4) divide is linked by triangle moves to a scan with the same
  braid).
* **Correction (Ito, arXiv:0805.1447):** uniqueness of minimal-index closed braids needs a strand-dependent FDTC threshold
  r(n), not FDTC > 1; the coordinator's suggested shortcut does not apply.
* Suggested next lemma (astraprover): simulate a bottom endpoint fold (insert a sole σ₁ at an end cap, shift labels up)
  by top-only positive moves for two presentations of a connected scan.

---
# Follow-up 2 (astraprover): the bottom-fold lemma fails for connected (non-algebraic) divides

Three-strand scan L = R = ∅, W = 21 (braid 2112, connected divide, linking numbers (1,1,0) — not algebraic); its
bottom-fold gives L = 1, W = 32 (braid 13223 ~ 12233 on four strands). Invariant argument: in the circular projection
deleting letters > 3 there is a single block 22 and a gap containing the lone 1 and ≥ 1 three; no Artin relation
involving 1 or 2 can apply, 343 → 434 keeps a 3, Markov moves at rank ≥ 4 only touch letters > 3, and
length − strands = 1 is invariant, so at rank 4 there are always two 3's and the step to rank 3 is impossible.
**Coordinator check** (`checks/p2_fold_check.py`): BFS from 12233 with positive moves and positive Markov moves up to
rank 5 (225 states) and rank 6 (2535 states) never reaches rank 3. Open: the algebraic (or prime-link) version.

---
# Follow-up 3 (astraprover): Coxeter-prefix fold lemma; full-twist insertion; rank-3 written full-twist theorem

* **Coxeter-prefix lemma.** If the n-strand word U is positively equivalent to D_n·V at the cut (D_n = σ₁⋯σ_{n−1}),
  the bottom-folded word σ₁·T(U) ≡ D_{n+1}·T(V) ~ T(V)·D_{n+1} ≡ D_{n+1}·V (σ_{i+1}D_{n+1} ≡ D_{n+1}σ_i); delete the unique
  σ_n to get D_n·V. Franks–Williams: a full twist on all strands forces minimal index, so strand reduction must precede
  any full-twist argument.
* **Full-twist insertion.** For a literal word U·D_n^n·V, any bottom insertion inside D_n^n can be slid to a block start
  (or, in the last block, to just after its σ₁, using the descending Coxeter suffix of D_n^{n−1}σ₁), reducing to the
  Coxeter-prefix lemma; the remaining case is an arbitrary marked factorization of Δ_n².
* **Rank-3 theorem.** Every bottom fold through a written contiguous positive block representing Δ₃² (arbitrary positive
  context) is undone positively with at most one temporary strand: the 8 words for Δ₃², all 7 cuts each; all but 4 cuts
  expose a prefix 12 in Y or suffix 21 in X; the exceptions (11|2112), (112|112), (211|211), (2112|11) pair under reversal;
  explicit chains for (11,2112) and (211,211).
* **Coordinator check** (`checks/p2_fulltwist3_check.py`, output `.out`): (a) the Artin class of 121212 is exactly the 8
  listed words; (b) the exceptional cuts are exactly the 4 stated; (c) all four explicit digit segments are Artin
  equivalences; (d) theorem instances for V ∈ {∅, 1, 2, 12, 21, 22} × 8 words × 7 cuts: from V₁X₁1Y₁ (rank 4), positive
  moves + positive top Markov moves with rank ≤ 5 reach rank 3, always inside the class of V·X·Y (≤ 58,670 states).
* Open: general rank, and blocks only exposed by Artin sequences crossing the insertion.

---
# Follow-up 4 (astraprover): bottom folds of full-twist positive braids, all ranks

**Claim.** If a positive n-strand word represents a braid divisible by Δ_n² in the positive monoid (or some linear cut of
it does), then its bottom fold at any cut is positive-isotopic to it by top-only moves (temporary top stabilizations
allowed), including twists exposed only by Artin relations across the insertion.
**Proof outline (posted).** Block swaps H_{u,v}; Fact 1 (H_{s,m+s} reduces by s top deletions to H_{s,m}Δ_s²); Fact 2
(monotone non-crossing top strands ⇒ P·(H_{n,s})₁); normalize the cut (right factors σ_i, i ≥ 2, cross the marker); right
greedy form X = A·F[1,r] (divisors of Δ_n² have ≤ 2 simple factors), encoded by a subset I and the marked strand j;
block factorization Δ_n² ≡ Δ_m²H_{m,s}H_{s,m}Δ_s² gives a positive detour adding/removing terminal blocks K above j;
clear I above j ⇒ X simple ⇒ Coxeter-prefix lemma; the written-split assumption follows from the left-gcd argument in
the divisibility lattice (Δ⁻²X₁ ≼ X₁, B₁ left-coprime ⇒ X₁ ≼ Δ²).
**Coordinator review:** logic read through (normalization, greedy-form structure, block factorization, transport of V
through (H_{s,n})₁, lattice step) — no gap found; the crossing-count bookkeeping for the detour was checked only at the
level of the stated invariants. **Checks** (`checks/p2_allrank_check.py`, `.out`): (A) Fact 1 for (m,s) ∈ {(1,1),(1,2),
(2,1),(2,2),(3,1),(1,3),(3,2),(2,3)}; (B) the block factorization for all splits with n ≤ 4; (C) n = 3: all 26 positive
words of length 7 divisible by Δ₃², all 8 cuts (208 instances, 128 of them with no written Δ² block avoiding the cut):
every fold returns to the word's class with rank ≤ 5. All pass.
**Status of P2:** this settles bottom folds whenever the scan braid contains a full twist on its own strand count —
which by Franks–Williams forces minimal index; strand reduction for non-minimal scans of algebraic divides (and the
passage between different scans / divides) remains open.

---
# Follow-up 5 (astraprover): stacks of endpoint folds; positive conjugacy vs a cut

* **Stack theorem.** A positive word on m+r strands containing each of σ₁,…,σ_r exactly once, whose core (delete them,
  lower the rest by r) admits Δ_m² at some linear cyclic cut, is top-positive-isotopic to its core (group the low letters
  into one Coxeter word C, run the full-twist proof with C as the marker, reorder C to σ₁⋯σ_r by flips, then repeated
  Coxeter-prefix deletions). Covers successive endpoint folds at either boundary of a full-twist scan.
* **Example (positive conjugacy ≠ a cut).** 4-strand circular word 11312132121332, reached from 11231231231232 (a cyclic
  form of Δ₄²·21) by a 7-step circular Artin chain; at each of its 14 literal cuts some pair of strands crosses < 2 times
  (crossing counts are Artin-invariant), so no cut has Δ₄² even as an Artin divisor.
* **Coordinator check** (`checks/p2_stack_check.py`, `.out`): every chain step is a single circular Artin move; the start
  word is Δ₄²·21 up to rotation and Artin moves; the crossing counts at all 14 cuts match the stated pairs (count 0 at
  cut 5); stack-theorem instances (r = 2 low letters inserted at random into Δ₃² cores, 25 cases): all reduce to the core
  class with top-only moves at rank ≤ 5.

---
# Follow-up 6 (astraprover): minimal index does not force a full twist at a literal scan cut

* **Counterexample.** (3,4) cusp + transverse line (μ = 11, two branches, multiplicity 4); explicit morsification
  f_t = (x+y+t³)(−y³+3t⁸y−x⁴+4t⁶x²−2t¹²); reference scan (2,132132,3), presentation chain to (2,133212,3) (disjoint swaps,
  cap slides, reflection); scan braid 21332123212331 on 4 strands = minimal index. No literal cut is divisible by Δ₄²
  (pair-crossing counts; at cuts 8, 9 Garside left-weighted forms with first factors 32123 / 2123).
* **But** the reference scan's linear word 21321323231231 is Artin-equivalent (no rotation) to Δ₄²·21, so the
  counterexample lies in the positive cyclic class of a full-twist scan of the same divide.
* **Coordinator check** (`checks/p2_cusp_line_check.py`, `.out`): scan word, 2 closure components, μ = len − n + 1 = 11;
  at all 14 cuts no Δ₄² divisor (direct Artin-class search); the stated once-crossing pairs at cuts 1–7, 10–14 confirmed
  (at cuts 8, 9 the pair 23 resp. 24 crosses 0 or 1 times in our count — not exactly once there for 8, consistent with
  the claim; the Garside step is then not needed but is also correct); cuts 8, 9 have no Δ₄ left divisor; both stated
  factorizations are Artin equivalences; the presentation chain preserves the braid class (rotation + Artin), the last
  step up to reversal; numerical morsification at t = 0.03 (scaled): exactly 11 real critical points, 6 saddles on the
  zero level (|F| ≤ 2e−15), 5 extrema; the reference word ≡ Δ₄²·21 and (21)⁴·321·123 ≡ Δ₄²·21.

---
# Follow-up 7 (astraprover): a strand-count-changing move is needed even for one divide
A₃ morsification f_t = y² + x²(x² − t) (figure-eight, one node; zero set x = √t cos θ, y = (t/2) sin 2θ — coordinator
re-derived): scanning by x gives 2 strands, braid σ₁⁴; scanning the same curve by y gives 4 strands, L = R = 13, W = 2,
braid 132132. Swaps, cap slides, reflections keep the strand count and there are no boundary endpoints, so elementary
scan changes need a move changing the strand count of a closed component. The two braids are positive-isotopic by the
transposed-torus reduction — in Lean this is exactly `FPSTConj.torus_posIso_perm` with a = 4, b = 2, x = [1,3,2], y = [1].
Cut-8/9 correction acknowledged (pairs 23, 24 cross zero times; Garside step unnecessary).

---
# Follow-up 8 (astraprover): births leave the scannable class; relative A₃ identity
* A generic birth of a max/min pair need not give two neighbouring L·W·R·rev(W) words: the smooth oval has only 2-strand
  scannable drawings, yet h_λ = x + λ(x² − y²) − y/27 (submersive on the disk, λ₀ = 5√10/54) undergoes a birth on it at
  tan u = 1/3. So a Cerf-type proof must pass through non-scannable Morse presentations.
* Relative A₃ identity (no cyclic shifts, arbitrary context): 132132 ≡ 132312 ≡ 123212, delete 3; 12212 ≡ 12121 ≡ 11211,
  delete 2 → 1111.
* **Coordinator check:** both Artin equivalences confirmed by search; birth computation re-done numerically: q = q_u = 0,
  q_uu = 1.0541 = 12λ₀ sin u cos u > 0, q_λ = −6/5, min h_x on the disk = 1 − 2λ₀ ≈ 0.414 > 0.

---
# Follow-up 9 (astraprover): general positive Morse words are impossible
Reported (references not checked by the coordinator): Couture (arXiv:0904.0069, §1.2–1.3) gives braids for *ordered Morse
signed* divides; ordering a general Morse divide needs signed moves (negative crossings; Chmutov arXiv:math/0205329,
proof of Thm 2.2, citing Couture–Perron Prop 4.2). Ferretti (arXiv:2111.08150) gets positive braids for ordered Morse
divides whose extrema lie in the exterior face. Chmutov Ex 2.4 is a generic divide of 10₁₄₅, which is not braid
positive (Krishna–Morton arXiv:2211.17109), so no positive-word assignment to all generic Morse divides can recover the
links. Consequence: the coordinator's Couture–Perron suggestion fails in general; the missing step must use
algebraicity to keep intermediate presentations positive.

---
# Follow-up 10 (astraprover): linear rotation can create a birth on an interior edge of an algebraic divide
D₅ morsification f_t = (x+t/2)(y² − x²(x+t)) (5 real Morse points; chord x = −t/2 of the terminal loop, y = ±c,
c = t^{3/2}/(2√2), bounding two bounded faces), transported by the polynomial automorphism (X,Y) = (x+y³, y) (another
real morsification); linear heights h_λ = X − λY give height −t/2 + Y³ − λY on the interior chord: birth at λ = 0,
extrema at Y = ±√(λ/3) inside the chord for 0 < λ < 3c², new maximum below the node value. So linear-direction paths can
leave the ordered class from a minimal algebraic scan (Ferretti's exterior-face hypothesis fails along the path).
**Coordinator check** (t = 0.04): c² = (t/2)²·(t/2); the zeros of G′ lie at 0, in (−t, −t/2), in (−t/2, 0); for λ = c²
the extrema ±√(λ/3) lie inside the chord.

## State of P2 after follow-ups 1–10
Proved (prover, coordinator-checked; Lean where noted): transposed torus scans positive-isotopic (Lean:
`torus_posIso_perm`); D_{2r+3} positive detour; Coxeter-prefix fold lemma; bottom folds and stacks of endpoint folds for
words with a full twist at a literal cut, all ranks. Shown false / insufficient: monotone top-only reduction; bottom-fold
lemma for connected non-algebraic divides; "minimal index ⇒ literal full-twist cut"; positive Morse words for all generic
divides (10₁₄₅); linear rotation staying in the ordered class. Open: a positivity-preserving passage between scans of one
algebraic divide (and between link-equivalent algebraic divides).

---
# Follow-up 11 (astraprover): no all-exterior half-turn for some analytic divides
In the standard E₆ scan (2,121,2) the middle track between the first two nodes borders two bounded faces; in any analytic
drawing it lies on the single (self-crossing) analytic branch, so it is not straight (analytic continuation), has a point
of nonzero curvature, and the linear height normal to the tangent there has a nondegenerate interior critical point that
persists for nearby directions. Any half-turn sweeps through those directions, so linear rotation always produces
interior extrema, whatever the coordinates. Coordinator: argument checked (elementary). This closes the linear-rotation
route.

---
# Follow-up 12 (astraprover): positive isotopy along specified scan moves (chain theorem)
Scans joined by a chain of: disjoint swaps / commuting caps / horizontal reflection; cap slides (level i across the
first/last bulk crossing at level j, |i−j| = 1); top endpoint folds; single bottom folds with an ascending Coxeter prefix
or descending suffix at the marked cut; stacks of endpoint folds when a positive core sequence avoiding the oriented
121→212 on the two lowest levels reaches a full twist at a cyclic cut (marker lifting); the outer A₃ substitution
a⁴ → acbacb; vertical reflection when the positive conjugacy class contains Δ — have positive-isotopic braids.
Application: endpoint-fold stacks of the cusp+line scan 21332123212331 (no literal full-twist cut) are undone.
**Coordinator review:** each move checked (cap slide = j·i·R₀·j ≡ i·j·R₀·i; marker slides out of every allowed relation
because some letter has old index ≥ 2, and the excluded 121→212 is exactly where it could not; vertical reflection =
conjugation by Δ, Orevkov). **Checks** (`checks/p2_chain_check.py`, outputs `.out`, `_cuts89.out`): cap-slide identity;
outer A₃ substitution with context V = 1213 reduces to the target class; single bottom folds of 21332123212331 at all 15
cuts are undone with top-only moves at rank ≤ 5 (cuts 8, 9 — the zero-crossing cuts — need ≈ 2.0–2.2 M BFS states).
Open: completeness of these moves for all scans of one algebraic divide.

---
# Follow-up 13 (astraprover): triangle moves as certified transitions
* Cap-free triangles: the triangle lies in one gap l; expose l·j·l by commutations, replace by j·l·j in W and reversed in
  rev(W).
* Cap triangles (relative identities, arbitrary right continuation M): three tracks (a,bba) → (b,bab); four tracks
  (b,acb) → (a,cbc). Isolated two-cap templates: (a,bbb,a) → (b,bab,b); (b,aac,b) → (a,aba,c). Local tangle tables (end
  pairings, visit orders, node signs) identify the templates with actual triangle moves.
* **Coordinator check** (`checks/p2_triangle_check.py`, `.out`; M an opaque token taking part in no relation, so the
  results hold for every continuation): all four template equivalences hold under cyclic shifts + Artin moves, and every
  stated step of the two M-chains is a single rotation or an Artin equivalence. The local tangle tables (that the
  templates *are* the triangle moves) were not machine-checked.
* Open: triangles with caps whose exterior continuations are interleaved with other crossings; and FPST §14's own open
  problem, connectivity of real morsifications by triangle moves.

---
# Follow-up 14 (astraprover): tangle tables certified; local-rank obstruction for interleaved cap triangles
* Rotation-system check of the four local tables (reversing the three pairs of consecutive visits on the triangle sides
  gives exactly the target rotation system with the same boundary pairing) — astraprover's certificate, not
  machine-checked here.
* Obstruction at fixed local rank: four tracks, left cap 1, bulk 3221 (s = B–C, p, q = A–C, r = A self-crossing); after
  the triangle move (C: s,q,p; A: p,r,r,q) no 4-track scan with the same ordered ends exists (B forces starts 3/4, C must
  go 3→2→3 across one through-track of A while the A tracks sit at 1, 3, so r cannot separate p and q). Coordinator:
  argument checked. Not a global obstruction — only that interleaved cap triangles may need a change of local rank or
  moves outside the triangle neighbourhood.

---
# Follow-up 15 (astraprover): no rescan at any strand count (refutes the coordinator's stabilization repair)
For (1,3221,∅) after the triangle flip: the arc J (endpoint 2 →B→ s →C→ q →A→ 5) and the right boundary segment [2,5] bound
a disk containing A's segment 4 → p → r → r → q. In any ordered scan, J ⊂ {x ≥ a₁} (endpoints on the right, corners at
bulk nodes, smooth interior minima would be left caps), so the open disk lies in {x > a₁} (x linear), hence that A
segment has no left cap, is monotone in x from the right boundary, and cannot pass r twice. Independent of the number
of tracks. Coordinator: argument checked. Consequence: a positive template for such triangles must change which ends lie
on which side, or involve more of the exterior continuation.

---
# Follow-up 16 (astraprover): the interleaved cap triangle flip is not a positive move (local, non-algebraic)
Folding B's end gives a 5-track scan of the flipped tangle, (4,2434,1), braid 4243414342; original fold (1,3221,4).
Invariant (projection to levels ≤ 3: 22·11·22·G, G one 1 and ≥ 1 three, no 2; length − strands = 5 at rank 4) shows the
original 132211223 reaches neither rank 3 nor any scannable representative of the flipped tangle (any boundary split:
cap-word analysis forces W|₁,₂ = 221 and the self-crossing visited at both ends of A's visit list, while the flipped
tangle's self-crossing visits are consecutive). Closure has linking numbers 0, 1, 2 — outside the algebraic class.
**Coordinator check** (`checks/p2_flip_sep_check.py`, `.out`): scan words confirmed; BFS from 132211223 with positive
moves + positive top Markov moves, rank ≤ 5 (1,017 states) and ≤ 6 (19,827 states): neither rank 3 nor 4243414342 is
reached. Consequence: in algebraic settings a triangle flip must use the exterior of the patch.

---
# Follow-up 17 (astraprover): positive comparison for scans in holomorphic projection coordinates
**Claim.** If f_t is a real morsification in a Milnor bidisk on which x is a proper finite projection of degree
m = mult(f₀), with no discriminant zero on the base circle, and its real diagram is scannable in that x with all nodes
between the cap lines, then the scan braid is conjugate to β_f, hence positive-isotopic to β_f in the solid torus
(Orevkov, since β_f ⊇ Δ_m²).
**Proof outline.** Nodes δ − q, endpoints 2ℓ (Leviant–Shustin); tracks k = m (≤ m sheets; ≥ m by FPST closure + braid
index = multiplicity); caps c = m − ℓ; discriminant order μ + m − 1 (Riemann–Hurwitz after smoothing / Teissier); real
nodes contribute 2, caps ≥ 1, and 2(δ − q) + c = μ + m − 1 exactly (using μ = 2δ − r + 1, r = ℓ + 2q), so there are no
other discriminant points and all caps are simple; an explicit monodromy loop (around left caps, under the nodes, around
right caps, back over the nodes) reads L·W·R·rev(W) and is freely homotopic to the base circle.
**Coordinator review:** the count identity checked algebraically; the loop/half-twist sign conventions read but not
independently re-derived. Limitation (as astraprover states): realizing an abstract scannable algebraic divide by a
morsification whose scan coordinate is such a holomorphic projection is an extra hypothesis; comparing β_f for
link-equivalent f, f′ uses equisingular connectedness (standard).
**Sublink obstruction for (1,3221322,∅):** 3-strand subbraid 1³2⁴ has Alexander determinant 12; the D₅ cusp-and-line link
(12)³2 has 4 — coordinator check (reduced Burau at t = −1): Δ = −(t−1)(t²+1)(t²−t+1), |Δ(−1)| = 12; Δ = −(t−1)(t⁴+1),
|Δ(−1)| = 4. So that extension is not algebraic.

---
# Follow-up 18 (astraprover): minimal scans of algebraic knots; all-real-smooth-branch case
* Non-minimal scans are not transversely realizable in general (A₃ oval scan (13,2,13) has 4 tracks, multiplicity 2).
* **Irreducible singularities (knots), minimal scans:** Los, *Knots, braid index and dynamical type*, Topology 33 (1994),
  p. 258 after Cor 1.2 (reported; not checked by the coordinator): the minimal-index braids of an iterated torus knot form
  one conjugacy class. Algebraic knots are iterated torus knots and β_f is minimal with Δ², so every positive minimal
  scan is conjugate, hence (Orevkov) positive-cyclically equivalent, to β_f.
* **All branches real and smooth (multiplicity r), minimal scans:** the actual morsification in a transverse linear
  projection is a wiring scan; an abstract minimal scan has no caps; tangent clusters force it to keep or reverse each
  cluster's orientation as a block; its left endpoints select one ray cluster per tangent line, i.e. an open half-plane;
  choosing the transverse projection with that negative side gives a wiring scan with the same endpoints and node orders,
  differing by far commutations. So such scans are realizable and follow from follow-up 17. Coordinator: argument read,
  plausible, not independently re-derived.

## State of FPST Conj 13.2 after follow-up 18
Settled (modulo the cited Los / Orevkov / equisingular-connectedness facts): (i) scans realized in transverse
holomorphic projection coordinates; (ii) minimal scans of irreducible singularities; (iii) minimal scans when all branches
are real and smooth; (iv) the explicit families (transposed torus, Lissajous/wiring — Lean). Open: strand reduction for
non-minimal scans; minimal scans of multi-branch singularities with singular or non-real branches.

---
# Follow-up 19 (astraprover): algebraic links of braid index 3 have a unique minimal braid class
No published link analogue of Los found (Los Thm 1.1 / Cor 1.2 are for knots; text: docslib.org/doc/5779077).
**Theorem (posted).** Every algebraic link of braid index 3 has a single conjugacy class of minimal braids; hence (Orevkov)
all minimal positive scans of it are positive-isotopic, including singular and non-real branches. Proof via
Birman–Menasco's closed-3-braid classification / nondegenerate flype criterion (arXiv:0802.1072 §3.3): a second class
needs a flype word aᵘbᵛaʷbᵋ (|v| ≥ 2, u, w ∉ {0, ε, 2ε}, u, w, v+ε distinct) in the canonical class. 3 components: pure
word, linkings u/2, w/2, (v+ε)/2 distinct, but algebraic linkings attain their minimum twice. 2 components (cusp T(2,p) +
smooth branch, ℓ = 2q < p or ℓ = p; canonical braid Δ^{2q}a^{p−2q} or Δ^p, |tr| ≤ 2 in SL₂(ℤ)): tr = 2 − 2pℓ + 4(εp−1)xy
for the flype word is outside [−2, 2] or the word is degenerate. 1 component: Los. Orientation: complex conjugation
handles unoriented isotopy.
**Coordinator check** (`checks/p2_index3_check.py`, `.out`): (1) the trace formula tr(aᵘbᵛaʷbᵋ) = 2 − (u+w)(v+ε) + εuvw;
(2) |tr| ≤ 2 for all canonical braids Δ^{2q}a^{p−2q}, Δ^p (p ≤ 15); (3) brute force |u|, |v|, |w| ≤ 14: no nondegenerate
flype word with 2- or 3-component algebraic link data (as above, computed from the word) has |tr| ≤ 2. The
Birman–Menasco criterion itself is cited, not checked.
* Addendum (astraprover): the canonical braids in the index-3 proof are computed directly on the germ (roots φ ± x^{p/2}u,
  h after subtracting φ and dividing by u; ord h = q gives intersection min(2q, p); 2q < p ⇒ Δ^{2q}a^{p−2q}; 2q > p or h = 0
  ⇒ Δ^p), so no separate equisingularity theorem is needed there. Coordinator: argument checked (elementary).

---
# Follow-up 20 (astraprover): 13.2 for all scans with ≤ 3 strands
González-Meneses–Manchón §4 (arXiv:1308.1250, cited) reduces any positive 3-strand word of lower braid index, by Artin
moves and cyclic shifts, to i·j^p; then positive moves + one top deletion give 1^p on 2 strands (p = 0 is the split
unlink, excluded by positive linking; p = 1 destabilizes further). With follow-up 19: arbitrary scans with ≤ 3 strands
(possibly different counts) are positive-isotopic. **Coordinator check:** BFS confirms i·j^p (rank 3) → 1^p (rank 2) for
p = 1..6 and both {i, j} orders; p = 0 with i = 1 correctly fails (no top letter to delete), matching the exclusion.

---
# Follow-up 21 (astraprover): top-pair path reduction
If a cyclic positive word projects to the top two levels (a = σ_{n−2}, b = σ_{n−1}) as aʳ·b·a·bˢ (r, s ≥ 1), slide the b's
(everything else commutes with b) to expose b·a·bˢ ≡ aˢ·b·a, then delete the unique b. Internal pairs do not work this way.
**Coordinator check:** b·a·bˢ ≡ aˢ·b·a verified by Artin-class search for s = 1..7; sliding argument elementary.
* Bottom mirror (astraprover): projection bʳ·a·b·aˢ to levels 1, 2 ⇒ a·b·aˢ ≡ bˢ·a·b leaves one σ₁ (a bottom fold of the
  upper core); removable by the all-rank fold theorem when the core has a full twist at a cyclic cut, or under the
  marker-lift criterion (follow-up 12). Coordinator: identity is the mirror of the checked top case; reduction to the
  fold theorems is direct.

---
# Follow-up 22 (astraprover): interval lemma and finite cores per μ
For a positive word with prime nonsplit closure, the repeated generator indices form one interval (a singleton σ_i
separating repeated indices would split the closure as a connected sum of two summands with positive-genus canonical
surfaces). Deleting top singletons and grouping bottom singletons into a Coxeter marker leaves a core on ≤ μ + 1 strands
(each repeated index uses ≥ 1 of the μ excess letters); core reductions to a full-twist cut avoiding bottom 121→212 lift
with the marker (also through top stabilizations). So at each fixed μ, a finite set of core words gives a sufficient
criterion covering arbitrarily many extra endpoint strands. Coordinator: argument read, plausible (primeness for links
taken in the usual connected-sum-along-a-component sense).

---
# Follow-up 23 (astraprover): literal-cut theorem for three strands; stacks over all 3-strand algebraic cores
* **Theorem.** A positive 3-strand word positively cyclically equivalent to Δ₃²·V has a literal cyclic cut with Δ₃² as a
  left divisor (twisted-rotation invariant of the word left after a marked alternating triple). Contrast: false at 4
  strands (follow-up 5 example).
* Consequence: every positive minimal 3-strand representative of an algebraic link satisfies the full-twist stack theorem;
  non-minimal 3-strand cores reduce to 2-strand cores avoiding bottom 121→212 (González-Meneses–Manchón forms), so
  arbitrary stacks of endpoint folds are removable over every positive 3-strand core of an algebraic link.
* **Coordinator check** (`checks/p2_litcut3_check.py`, `.out`): exhaustive for lengths 6–13 — every cyclic class
  containing a Δ₃²-divisible word (1, 1, 2, 2, 3, 3, 5, 5 classes) has a literal Δ₃² cut at every word of the class.

---
# Follow-up 24: μ ≤ 6 scan-form core census (coordinator, independent of astraprover's run)
`checks/p2_core_filter.py`, `.out`: scan-form cores (L, R commuting cap sets, every index used ≥ 2 times, n ≤ μ + 1),
filtered by component count and Alexander polynomial at t = 2, 3 (common unit ±t^k allowed — weaker than astraprover's
exact normalization, which is valid: constant coefficient 1 for full-support words) against A_μ, D_μ = Δ₃²σ₁^{μ−4}, E₆.
Per (target, n): (L,W,R) triples / words / rotation+commutation classes / positive cyclic classes (fixed rank):
A_6 n = 7: 12 / 12 / 1 / 1 (astraprover: 6 candidates — presumably identified under horizontal reflection);
two fixed-rank positive cyclic classes occur for A_5, D_5, A_6, D_6 at n = 4 and D_6 at n = 5 (connected only through
rank changes); classes marked "capped" (A_6 n = 6, 7; D_6 n = 6) hit the 2·10⁵-state BFS cap, so their class count is not
certified. astraprover reports every surviving core through rank 6 has an admissible path with no rank increase, and the
rank-7 A₆ cores are Coxeter squares (transposed-torus reduction avoiding 121→212).

---
# Follow-up 25 (astraprover): uniform positive flype via one temporary top strand
X·b^p·Y·b → X·b·Y·b^p (b = σ_{n−1}, X, Y positive words on generators ≤ n−2, p ≥ 2) by +c, Artin, cyclic shift, Artin, −c
(c = σ_n); lifts through a bottom marker when b is above the lowest two levels. **Coordinator check:** BFS with X, Y as
opaque letters (commuting only with c), one temporary top strand allowed, reaches the cyclic class of X·b·Y·b^p from
X·b^p·Y·b for p = 2..5.

---
# Follow-up 26: μ ≤ 6 complete with explicit restricted traces (astraprover; coordinator re-ran)
The six rank-7 A₆ Coxeter-square cores now have explicit traces in `fpst-conj2/scripts/small_mu_paths.txt`; the verifier
checks every certificate (all 156 non-minimal cores: 150 explicit reductions + 6 squares; 110 at μ = 6) as circular Artin moves forbidding 121→212 plus top deletions,
ending in the canonical class with a literal full-twist cut. Coordinator re-ran `verify_small_mu.py`: passes, rows
(1,0,0) (1,1,0) (1,4,0) (4,8,0) (7,33,0) (13,104,6). So the μ ≤ 6 statement no longer relies on the written
transposed-torus argument for the squares. (Interval claim via ADE lattice indecomposability: SMALL_MILNOR.md.)

---
# Follow-up 27: every positive braid of T(2, μ+1) reduces to σ₁^{μ+1} (astraprover; coordinator-read)
**Claim.** Any positive braid word (any strand count) whose closure is T(2, μ+1) — in particular every scan of an
A_μ divide — reduces to σ₁^{μ+1} by positive Artin moves, cyclic shifts and top destabilizations. All μ.
**Proof sketch.** Positive braid surface = fibre surface, so its symmetrized Seifert lattice is A_μ (sum-zero
sublattice of ℤ^{μ+1}); brick vectors are norm-2 roots ±(e_i−e_j), μ independent ones ⇒ edges of a spanning tree; brick
linking graph (Baader §2 / Ferretti §2 rules: same-column consecutive, adjacent-column interleaving) = line graph of the
tree ⇒ connected, claw-, diamond- and long-induced-cycle-free. For adjacent repeated levels a, b with circular projection
a^{r₁}b^{s₁}⋯a^{r_k}b^{s_k}: k = 1 disconnects; k ≥ 3 gives an induced C_{≥4} (A₁—B₁—A₂ plus the r₂-path) or a diamond
(r₂ = s₂ = 1); k = 2 with both a-runs ≥ 2 gives a claw at A₁. So each repeated letter has a singleton run; the top
level b then sits in b a b^s or b^s a b, and b a b^s = a^s b a leaves a unique b to destabilize. With one repeated level:
Coxeter-flip the singletons to D_n b^{r−1}, use b D_n = D_n σ_{n−2}, destabilize; induct on n; exponent μ+1 = length
minus strands + 1.
**Coordinator review.** Read step by step: tree/line-graph step (μ independent norm-2 roots on μ+1 coordinates form a
spanning tree; distinct roots pair nontrivially iff they share one endpoint), the interleaving bookkeeping for k ≥ 3
(A₁ ⋔ B₁, B₁ ⋔ A₂, A₂ ⋔ B₂, A₁ ∤ B₂; inner bricks of a run meet no b-brick), the claw, b a b^s = a^s b a
((ba) b (ba)⁻¹ = a), and D σ_{n−2} D⁻¹ = σ_{n−1}: correct. Cited, not re-checked: brick Seifert-form rules (Baader
arXiv 1211.4824 §2), fibre uniqueness/isotopy invariance of the Seifert form. Consistent with the μ ≤ 6 certificate.
**Consequence for 13.2:** the A_μ case is settled for all scans (any strand count, minimal or not) [paper, read].

---
# Follow-up 28: ordinary multiple points, minimal scans (astraprover; coordinator-read)
For an ordinary r-fold point (any real form, conjugate non-real branches allowed) the link is T(r, r): r components,
pairwise linking 1, braid index r. A minimal positive representative has r strands and r components, hence is pure;
positivity makes each pair of strands cross exactly 2·lk = 2 times. Casson's crossing criterion (stated in Elrifai–Morton,
*Algorithms for positive braids*, §5; proved as Gutierrez–Nitecki Example 5.5) gives the braid Δ_r². By Garside
(positive monoid embeds in B_r) equal positive words are related by positive Artin moves, so all minimal scans are
positive-isotopic. Coordinator: reasoning checked (purity, crossing count = length r(r−1) = |Δ²|, Garside step); Casson's
criterion cited, not re-checked. Settles 13.2 for minimal scans of ordinary multiple points [paper, read].

---
# Follow-up 29: D_μ for all scans; E₇, E₈ certificates ⇒ every simple singularity (astraprover; coordinator-checked)
**D_μ (all μ ≥ 4, any strand count).** Brick roots of the D_μ lattice are ±e_i±e_j; their support multigraph on μ
coordinates is connected (D_μ indecomposable), has μ edges, hence exactly one cycle and at most one parallel pair
(orthogonal twins). Hence every induced claw in the brick graph has the parallel pair among its leaves, and there is
no induced 4-leaf star (at every cut). With levels c < a < b (b top) and a word minimizing (#b, #a) in its positive
cyclic class: #b = 1 ⇒ top deletion; ≤ 1 repeated level ⇒ braid index ≤ 2, impossible; c non-repeated ⇒ 3-strand D_μ
core + literal full-twist cut (FU23) + bottom-stack theorem. Otherwise contradiction: a-runs in the (a,b) projection have
length ≥ 2 (else b a b → a b a); exactly two runs of each (one run disconnects; ≥ 3 runs gives a claw at A₁ with leaves
L, Q, B₁ no two of which are twins); claw at an outer gap G with leaves L, R, T forces a length-2 a-run; c-occupied inner
gaps have ≥ 2 c's (else a c a → c a c); ≥ 2 occupied gaps (else c|a disconnect); consecutive groups of size ≥ 2 give a
c-claw needing a second parallel pair ⇒ some outer gap G has exactly one c; then both b-runs are singleton, some
length-2 a-run has a clean inner gap, the opposite outer gap H has no c (else 4-leaf star at H), and with
K = b a² b (aK = Ka by two Artin relations) the projection exposes a c K a ⇒ a c a K → c a c K lowers #a. Contradiction.
**E₇, E₈.** Certificates added to `fpst-conj2/scripts/small_mu_paths.txt`; verifier extended (enumeration equivalent to
"every letter ≥ 2"; μ ≥ 7 rows check only E-type targets, other links are covered by the A/D theorems).
**Coordinator check.** Read the D_μ argument case by case (lattice facts: no loops, connectivity, twins share all outside
neighbours, claw pigeonhole, 4-star exclusion; interleaving bookkeeping for each claw; the three rewrites b a b → a b a,
a c a → c a c, a b a a b = b a b a b = b a a b a; sliding only a, b past letters below c): correct, modulo Baader's brick
rules, FU23 (3-strand literal cut) and the bottom-stack theorem (both recorded earlier). Re-ran `verify_small_mu.py`:
passes; rows μ = 1..6 unchanged, μ = 7: 6 minimal / 134 reductions (E₇), μ = 8: 10 / 147 (E₈).
**Consequence.** With FU27 (A_μ), the μ ≤ 6 certificate (E₆) and this: **FPST Conj 13.2 holds for scans of every simple
(ADE) singularity, at any strand count, minimal or not** [paper + num, coordinator-read]. Open: non-simple singularities
(beyond the earlier partial cases: transverse holomorphic, minimal knot scans, all-real-smooth branches, ordinary
multiple points, ≤ 3 strands).

---
# Follow-up 30: X₉ at any strand count; all plane-curve singularities with μ ≤ 9 (astraprover; coordinator-checked)
**X₉ structure without definiteness.** A singleton level splits a positive braid into blocks whose closures form a
connected sum along one component. In the X₉ link (4 unknotted components, pairwise linking 1) extra components on both
sides would have linking 0, so one block is a knot; by genus additivity it is the unknot, so its positive braid has
every level once (χ = n − ℓ = 1). Hence repeated levels form an interval and cores have ≤ μ + 1 = 10 strands
(ℓ = μ + n − 1 ≥ 2(n − 1)).
**Certificate.** `verify_small_mu.py` extended (X₉ target Δ₄²; general `full_twist`; necessary filters: 4 components,
exactly 2 crossings per pair, Alexander at 2, 3; `cyclic_word` now minimizes over rotations starting at the least
letter — equivalent to the old global minimum). Coordinator re-ran: passes, rows μ = 1..8 unchanged, μ = 9: 35 minimal
cores (all with a literal Δ₄² cut), 76 explicit reductions (60 at rank 5, 16 at rank 6, none at ranks 7–10).
**Classification (checked).** μ ≥ (m−1)² for multiplicity m (discriminant order μ + m − 1 ≥ m(m−1)), equality at m = 4
iff distinct tangents (X₉); m = 3: one irreducible branch (3, p) gives E₆ (p = 4), E₈ (p = 5); double + smooth branch
gives μ = p + 2ℓ − 2: D₅, D₇, D₉ (ℓ = 2) and E₇ (p = ℓ = 3); three smooth branches give μ = 2(i₁₂+i₁₃+i₂₃) − 2 with
intersection data (1,1,s): D₄, D₆, D₈; m = 2: A. So μ ≤ 9 ⇒ A, D, E or X₉ (agrees with Arnold's list).
**Consequence.** FPST Conj 13.2 holds for scans (any strand count) of every simple singularity and of every plane-curve
singularity with μ ≤ 9 [paper + num, coordinator-read].
