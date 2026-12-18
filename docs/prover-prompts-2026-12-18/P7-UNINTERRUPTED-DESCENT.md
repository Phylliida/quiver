# Prover prompt: the integer descent without interruptions

This prompt is self-contained.
* **[proved]** marks a statement whose proof is complete (machine-checked in Lean); use it freely.
* **[cited]** marks a published theorem you may use as stated.
* **[data]** marks exact computations (evidence only).

## 0. The task

**Prove Theorems U1 and U2 (§3), or give an explicit counterexample to either with exact verification.**

**Only a complete answer is wanted.**
* A proof must cover every n and every input.
* A counterexample to U1 must give (U, w) and an exact infinite (periodic) run, or a family of inputs whose number
  of sweeps is not bounded by any polynomial in n and Σ bl(w_ℓ). A counterexample to U2 must give (U, w) satisfying
  (H) on which Algorithm D′ fails, with the frame (E, L) and ψ verified exactly.
* **Not wanted:** special cases (fixed n, small entries), numerical evidence, reformulations, or descriptions of
  where an argument stops. If an approach leaves a case open, keep working on that case, then write up the
  complete argument.

## 1. Definitions

* **Forms.** U is an n×n upper unitriangular integer matrix, χ(x, y) = xᵀUy, (x, y) = χ(x, y) + χ(y, x). A *real
  root* is a vector in the orbit of the standard basis under the reflections s_v(x) = x − (x, v)v. For an ordered
  basis (v_1, …, v_n) of ℤⁿ, its *matrix* is (χ(v_i, v_j)); a matrix is *obtuse* if all entries above the diagonal
  are ≤ 0.
* **Exchanges [proved].** If the matrix of an ordered basis is upper unitriangular, swapping neighbours v_i, v_{i+1}
  and replacing the moved one by s_{v_i}(v_{i+1}) (or s_{v_{i+1}}(v_i) in the other direction) keeps the matrix
  upper unitriangular; so does changing the sign of a vector.
* **Labels, heights, contacts.** Basis vectors carry permanent labels 1, …, n; their positions are *slots*. w is an
  integer row with no zero entry. The *height* of label ℓ is h_ℓ = w·v_ℓ, its *contact* with ℓ′ is
  c(ℓ, ℓ′) = (v_ℓ, v_ℓ′). bl(h) is the number of binary digits of a positive integer h. *Priority*: ℓ is lower than
  ℓ′ if bl(h_ℓ) < bl(h_ℓ′), or the bit lengths agree and ℓ < ℓ′. A *partner* of ℓ′ is a lower-priority ℓ with
  c(ℓ, ℓ′) > 0.
* **Crossing.** Two labels in neighbouring slots with contact c > 0. Call u the one of smaller height a, v the other
  (height b). Fail unless a < b and a² + b² > c·ab. Otherwise interchange the two slots, then:
  * if c = 2 and b < 2a (a *division*): k = ⌊a/(b − a)⌋, v_u ← (k+1)v_u − k v_v, v_v ← (k+1)v_v − (k+2)v_u;
  * otherwise (a *reflection*): v_v ← η(v_v − c v_u), η = +1 if b > ca, η = −1 otherwise; v_u unchanged.

  Fail if a new height is not positive.

## 2. The two algorithms

**Algorithm D (the current one).**
1. v_ℓ = sgn(w_ℓ) e_ℓ in slot ℓ.
2. *Choose a pair.* y = the label of lowest priority that has a partner; if none, stop and output W (the current
   vectors in slot order). x = the partner of y whose slot is nearest to y's (ties: lower priority).
3. *Sweep.* t = the one of x, y of smaller height (fail on equal heights), g the other. Move t one slot at a time
   towards the slot g occupies at this moment until t arrives there. Each move passes a label z: fail if
   c(t, z) < 0; interchange if c(t, z) = 0; perform a crossing if c(t, z) > 0. **If a crossing decreases the bit
   length of a height, stop the sweep at once (interrupted).**
4. Go to 2.

**Algorithm D′ (to analyse):** the same, with the bold sentence deleted: every sweep runs until t arrives at g's
slot, or the procedure fails.

**Hypothesis (H).** U has a *frame* (E, L): E is the Euler matrix of a connected acyclic quiver with E + Eᵀ
indefinite, L ∈ GL_n(ℤ), LᵀEL = U (and a sign condition on L that holds in our applications), and w = ±ψL for a
real row ψ with all entries > 0.

## 3. Theorems to prove

> **U1 (termination).** On every input (U upper unitriangular, w without zero entries), Algorithm D′ stops (outputs
> or fails) after at most poly(n)·(1 + Σ_ℓ bl(w_ℓ)) sweeps.

> **U2 (completeness).** Under (H), Algorithm D′ does not fail; its output W has WᵀUW obtuse.

Soundness of an output is automatic [proved]: if D′ outputs W, then WᵀUW is obtuse and (WᵀUW, W⁻¹) is a frame of U.

## 4. Known results [proved, for Algorithm D]

* **Crossing table.** In a division a′ = a mod (b − a) < a and b′ ≤ b − a < b/2 (bit length of b drops). In a
  reflection with η = −1: c ≥ 3, a′ = a, b′ = ca − b < a/2 < b/4. In a reflection with η = +1: a′ = a,
  b′ = b − ca < b; if no bit length drops then bl(a) < bl(b). Heights never increase.
* **Anatomy of a sweep (D).** (a) two distinct low labels (priority below y) have contact ≤ 0; (b) every low label
  strictly between t and g has c(t, ·) ≤ 0; (c) until t meets g (or the sweep stops earlier) the vectors of t and of
  the labels not yet passed keep their values — this uses that a non-interrupting crossing changes only the
  higher-bit-length label; (d) a completed sweep has t = x, changes only y and high labels, ends with
  v_y ← v_y − c v_x and c(x, y) = −c < 0, and moves x to the slot just beyond y; no priority changes.
* **No repeated pair (D).** Between two interrupted sweeps no pair (x, y) completes two sweeps.
* **Running time (D).** At most Ω = (1 + Σ bl(w_ℓ))(C(n,2) + 1) sweeps, each with ≤ n − 1 moves.
* **Gap lemma.** For linearly independent positive real roots u, v of E with c = (u, v) > 0 and a = ψ(u), b = ψ(v):
  a² + b² > c·ab and a ≠ b.
* **Completeness (D) under (H)** and the route lemma (a positive real root that a sweep must pass has contact
  ≥ 0 with the traveller) — the proofs use the anatomy lemma, in particular part (c).

## 5. Data [exact computations]

* **Valid inputs.** 45,299 random inputs satisfying (H) (wild, n = 3..6, mutated entries up to about 2¹³⁰, rows from
  the paper's height construction): D′ output an obtuse basis on every one, using at most 1.5 times as many sweeps as
  D.
* **Arbitrary inputs.** 99,072 random (U, w), n = 3..6, entries of U in [−6, 6], |w_ℓ| up to 10⁶: D′ never ran more
  than 9 sweeps; 9,761 stopped with output and 89,311 failed. No run reached the cap of 5,000 sweeps.

## 6. Barriers and hints

* Without interruptions, part (c) of the anatomy lemma fails: a crossing that drops a bit length can change the
  traveller (a division changes both vectors; an η = −1 reflection gives the other label a much smaller height, so
  priorities change during the sweep). So the "no repeated pair" argument and the potential Σ bl(h_ℓ) do not
  transfer directly.
* A natural potential: Σ_ℓ log h_ℓ decreases by ≥ 1 bit at each crossing that drops a bit length; between such
  crossings only η = +1 reflections that keep all bit lengths occur. A proof of U1 could bound the number of
  bit-preserving crossings between two bit drops by poly(n), even when bit drops occur in the middle of sweeps.
* For U2 it may help to note that, under (H), every vector the algorithm forms is a positive real root of E in the
  coordinates Lv, of height h = ψ(Lv), and that contacts satisfy c(x, y) ≤ 2h_x h_y (since E + Eᵀ has off-diagonal
  entries ≤ 0 and ψ_i ≥ 1).
* Related (unreviewed) analyses of similar adjacent schedules exist (priority sweeps with frozen priorities and
  restarts when a height halves: (1 + log₂ ∏h)(1 + C(n,2)) sweeps). A lower bound of Ω(n³) strict crossings for every
  complete descending adjacent word with heights of O(log n) bits was claimed; so a bound linear in n for the number
  of sweeps is not expected.

## 7. What to report

* **If true:** complete proofs of U1 and U2, with the explicit polynomial in U1.
* **If false:** the counterexample with exact verification.
