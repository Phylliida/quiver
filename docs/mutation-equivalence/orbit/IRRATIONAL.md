# A ten-vertex unlooped quiver with irrational persistent cone

**Answer to the conjecture in GATES.md §7: no**, if phrased as
`unlooped and K∞ ≠ 0 ⇒ K∞ contains a nonzero rational point`.
This remains false with a **strictly positive generator at the input** and a
permanent marked vertex. The all-positive, no-return question is different:
our class intersects the zero slice, so the search in §7 would not get stuck.
The ten-vertex counterexample is checked in Lean (see §8).

Here `K∞(B)` is the cone of real vectors in `ker B` that remain coordinatewise
nonnegative after transport along **every** mutation word. All vertices are
mutable. A genuine labelled loop is a returning word not equivalent to the
empty word by cancellations and zero-entry commutations (in the sense of
`Restoring.Moves`). All indices below start at 1.

## 1. Construction

Let C be the cycle `1→2→3→4→1`, weight 4 on every edge. Put

    P = diag(C,C),       B = [ P  −Qᵀ ]       F = [  0   8 ]
                             [ Q   F  ],          [ −8   0 ],

    Q = [ −24  8 −8  8    8  8  8 −8 ]
        [  −2  4  0  0    0  2  0  0 ].

Thus B is connected, integral and all-even. Call 1–8 controls and 9,10 links.
These names restrict no mutations. Write `p(a,b)=(a,b,a,b)` and

    L = [ 2 −1 ] .
        [ 1 −2 ]

On `ker P`, with coordinates `(a,b;c,d)`, the map Q is exactly
`diag(16,2) ((c,d) − L(a,b))` and in particular is onto. For a vector `(z,y)∈ker B`,
`Pz=Qᵀy`; pairing with `ker P` shows `y=0`. Consequently B has corank two,
with kernel

    (p(a,b), p(2a−b,a−2b), 0, 0).

**Claim.** For `α=2+√3`,

    K∞(B) = ℝ≥0 · (p(α,1), √3 p(α,1), 0, 0),

and B admits no genuine labelled loop.

## 2. The upper inclusion by a single itinerary

The word `w=(1,3,2,4)` restores C: each opposite pair changes C to −C or
back. Its kernel transport is

    (a,b) ↦ (4b−a, 4(4b−a)−b),    T = [ −1   4 ] = 7I − 4L.
                                      [ −4  15 ]

This is the weight-four register of `docs/kernel-descent/corank_checks.py`.
The eigenvectors `v₊=(2+√3,1)` and `v₋=(2−√3,1)` of L have eigenvalues
`√3` and `−√3`, and T eigenvalues `λ=7−4√3 ∈ (0,1)` and `λ⁻¹`.
Apply w on both cycles, n times. Only P need be restored, **not B**. The
link coordinates stay zero, so transport on the controls ignores the links.
For `(a,b)=s v₊ + t v₋`, the two pairs at time n are

    s λⁿ v₊ + t λ⁻ⁿ v₋,      √3 (s λⁿ v₊ − t λ⁻ⁿ v₋).

Nonnegativity of the second entries forces `s≥0` and `|t|≤s λ²ⁿ` for every
n, so `t=0`. The conjugate direction has opposite signs on the two cycles:
this is why coupling them with L, rather than using either alone, matters.

## 3. Persistence under all control words

On C, `p(1,1)` is a strictly positive strict source: all budgets are 4.
Tang normalization therefore makes all its transported coordinates ≥1.
The same holds after any number of backward w periods followed by a fixed
arbitrary word U. In initial pair coordinates,

    (1,1) = s₀ v₊ + t₀ v₋,   s₀=(√3−1)/(2√3)>0,   t₀=1−s₀.

Apply the fixed linear transport of U, denoted by A, after n backward periods:

    s₀ λ⁻ⁿ A p(v₊) + t₀ λⁿ A p(v₋) ≥ 1    coordinatewise.

Thus **every entry** of `A p(v₊)` is strictly positive: a nonpositive entry
would give a left side bounded above by a term tending to zero. The cycles
mutate independently during any control word, proving the assertion for both
of them at once. Further, each link row on controls stays nonzero on every
such word. For example, its ordinary row mutation is invertible, and zero
maps to zero. It annihilates the positive control grading by kernel transport.
Hence its budget is strictly positive.

## 4. Why the links can be fully mutable

Here is the general lifting argument. For a nonnegative kernel grading put
`S_i=Σ_j [b_ij]₊ x_j` and `d_i=S_i−2x_i`; mutation adds `d_i` at i and
reverses its sign. For linked i,j, `d_i+d_j≥0` since `S_i≥|b_ij|x_j`,
`S_j≥|b_ij|x_i` and the nonzero magnitudes are at least 2. This uses both
expressions for the budget, equal on kernel vectors. These statements work
over the reals. Unlinked mutations commute and preserve each other's
increments and coordinates.

**Zero-link lifting lemma.** Suppose x vanishes on the links, is positive on
controls after every control-only word, and at each such state the link
budgets are positive. Then x is nonnegative under *all* words. Every word
is move-equivalent to a control-only prefix followed by a nondecreasing
suffix, preserving the matrix and grading. If the endpoint grading vanishes
on the links the whole word is equivalent to a control-only word.

Proof: among equivalent words of minimal length choose one maximizing the
length of its initial control-only segment. If there is a first link move it
is strictly increasing. If subsequently a first strict decrease occurs,
all states from just before that link to just before this decrease are
nonnegative. Commute the decrease left across every preceding nondecrease
back to and including that link. Indeed the inverse of the preceding step
is nonincreasing; it must either be at the same index (giving a forbidden
cancellation), or unlinked by the increment inequality. The earlier states
tested in this argument are the original ones. The decrease now at the end
of the original control prefix must itself be a control, since all link
budgets there are positive and their coordinates zero. This contradicts
maximality of the prefix. Thus the suffix is nondecreasing, and if nonempty
leaves at least its first link strictly positive. ∎

This proves the lower inclusion in §1, with unrestricted mutation. The
identified ray contains no nonzero rational vector, by its first two entries.

## 5. Why there are no genuine loops

A word returning B transports the grading to `ker B`, where both link
coordinates must vanish. By §4 it is move-equivalent to a control-only word
returning B. The latter acts separately on the two kernels of C. Its action
R on `ker P` satisfies `QR=Q`: for **every** z in this kernel, extend by two
zeros and use charge conservation along the controls. In detail, if the
current matrix is M then `M' x' = M x` when `(M x)_k=0` at the fired index;
the other rows need not annihilate x. The last two entries are the charges.
Since R is block diagonal and Q restricts injectively to *each* square kernel
(`det L=−3`), R is the identity. Thus it fixes the all-ones control vector.
This is a strict source for the control-only system with links set to zero.
By strict normalization (`Restoring.moves_nil_of_loop`), the word reduces to
the empty word: a nonempty strictly increasing path could not fix this
vector. These are legal moves also in the ordinary quiver. ∎

## 6. Strictly positive ray at the input, and a permanent marker

Take **Y = μ₁₀ μ₉ B**, i.e. mutate 9 and then 10. By §4 the transported
vector is still persistent. It is now strictly positive: at the first step
9 sees a positive control; at the second step 10 sees 9 by the weight-8
arrow. Both steps start with zero at the vertex being changed. Transport
between adjacent matrices on the kernels is an integral isomorphism, with
inverse given by the reverse mutation. It identifies their persistent cones,
so the new cone is again a ray with no nonzero rational point. In particular
the first two coordinates are unchanged. Nontriviality of a loop is preserved
by conjugation along a path (conjugate back and cancel), so Y also has no
genuine loops.

All off-diagonal entries of row 9 are congruent to 8 modulo 16. This
persists under *any* word: evenness makes every correction to this row a
multiple of 16, and negation preserves the residue. Thus 9 is permanently
adjacent to all other vertices, with weights of magnitude ≥8. It has unique
row gcd 8, as all other rows have an entry of magnitude 2 or 4 in B.

The example disproves rationality even in the smallest possible corank:
a one-dimensional rational kernel has a rational generator, one of whose
signs works if the persistent cone is nonzero. In particular, the permanent
marker does **not** suffice to force rationality. However a stronger
hypothesis that **every** matrix in the class has some strictly positive
grading is not satisfied: undoing the two mutations returns to B, whose
whole kernel vanishes on two coordinates.

Another consequence is that the class has no nonzero nonnegative weak
grading at any seed. Indeed any real witness at one seed would give a
rational witness there by finite rational linear feasibility (normalize the
coordinate sum to 1). Tang normalization would make it persistent, contrary
to the result. This is not a claim of undecidability of the example's orbit.

## 7. Generalization (paper)

The same construction realizes *every real quadratic field* as the field of
the projective coordinates of such a ray. Replace 4 by `2m` for an integer
`m≥2`, take any even `p>2m`, and use

    Q₁ = p(1−2m,1,−1,1,1,1,1,−1),     Q₂ = 2(−1,m,0,0,0,1,0,0),
    F₁₂ = p,   L = [ m  −1 ],   T = (2m²−1)I − 2mL.
                  [ 1  −m ]

Indeed Q on the paired coordinates now gives `diag(2p,2)((c,d)−L(a,b))`.
Take `r=√(m²−1)`, `α=m+r`, `β=m−r`. Then `v₊=(α,1)`, `v₋=(β,1)` have
L eigenvalues `r,−r` and T eigenvalues `β²,α²`. Since `0<β<1<α`, the
strict-source, positivity and opposite-sign proofs are unchanged. The
marker is `p mod 2p` and has uniquely largest row gcd p. Distinct p give
inequivalent quivers, since the maximum of the row gcds is invariant. Given
any nonsquare positive integer D, Pell's theorem supplies `m²−Dk²=1` with
`m>1,k>0`, so `ℚ(r)=ℚ(√D)`; the ratio of the first two entries already
generates the field. This extension does not require any new mutation facts.

## 8. Lean record

Files under `lean/QuiverMutation/Irrational/` use zero-based indices, so
9 and 10 above are `8` and `9`. Namespace `Persistent`. The ordinary
transport in `Kinf` is `QuiverMutation.PolyArea.rtransportSeq`, along any
`List (Fin 10)`; `Moves` is the repository's equivalence generated by
backtracks and commuting squares. No loop theorem requiring a weak starting
grading is used here.

* `Lift.lean`: `lifting` (real sorting and the zero-link lemma).
* `Square.lean`: `sq_pos` (strict positivity for arbitrary words on C).
* `Blocks.lean`: explicit matrix B, kernel parametrization `ker_z`,
  projection of a control word, `survives`.
* `Loops.lean`: `charges_fix` and `unlooped`.
* `Main.lean`: `ray`, `counterexample`. The upper inclusion uses the
  equivalent growth argument that `a−α b` expands by `7+4√3` under T,
  whereas the sign restrictions on the two square factors keep it bounded.
* `Positive.lean`: `rayY`, `positive_counterexample` (including the
  permanent adjacency bound through every mutation word).

All six files were checked with `lean -DautoImplicit=false` against the
repository dependencies. The headline axiom reports contain only
`propext`, `Classical.choice` and `Quot.sound`. The arbitrary-m and Pell
statements of §7 are not part of those formal statements.
