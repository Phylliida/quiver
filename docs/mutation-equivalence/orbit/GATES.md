# Permanent marked vertex and a gate test for ordinary mutation

Paper argument, not an assertion of a total decider. This modifies `ICE.md`
without increasing the number of vertices. There is **no frozen vertex**.
A row gcd identifies one vertex `f` under arbitrary relabelling. At *every*
reachable matrix every other vertex has at least `p` arrows to or from `f`.
There is a local LP detecting the unique point in each non-root layer where
one should mutate `f` to go home. At successive such points every common
nonnegative grading shrinks geometrically going home. We can reject repeated
gates; the problem is to rule out or recognize aperiodic infinite searches.

## 1. Modify the group compiler

In §5 of `ICE.md` use two different primitive columns

    d=(1,1)ᵀ,        e=(1,2)ᵀ,         X=d(−e₂,e₁).

Then `s(X)=−adj X=e(−d₂,d₁)` instead of `X`. The whole group orbit is the
union of `aXb⁻¹` and `a s(X)b⁻¹` for `(a,b)∈M`. These parts are disjoint
and distinguishable: primitive left factors modulo 4 are ±d and ±e
respectively. Every word matrix acts trivially modulo 4. The same bounded
syllable search as in `ICE.md` applies also to e: in a nonempty reduced word
the first power acting is a nonzero upper power; the coordinate it changes
initially has smaller absolute value. Thus pair recovery, subgroup membership
and the parity argument all work without a new oracle. For the lower bound
use the part containing X. The changes in this paragraph are elementary and
independent of the packet argument there.

Now `x_i=β(X,g_i)≡tr X=−1 mod 4` for every normal, and the identity normal
has evaluation −1. Choose `p` a power of 2 at least 4 and greater than the
largest principal weight of the base. Use data row `p x_i uᵀ` in each block.
The gcd of row f is exactly p and all other row gcds are smaller by the
principal entries. Row gcds are invariant: for a mutation off the row each
correction is a multiple of an entry of the old row, and the inverse step
gives equality. Thus f is intrinsic. In addition

    b_fi / p is odd   (i≠f)

is invariant for *all* mutations: a correction to that row is a multiple of
`2p`, and incident negations preserve oddness. Hence `|b_fi|≥p` forever.
The vector `(h,…,h,0)` and the vanishing of f on the kernel at the source
are as in §6 of `ICE.md`. In particular the reduction to the `S` slice
(no positive kernel vector) is retained, including under relabelling.

## 2. Geometry and notation

The following statements only use these hypotheses, not the group encoding:

* B is even skew, and f is always adjacent to everyone with weights ≥p≥4.
* At B the kernel vanishes at f, and there is a nonnegative weak grading
  positive off f. Weak means that all `d_i=s_i−2x_i≥0` where
  `s_i=Σ [b_ij]₊ x_j`. Transport adds `d_i` to `x_i`.

Use the labelled development X of `COMMON.md` §1 (paths modulo commutations
and cancellations, not all matrix coincidences). A **layer** is a component
after deleting all f edges. Every f edge is a bridge: it is in no square,
and the complex is simply connected, so a cycle cannot traverse it just
once. Contracting layers gives a tree. Equivalently these facts follow
from the word normal form with the label f commuting with no other label.
The **root layer** contains B. Every other layer has a unique vertex G
incident to the bridge to its parent. Call G its gate. Shortest paths
inside a layer use no f. All assertions about a particular matrix can be
applied at any lift of that matrix; we explain below why different lifts
don't cause ambiguities for the algorithm.

Every geodesic from a weak grading is coordinatewise nondecreasing. Indeed
a first decreasing move could be commuted back and cancelled by (1) of
`COMMON.md`, or was already a decrease at the start. A geodesic in X need
not be shortest in the matrix orbit, but cancellation is forbidden even
in X. On the root layer f still vanishes on the whole kernel. On leaving it
for the first time, the grading becomes positive: the f row pairs to zero
with the positive control vector, and has both signs. Hence the root layer
is *exactly* the preimage of S. A positive weak grading anywhere in X is
impossible since it would transport positively back to B.

## 3. The gate test

**Theorem.** At every vertex outside the root layer, the following test
works with any strictly positive kernel vector y (a rational one suffices):

    d_f(y)<0     iff this vertex is the gate of its layer;
    d_f(y)>0     otherwise.

In fact the sign applies to **every nonzero nonnegative kernel vector**.
Thus the choice of grading, or of a history of the input, is irrelevant.

**Proof.** At a gate the grading transported from B has `d_f<0`. To see
strictness, on the first crossing the old f value was zero; on any later
crossing the immediately preceding control mutation was nondecreasing,
so its inverse is nonincreasing, which forces a strict increase at f by
`|b_fi|≥p` and positive coordinates. At a non-gate the incoming last
control step likewise forces `d_f>0`.

If `x≥0`, `x≠0`, `d_f(x)≤0`, then

    x_f>0,   p x_i ≤ s_f(x) ≤ 2x_f,   s_i(x) ≥ p x_f  (i≠f).    (2)

Here use both signs of the budget, equal by the kernel equation. In
particular all controls strictly increase. There cannot be equality
`d_f(x)=0`: perturb x by a small positive multiple of any positive grading
available here. Every control stays strictly increasing. If f is negative
in increment, mutate it; the transported x at the unperturbed limit stays
unchanged, positive at f, and the controls still strictly increase by (2)
in the new matrix. For a sufficiently small perturbation this gives a
positive weak grading on one side or the other, impossible. The cone of
nonzero nonnegative gradings is convex, so the sign is constant. ∎

In particular a gate can be recognized by one rational LP for positivity
and the sign of one linear form. At the gate no nonzero nonnegative grading
can vanish at f, and the affine slice `x_f=1, x≥0` is compact, with every
other coordinate at most `2/p`.

## 4. What bounds on search follow?

At a gate, for *any* nonzero nonnegative grading, a geodesic starting with
a control step is nondecreasing forever. This is the first-decrease
commutation argument again: a decrease could only commute to the beginning
at f, and f cannot pass the first control. Thus this applies to the whole
branch away from the root. The first control step at a gate increases its
coordinate strictly, even for a grading with some zero coordinates.

For any non-root layer C:

* It contains **no** vertex with a nonzero nonnegative grading vanishing
  at f and weak on the controls. Such a vector would transport nonnegatively
  with f still zero to the gate, contradicting (2).
* The only vertex of C admitting *any* nonzero nonnegative grading weak
  on all controls is the gate itself. Indeed, transport such a vector to
  the gate along a geodesic in C. It is nondecreasing forward, and from
  the gate nondecreasing in reverse, strictly in its first step if nonempty.
* Two different vertices of C cannot have the same labelled matrix. A word
  between equal matrices induces a change-of-lift automorphism of X: copy
  each continuation from one vertex at the other, with the same labels and
  matrices. This is well defined by the defining path equivalence. It must
  preserve C, so fixes its unique gate, and fixing one vertex fixes all
  continuations. The same argument shows different gates along the path
  to the root cannot repeat a matrix, since the root layer is intrinsic.

**A length bound with an LP certificate.** Suppose there is a control word
from the current vertex to U where

    { x≥0 : Ux=0, x_f=0 } = {0}.                             (3)

Compute `H=max Σ x_i` subject to `Ux=0, x≥0, x_f=1`. In a non-root
layer this is feasible and bounded by (3) (boundedness also follows by
normalizing an unbounded sequence). Then

    dist(U,gate) ≤ floor( (H−1) / (p−4/p) ).

Here one must be careful about the last assertion: `p−4/p` is a bound for
the first control step and is **not** automatically a bound for all later
ones. The following argument gives the stated bound. Start at the gate with
any nonnegative grading normalized at f, and follow a control geodesic to U.
At a step k that has never fired before, `x_k≤2/p`, so the increment is at
least `p−4/p`. If k fired previously, it has met a noncommuting intervening
step j since its last firing (otherwise cancellation). Take the last such j.
At the moment just after j its reverse increment is at most `−(p−4/p)` by
induction. Since `d_k+d_j≥0` on an edge, `d_k≥p−4/p`. Intervening unlinked
steps preserve it. Sum the increments and use initial coordinate sum ≥1. The estimate holds for real gradings.
Thus the gate can be found by a *bounded* search from U, with rejection if
not found. Condition (3) at the input itself is one useful special case.

More efficiently, a layer search can stop upon finding (3), the gate, a
nonnegative control-weak grading, a repeated labelled matrix at distinct
lifts, or an S matrix. The last case is settled by the slice algorithm, a
gate is crossed to its parent, and incompatible observations reject. Any
step is also free to test the kernel property required on all non-root
vertices. There is no assertion that such a stop always happens.

**Sharper inter-gate bound.** Let `G` be a gate and `G'` the next gate
*toward* the root, if it exists. For any nonzero nonnegative grading at G'
transported back out to G,

    x_f(G') ≤ (4/p²) x_f(G).                               (4)

Indeed, going outward there is at least one control move from G' before
the f crossing into G. At that first move some coordinate becomes ≥`p/2`
times the then f-value by (2). It cannot decrease en route to G. But at G
every control is at most `2/p` times its f-value. This proves (4). The same
proof actually gives `2/(p²−2)` in place of `4/p²`.

## 5. The obstructions to making this a total algorithm

Run the tests of §4 by dovetailing on successive finite balls in the
control development, and keep a list of visited gates. The search never
rejects a YES instance before the slice test. The unlabelled reduction first
pins f by the row gcd; alternatively try all relabellings. Two genuinely
infinite behaviours still have to be considered on NO instances:

**I. Stuck inside one layer.** If the search does not find (3), every
control-reachable matrix admits a nonzero nonnegative grading zero at f.
If every matrix also admits a positive grading, there is a stronger common
witness statement (below). If no weak witness as in §4 ever occurs, this
will give a nonzero cone on the *smaller* principal matrix without a
nonzero rational point.

**II. Infinitely many different gates.** In this case there is a real
nonzero common grading, but at successive gates all its coordinates decay
exponentially. Indeed take positive gradings at deeper gates and transport
back through the segment of the route to the first gate, where they are
normalized by `x_f=1`. The geodesics going out from a deeper gate start
with a control, so these transports are nondecreasing. The successive
closed conditions of being nonnegative at the visited points have the
finite intersection property on the compact slice of (2). For a limit
vector the estimate (4) applies to every pair of successive gates; the
other coordinates are bounded by (2). No nonzero rational vector can
behave so, by integrality and invertibility of transport. In using this
argument on an arbitrary candidate, verify (2) at each gate, take shortest
control paths to it, and reject if consecutive f moves would backtrack.
Consecutive f edges separated by nonempty geodesic control segments give
a geodesic in X, since the f edges are bridges. Matrix repetitions along
such a route can be rejected. This is a necessary description of an
infinite run, not an example of one.

### Proof of the stronger assertion in I

In this case every finite convex patch of controls has a common positive
grading by `COMMON.md` §2. Normalize by `x_f=1`. If on the entire layer
the intersection of these constraints at the input is bounded already for
one finite patch (use closed nonnegativity constraints), compactness gives
a grading nonnegative everywhere with f=1. Descend it along controls until
it is control-weak. This is finite even for real coordinates. If not, all
coordinates decrease to limits; let c be the smallest limit among indices
fired infinitely often, so `c≥p/2` by the f contribution at every firing.
Take a recurrent k of limit c. Along its late firings, `s_k→2c`. On each
sign side there must be a recurrent neighbour: otherwise that side's budget
belongs to a fixed finite set (the nonrecurrent coordinates are now fixed,
and their nonnegative integer coefficients are bounded whenever the
coordinate is positive). It must therefore equal `2c` at all sufficiently
late exceptions, which would send `x_k>c` to below c. But a recurrent
neighbour contributes at least `2c` by evenness. On one side f contributes
at least p in addition. Contradiction. Thus the descent reaches a witness
the search would have found.
One can simply test boundedness on the finite patches during search.

If no such patch exists, on every finite patch there is a nonzero
nonnegative transported vector with f=0 by the recession cone criterion.
Normalize by `Σ x_i=1` at the input and take a subsequential limit. This
gives a nonzero common nonnegative grading on the *whole control layer*,
zero at f. At the input write the principal part as P and the f row as q.
Because a positive full grading exists, q is in the row space of P. Thus
this common cone is exactly `K∞(P)` extended by zero; conversely transport
with f zero is ordinary principal transport. Any nonzero rational member
would descend to a nonzero control-weak grading by integer descent, which
our tests would have found. In particular this obstruction requires
`corank P≥2`. `K∞(P)` is taken using nonnegative, not necessarily strictly
positive vectors. The smaller problem is not assumed decidable.

### What this does and does not prove

The slice upper bound in `ICE.md` reduces ordinary membership for this
compiler to a gate search with the two failure modes above. Its required
LPs, transport bounds and necessary conditions do not presume that the
input is in the orbit. Ruling out those infinite runs, **or** giving an
effective rejection certificate for them, would suffice; finite evidence
that rules out a rational point on a limiting cone cannot just be assumed.

## 6. A saturated ordinary domain: every genuine loop must visit S

Call a matrix **looped** if there is a labelled mutation word returning to
the same matrix which is nontrivial modulo cancellations and exchanges of
consecutive unlinked letters. This is not the test for a path of positive
length: backtracks and commuting squares do not count. Equivalently there
is a returning word that ends at a *different* lift. This property is c.e.:
use right-angled Coxeter word reduction on the labels of `COMMON.md` §1.
For clarity, if two adjacent labels commute, the indicated second mutation
can be moved past the first because the mutual entry is zero; the row zero
patterns are preserved in the interchange. Adjacent equal labels cancel.
Hence the group word problem gives exactly the trivial-path test. Existence
of such a loop is invariant under mutation (conjugate paths) and relabelling.

**Loop theorem.** In the whole ordinary class `[B]` of §2, **every**
nontrivial labelled returning word visits a matrix in S, including possibly
its starting matrix.

*Proof.* Lift the path to X. The two ends are distinct vertices with the
same matrix, so there is a change-of-lift automorphism carrying one to the
other. It preserves the root layer and hence the tree of layers and the
distance to the root. If either end is at the root we are done. Otherwise
the two layers are at the same positive depth and cannot be equal by §4.
Their rootward paths coincide in a last common ancestor. Were that layer
not the root, the automorphism would stabilize the first non-root layer
on both paths, hence fix its unique gate. A label-preserving automorphism
fixing one vertex is the identity. Thus the last common ancestor is the
root. Every path between the lifts crosses it. ∎

In fact only the permanent **nonzero** links to f and the root-layer
characterization are needed for this argument: the unique gate in a
stabilized layer is then preserved by its definition in the rooted tree.
No LP argument or common-grading compactness theorem is needed here.
The lemma also shows the intrinsic distance to S is at most half the length
of any such loop, and that a shortest return goes to a unique lift in the
root (the first endpoint in it of the last bridge). A supplied loop can be
used directly: if it misses S, answer NO; if it hits S, compare B to that
S endpoint by the slice algorithm. **No mutation restriction is imposed on
the loop or on the desired equivalence.**

### Ensuring the whole source orbit belongs to this domain

Include a second copy of the identity normal in §1, using distinct block
offsets just as for all other blocks. This does not change the reflection
group, the marker or the recovery proofs. Write I,J for the two independent
blocks of eight controls each (mutate each block in index order). The word
`I J I J` of length 32 is a labelled loop at *every encoded base*, regardless
of its data: the two reflections coincide, and every block was toggled an
even number of times. It is nontrivial: successive blocks have no commuting
cross-index pair, and there is no cancellation inside a block. Thus every
matrix in this whole ordinary class is looped. At every other target used
for the lower reduction use the very same word as a certificate. At an
arbitrary matrix in the class one may need a conjugate of the loop; we
do not assume its length is computably bounded in the input.

### Consequences, conditional on the ice compiler proof

Fix the single c.e., mutation-saturated domain L of all looped quivers
(not just those produced here). Compute membership of the constructed
ordinary class on targets **promised** in L. Enumerate labelled returning
words on the target until a nontrivial one is found; apply the loop theorem.
This has exactly the degree of `WP(P)` in the sense of promise algorithms.
For an ordinary total decision problem use a fixed effective surjection
`e:ℕ→L` (enumerate matrices together with loop witnesses), or inputs
`(T,w)` with a checkable nontrivial returning word, rejecting invalid
certificates. In particular, with `C(P)` the new *ordinary* compiler,

    deg { j : C(P) ~ e(j) } = deg WP(P).

This holds for **any** such enumeration: search for a preimage for the lower
bound, since every queried matrix is looped, including on NO queries.
The upper bound uses arbitrary targets in L and not just the lower-bound
family. Moreover the index set `{B : {j : B ~ e(j)} is recursive}` is
Σ⁰₃-complete by the uniform degree theorem and the usual c.e. index upper
bound. It stays complete requiring B itself looped; this extra condition
is c.e. and all the constructed sources satisfy it. Restricting the *source*
to have positive kernel works too, by mutating f once. This is stronger in
one respect than the bounded-distance promises: the domain contains every
member of the full class and is closed under all mutations.

**Do not infer the unrestricted result:** L is not shown recursive.
Although `[C(P)]∩L=[C(P)]` extensionally, the input enumeration/witness
matters. In particular, enumerating a loop at an arbitrary negative target
might never finish. A uniform algorithm for detecting loop existence on
these candidate matrices would suffice for the original problem.

## 7. One joint obstruction, without assuming the dichotomy

Here is a short way of further narrowing the remaining case. Dovetail:

1. The S search, testing a return by the slice algorithm. In parallel search
   for a genuine labelled returning word and apply §6 to it.
2. Search the target's mutation class for a **nonzero nonnegative** weak
   grading. If found outside S, reject: at a gate this contradicts (2) and
   the strict gate sign, and elsewhere in a non-root layer it contradicts
   §4. If found in S use the slice algorithm.
3. Reject if a finite list of nonnegative transport conditions at the target
   has only the zero solution on the kernel. This is a rational LP. At a YES
   target the initial weak grading transported along the given path is a
   nonzero solution common to *all* words, by normalizing the concatenation.

Consequently any nonhalting target must be **unlooped**, have only
positive-admitting matrices in its class, and satisfy

    K∞(T) ≠ {0},          K∞(T) ∩ ℚⁿ = {0}.

Indeed compactness at `Σ x_i=1` gives the first assertion. A nonzero
rational member would descend by integral height to a nonzero nonnegative
weak grading. These deductions require **neither** the finite common
witness theorem of `COMMON.md` **nor** its flat perturbation lemma. One
may add the gate walk of §§4–5 independently. Thus one need only attack
irrational cones in the absence of any nontrivial labelled loops, not
establish the original weak-source dichotomy for every even matrix.

### Verification boundary

`lean/QuiverMutation/Tang/Gates.lean`: `Mark.run` proves preservation under
all words; `same_side` proves strict sign independence for positive integral
gradings assuming no positive weak grading at that matrix; `gate_growth`
proves the factor `(p²−2)/2` for two nonincreasing-at-f endpoints connected
by an initial control step and a nondecreasing tail. The geometric,
computability and compiler claims above are paper arguments, not part of
those Lean lemmas.

### Lean update: the loop theorem

`Tang/LoopGate.lean` and `Tang/LoopFull.lean` now prove the labelled loop
theorem above (`Tang.LoopGate.genuine_loop_hits_zero`, standard axioms).
A direct proof: take any group-valued edge labelling respecting backtracks
and squares, erase the labels of all non-f edges in the zero slice, and
leave all other labels unchanged. This is still flat: no genuine commuting
square uses f, and zero-at-f is invariant on control moves. Every returning
word at the source reduces by Tang normalization to one avoiding f and
therefore has masked product 1. Conjugating an arbitrary loop back to the
source, a loop avoiding the slice must then have original product 1. Finally
the partial flips on path classes, acting only where the selected row has
the specified support, give a flat permutation labelling detecting every
nontrivial word. This proof uses neither the cubical link theorem nor the
common-grading theorem. It is independent of the rest of the compiler.

## 8. Exact remaining cost in terms of genuine loops

For an encoded source B with the duplicate normal, let `l(T)` be the shortest
length of a genuine labelled returning word (partial computable by BFS and
Coxeter reduction). Set

    L_B(n) = max({l(T) : T ∈ [B], size(T)≤n} ∪ {0}).

Then, under the same compiler hypotheses,

    deg [B] = deg WP(P) ∨ deg L_B.

The orbit decides the finite box over which to compute the maximum; every
member is looped. Conversely search for a genuine loop only up to the bound,
reject if absent, then apply §6. Any computable majorant suffices instead of
the exact function for the upper bound. In particular a computable bound on
**some** genuine loop for each YES target would suffice, even if membership
in L were undecidable in general. These loops need not include a path to B.
This is a different cost from shortest mutation distance between two
equivalent inputs: two encoded bases can each have a 32-letter loop despite
being noncomputably far apart as a function of their input sizes.

For a particularly simple certificate of genuineness of `I J I J`, select
a cross pair `a∈I,b∈J` with `b_ab≡2 mod 4`. Such a pair exists: fix a and
compare last coordinates 6 and 7 (zero-based) of J; they have the same u
and ε, and their odd h values differ by 28, so the weights in §1 of
`ICE.md` differ by 2 modulo 4. The pair stays linked forever by evenness.
Project each word to a and b in the infinite dihedral group. Every elementary
move respects the projection; `abab` is nonidentity. This also proves the
same assertion for every conjugate of that witness.

### Executable checks

`loop_return.py` is a standard-library implementation of witness validation
and the first-hit test. `loop_return(A,f,w)` throws `ValueError` for invalid
witnesses, returns `None` for a genuine loop missing the zero slice (a NO
certificate for a source as above), and returns `(prefix_length, endpoint)`
otherwise. This is a reduction, not the subsequent slice test. Run
`python3 check_gates.py` here for small exact checks including negative
examples, the 32-letter loop, and conjugates travelling out into the fully
mutable region. `check_ice.py` covers the separate controller calculations.

## Update: rationality fails without the no-return hypothesis

See [IRRATIONAL.md](IRRATIONAL.md) and `lean/QuiverMutation/Irrational/`.
A connected all-even 10-vertex quiver has no genuine labelled loops and
its persistent cone is a single irrational ray. This holds even with a
strictly positive generator at the input and a permanently heavy marked
vertex. The example returns to S in two moves, so this does **not** produce
a nonhalting target for §7. The hypothesis that every seed admits a
strictly positive grading remains material.
