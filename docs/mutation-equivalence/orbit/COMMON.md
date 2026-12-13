# A common grading for finite convex sets of mutations

This is a non-ice result. It is a proof draft, not Lean. It uses the principle
of searching for *one witness shared by a whole history* (compare R25.1 in
`docs/adjacent-descent/PROVER-INSIGHTS.md`), not that section's Coxeter pencil.
The witness here is a grading. The main subtlety is that different matrices
can have very different cones of positive gradings.

Let B be a finite all-even integral skew-symmetric matrix. Assume no isolated vertices (e.g. connected of order at least two). The arguments also
work if all its reachable nonzero entries have absolute value ≥ 2. Everything
in the discussion is labelled. A **grading** is a real vector x in ker B. Write

    s_i(x) = Σ_j [b_ij]₊ x_j,      d_i(x) = s_i(x) − 2 x_i.

Across mutation at i replace x_i by s_i−x_i; equivalently add d_i to x_i.
This is an integral lattice isomorphism of kernels, reversing d_i. Unlinked
indices commute including the transport, preserving each other's rows and
increments. For nonnegative x and an edge ij, the two expressions for s_i
using positive or negative parts give

    s_i ≥ |b_ij| x_j,      d_i + d_j ≥ 0.                         (1)

A weak source has x strictly positive and all d_i≥0. Let S be the set of
matrices *without* a strictly positive kernel vector.

## 1. Which finite patches?

Use the cubical development X of mutations. Vertices are paths from B modulo
backtracking and exchanges of consecutive unlinked indices, not modulo all
coincidences of endpoint matrices. There is one edge of each index at each
vertex. Fill a cube on every set of pairwise unlinked moves. This is a
locally finite finite-dimensional CAT(0) cube complex:

* The 2-skeleton is simply connected by the path equivalence defining the
  vertices. The link at a vertex is flag, since a set of pairwise unlinked
  moves can be made in any order, and all their mutual zero entries persist.
* No vertices of a cube are collapsed: letter parities are invariant. Faces
  are identified by the starting path and the move indices, translated to any
  one corner, so the link has just one simplex per clique. Apply the cubical
  link criterion. Alternatively use the right-angled Coxeter development with
  labels `(index, zero pattern of row)` of `Restoring/TorsionWords.lean`:
  the allowed consecutive interchanges are exactly commuting letters; Tits
  reduction only cancels and interchanges, and applies to any legal word.

Use a finite **convex** subcomplex C (combinatorial convexity, containing all
shortest paths between its vertices and full on cubes). Such patches exhaust
X: the convex hull of finitely many vertices uses only the finitely many
hyperplanes separating some pair, and each vertex of that hull is determined
by its choices of sides. These are the usual hyperplane properties of CAT(0)
cube complexes. C is contractible and, being a finite polyhedron, has the
fixed point property by Lefschetz. We need that the link in C is the full
subcomplex on the available edge directions; this follows also directly by
completing squares inside the convex hull. An arbitrary truncated BFS ball
need not have this property.

Transport is well defined on X. Regard all the vectors x(v) at vertices v as
linear functions of one variable x in the starting kernel. For each x let
H_x(v) be the sum of its coordinates at v. Extend H_x affinely over each cube:
this is possible because the increments on parallel edges agree.

## 2. Finite common grading theorem

**Theorem.** If every vertex of C individually admits a strictly positive
grading, there is a vertex v of C and a single x with x(v)>0 and all
increments along edges from v into C nonnegative. In particular x(w)>0 at
*every* w in C. One can choose x integral, and `min_i x_i(w) ≥ 1` throughout.

**Step A: cubes.** In each cube F, one x is strictly positive at all its
vertices. Indeed, the inequalities for each index i of the cube are just
`x_i>0` and `s_i−x_i>0` in coordinates at one corner; the other coordinates
must be positive too. If infeasible on the kernel, Gordan's alternative gives
a nonzero nonnegative combination of the left sides that vanishes identically
there. Replace matched coefficients of `x_i` and `s_i−x_i` by the same
coefficient of `s_i`, a nonnegative combination of *outside* coordinates.
Every i has a nonzero s_i unless isolated: a nonzero row admitting a positive
kernel vector has entries of both signs. An isolated direction in F is an
exception to this argument: mutation there negates an unconstrained coordinate
and simultaneous positivity is impossible. **We therefore assume no isolated
vertices throughout this theorem and its consequences below** (in particular,
connected matrices of order at least two). This condition is mutation-invariant.
The resulting relation is still nonzero in its coefficients and supported on
the coordinates at a single corner, contradicting positivity there.

**Step B: a continuous choice.** Choose a vector x_F as in Step A for every
nonempty face F, including vertices. Interpolate these at the barycentres in
the barycentric subdivision. At each point p we get a vector x(p) strictly
positive at *some corner* u of its minimal cubical face: use any corner of
the smallest face in the participating chain. We do not claim positivity at
every corner of the largest face. The open sets

    U_u = {p : u is a corner of the minimal face of p, x(p)(u)>0}

cover C. They lie in the open stars (unions of relative interiors of cubes
containing u).

**Step C: a small continuous descent map.** We give details because simply
calling H convex in the CAT(0) metric is not justified by (1). Shrink the
finite cover to open sets V_u with closures in U_u that still cover C. On the star of u
write p by coordinates `0≤t_i<1` on the incident edges, with the positive
support a clique of commuting indices. Freeze the vector `x=x(p)` and put
`a_i=d_i(x(u))` on these edges. In this chart H_x is a constant plus
`Σ a_i t_i`. For small τ>0 define the following move on V_u:

* if `a_i≥0`, put `t'_i=max(0,t_i−τa_i)`;
* if `a_i<0`, put `t'_i=t_i+(-a_i) max(0,τ−b_i)`, where
  `b_i=max_{j incompatible with i} t_j/a_j`, with empty maximum zero.
  Incompatible means noncommuting, not including i. By (1), every such
  a_j is at least −a_i>0. In particular if t_i>0 then b_i=0.

Choose one τ so small that all new coordinates stay below 1 on all V_u;
this uses compactness of their closures and bounded slopes. The formula is
continuous, including at `a_i=0` since the change is bounded by `τ|a_i|`.
The resulting support is a clique: two increasing coordinates are compatible;
an increasing coordinate waits until every incompatible one has reached 0.
This map alone need not send p into a common cube with p. For gluing, no averaging is necessary, as we verify next.

On an overlap V_u ∩ V_v the face of p contains both corners. Directions in
which u and v differ (the axes of their interval cube) have positive
coordinates in both charts and stay strictly interior for the entire move by
the same uniform choice of τ: the coordinate in the other chart is its
complement. More explicitly choose `2τ max |a_i|` less than the minimum gap
to 1 on the closures (take any τ for zero slopes). The common axes move
linearly and compatibly because changing corner reverses the sign of their
slope as well as their coordinate. Every edge at u compatible with all those
axes has a parallel edge at v, with the same slope, and conversely, by the
full-link property. All other axes start at 0 and stay at 0: if negative in
slope they are blocked for the entire time by some differing axis. Thus they
also cause zero delay for any common direction. The formula agrees on all
remaining axes, since the incompatibilities there are the same at both
corners (complete the corresponding cubes). Hence the local maps glue to a
continuous self-map of C.

**Step D: fixed point.** At a fixed point p choose u with p∈V_u. For any
positive t_i one must have a_i=0. Every negative a_i would be compatible
with all these positive-coordinate directions by (1), so could not be
blocked, contradicting fixedness. Thus all a_i≥0 at u. This is the local
conclusion with x=x(p).

Finally follow any shortest edge path in C from u. Its first decrease, if
any, can be commuted back through the preceding nondecreasing steps: their
inverses are nonincreasing and (1) forces commutation or cancellation. All
squares stay inside C by convexity. This contradicts shortestness or the
local conclusion at u. Thus every coordinate remains positive on the patch.
All requirements are finite rational linear conditions; rescale a rational
solution to an integral one. ∎

## 3. Compactness, and the exact rationality issue

Set `K∞(B) = {x ∈ ker B over ℝ : x(v) ≥ 0 for every v in X}`. This is a
closed pointed convex cone; changing the base vertex transports it linearly.
Suppose every matrix in the class admits a positive grading (call this
**no return**). By §2 the finite intersections of these inequalities,
normalized by `Σ x_i=1` at the base, are nonempty. Thus `K∞` contains a
nonzero vector, by compactness of the simplex. Moreover **no transported
coordinate functional vanishes on the whole kernel**. Beware: this need not
imply strict positivity on `K∞`.

* A positive weak source gives a rational strictly positive transport on all
  of X by Tang normalization. Conversely a rational vector positive on all
  of X descends to a positive weak source by the integral sum of heights.
* If `K∞` has full dimension in the kernel, a rational interior point is
  strictly positive everywhere: each coordinate functional is nonzero and
  nonnegative on this cone. This suffices for the dichotomy.
* More generally, a **nonzero rational** member of `K∞` is equivalent to a
  nonzero *nonnegative* weak grading somewhere. Use the same two proofs,
  allowing zeros, and note that transport is invertible. A real nonnegative
  weak grading at one vertex also gives a rational one by linear programming.
* If the span of `K∞` is rational, a nonzero rational relative interior
  point exists. The next section explains why zeros can often be removed.

None of these statements asserts that the intersection of countably many
rational polyhedra must contain a rational point.

## 4. Removing zero coordinates from a weak grading

Here is a perturbation result that also works in the presence of flat
moves. All-even is assumed. Suppose a connected matrix B has both a
positive kernel vector and a nonzero nonnegative weak grading x. Write
`A={i:x_i>0}`, `Z={i:x_i=0}`. Let `J⊆Z` be the indices having no neighbour
in A; exactly the x-flat indices in Z. We may take x integral by rational
linear algebra preserving the support and all flat/strict comparisons.

**Perturbation lemma.** If there is `y ∈ ker B` positive on Z and with
`d_j(y)≥0` on J, then there is a positive weak source in the mutation class.
No sign requirement on `y|A` is needed. In particular this holds if `J=∅`.

**Proof.** The case `Z=∅` is immediate. Otherwise take y integral. While
possible mutate at a positive-weight index k flat for x and decreasing for y.
Here `d` is linear on the kernel even when y has mixed signs. The x vector
is unchanged, and the y coordinates are nonincreasing. The rows at J are
unchanged since they have no A neighbours; the coordinates on Z are fixed
positive. Vertices of Z outside J keep their nonzero restriction to A (or use
involutivity). **All x budgets stay weak**, since a new strict
decrease beside a flat is impossible by (1), and a row not adjacent to the
fired vertex is unchanged.

If the process were infinite, let I be the indices fired infinitely often and
ignore an initial segment after which no other indices fire. Then `y_i→−∞`
for `i∈I`. Let `c=min_{i∈I} x_i`, `M={i∈I:x_i=c}`. At every sufficiently late
firing at `k∈M`, **each sign side** of the row must have a neighbour in I:
otherwise that side's y-budget is bounded below. Indeed contributions from
Z are nonnegative and the other, fixed coordinates have bounded coefficients
because their x-weights are positive and the x-budget is `2c`. But both
expressions for the y-budget must be strictly below `2y_k→−∞`.

Consequently each side has exactly one positive-weight neighbour l, in M,
with multiplicity 2, exhausting the x-budget on that side. In particular the
M-neighbours at each such firing are the same two vertices: in an even matrix
entries are invariant mod 4, and any M-neighbour at the time of firing has
absolute entry 2. For each of these edges we have

    2y_l − y_k ≤ y'_k < y_k,

since any remaining contribution on that sign side is from Z. Hence `y_l<y_k`
and `|y'_k−y_l| ≤ |y_k−y_l|`, with equality only when there is no contribution
from Z on that side. Sum the absolute differences over the fixed undirected
mod-4 parity edges inside M. This nonnegative integer cannot decrease forever.
Thus at every sufficiently late M firing the fired row has **no neighbours
outside M**, including in Z. Between two such firings, an already separated
vertex of M stays separated from the complement: steps outside M are not
adjacent to it, and steps inside M have no outside neighbours when taken.
Once each M vertex has fired again this disconnects M from the nonempty Z,
contrary to connectedness and mutation involutivity. The process terminates.

At termination x remains weak. At all its flat indices y is nondecreasing,
so `N x + y` is positive and weak for large enough integer N. ∎

**Correction to the informal intuition about flat steps:** a strictly
increasing x direction may become flat; the proof uses a fresh test of
flatness at each step, not invariance of the set of flat indices.

### Two consequences for ordinary quivers

1. If no return holds and a nonnegative weak grading exists with dominating
   support (every zero vertex has some neighbour of positive weight), the
   positive weak-source alternative follows. This covers any grading with
   just one zero, and all complete underlying graphs at that seed.
2. If no return holds, the matrix is connected and its corank is **two**,
   **any** nonzero rational member of `K∞` suffices. Descend it to a weak x.
   If Z is nonempty take any integral y in the kernel positive on Z. For
   every word supported on J, the transported y is still positive on Z.
   Indeed, by §2 there is a vector positive at the start and end, and this
   vector is a linear combination of x and y with a strictly positive
   coefficient of y, as seen at one zero. The x transport is unchanged.
   The J rows still have no A neighbours. Descend y at any y-decreasing
   direction in J until the sum on Z stops decreasing, then apply the
   perturbation lemma. Here J keeps its index set under J mutations because
   those mutations never change the links between Z and A.

In particular in corank two a counterexample to the dichotomy would have
`K∞` **a single irrational ray** (nonzero by compactness, not full-dimensional,
not rational). Such a ray is strictly positive at every vertex: a nonzero
rational linear functional on a rational plane cannot vanish on it.
