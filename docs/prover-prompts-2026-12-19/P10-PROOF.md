# Totally linearly proper orders and cuts

We use the notation and the cited theorems of the [P10 prompt](P10-TLP-ORDERS.md). A **cut arrow** is an arrow going backwards in the given linear order. Give an arrow $a$ the degree $d(a)=1$ if cut, $0$ otherwise. The degrees encode precisely the linear wiggle class. Parallel arrows always share their degree. On traversing an edge against its arrow, use the negative degree in a signed sum.

## The cyclic class

For any closed walk $C$ the signed degree sum is its winding $w(C)$. Indeed, an edge traversed against its arrow contributes its descent indicator minus one, and an edge traversed with its arrow contributes its descent indicator. Cutting the circle elsewhere changes the degrees by differences of vertex potentials and preserves these sums.

**Lemma.** The cyclic closure of a TLP order is totally proper.

**Proof.** Either linear properness condition puts all out-neighbors before all in-neighbors when reading cyclically starting just after the vertex. A linear proper mutation gives the cyclic proper mutation. In cyclic terms it places the vertex just after the outgoing group, equivalently just before the incoming group, up to wiggles. For clarity, two cyclic representatives proper at the same vertex $k$ give the same cyclic wiggle class after mutation. Cut each representative just before $k$. Its incident degrees are now fixed, zero on outgoing and one on incoming. Two degree assignments with equal windings differ on arrows $i\to j$ by $p_j-p_i$, by integrating their difference on paths in each component. Thus $p$ is constant on the closed neighborhood of $k$. After moving $k$ past its outgoing group, all incident arrows are forward in both new orders. For any new adjacency through $x\to k\to y$, the relative order is $y\prec x$ in both. All surviving comparisons away from $k$ are inherited. Hence the new degree assignments still differ by the same potential differences. Apply FN Theorem 2.14. If one neighbor group is empty, positions within the gap across the linear cut are cyclically equivalent as well.

For each sequence, TLP supplies a realization ending in a linearly proper matrix. Its closure is proper at each index up to cyclic wiggles. By the preceding uniqueness at each step this holds for the cyclic class reached by any proper realization of that sequence, which proves total properness. $\square$

## Simultaneous properness (L2)

By FN Theorem 14.3 and Neville Theorem 1.1 this is the unique totally proper cyclic class of a mutation-acyclic quiver. By FN Corollary 14.10 the winding of any chordless cycle is $1,-1,0$ according as its arrows agree with the traversal throughout, disagree throughout, or have both directions.

Let $b(C)$ count edges traversed against their arrows. For **every nonempty closed walk** in the simple graph,

$$2w(C)+b(C)\ge1.$$

Indeed a backtrack has value one. On a chordless cycle of length $l$ the three possible cases give $2,l-2,b(C)$ respectively, all positive. Split at repeated vertices to add the values for two shorter closed walks. Splitting a simple cycle along a chord instead makes the sum of the two shorter values exactly one larger than the original value, because the two chord traversals have opposite directions. Induction proves the inequality.

At a linearly proper vertex there cannot be both an incoming and an outgoing cut arrow. Orient the simple graph in the given linear order. Add the comparison $z\prec x$ for each directed two-path $x\to y\to z$ of total degree one. This enlarged graph is acyclic. Indeed a directed cycle would expand to a closed walk by traversing every added comparison backwards along its two-path. An original comparison contributes $0$ or $-1$ to $2w+b$, while an added one contributes $-2+2=0$. This contradicts the inequality.

Any linear extension is in the original wiggle class. Every directed two-path has degree zero or one. At degree zero the three vertices are in path order. At degree one the added comparison makes their order a cyclic shift of path order. Hence the cyclic closure of this one representative is vertex-proper, proving L2. The argument gives the same conclusion for any class with the prescribed chordless windings and no successive cut arrows.

## Acyclic quivers, stars and the count (L1)

**Proposition.** For an acyclic matrix $B$, the TLP classes are exactly the linear wiggle classes of tearings of topological orders. Equivalently, on each component the degrees have the form

$$d(i\to j)=h_j-h_i,\qquad h_i\in\{0,1\}.$$

The equivalence of the two descriptions follows by taking $h=0$ on the prefix moved to the end and $h=1$ on the suffix. Conversely, concatenate topological orders of the zero and one levels, then move the zero level to the end.

**Necessity.** All chordless windings vanish, so all closed signed degree sums vanish by splitting along chords and repeated vertices. Integrate $d$ to an integer potential $h$. If the range on a component is at least two, take a shortest path from a minimum level to the level two higher. Its first and last steps go up and all intermediate vertices have the intermediate height. It has no chord by minimality. On this induced path both end arrows point along the traversal and are cut. The interior arrows are uncut with either orientation.

TLP restricts to an induced subquiver. Indeed for a sequence on the retained vertices the matrix mutation formula restricts, wiggles restrict to wiggles or identities, and crossing the outgoing or incoming group crosses precisely the retained neighbors in that group. The endpoint linearly proper condition also restricts. On the path above, length two is already forbidden. At greater length mutate the second vertex. Its incoming cut forces the plus move. If the next edge points forward along the traversal the mutation creates a cut shortcut from the first vertex to the third, since the third must precede the first in the proper representative. Discard the second vertex. If the next edge points back, the second vertex is a sink and the reversed second edge is now a cut along the traversal. Discard the first vertex. Both operations give the same obstruction on a shorter induced path. The move was forced, so every continuation would have to be realizable from its unique output class. Induction excludes TLP.

**Sufficiency.** We spell out the propagation using NT Theorem 5.2. For a seed from an acyclic initial matrix with Euler matrix $E$, write $C$ for the c-vector matrix. In the noncrossing order its Gram matrix $C^TEC$ is the upper unitriangular companion, with positive columns placed before negative ones and nonpositive off-diagonal pairings within either sign. NT Theorem 5.2 gives linear properness in this class. A backward arrow thus has negative tail and positive head. At a positive vertex $k$ every outgoing arrow is forward. If there is a backward incoming arrow, only plus is possible by linear properness, and otherwise plus holds automatically. Dually minus is available at each negative vertex.

For clarity, the c-vector update at a positive vertex replaces $c_k$ by $-c_k$ and adds $[b_{kj}]_+c_k$ to each other $c_j$, by the coefficient mutation formula. This update realizes the plus move on the Gram order. In a plus representative the crossed outgoing neighbors have $U_{kj}=-b_{kj}$ and $U_{jk}=0$. The new pairing of $-c_k$ with each crossed column on its right argument is zero. Between two crossed columns the correction is $-b_{ki}b_{kj}+b_{ki}b_{kj}=0$. For a vertex passed over with no edge to $k$ both pairings with $c_k$ vanish. A vertex outside the traversed interval pairs to zero in the lower triangle with $c_k$ by triangularity. Thus the new Gram is upper unitriangular in the moved order. Its skew difference is the mutated matrix by direct substitution. At a negative vertex the update uses $[-b_{kj}]_+$ and the same calculation with the order reversed and the form transposed gives minus. Upper triangularity of a given Gram fixes every comparison on an edge, so the resulting order is in the new noncrossing class. This proves propagation along arbitrary words.

Now split a topological order of $B$ into prefix $P$ and suffix $Q$. Start with the acyclic quiver obtained by reversing all arrows between the two sets, topologically ordered $Q,P$. Mutate the vertices of $P$ in reverse prefix order. Each is a sink at its turn with positive standard column, so it negates only its own column and the plus move leaves the order fixed. At the end the quiver is $B$ and the order is $Q,P$. The propagation just proved makes this tearing TLP. $\square$

For $k$ incoming leaves and one outgoing leaf, with arbitrary positive multiplicities, any subset of incoming leaves may be placed after the center together with the outgoing leaf. These $2^k$ classes tear topological orders. Putting every leaf before the center gives one more tearing. Any other class has an incoming and an outgoing cut at the center, violating linear properness. The count is exactly $2^k+1$, exponential in $n=k+2$. For $k=2$ these are precisely the five classes of L1. A single cyclic ordering has only four tearings in that case, disproving NT Corollary 1.31.
