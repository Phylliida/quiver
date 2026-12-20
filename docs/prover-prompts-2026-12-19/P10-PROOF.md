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

## A difference-inequality description for general mutation-acyclic matrices

The following describes the family for a fixed $B$. The computation of its bounds uniformly in polynomial time remains open here.

Choose any reference order with the prescribed windings, writing $g_{ij}$ for its degree on each arrow $i\to j$. The existence follows from NT Theorem 5.1 and the cyclic-class lemma. The reference can be the candidate order after checking its windings. This check takes polynomial time. Split each fundamental cycle of a spanning forest along chords until only chordless cycles remain, then check the prescribed values for the resulting lists. Each split preserves the sum of the cycle lengths minus two per cycle, so the lists have polynomial total size. Comparing to an existing totally proper class, agreement on these lists gives agreement on all fundamental cycles, hence on all cycles.

In this cyclic class every order has degrees $d_{ij}=g_{ij}+p_j-p_i$ for integers $p_i$ unique up to a common additive constant per component. Conversely if all these numbers are in $\{0,1\}$ they give an order. Indeed the comparison graph is acyclic by the winding inequality in L2, even without adding extra comparisons. The same argument with extra comparisons shows that a particular index $k$ can be made proper as soon as it has no two successive cut arrows through it. Just add the comparisons for the two-paths through $k$. A plus move is available exactly when every outgoing degree is zero. A minus move is available exactly when every incoming degree is zero.

**Proposition.** For any finite mutation word the initial classes in this cyclic class that can realize it with a linearly proper endpoint are given by inequalities $p_i-p_j\le D_{ij}$ with integer bounds for pairs within components. Once the intermediate matrices are known the bounds can be computed by a shortest path calculation of size polynomial in $n$ and the word length. The same form with at most $n(n-1)$ bounds describes the TLP classes.

**Proof.** First consider an actual move at $k$. Write $s=0$ for plus, $s=1$ for minus. For each arrow $k\to j$ the new degree on $j\to k$ is $s-d_{kj}$, and for each $i\to k$ the new degree on $k\to i$ is $1-s-d_{ik}$. These follow by noting which neighbors the moved vertex crosses. In particular $s$ is legal exactly when all these numbers are zero or one. Surviving comparisons off $k$ are unchanged. A new arrow $i\to j$ from $i\to k\to j$ has degree $d_{ik}+d_{kj}$ by the right turn. This holds also if an old arrow $j\to i$ is overcome, since the winding of the triangle was one. When an arrow in the old direction survives we simply keep its degree.

Propagate a formal integer array $g$ for the entire word using the same formulas with $s=0$ regardless of legality. For arrows off $k$ use the old degree if the same directed edge survives and the two-path sum for any new direction. Introduce one potential per vertex at the start and one fresh potential $p'_k$ at each mutation, retaining $p'_j=p_j$ for $j\ne k$. Impose the following constraints.

* At every time, for each current arrow, require $0\le g_{ij}+p_j-p_i\le1$.
* At each mutation require $0\le p'_k-p_k\le1$.
* At the endpoint require $g_{ik}+g_{kj}+p_j-p_i\le1$ on every directed two-path $i\to k\to j$.

Every realization gives an integral solution by putting $p'_k=p_k+s$. Conversely these constraints give a realization by induction. Take $s=p'_k-p_k$. On a reversed outgoing arrow the new expression is $-g_{kj}+p'_k-p_j=s-d_{kj}$, and on a reversed incoming arrow it is $1-g_{ik}+p_i-p'_k=1-s-d_{ik}$. The edge bounds thus ensure the chosen sign is legal. For a new off-index arrow the old potential at $k$ cancels in the two-path sum. The computed degrees consequently agree with the proper mutation, whose cyclic class stays totally proper by the cyclic-class lemma and the definition of total properness. The last inequalities are exactly linear properness at the endpoint. This argument allows the signs to depend on the entire word.

Use an arc $i\to j$ of cost $c$ for each inequality $p_i-p_j\le c$. The full system is feasible for some initial potentials by NT Theorem 5.1. Hence it has no negative cycle. In each component let $D_{ij}$ be the directed shortest distance between initial variables. These distances are finite since the initial edge bounds use both directions, and every new variable has two arcs to its predecessor. They are the exact projected bounds. Necessity follows by summation along paths. Given integral initial potentials satisfying them, extend to any variable $x$ by

$$p_x=\min_{j\text{ initial in its component}}\bigl(\operatorname{dist}(x,j)+p_j\bigr).$$

The triangle inequality verifies each constraint and the initial values are preserved. The graph has at most $n+$ (word length) vertices. The formal degrees grow in absolute value by at most $M\mapsto 2M+1$ per step, so the costs have polynomial bit length in that length.

For each ordered pair take the minimum of $D_{ij}$ over all finite words, including the empty word. Every such distance is at most $n-1$ by the initial edge constraints. An initial TLP solution exists and has $|p_i-p_j|\le n-1$ within components, so the distances are at least $-(n-1)$. Thus each minimum is attained. Intersecting the word conditions gives exactly these pairwise minima as a table describing all TLP orders. $\square$

In particular at most $n(n-1)$ test words suffice for a fixed $B$, by choosing one attaining each minimum. This bounds the number of words but gives no uniform bound on their lengths or the running time needed to find them.

## A TLP class missed by all acyclic seed orders

Take $A$ with $0\to1$, $1\to2$, $0\to2$ all of weight two. Let $B=\mu_0\mu_1 A$, with arrows

$$0\xrightarrow{2}1\xrightarrow{10}2\xrightarrow{6}0.$$

The order $1,2,0$ is TLP and no seed obtained from principal coefficients at any acyclic quiver gives this noncrossing order at $B$.

**Mutation paths.** In the mutation class of $A$, every acyclic triple is transitive with weights two. Every cyclic triple has all weights at least two and a unique largest weight, and only mutation opposite that largest weight reduces the maximum. To see this, start at $A$ and cancel adjacent repetitions in a mutation word. Source and sink steps preserve transitivity and the three weights. A middle step produces an oriented triangle with weights $2,2,6$, in which the largest edge is opposite the last mutation. If $c$ is the unique largest weight, a reduced continuation replaces a different weight $a$ by $bc-a>c$, with $b\ge2$. This again gives a cyclic triangle and the new largest edge is opposite the new letter. Induction proves all the assertions. In particular every reduced path from an acyclic seed to the labelled $B$ ends with the same two steps from $A$, by undoing the unique largest edges first at vertex 0, then at vertex 1. Relabellings can be transported to the start.

The graph therefore stays complete. The totally proper cyclic order exists by Neville Theorem 1.1. On a cyclic triple it follows the arrows and on a transitive triple it follows the topological order, by the windings. With complete support there are no wiggles. Every tearing of either cyclic order is linearly proper. Indeed every two-path turns right, so it has at most one cut arrow and the required comparison holds in that tearing. At each step either available linear move closes to the proper cyclic move, giving another such tearing. This proves TLP for all three tearings, including $1,2,0$.

**Signs along all acyclic beginnings.** Cancel equal adjacent mutations on the entire extended matrix, using involutivity. The reduced acyclic part consists of source steps only or sink steps only since changing direction would immediately repeat a vertex. In the changing topological order, after a nonempty sequence of source steps the columns have the form $(p,q,-r)$ with $p,q\ge r\ge0$ componentwise and each column nonzero. The first step on the standard basis gives this pattern. Each further source step sends it to

$$ (q+2p,\ 2p-r,\ -p), $$

preserving the inequalities. On a sink sequence the first three steps negate standard columns one by one, forming a negative prefix and reaching the negative identity in the original order. Thereafter reversing the topological order and negating all columns gives the source recurrence, since reversing the arrows and negating the coefficient rows commutes with extended mutation. Thus after more than three sink steps the triple is $(r,-q,-p)$ with the same bounds.

Write $(x_0,x_1,x_2)$ for the columns upon arrival at $A$. Whenever $x_1$ is negative we have $x_0\le -x_1$ by the preceding cases. If $x_1$ is positive, $\mu_1$ negates it and the subsequent $\mu_0$ can add only a nonpositive vector to that column, since $1\to0$ at the intermediate quiver. If $x_1$ is negative, $\mu_1$ makes column 0 equal to $x_0+2x_1\le x_1$, a negative vector. Then $\mu_0$ gives column 1 equal to

$$ -x_1+2(x_0+2x_1)=2x_0+3x_1\le x_1.$$

In both cases column 1 at $B$ is negative. The prescribed order cuts $0\to1$, forcing column 1 positive in a noncrossing order. This proves the exclusion. $\square$

## Exponential length of a shortest failing word in rank four

**Proposition.** For every integer $m\ge2$ there is a mutation-acyclic four-vertex input with entries of magnitude at most $m+3$ whose shortest failing word has length $m+1$. This gives an exponential lower bound in the bit size on the lengths needed in an explicit list of test words.

Write $D(t;p,q)$ for the quiver with central arrow $a\to b$ of weight $t$ and paths $b\to u\to a$ of weights $q_u,p_u$ for $u=x,y$, with $x,y$ nonadjacent. Take

$$ B_m=D(2;(m,m+2),(m+1,m+3)),\qquad x\prec a\prec b\prec y.$$

Use the same formula down to $m=0$, omitting a zero-weight edge. The cut arrows are $b\to x$ and $y\to a$. Each vertex is proper in the displayed order. Mutation at $a$ is forced plus. For $m\ge1$ it gives $B_{m-1}$ with the names $a,b$ exchanged and with the same displayed order in the exchanged names. Indeed $a$ moves just past $b$ and the shortcut weights on $u\to b$ are $2p_u-q_u$. The move is unique up to wiggles, as the comparison chain $x\prec a\prec b\prec y$ is forced at positive levels. At level zero $a$ must still move past $b$ and the move gives successive cuts $y\to b\to x$. This proves failure at length $m+1$. The quiver at failure has $b\to a$, $a\to y$, $y\to b$, $b\to x$ of weights $2,2,1,1$. Mutating $y$ cancels the central edge and gives an acyclic quiver. In particular every $B_m$ is mutation-acyclic.

**A complete-support region.** We use the following elementary fact. Suppose a complete quiver has weights at least two, and deleting $r$ gives a transitive order with two nonempty consecutive groups $P,Q$. Suppose $r\to P$, $Q\to r$, and each arrow $i\to j$ from $P$ to $Q$ outweighs both $r\to i$ and $j\to r$. Mutating any $k\ne r$ gives this same property with $k$ distinguished. Indeed for $k\in P$ write $P=P_-,k,P_+$. The new transitive order off $k$ is $r,P_-,P_+,Q$ with groups $(r,P_-)$ and $(P_+,Q)$. All edges across these groups receive a product of the two corresponding incident weights. The old edges from $r$ to $Q$ were opposite. Their new weights are $uv-w$ with $u$ the weight on $r\to k$, $v$ on $k\to j$ and $w$ on $j\to r$. As $u\ge2$ and $v>\max(u,w)$, we have $uv-w>\max(u,v)$. All other such products reinforce existing arrows. For $k\in Q$ reverse all arrows and the transitive order. Thus after entry into this region, with the last letter distinguished, reduced continuations stay complete.

**Short matrix words.** We describe the support of every matrix within $m$ mutations of $B_m$. It suffices for this purpose to take shortest words to the individual labelled matrices. While $x,y$ are nonadjacent they commute, so runs of these two letters use distinct letters. A repeated adjacent letter anywhere cancels. The following calculations classify the steps at any $D(t;p,q)$ reached before leaving this shape. Exchanges of names in the calculations are only for displaying the resulting shape.

* Central letters $a,b$ give respectively $(t;tp-q,p)$ and $(t;q,tq-p)$ after exchanging the central names, whenever the new entries are positive. Consecutive central letters in a reduced word repeat the same formula in these changing names.
* A single letter $u\in\{x,y\}$ replaces $a\to b$ by $b\to a$ of weight $L=p_uq_u-t$ when $L>0$. The $u$-triangle remains directed and the triangle on the other vertex $v$ becomes transitive. The two-letter run $u,v$ returns to the $D$ shape with parameters $(p_xq_x+p_yq_y-t;q,p)$ after the name exchange.
* A single $u$ followed by a central letter enters the complete-support region above, provided all four side weights are at least two and $L>\max(p_u,q_u)$. For the letter $b$, the remaining order is $u,v,a$ with groups $(u)$ and $(v,a)$. The cross weights are $q_uq_v$ and $q_u L-p_u$, both strictly greater than their two corresponding incident weights. For the letter $a$, the remaining order is $b,v,u$ with groups $(b,v)$ and $(u)$, and the cross weights are $Lp_u-q_u$ and $p_vp_u$. The inequalities follow from the same product estimates.

Here are the bounds ensuring these calculations apply. The initial run of central letters changes the parameter $m$ by one per step, always in the same direction. Until it reaches level one, every pair $p_u,q_u$ has smaller entry at least two and larger entry at least three, and for each $u$ we have $p_u q_u-t>\max(p_u,q_u)$ since $t=2$ and the entries are consecutive. Call these the three bounds. Whenever they hold, a two-letter run $x,y$ or $y,x$ gives a new central weight larger than every side weight. Any subsequent letter must be central by commutation and cancellation. The new side entries after that central move are, in either formula, one old entry and an entry $tz-w$ where $z,w$ were side entries less than the new central weight $t$ and $z\ge2$. Thus $tz-w>t$, it exceeds the retained entry $z$, and the three bounds hold again. In fact if the larger side entry is $M>t$ the product minus $t$ is at least $2M-t>M$. Each further consecutive central step replaces the larger entry $M$ by $tM-z>M$ and retains $M$, keeping these bounds. Induction over runs proves the description after the first two-letter run. A one-letter run either ends the word or enters the complete-support region on the next step.

The only remaining case within the length budget is an initial descent to level one, costing $m-1$ letters. One more central move continues to $B_0$ or reverses the previous letter. A final $y$ gives the directed and transitive triangles described above. A final $x$ cancels the central edge and leaves a directed four-cycle.

**Orders along the words.** Each $B_m$ has the indicated totally proper cyclic class by the chordless windings and FN Theorem 2.14. Indeed the two triangles span the cycle space and each has one cut. Every proper move therefore retains the prescribed windings. For each support just classified, except $B_0$, *every* class with these windings is linearly proper.

* On complete support there are no cyclic wiggles. The totally proper circle makes all turns right, hence every tearing is linearly proper.
* In the $D$ shape with both triangles directed, each triangle has one cut. If the central edge is cut there are no others, and otherwise all cuts lie on $b\to u\to a$, one per path. Successive cut arrows are impossible.
* For one directed and one transitive triangle write the central edge as $b\to a$. On the transitive path $b\to v\to a$ the degree sum is the central degree. On the directed return path $a\to u\to b$ the degree sum is one minus the central degree. Again there are no successive cuts.
* On the directed four-cycle the winding gives exactly one cut.

In the last three cases the simultaneous-properness argument of L2 applies. The support of $B_0$ has a leaf, so it can occur within this budget only at distance $m$, along the initial alternating descent. On this word the prescribed cuts were verified directly. Applying the classification to every prefix shows that every word of length at most $m$ has a proper realization ending in a linearly proper order. Using shortest matrix words to classify the supports required no cancellation in the ordered realization itself. This proves the lower bound. $\square$
