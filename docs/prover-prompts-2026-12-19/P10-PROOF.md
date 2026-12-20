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

## Acceleration for words on two indices in arbitrary rank

**Proposition.** For a mutation-acyclic input, the universal lifting condition restricted to all words using at most two different indices is decidable in polynomial bit time. The algorithm applies after the totally proper winding check, as in the full characterization above. The implementation provides `all_two_index_words` for this condition. Its additional function `alternating_obstruction` returns a failing alternating word by first two letters and binary length if such a word exists. [Implementation](checks/p10_alternating.py)

The matrix graph on two indices can be covered by a line with alternating edge labels since each mutation is involutive. Starting at the origin, consider each of the two rays separately. It suffices to handle arbitrary walks on each ray starting at the origin. In fact, any excursion from the origin returning to it can lift with the original order restored. Choose a lift along the ray up to the largest position visited by that excursion. Use its steps in the appropriate directions, including their inverses, to follow the excursion. The inverse of a plus move is a minus move and conversely, by the neighbor blocks in the definition. Now lift the final piece following the last return to the origin by the assumed property of that ray.

Fix the pair and call the first letter $a$, the other $b$. Reverse all arrows and the order together if needed, so $B_{ab}=r\ge0$. This symmetry interchanges plus and minus. Mutate $a$ and exchange the names $a,b$ after each step. The entry from $a$ to $b$ stays $r$. Keep all reachable cut sets, starting at the given one. Test for a linearly proper endpoint at each prefix but keep every reachable state for subsequent moves. The difference-inequality section gives the exact update at each move. At any one length there are at most four reachable sets. Indeed any two realizations differ by vertex potentials supported on $a,b$, by the rule for $p'_k$. The exterior degrees therefore agree. The comparisons on a forest with at most two edges joining these two vertices to the exterior, contracted to one point, determine all the other degrees by integration. Use a spanning forest after the contraction, allowing disconnected components.

For an exterior vertex $u$ at time $t$ put $x_t=B_{ua}$ and $x_{t-1}=B_{bu}$. Direct mutation gives

$$x_{t+1}=r[x_t]_+-x_{t-1}.$$

For $r\ge2$ ignore identically zero sequences. For an interval where every nonzero sequence has both displayed values positive at every time, the only incident arrows are $a\to b$ and the paths $b\to u\to a$. The normalized support stays fixed, including all edges among exterior vertices since every exterior neighbor is incoming at $a$. Write $d$ for the central degree and $C$ for the set of cut arrows $u\to a$, identified by $u$. Each triangle has winding one. Thus $d=1$ forces $C=\varnothing$, and the degrees on $b\to u$ are $1-d-[u\in C]$. For a transition within the interval the following are exactly the choices.

* If $d=0$, plus keeps $(d,C)$ fixed.
* If $C=\varnothing$, minus takes $(0,\varnothing)$ to $(1,\varnothing)$ or $(1,\varnothing)$ to $(0,\text{all})$.

These rules follow by using degree $[u\in C]+d$ on the new shortcuts $u\to b$. The relation raised to any power at least two has the same effect on sets of states. This includes the case of no exterior neighbors. Hence after testing the first two transitions of such an interval one can skip the rest. The test for properness uses only the support and the cuts.

For $r=2$ the positive recurrence is affine. From a current pair $(x_{t-1},x_t)=(p,x)$ with both entries positive, the number of further steps staying positive is infinite for $x\ge p$ and $\lfloor(x-1)/(p-x)\rfloor$ otherwise. Use the minimum over all exterior neighbors. To skip $l$ steps add $l(x-p)$ to both members of every pair. There are only $O(n)$ exceptional steps. Indeed after a positive pair reaches a nonpositive entry the next term is negative, and the next is nonnegative. If zero occurred the pattern around the zero is $p,0,-p,0,p,2p$ for $p>0$. In all cases a positive increasing pair follows and stays increasing. The same recurrence from an arbitrary starting pair with a nonpositive entry enters this increasing region within four steps. In particular each nonzero sequence has at most three consecutive nonpositive terms. The length of a descending positive run is bounded by its starting positive entry. With initial magnitudes at most $M$, each sequence has absolute values $O((t+1)M)$ by the affine formulas. The last exceptional step occurs by time $O(M+1)$. Thus all incident values used have $O(1+\log(1+M))$ bits and only $O(n)$ exceptional steps can change exterior entries, by products of such values.

For $r\ge3$, as long as positive descent persists, $x_{t+1}\le x_t$ implies $x_t\le x_{t-1}/(r-1)$. After reaching an increasing positive pair it remains increasing. The nonpositive transition again takes at most four steps by the recurrence. Thus one can simply iterate to the permanent positive interval in $O(1+\log(1+M))$ steps. Incident magnitudes grow at most by a factor $r+1$ per step and exterior entries change by at most products of two incident magnitudes. The bit cost is polynomial.

For $r=0$, the normalized matrix returns after four steps by commutation and involutivity. For $r=1$, the map $(p,x)\mapsto(x,[x]_+-p)$ has order five. It sends the rays through $(1,0),(0,-1),(-1,0),(0,1),(1,1)$ successively to one another in this order, and is linear on each sector between consecutive rays. For two exterior rows $(x_i,z_i)=(B_{ia},B_{ib})$, the quantity $B_{ij}-(x_i z_j-z_i x_j)/r$ is constant when $r>0$. Indeed the row changes to $(z_i+r[x_i]_+,-x_i)$, so the determinant divided by $r$ changes by $x_i[x_j]_+-[x_i]_+x_j$, precisely the mutation correction. Thus for $r=1$ the labelled matrix returns after ten steps.

Use period $P=4$ or $10$ respectively. In the formal degree recurrence with $s=0$, any initial potential difference is carried along unchanged in physical labels. At the end of one period the formal degrees differ from the initial ones by a potential, since the endpoint has the same totally proper cyclic class and the formal degrees differ from those of a proper reference lift by a potential. Such a reference exists by NT Theorem 5.1. Thus for each phase modulo $P$, the formal degrees at successive visits form an arithmetic progression on each edge. On exterior edges these degrees must equal those of every realization from the tested input. If the test survives three visits to a phase, each exterior progression at that phase is constant since its three values belong to $\{0,1\}$. Across visits to this phase all realizations then lie in a single family of at most four states. To see the potential assertion even when the exterior graph is disconnected, observe that the formal change per period has zero potential difference between any two exterior vertices in one connected component of the full graph. Indeed reference lifts from an initial TLP order exist for arbitrarily many periods, and their exterior potentials relative to the formal ones stay fixed. A nonzero period drift between two exterior vertices would eventually contradict the bounded degree sums along a path between them at this phase. Hence after a constant number of steps the phase and the set of reachable states repeat, or the test has already failed. For arbitrary walks take positions modulo $P$, with either direction available at each position. This gives precisely the same matrix and cut updates as on the line because $P$ is even and the labelled matrices repeat. All histories to a position modulo $P$ give degree arrays differing by potentials supported on the two centers. Indeed the reference degrees may be chosen along one period, going backwards by inverse moves. Upon passing a period boundary their difference from the next reference is supported on the centers by the drift argument. Thus the same constant bound applies to walks with backtracking.

**Arbitrary walks for $r\ge2$.** Label positions in the continuously exchanged names used in the recurrence. On a step back towards the origin undo the exchange and mutate, which gives the inverse relation on orders. At each position, even for histories with returns, there are at most four cut sets in total. To compare any finite collection of histories, choose a reference lift of the whole ray up to their largest position, starting at a TLP order. Use its inverse steps in the reverse direction. The exterior potentials relative to this reference stay fixed, so the forest argument still applies.

On an interval with the positive pairs described above let $R$ denote the one-step forward relation on cut sets. The relation $R$ and its inverse are both defined on every state occurring on the interval. Indeed at each of the two centers all incident two-paths are in the directed triangles through the central edge, and the one-cut rule precludes successive cuts there. The explicit formula for $R$ shows that $R^j=R^2$ for $j\ge2$, and taking inverses gives the same property in reverse. A shortest failing walk cannot reverse direction in the interior of such an interval. For if two successive steps traverse one such edge and back, the output set after that pair contains the input set, by availability and invertibility. Deleting the pair therefore gives a shorter failure. This reasoning concerns sets of all reachable states, so the lookahead convention is respected.

Replace any finite such interval of length greater than four by four steps with the same support, and the infinite final interval by two steps. For a shortest failing walk each traversal between boundaries therefore gives the same relation, and any final partial traversal into an interval uses just zero, one or at most two steps to give the same output set. Conversely the same deletion argument applies to a shortest failure on the compressed ray, so its full traversals can be expanded and its final partial traversal realized in the original. One can evaluate transitions on either side of a skipped part using the actual magnitudes on that side, since the support and the relation across the skip are constant. This proves exactness of the compression.

Finally search the directed graph of pairs consisting of a position and a subset of its at most four cut sets, starting with the initial singleton. For either available direction take the union of all successors of the current subset. A reachable pair with no linearly proper member is precisely a failing word. In particular intermediate subsets retain states even when those states are not linearly proper. The number of pairs is at most 16 times the compressed position count. The estimates above give polynomial bit complexity, including the loop over the ordered pairs of indices. $\square$

### Computing the whole table for the two-index restriction

The restricted test also gives a polynomial-time construction of the difference bounds simultaneously for all input orders having the prescribed windings. Here is a reduction to polynomially many fixed word systems on compressed rays.

When $r=0$ it suffices to test the empty word, the single letters and the two orders of the distinct letters. Indeed the two mutations commute, and neither changes the other's incident degrees. To realize an arbitrary word choose the signs at the first occurrences of its odd-multiplicity letters from the corresponding short test in first-occurrence order. For the even-multiplicity letters choose an available initial sign. Undo each choice at every second occurrence. The two separate updates to the center incidences and hence the two potential changes are independent. To see that all exterior degrees at the end are also the required ones, note that mutating twice at a center with inverse signs restores every comparison. Interchanging the centers preserves every comparison as well. In fact each center adds to a given exterior pair the arrows going through that center, with their shortcut degrees. If both centers contribute, these degrees agree in a common direction, or sum to one for opposite directions. This follows from the triangle windings when the pair was adjacent, and from the chordless four-cycle winding otherwise. Thus the two contributions can be combined in either order, including in the case of a cancellation along the way. The lifted endpoint is the one of the short test.

Suppose now $r>0$. On each ray it suffices to test monotone outward walks to $R$ and walks going to $R$ and then straight back to $q$, for $0\le q\le R$. We prove this assertion first on the uncompressed line. In the formal reference choose the initial central degree to be zero by a potential change, and use $s=0$ on all outward steps. Write $h_t,h_{t+1}$ for the two center potentials at position $t$ in the alternating names. The formal central degree stays zero. The central and vertical constraints on a segment of outward steps become

$$0\le h_{t+1}-h_t\le1,\qquad 0\le h_{t+2}-h_t\le1.$$

The first inequalities are imposed at every position and the second on every step. Fix the starting order and therefore the exterior potentials. All remaining constraints are unary bounds on individual $h_i$, or requirements involving only the exterior. This includes imposing linear properness at any one position. Indeed the only two-path constraints with both centers as endpoints are automatic by the triangle windings and the central degree bounds. Edge constraints plus the vertical constraint enforce the chosen mutation sign as proved in the difference-inequality section. Every transition can be traversed backwards by using the inverse sign.

For these central and vertical constraints the distance from index $i$ to $j$ in the difference graph on an interval is zero for $i\le j$ and $\lceil(i-j)/2\rceil$ otherwise. One can move forward at cost zero and back one or two at cost one. In particular these distances are independent of enlarging the interval. Unary bounds are feasible together precisely when every lower bound at $i$ is at most every upper bound at $j$ plus this distance. This follows by including one extra vertex for the constant zero and testing negative cycles. All bounds are integers.

Consider a walk on the ray reaching a maximum position $R$ and ending at $q$. Seek a single lift of the monotone interval $[0,R]$ with linear properness at $q$. Without the extra properness requirement it is feasible by the test to $R$. Each new unary bound is at one of $h_q,h_{q+1}$. A comparison involving a new bound and any other bound is covered either by the test to $q$, on indices $0,\ldots,q+1$, or by the returning segment of the test to $R$ and back to $q$, on indices $q,\ldots,R+1$. The latter segment can be reversed to give a feasible assignment on that interval without any starting-value condition at $q$. In both cases the distance is the same as on the full interval. Thus the sought lift exists. Following it in both directions realizes the prescribed walk and gives the required proper endpoint.

For $r=1$ a shortest failure has length bounded by 160 by the finite graph argument, so only bounded $R$ need be tested. For $r\ge2$ take the finite compressed ray above. The outward formal reference can be computed along that compressed list by the same updates. At the one interface where stable steps were skipped the normalized support and the cut update agree with an ordinary stable step. In particular $g_{ua}$ is constant along the stable run since $g_{ab}=0$, and so is $g_{bu}=1-g_{ua}$, by the triangle winding identity. Exterior degrees stay fixed. This identifies the formal states at the two sides of the skip, and the same interval proof applies on the compressed ray. A fixed compressed walk is tested by the usual difference graph, using inverse reference moves on the return. Intersect these projected systems over the polynomially many $q,R$ and ordered pairs. This computes a table for the two-index condition with polynomial bit cost. $\square$

## Full recognition on at most four vertices

**Theorem.** On at most four vertices of a mutation-acyclic quiver, TLP is equivalent to the prescribed cyclic windings together with the universal test on all two-index alphabets. Thus `tlp_rank4(B, order)` is a polynomial bit-time recognition algorithm. [Implementation](checks/p10_alternating.py)

We work component by component. Components have independent edge orders and mutations. Restrictions of a realization give the component conditions, and component realizations can be interleaved in a concatenation of their orders. We may add isolated vertices to display four labels.

### Intervals from freezing a pair

Choose reference degrees $g$ with the correct windings. We permit a change of reference by any integer potential, so the reference degrees themselves may be outside $\{0,1\}$. The tested degrees are $d_{ij}=g_{ij}+p_j-p_i$. For a traversal from $i$ to $j$ write $g(P)$ for the signed sum along a path $P$. On every path of length one or two impose

$$ -1\le g(P)+p_j-p_i\le1,$$

strengthening the lower bound to zero when traversing a directed path in its arrow direction. This includes the reverse traversal. These conditions are necessary and sufficient for linear properness in this cyclic class, by the simultaneous-properness argument in L2.

For each pair $i,j$ within a component, freeze them and consider every matrix along the line of alternating mutations on the other two vertices. Include the starting matrix. At each position impose these path tests with **endpoints $i,j$**, using the transported formal reference. They are all intervals on $p_i-p_j$, since these two potentials stay fixed. Write the intersection as

$$ -C_{ji}\le p_i-p_j\le C_{ij},\qquad C_{ii}=0. $$

They are necessary for the two-index test. A realization ending in a linearly proper order satisfies the path bounds there, and the endpoint potential difference is fixed even if the choice of realization depends on the word.

They are intrinsic with the following covariance. Transport $g$ across one mutation of a vertex $k$, choosing formal sign zero or one as in the difference-inequality section. For $i,j\ne k$ the entire line defining their bounds is the same line with origin moved by one step. The bounds for $p_i-p_j$ therefore stay the same. Indeed a formal return uses the complementary sign to undo the change. Other sign choices change the reference by potentials supported on the two mutable vertices, which telescope along the tested paths. These facts also follow by comparison with any sequence of actual proper cyclic moves, using the potential transformation rule. In particular when testing at a new position one may always put the reference in any convenient gauge, translating the interval endpoints accordingly.

### Width lemma

**Lemma.** $C_{ij}+C_{ji}\ge1$ for distinct vertices in a component. For adjacent vertices the interval is exactly the edge interval. For vertices joined by a directed two-path it is exactly the interval of that directed path.

**Proof.** The last two assertions follow from the width assertion since their defining intervals already have length one. Fix the pair $x,y$ and denote the two other labels by $a,b$.

First suppose $a,b$ are nonadjacent. At either center the two exterior incidences only reverse. A two-path through this center therefore gives the same interval throughout. Indeed if the center is a source or sink on that path, reversal preserves its signed sum up to the same endpoint potential change, and if the path is directed of degree sum $s$, the reversed directed path has sum $1-s$. If both centers give two-paths, their intervals have a common unit interval. When $x,y$ are adjacent their edge interval is contained in both by the triangle windings. Otherwise use the chordless square. The signed sums agree unless the square is directed, in which case the two directed paths have opposite orientations and their arrow sums add to one. If an edge between $x,y$ changes, the change is through a directed two-path so its unit interval matches that path. If there is only a persistent edge its interval suffices. A shortest path of length three would need the missing central edge. This proves the assertion here.

Now take $a\to b$ of weight $r>0$, put $g_{ab}=0$ by a potential change, and proceed by formal plus and the exchange of center names. The line extends in both directions, with central degree zero throughout. For $u=x,y$ write $x_t(u)=B_{ua}$ at time $t$, so $x_{t-1}(u)=B_{bu}$ there. Then

$$ x_{t+1}(u)=r[x_t(u)]_+-x_{t-1}(u). $$

An identically zero row on the centers leaves only a fixed direct edge as a possible path from that exterior vertex to the other. Assume both sequences are nonzero.

Call the first center at time $t$ slot $t$, and the second slot $t+1$. For each incidence with slot $s$ define $L_s(u)$ to be the comparison cost from $u$ to that slot, namely $g_{uv}$ if $u\to v$ and $1-g_{vu}$ if $v\to u$. This is well defined if the slot is incident in either of its two appearances. In fact a change of direction at the shared slot is through a directed two-path, and the triangle winding with zero central degree gives the same comparison cost before and after. At consecutive incident slots in a single matrix the two costs coincide except when $x_t(u),x_{t-1}(u)$ are both negative. In this case the path is $a\to u\to b$ and $L_{t+1}(u)=L_t(u)-1$. These assertions follow by summing the degrees on the triangle in each orientation. Across the reversal of the incidence of the mutated center, $L_{t+2}(u)=L_t(u)-[x_t(u)<0]$ whenever $x_t(u)\ne0$, directly by the formal update.

For precision the following describes all the drops of this cost. If $r\ge2$, either all entries are positive, or there are two adjacent negatives surrounded by positives, or a block $0,-,0$ surrounded by positives. Indeed a zero forces opposite neighbors, a negative forces its two neighbors to be opposite, and from a pair of negatives the two outward recurrences enter increasing positive pairs. From $0,-,0$ they do so as well. If $r=1$, these patterns repeat with period five, with one negative block per period, by the five-sector computation above. For consecutive negatives at $l,l+1$ mark $z=l+3/2$. For a negative at $l$ flanked by zeros mark $z=l+1$. In the periodic case mark all translates by five. Then

* $L_s(u)$ is constant between marks and drops by one at each mark, where a slot equal to a mark has no incidence. This follows from the two cost recurrences above, using the two-step recurrence to cross the missing slot.
* In the first-center appearance of slot $s$, the arrow goes **to** $u$ for $z-2<s<z$ and **from** $u$ outside these intervals, with no incidence at equality. In the second-center appearance the arrow goes **from** $u$ for $z<s<z+2$ and **to** $u$ outside, with no incidence at equality. These rules just use $x_s(u)$ and $-x_{s-2}(u)$.

In the nonperiodic case rename the two exterior vertices if necessary so the drop of $x$ precedes that of $y$, with a missing drop placed at infinity. In the periodic case take a drop of $x$ followed by the next drop of $y$, allowing equality. Let $S$ be the difference $L_s(x)-L_s(y)$ before this pair of drops, using the constant levels on the intervals between marks, even when there is no integral slot strictly between two marks. The difference is $S-1$ between the two drops and $S$ otherwise, with simultaneous drops leaving it $S$ throughout.

At a common incidence having difference $S$, there is no directed path $x\to v\to y$ through that slot. In the first-center appearance the next mark of $x$ is no later than that of $y$. If $v\to y$, the next mark of $y$ is less than two ahead, so $v\to x$ as well. In the second-center appearance the previous mark of $y$ is no earlier than that of $x$. If $x\to v$, the previous mark of $x$ is less than two behind, so $y\to v$ as well. This argument uses the same ordering on either side of a simultaneous pair and applies with absent previous or next marks by omitting their intervals. At difference $S-1$ the roles reverse, excluding $y\to v\to x$.

For difference $D=L_s(x)-L_s(y)$ a two-path through the slot gives $[D-1,D+1]$ for $p_x-p_y$ if the two arrows both enter or both leave the slot. It gives $[D,D+1]$ for $x\to v\to y$, and $[D-1,D]$ for the reverse. Thus every such comparison contains $[S-1,S]$.

If any directed two-path occurs its interval is this very unit interval. Any direct edge present at that time has the same interval by the triangle winding. Whenever the direct edge is created, reversed or canceled, a directed two-path gives its interval immediately before or after the move. A persistent edge in the absence of any directed two-path has its own unit interval contained in every two-path interval by the triangle windings. An induced path of length three requires the entire graph to be that path. Its test is implied by the shorter tests on the line. When a directed two-step portion occurs, mutating its internal vertex shortens the path by a shortcut with unchanged degree sum. If there is no such portion, first reverse an internal source or sink, which preserves the signed path sum and creates a directed two-step portion. In this last case the original test only asks for absolute sum at most one. This proves the width assertion. $\square$


### Triangle inequalities and extension across one mutation

**Lemma.** Within any component $C_{ij}\le C_{ik}+C_{kj}$.

**Proof.** In the acyclic case take $g=0$. The length-three argument at the end of the width lemma shows that every induced path, even one of length three, gives the necessary bound in the frozen-pair table. This gives $C_{ij}\le1$ for distinct vertices and $C_{ij}\le0$ if $i$ reaches $j$ along a directed path. For the latter use a shortest directed path, which is induced by acyclicity and minimality. Conversely every isotone zero-one potential gives a TLP order by the acyclic theorem. The constant potential attains zero, and the indicator of the vertices reachable from $i$, including $i$, attains one when $j$ is outside that set. Hence $C_{ij}=0$ if $i$ reaches $j$, and $1$ otherwise. This satisfies the triangle inequalities.

For the cyclic case consider first a triple having a common neighbor within the triple, say $k$ adjacent to both $i$ and $j$. Put $k$ first by cutting the reference circle there. Then $C_{ki}=C_{kj}=0$ and $C_{ik}=C_{jk}=1$ by the width lemma. The two-path via $k$ gives $C_{ij},C_{ji}\le1$. The width lemma therefore implies $C_{ij},C_{ji}\ge0$. These bounds give all the triangle inequalities on this triple.

In a connected cyclic quiver on at most four vertices, the only triple with fewer than two edges consists of two vertices of a directed triangle and the pendant vertex of a triangle with one leaf. Call the common neighbor outside this triple $h$. Reverse the arrows and order if needed so $h\to l$ for the leaf $l$, and write $h\to i\to j\to h$. Put $h$ first as above. The triangle winding gives $C_{ij}=0$, $C_{ji}=1$. The directed path $j\to h\to l$ gives $C_{lj}=0$, $C_{jl}=1$. Both $C_{il},C_{li}$ are between zero and one by the preceding calculation with common neighbor $h$. These values satisfy every triangle inequality. Reversing both arrows and order negates the signed path sums in a fixed traversal and transposes the bounds, preserving the assertion. $\square$

**Proof of the theorem.** Take an initial class passing the two-index test. Its potentials satisfy $p_i-p_j\le C_{ij}$ and hence its order is linearly proper. We show how to retain these inequalities across any mutation at $k$. Choose the new formal reference by plus. Denote the new table by $C'$. Since $C'_{ij}=C_{ij}$ off $k$, the possible extensions of the unchanged potentials are exactly the nonempty integer interval

$$ \max_{i\ne k}(p_i-C'_{ik})\ \le p'_k\le\ \min_{i\ne k}(p_i+C'_{ki}), $$

using just the component of $k$. Nonemptiness follows from $p_i-p_j\le C'_{ij}\le C'_{ik}+C'_{kj}$. We can ignore isolated vertices. It remains to meet $0\le p'_k-p_k\le1$.

For each old outgoing arrow the new degree is $(p'_k-p_k)-d_{kj}$, so the lower bound on the increment follows when there is an outgoing arrow. For each old incoming arrow the new degree is $1-(p'_k-p_k)-d_{ik}$, giving the upper bound when there is an incoming arrow. This settles mixed vertices.

For a source choose reference degrees zero on the arrows out of $k$, which gives zero on the reversed arrows as well. It suffices to show $C_{ik}\le1+C'_{ik}$ for every $i$, since then the lower end of the extension interval is at most $p_k+1$. This holds for adjacent $i$ by the edge intervals. When the component is acyclic take $g=0$ throughout. It stays acyclic and the formula in the preceding proof applies on both sides. In the remaining case the other three vertices form a directed triangle. For a nonneighbor $i$ choose a common neighbor $j$ with $k$. If $j\to i$, then $C_{ik}=C_{ij}$ by the old directed path $k\to j\to i$, and $C_{ij}=C'_{ij}\le C'_{ik}+C'_{kj}=C'_{ik}+1$. If $i\to j$, the new directed path $i\to j\to k$ gives $C'_{ik}=C'_{ij}=C_{ij}$, and $C_{ik}\le C_{ij}+C_{jk}=C_{ij}+1$. This proves the required bound. For a sink reverse the arrows and order, apply the source result and reverse back. The two moves are interchanged by this symmetry, and the path-test system is preserved.

Taking the increment as the mutation sign now gives a legal move by the difference-inequality calculation. The new order again satisfies all the frozen-pair inequalities. Inducting realizes every word through linearly proper states, with no lookahead required. Necessity follows from L2 and restriction of the universal quantifier on words. This proves the theorem. $\square$

## Two obstructions on five vertices

**Two-index tests.** Consider the order $(0,4,3,1,2)$ on

$$ B=\begin{pmatrix}
0&-13&0&-111&6\\13&0&6&-3&-2\\0&-6&0&-56&3\\111&3&56&0&-19\\-6&2&-3&19&0
\end{pmatrix}. $$

The word $(4,2,0,3)$ gives an acyclic matrix with topological order $(0,1,2,3,4)$. The given order has the prescribed windings. The support is complete except for $0,2$, and the triangle windings suffice. The code below verifies by the proved all-length two-index algorithm that the given order passes every two-index word. Yet on the word $(4,1,3)$ the successive choices are forced plus, minus, plus, and the cut sets after the steps are

$$ \{1\to0,2\to3,4\to0\},\quad
\{2\to3,4\to0,4\to1\},\quad
\{2\to4,3\to1,4\to0\}. $$

The last set makes vertex 4 improper. To reproduce the two-index check, run in `checks/`.

```python
from p10_alternating import all_two_index_words
B = [[0, -13, 0, -111, 6], [13, 0, 6, -3, -2], [0, -6, 0, -56, 3],
     [111, 3, 56, 0, -19], [-6, 2, -3, 19, 0]]
assert all_two_index_words(B, [0, 4, 3, 1, 2])
```

**Width of frozen-pair intervals.** Take two directed triangles sharing vertex 3. Their arrow lists with weights are

$$1\xrightarrow{3}0\xrightarrow{3}3\xrightarrow{1}1,
\qquad 2\xrightarrow{8}3\xrightarrow{22}4\xrightarrow{3}2.$$

The word $(2,1,4,2)$ gives an acyclic matrix in topological order $(0,1,2,3,4)$. Let $g$ cut just $0\to3$ and $2\to3$, giving winding one on each triangle. Freeze vertices $1,2$. The path $2\to3\to1$ has degree sum one and gives $0\le p_2-p_1\le1$. Now apply $(0,4)$ with formal plus. The new arrows $1\to3$ and $3\to2$ have weights eight and 58, and reference degrees one and zero respectively. Their directed path gives $0\le p_1-p_2\le1$. Hence the intersection forces $p_1=p_2$. Existence of a TLP order ensures nonemptiness even after all further tests. This is a singleton interval for the frozen pair.

### Failure of the triangle inequality

In the same two-triangle example use the frozen-pair bounds defined by paths of length at most two after arbitrary mutations away from the tested pair. We have $C_{21}=0$. Mutating 2 creates $4\to3$ of weight $3\cdot8-22=2$ and formal degree one. Thus $4\to3\to1$ gives $C_{14}\le0$. On the other hand $C_{24}=1$. Indeed for a frozen pair $i,j$ with complement $S$, the gcds of their two rows restricted to $S$ are invariant under mutations on $S$. Each update adds multiples of the negated entry to the other entries. Their product therefore divides every change to $b_{ij}$. For $4,2$ the product is $22\cdot8$, which does not divide the starting weight three. Hence the direct edge persists. Its interval stays constant even if its direction flips, by the triangle windings and the shortcut degree formula. Every two-path comparison contains that interval. Thus $C_{24}>C_{21}+C_{14}$.

## Lookahead and online properness differ on five vertices

**Theorem.** On the mutation-acyclic quiver $Y$ with arrows

$$ 0\xrightarrow{3}1\xrightarrow{1}3,\qquad
 2\xrightarrow{8}3\xrightarrow{22}4\xrightarrow{3}2 $$

the order $(0,1,2,3,4)$, cutting only $4\to2$, is TLP in the literal sense of NT Definition 1.23. There is no online strategy even for words of length at most three.

**Online obstruction.** The first request is 1. After plus the cuts are $1\to0,4\to2$. Request 0, forcing plus, and then 4, forcing minus. The resulting cuts are $1\to3,3\to2$. After an initial minus at 1 the cuts are $3\to1,4\to2$. Request 2, forcing plus. The resulting cuts are $3\to1,4\to3$. In each case the final order fails linear properness at 3. All these lists follow by the degree update above.

**Two seed orders.** Let $P=\{0,1,3\}$. The following data are obtained by applying the specified words to $Y$, using the resulting acyclic matrices as initial seeds, and then following the words in reverse back to $Y$ with standard principal coefficients. Columns are labelled throughout. The two initial quivers have the common arrows $0\to1,1\to3,4\to2$ of weights $3,1,3$, respectively.

| Word from $Y$ | Other initial arrows, each of weight 2 | Columns at $Y$ on $P$ | Cut set at $Y$ |
|---|---|---|---|
| $(2,4)$ | $3\to2,3\to4$ | $c_j=e_j$ | $\{2\to3\}$ |
| $(0,1,2,4,3)$ | $2\to3,4\to3$ | $c_j=-e_j$ | $\{3\to4\}$ |

In both cases $c_2=-e_2-3e_4$, $c_4=3e_2+8e_4$. To check the columns, the common reverse steps 4 and 2 start with columns 4 and 2 equal to their unit vectors. Step 4 adds $3e_4$ to column 2 and negates column 4. Step 2 adds three times its new column to column 4 and negates column 2. For the second seed the preliminary step 3 and final steps 1 and 0 are positive sink mutations, negating just their own columns. The cut sets follow by the Gram formula. Call these two seed orders $T_2,T_4$, respectively. By the propagation proof above each can follow all words using the signs of its columns.

**Following a prefix in $P$.** Fix $i=2$ or $4$ and work in $T_i$. Throughout any prefix on $P$, the columns on $P$ are supported there. For $j\in P$ we have

$$ b_{ij}=m_i(c_j)_3,\qquad m_2=8,\quad m_4=22. $$

Indeed the two rows agree initially after division by $m_i$, and the coefficient mutation formula updates the rows identically by positive homogeneity. Consequently, at a request $j\in P$ the seed move is plus if $i\to j$, minus if $j\to i$, by sign coherence. In either case $c_i$ receives zero correction, so it stays fixed. The equalities for $i=2$ and $4$ here refer to their respective seeds.

In $T_2$ keep 2 last, and in $T_4$ keep 4 first. This is possible initially, and the indicated sign rule keeps the distinguished vertex at that end. In detail, placing $i$ last or first in a representative where the move is proper preserves the condition at $j$. For $i\to j$ the plus condition allows the incoming vertex at either end, and for $j\to i$ the minus condition allows the outgoing vertex at either end. The move crosses only the opposite group. The same observation allows one to follow the identical moves with $i$ rotated to the other end throughout. Both rotated orders start in the tested class with just $4\to2$ cut.

If the requested word contains a letter outside $P$, choose $T_i$ according to which of 2 and 4 occurs first. Use the rotated lift of its prefix in $P$. At that first request $i$, use the opposite sign to the seed. The seed has $i$ last with negative column or first with positive column. In the proper seed representative all outgoing neighbors of $i$ precede all incoming neighbors of $i$ among the other letters. Thus from either end the two signs place $i$ in the same gap up to wiggles. This rejoins the seed order exactly, and the remaining word can follow the seed to a linearly proper endpoint.

**Words entirely in $P$.** Use the rotated lift from $T_2$. We verify linear properness also at this endpoint. Rotating 2 from last to first deletes cuts out of 2 and adds cuts into 2. Every $j\in P$ with $j\to2$ has negative column by the row formula, hence has no incoming cut in the seed order. Thus the only possible conflict is at 4 when $4\to2$.

Let $E$ be the first initial Euler matrix and $\chi(x,y)=x^TEy$. At this point $c_4=3e_2+8e_4+w$ for $w$ supported on $P$, because all updates to it come from $P$. Sign coherence gives $w\ge0$. As 2 is last in the seed order, the arrow $4\to2$ gives

$$ 0>\chi(c_4,c_2)=-3+8w_3. $$

Hence $w_3=0$. The identity $\chi(c_4,c_4)=1$ now gives $w_0^2+w_1^2-3w_0w_1=0$. Its only integral solution is zero since the discriminant is five. Therefore $c_4=3e_2+8e_4$ and $\chi(c_4,c_j)=0$ for every $j\in P$ by the initial arrows. An incoming cut $j\to4$ would require this pairing to be positive. This excludes the final conflict. The rotated order has the totally proper windings, and the simultaneous-properness argument proves linear properness. All words are covered. $\square$

## The shortest-path closure of all frozen-pair tests can miss a failure

**Proposition.** Consider the matrix and order

$$
 B=\begin{pmatrix}
 0&0&0&2&3\\
 0&0&1&1&-2\\
 0&-1&0&0&1\\
 -2&-1&0&0&2\\
 -3&2&-1&-2&0
 \end{pmatrix},\qquad (0,2,3,4,1).
$$

This order passes every frozen-pair inequality from paths of length one or two, hence also their shortest-path closure. It fails the TLP test on $(3,1,3,0)$.

**Proof.** Use the reference cutting only $4\to1$. The given order cuts $1\to2$ and $1\to3$, with potential $p=(1,0,1,1,1)$ relative to this reference. Two seed orders supply the following witnesses. Apply the indicated word to $B$ and take that acyclic matrix with principal coefficients as initial seed. The middle column gives a topological order there. Follow the word backwards to obtain the c-vector matrix in the third column, with row and column labels in numerical order.

| Word | Topological order | Matrix of c-vectors at $B$ | Potential |
|---|---|---|---|
| $(1,2)$ | $(0,3,1,2,4)$ | $\begin{pmatrix}1&0&0&0&0\\0&-1&0&0&2\\0&0&-1&0&1\\0&0&0&1&0\\0&0&0&0&1\end{pmatrix}$ | $(1,0,0,1,1)$ |
| $(0,3,1,2,4)$ | $(0,1,2,3,4)$ | $\begin{pmatrix}-1&0&0&0&0\\0&0&0&-1&0\\0&1&-1&-1&0\\0&1&0&-1&0\\0&0&0&0&-1\end{pmatrix}$ | $(0,0,0,0,0)$ |

The table follows by the c-vector update and Gram formula. The first seed cuts $1\to3$ and $2\to4$, and the second gives the reference itself. Both are TLP by propagation. On any pair excluding 1 the required difference equals that of the second seed. On any pair including 1 and excluding 2 it equals that of the first seed. This proves all the required bounds except for $\{1,2\}$.

Freeze 1 and 2. Modulo two, the only edge within the remaining set is $0,4$. Row 1 on this set is supported on 3 modulo two, and row 2 has support contained in $\{0,4\}$ modulo two. These properties persist since a correction modulo two can be odd only along two odd edges. Thus the correction to $b_{12}$ is always even, and the direct edge persists. Its unit interval on $p_1-p_2$ remains constant. Indeed when its direction changes, the triangle winding and the shortcut formula replace its degree $d$ by $1-d$. Each two-path between the pair gives an interval containing this edge interval by the triangle winding. So the given potential passes all tests for this pair as well.

The requested letters $(3,1,3,0)$ force signs $(+,-,-,+)$ in succession. In order, the cut sets after those letters are

$$
 \{1\to2,3\to0\},\quad
 \{3\to0,3\to2\},\quad
 \{1\to0,4\to2\},\quad
 \{1\to3,1\to4,4\to2\}.
$$

The last two cuts through 4 preclude linear properness there. $\square$

## A bounded table for the set of lifts of a prefix

Work on a connected component of size $n$, with a starting order in the totally proper cyclic class. After a prefix keep **all** lifts performing the requested proper moves, allowing linear properness to fail at other vertices. The following update computes their exact endpoint classes. It uses $O(n^2)$ operations per letter, in addition to the matrix mutation, and $O(n^2\log(n+1))$ bits for the order data independent of the length of the prefix. [Implementation](checks/p10_projection.py)

Use the degree convention of the difference-inequality section. For a nonempty set of lifts store reference degrees $g$ of one reachable order, and the exact upper bounds $D_{ij}$ on $p_i-p_j$ in this gauge. The reachable classes are precisely the integral potentials satisfying these bounds, modulo translations. Start with the given degrees and $D=0$.

For mutation at $k$, write $J$ for its closed neighborhood and set

$$
 l_k=0,\qquad l_i=g_{ik}\ (i\to k),\qquad l_i=-g_{ki}\ (k\to i).
$$

Introduce the new height $y$ at $k$. In the formal plus gauge the constraints for this step are exactly

$$ p_i-y\le l_i,\qquad y-p_i\le1-l_i\quad(i\in J). $$

Indeed the two constraints at $k$ allow $s=y-p_k\in\{0,1\}$. The others say exactly that each reversed incidence has degree zero or one. This makes the sign legal, so the other degrees are automatically valid by proper mutation. The shortcut rule supplies the new formal degrees.

Put

$$ A_i=\min_{j\in J}(D_{ij}+l_j),\qquad H_i=\min_{j\in J}(1-l_j+D_{ji}). $$

The step stalls for every lift exactly when $A_j+1-l_j<0$ for some $j\in J$. Otherwise drop the old coordinate $k$ and put

$$
 D'_{ik}=A_i,\quad D'_{ki}=H_i\quad(i\ne k),\qquad D'_{kk}=0,\qquad
 D'_{ij}=\min(D_{ij},A_i+H_j)\quad (i,j\ne k).
$$

To prove the formulas use the complete directed graph with arc lengths $D_{ij}$ and append the single vertex $y$ with the displayed constraints. The old distances are exact and satisfy the triangle inequalities. A simple negative cycle must visit $y$, so the test enumerates its possible costs minimized over the old portion. In the feasible case shortest paths can be chosen simple. Paths to or from $y$ give $A_i,H_i$. A path between old vertices may visit $y$ once, giving the displayed minimum. Projection onto the new coordinates preserves exactly these constraints by the shortest-path extension proof above. The bounds are attained since for each $j$ the column $(D'_{ij})_i$ satisfies the constraints and has entry zero at $j$.

There is an equivalent description of stalling. Just before the request, some $a\to k\to b$ has **both arrows cut in every reachable class**. Indeed at an old feasible point the quantities $p_i-l_i$ equal $p_k-d_{ik}$ on incoming incidences, $p_k+d_{ki}$ on outgoing incidences and $p_k$ at $k$. A negative cycle gives a fixed pair $j,i$ with $D_{ji}+l_i+1-l_j<0$, hence $(p_i-l_i)-(p_j-l_j)\ge2$ at every such point. This forces the two cuts $j\to k$ and $k\to i$. The converse follows from the two sign conditions.

For normalization choose the least label $r$ and use $q_i=D'_{ir}$ as the new reference potential. Add $q_j-q_i$ to each new formal degree on $i\to j$ and to each entry $D'_{ij}$. The reference is reachable. The normalized table has nonnegative entries since it admits zero. On each edge the difference between two reachable degrees has absolute value at most one. Summing along a shortest undirected path bounds every normalized entry by $n-1$. The normalization is canonical since $q$ simultaneously maximizes every height after fixing height zero at $r$. Hence two prefixes yielding the same labelled matrix and this same table and reference have identical sets of possible continuations. The formulas use minima of $O(n)$ integers for each of the $2n$ values $A_i,H_i$ and constant work per remaining entry.

To test the endpoint, for each $i\to k\to j$ impose $p_j-p_i\le1-g_{ik}-g_{kj}$ on the current table. Feasibility is equivalent to a linearly proper endpoint by L2. This endpoint check takes $O(n^3)$ integer operations. It is applied to a copy of the table so a later request can still use any lift of the prefix. $\square$

## Comparing the two routes through a weight-one pentagon

Let $a\to b$ have weight one. Fix a starting order with the totally proper windings. Consider the two routes $(a,b)$ and $(b,a,b)$, with a final exchange of $a,b$ on the latter. A lift here requires the indicated moves to be proper. We retain all endpoint orders for use in continuations.

Use the slot notation of the width lemma. The initial position has slots $0,1$, and moving one position forwards replaces slots $s,s+1$ by $s+1,s+2$ by mutating the first center. Moving backwards mutates the second. Use formal plus forwards and formal minus backwards, with central reference degree zero. Fix the starting potentials, including all exterior potentials. Write $h_s$ for the potential on slot $s$. The two-letter route ends at slots $2,3$ and the three-letter route at slots $-3,-2$. For the latter report the endpoint as $(h_2,h_3)=(1+h_{-3},1+h_{-2})$.

**Proposition.** Suppose each route has at least one lift. Let $M,N$ be the sets of endpoint height pairs for the two-letter and three-letter routes respectively. Then

$$
 \varnothing\ne M\cap N
 =\{(h_2,h_3)\in M:h_3\le h_0+1\}
 =\{(h_2,h_3)\in N:h_2\ge h_1\}.
$$

Reporting equal pairs gives equal labelled endpoint classes. In particular, for a connected component with an exterior vertex this determines the entire intersection of the two sets of endpoint classes.

**Proof.** For an exterior vertex $u$, the cost $L_s(u)$ in the width lemma gives the interval

$$ I_s(u)=[p_u-L_s(u),p_u-L_s(u)+1] $$

on $h_s$ whenever the relevant incidence exists. Indeed the cost is $g_{uv}$ for $u\to v$ and $1-g_{vu}$ for $v\to u$, where $v$ occupies that slot. Ignore identically zero rows. By the period-five calculation the exterior incidences repeat after five slots, and $I_{s+5}(u)=I_s(u)+1$. For each row, the two interval endpoints increase weakly with the slot, increasing by one across each mark. A slot missing both incidences occurs only at an integral mark.

The exterior-exterior entries also repeat, by the determinant invariant in the two-index proof. Their formal degrees agree on returning after five steps. To see this, the degree drift is a potential supported on the two centers, by the same argument as for the labelled period ten. Indeed take arbitrarily many five-step periods in exchanged names with lifts from an initial TLP class. Any nonzero drift between exterior vertices of a component would make the sum along a fixed path unbounded. Thus equal reported pairs give equal endpoint degrees on all arrows. If an exterior vertex in the component meets the centers then its incidence and the central incidence determine both reported heights. Such an exterior incidence always exists when the connected component has more than two vertices.

At any position $s$ the central constraint is $0\le h_{s+1}-h_s\le1$. Across a step we also require $0\le h_{s+2}-h_s\le1$. The two-letter route therefore requires

$$ h_0\le h_1\le h_2\le h_3,\qquad h_2\le h_0+1,\quad h_3\le h_1+1. $$

For the three-letter route translate all the slots by five and put $h_5=h_0+1$, $h_6=h_1+1$. It requires

$$ h_2\le h_3\le h_4\le h_5\le h_6,\qquad
 h_4\le h_2+1,\quad h_5\le h_3+1,\quad h_6\le h_4+1. $$

In both displays impose the intervals for the incidences actually visited. All exterior-exterior comparisons are fixed along each route and valid by existence of a lift there. Hence the displayed conditions and intervals are sufficient by the difference-inequality proof.

Take a pair in $N$ with $h_2\ge h_1$. All central conditions for $M$ follow. Slot 1 already has the required values since $M$ is nonempty. At slot 2 we need its second-center incidences as well as its first-center ones. A row missing the latter but having the former has $x_2=0$, $x_0\ne0$ in the recurrence of the width lemma. Thus $x_0=x_1>0$, and $I_1=I_2=I_3$ for this row. Slot 1 has an incidence as first center in position 1, so existence of a lift in $M$ gives $h_1\in I_1$. Slot 3 has an incidence as second center in position 2, giving $h_3\in I_3$ from the chosen lift in $N$. Since $h_1\le h_2\le h_3$ the extra bound holds. This proves membership in $M$.

Conversely take a pair in $M$ with $h_3\le h_0+1=h_5$. Slot 5 has all required values since $N$ is nonempty. A row at slot 3 having only its first-center incidence satisfies $x_1=0$, $x_3\ne0$, so $x_2=x_3>0$ and $I_2=I_3=I_5$. Slots 2 and 5 both occur as first centers. The extra bound follows from $h_2\le h_3\le h_5$.

It remains to choose $h_4\in[h_3,h_5]$. This interval already ensures $h_4\le h_2+1$ and $h_6\le h_4+1$. Every required $I_4(u)$ intersects it by monotonicity using slots 3 and 5. If slot 3 is absent for that row then $I_4=I_5$, and if slot 5 is absent then $I_4=I_3$. The required intervals for slot 4 have common intersection by existence of a lift on the three-letter route. Thus they together with $[h_3,h_5]$ have an integral common point, proving membership in $N$.

Finally, if some pair in $M$ misses the bound $h_3\le h_0+1$, then $h_1=h_2=h_0+1$ and $h_3=h_0+2$. Any lift in $N$ has $h_3\le h_0+1$. Therefore the endpoint incidence intervals on slot 3 at position 2 contain $h_0+1$. Lowering the former $h_3$ by one keeps the pair in $M$ and puts it in the intersection. This proves nonemptiness. $\square$

The height pairs can also be read directly from the mutation signs. Put $s_i=0$ for plus and $s_i=1$ for minus at the $i$-th letter of the chosen route. The short route gives $(h_0+s_1,h_1+s_2)$. Each step backwards with formal minus adds $s_i-1$ to the replaced height, so the long route gives $(h_1-1+s_1+s_3,h_0+s_2)$ after the period shift. Thus a short lift has an endpoint outside the intersection precisely when $a\to b$ is initially cut and the second sign is minus. A long lift has an endpoint outside the intersection precisely when its first and third signs are both plus. These statements concern height pairs, hence also endpoint classes if there is an exterior vertex in the component.

### Placing a sink last

**Lemma.** For any sink $b$ of a mutation-acyclic matrix there is a TLP seed order placing $b$ last.

**Proof.** Use a word $W$ from an acyclic initial quiver to the given matrix. Write $E$ for the initial Euler matrix, $C$ for the c-matrix and $G=C^T E C$ for its Gram matrix. We use the noncrossing order and its sign rules as in the acyclic proposition above. All columns are primitive since the signed updates are unimodular. Throughout this proof labels are retained when reordering.

We give the change of initial seed explicitly. The calculation parallels the frame reflection in [the proof of P9](P9-PROOF.md). Reverse an initial sink $k$, then follow the letter $k$ and the old word, giving the same final exchange matrix. Set $e=e_k$ and $s x=x-(e^T(E+E^T)x)e$. The new initial Euler matrix is $E'=s^TEs$ by multiplication, with $s^2=I$. The new c-matrix at each corresponding prefix is $sC$ except when some $c_i=-e$. In this exceptional case it is $C$ with just that column replaced by $e$.

To check the exception, when $c_i=-e$, every other column has $k$-coordinate zero. For a column $j$ before $i$ this follows from $0=G_{ij}=-(c_j)_k$. Later columns are negative and $G_{ij}=-(c_j)_k\le0$, giving the same conclusion. In particular $i$ can be placed last. In exchange entries at the current seed, writing $a_j$ for the sum of the other coordinates of $c_j$ weighted by their initial incidences with $k$, we have $b_{ij}=a_j$ in this case and $b_{ij}=-a_j$ when $c_i=e$. This follows from $B=G^T-G$.

Induct on the old word to verify the change formula. At the empty prefix, mutation of the new initial source $k$ gives $sI$. In an ordinary step at $l$ with $c_l\ne e$, the two signs agree since $s$ changes only coordinate $k$ and both columns have one sign. Thus the two updates intertwine by $s$. A new column $-e$ at $j\ne l$ could arise only by adding a positive multiple of $c_l$ to $c_j$. The exceptional observation after this step gives $(c_l)_k=0$. Sign coherence of the old $c_j$ then forces $c_l$ positive. Thus $b_{lj}>0$ before the step, giving $j\to l$ afterwards, impossible since the new $j$ can be placed last and both new columns are negative.

If $c_l=e$, the old update at $l$ creates the exception. For $j\ne l$ the zero-coordinate observation gives $(c_j)_k=-[b_{lj}]_+$. Hence $(s c_j)_k=-(c_j)_k+a_j=[-b_{lj}]_+$. The update at the new column $-e$ subtracts exactly this from the $k$-coordinate. Thus the two updated matrices agree except for opposite signs at $l$, as claimed. The reverse transition follows by involutivity. Finally, while $c_i=-e$, a step at $l\ne i$ keeps that column fixed in both updates. Indeed $b_{li}=-a_l$ has sign opposite to $c_l$ or is zero. The other columns keep coordinate $k$ zero. This completes the induction.

Let $d=E^{-T}C^{-T}e_b$ and $f=E^{-1}C^{-T}e_b$ be the right and left Euler duals. Whenever $c_b$ is positive, both $d$ and $f$ are nonzero and nonnegative. For $f=C G^{-1}e_b$, this follows by back substitution on the positive block, whose strict upper triangle is nonpositive. For $d=C G^{-T}e_b$, forward substitution starts at $b$ with coefficient one. The later positive columns have coefficient zero since $G_{bj}\ge0$ by the sink property and $G_{bj}\le0$ within the same sign. The later negative columns have nonpositive coefficients, inductively using $G_{bj}\ge0$ and the nonpositive off-diagonal entries within the negative block. This proves the assertion.

Reverse the initial sinks in reverse topological order, re-rooting the word as above. While $c_b$ is positive, the vector $d$ changes to $s d$. This follows immediately in the ordinary case. In the exceptional case $i\ne b$, the row $e_b^T C^{-1}$ vanishes in coordinate $k$ since $c_i=-e_k$. Changing the sign of column $i$ preserves that row, which is also fixed by right multiplication by $s$. Thus $E'=s^TEs$ gives the same transformation of $d$.

One full round acts by $-E^{-1}E^T$ in the original topological numbering. Indeed each reflection changes only its own coordinate. In reverse order the coordinates already updated give the strictly upper triangular terms of $E$ and the others give the strictly lower triangular terms of $E^T$, so input $x$ and output $y$ satisfy $Ey=-E^Tx$. If $c_b$ stayed positive, the final right dual would therefore be $-f$, contradicting nonnegativity. At a stage with $c_b$ negative every incoming arrow at $b$ is forward by the sign rules. Move $b$ to the end by wiggles and apply seed propagation. $\square$

### Common continuations

**Theorem.** Fix any suffix in the matched labels, requiring linear properness at its end. If each pentagon route admits the suffix starting at the given order, the two routes have a common endpoint from which one and the same lift realizes the suffix.

**Proof.** Translate to $h_0=0$. Take successful pairs on the two routes. If either pair belongs to the intersection, use that pair. Otherwise the short pair is $(1,2)$ and $h_1=1$. The long pair has $h_2<1$, so it is $(0,0)$ or $(0,1)$ by the sign formulas and the central comparison. The pair $(1,1)$ belongs to the intersection by the lowering argument. The difference-inequality description for the suffix gives upper bounds on pairwise differences among the exterior potentials and the two heights $h_2,h_3$. The pair $(1,1)$ satisfies the bounds involving exterior potentials since each coordinate lies between the two successful values and the exterior potentials agree. It suffices to witness central difference zero, allowing arbitrary exterior potentials for that witness. A long pair $(0,0)$ already does so.

Suppose the long pair is $(0,1)$. In the matched matrix the central arrow is $a\to b$, cut at both successful pairs. We claim $b$ is a sink. If $b\to u$ for an exterior $u$, this arrow must be cut at $(0,1)$, since increasing the two heights by one lowers its degree by one. Hence $a,u$ are nonadjacent, as the triangle winding excludes two successive cuts. Just before the final mutation of the short route, the vertices form a directed triangle $u\to b\to a\to u$. This follows by undoing $b$ on the path $a\to b\to u$. Both short moves used minus. The first move reverses the initial cut $a\to b$ to a forward arrow and puts every new outgoing arrow of $a$ forward. The second requires every incoming arrow of $b$ forward. All three arrows in the intermediate triangle would therefore be forward, a contradiction.

By the lemma, the matched matrix has a TLP order with $b$ last. This order admits the chosen suffix and witnesses central difference zero. Thus $(1,1)$ satisfies the remaining bounds, as required. $\square$

For the preceding five-vertex example with cuts $1\to2,1\to3$, take $a=1,b=3$. Use $h_0=0,h_1=1$ and all exterior potentials zero. The short route gives $(1,1)$ and $(1,2)$. The long route gives only $(1,1)$. This follows from the two displays and the exterior intervals. Exchanging the centers on the long route matches the matrices, while the excluded pair $(1,2)$ is the lift on the short route that can continue at 0 to a linearly proper endpoint.

### A prefix can require different lifts for the two routes

**Proposition.** A single optional letter before the pentagon suffices to give a counterexample to the common-continuation statement with an arbitrary set of prefix lifts.

**Proof.** Start in order $(2,0,4,1,3)$ on

$$ B=\begin{pmatrix}
0&5&-3&3&1\\
-5&0&2&0&-2\\
3&-2&0&-1&1\\
-3&0&1&0&0\\
-1&2&-1&0&0
\end{pmatrix}. $$

The word $(4,3,2,3,4,3,2,3,1,3)$ gives the acyclic arrows $01,02,04,14,23,34$ of weights $1,1,1,2,1,1$ respectively, writing $ij$ for $i\to j$. The starting cuts $12,32$ give the prescribed windings. Indeed the chordless cycles are the triangles on $012,014,023,024,124$. The cuts also give linear properness.

Take prefix $(4)$ and then the pentagon on $a=3,b=2$. The matrix after the prefix has arrows $01,03,14,20,32,40,42$ of weights $7,3,2,3,1,1,1$. Write $M$ for $(3,2)$ and $N$ for $(2,3,2)$ followed by exchanging 2 and 3. The matched matrix has arrows $01,14,24,30,32,40,43$ of weights $7,2,1,3,1,1,1$. Use suffix $(4,1)$. The complete sets of reachable cut sets at the matched matrix are given below. Each entry in bold admits the suffix with a linearly proper endpoint.

| Prefix sign | After prefix | After $M$ | After $N$ |
|---|---|---|---|
| Plus | $\{32,40,42\}$ | $\{40,43\}$ | $\{40,43\}$, $\{24,30,40\}$, **$\{30,32,40\}$** |
| Minus | $\{14,32\}$ | $\{14,24\}$, **$\{14,32\}$** | $\{14,24\}$ |

These entries follow by the degree update. For additional detail, after the first step of $M$ the two rows have $\{40,42\}$ and $\{14\}$ respectively. The first two steps of $N$ give $\{40\}$ then $\{40\}$ or $\{32,40\}$ in the plus row, and $\{14,24\}$ then $\{14,24\}$ or $\{14,24,32\}$ in the minus row, before the final move and exchange.

At the matched matrix either $\{40,43\}$ or $\{14,24\}$ gives just $\{03,20,43\}$ after the suffix, with consecutive cuts at 0. The set $\{24,30,40\}$ stalls at 4. From $\{30,32,40\}$ one can finish with $\{20,31\}$ and from $\{14,32\}$ with $\{03,42,43\}$. Thus the two words each succeed. The successful short route requires the minus prefix and the successful long route requires the plus prefix. Every endpoint class common to the two routes fails on the suffix. $\square$

## All ranks of type A

**Theorem.** For any quiver mutation equivalent to a unit path, the following pairwise test decides TLP. A passing order has an online strategy giving a linearly proper class after every prefix. A failure on $n\ge2$ vertices has a witnessing word of length at most $3(n-2)$, allowing the empty word. The test takes $O(n^3)$ elementary operations on $O(\log(n+1))$-bit integers, including reconstruction from the labelled matrix. [Implementation](checks/p10_polygon.py)

### Diagonals and reference degrees

Use a convex $N$-gon, $N=n+3$, numbered $0,\ldots,N-1$ in boundary order. The labels of the quiver are the diagonals of a triangulation. Write $ab$ for the diagonal or side $(a,b)$ with $a<b$. Each triangular face $a<b<c$ gives the cycle

$$ab\to ac\to bc\to ab,$$

restricted to the sides that are diagonals. Use reference degree $g=0$ on the first two arrows and $1$ on the last when present. This is the cut assignment of lexicographic order on the pairs. The dual graph with triangles as nodes and diagonals as links is a tree, by splitting along a diagonal and inducting. The support graph on the labels is its line graph. Each simple cycle there lies among links incident to a single tree node. Indeed a tree link joining two distinct branching parts separates their remaining links in the line graph. Equivalently, the line graph is a union of the cliques at the tree nodes glued at single vertices along the tree. Thus all chordless cycles are the displayed triangles. Their degrees sum to one as required, so $g$ belongs to the totally proper cyclic class by the cyclic-class lemma and equality of windings.

Here are direct verifications of the polygon model. A quadrilateral $a<b<c<d$ has old diagonal $x=ac$ and replacement $y=bd$. The four faces before and after the exchange give

$$
\begin{array}{ll}
 ab\to x\to bc\to ab, & x\to ad\to cd\to x,\\
 ab\to ad\to y\to ab, & bc\to y\to cd\to bc.
\end{array}
$$

The upper line changes to the lower by mutation at $x$, keeping its label for $y$. Paths through $x$ cancel $bc\to ab$ and $ad\to cd$ and give $ab\to ad$ and $cd\to bc$. Boundary sides may simply be deleted in this calculation. Formal plus takes the reference degrees on the upper line to those on the lower line. In reverse, formal minus restores them.

A fan based at vertex 0 gives a directed unit path. Any triangulation is connected to that fan by flips. More generally any prescribed diagonal can be inserted by repeatedly flipping the first diagonal it crosses starting from one of its ends. The replacement is incident to that end, so the crossing count decreases by one. This preserves every specified diagonal already present which the desired one avoids. Insert the fan diagonals in turn. All orientations of a unit path are also in this mutation class. Indeed a flip at a leaf reverses that edge, and an internal sink or source reversal exchanges two consecutive different edge directions read along the path. Move the leftmost edge pointing the wrong way to the left end by these exchanges and reverse it there. This reduces their number by one. These arguments establish both directions of the identification with type A.

### The test

Solve on the arrows for integral heights $p$ of the initial diagonals,

$$ d(e\to f)=g(e\to f)+p(f)-p(e), $$

where $d$ records the given order. Reject if inconsistent. Integration along a spanning tree suffices, followed by checking the remaining arrows. By the winding argument, consistency is necessary for TLP. A failed winding here means a directed triangle has two cuts, so the empty word witnesses failure.

On pairs of integers $a<b<a+N$ let

$$ T(a,b)=(b,a+N). $$

Order pairs coordinatewise, writing $\le$ for that partial order. Extend the initial heights to the lifts of the initial diagonals by $p(T^r e)=p(e)+r$ for every integer $r$. The test is that this function be weakly increasing. Explicitly, for every ordered pair $e,f$ of initial diagonals in their numbered representatives, put

$$ m(e,f)=\min\{r\in\mathbb Z:e\le T^r f\}. $$

Require $p(e)-p(f)\le m(e,f)$. Indeed $T$ is an order automorphism, and the iterates of each pair increase in both coordinates. Only $r=0,1,2$ need be tried, since the first coordinate of $T^{-1}f$ is negative and both coordinates of $T^2 f$ are at least $N$.

### Necessity

Under an actual proper move from $ac$ to $bd$, the height of the new diagonal equals the old height plus $s$ for $s=0$ at plus and $s=1$ at minus. All other heights remain the same. This is the degree calculation for a mutation with formal plus. In reverse the height increment is $s-1$, since the reverse reference uses formal minus. Thus along **any** lift, preserving two diagonals keeps their heights fixed in this gauge.

For three polygon vertices $a<b<c$ the lifted sides satisfy

$$ ab\le ac\le bc\le T(ab). $$

For any two of them which are diagonals of one face, the pairwise test in both directions is exactly that the degree of their arrow lie in $\{0,1\}$. Two initial diagonals with a common end can be made incident to one face by inserting the third side, so their test is necessary.

For four distinct ends there are two cases, since the initial diagonals do not cross. Keep the two given diagonals and insert the other sides needed to exhibit faces $abc,acd$ with $a<b<c<d$. At most three new diagonals are needed. Write $z=ac$.

* For $e=ab,f=cd$, the arrows $e\to z$ and $f\to z$ have reference degrees $0,1$. Their actual degrees must be zero or one. Hence $p(e)\le p(z)\le p(e)+1$ and $p(z)\le p(f)\le p(z)+1$. This gives $0\le p(f)-p(e)\le2$, exactly the two bounds since $e\le f$, $f\nleq T e$, $f\le T^2e$.
* For $e=ad,f=bc$, both $z\to e$ and $z\to f$ have reference degree zero. Thus $|p(e)-p(f)|\le1$, exactly the bounds since $e,f$ are incomparable and each is below $T$ applied to the other.

Each insertion costs at most $n-2$ flips because the two fixed diagonals are never crossed. Thus a violation gives the asserted short witnessing word, regardless of sign choices. A single diagonal satisfies the test automatically.

### Sufficiency

Extend $p$ simultaneously to every lifted polygon diagonal $y$ by

$$ \widehat p(y)=\max\{p(x):x\le y,\ x\text{ a lift of an initial diagonal}\}. $$

For each initial diagonal the admissible powers of $T$ are a nonempty integer ray bounded above, so the maximum exists. On the initial lifts it equals $p$ by monotonicity. It is weakly increasing everywhere and satisfies $\widehat p(Ty)=\widehat p(y)+1$ by applying $T$ to the entire defining set.

On any triangulation the face inequalities above show that $g+\Delta\widehat p$ takes only values zero and one on the arrows. The winding argument gives an order with those degrees. On the displayed quadrilateral,

$$ ac\le bd\le T(ac). $$

Set $s=\widehat p(bd)-\widehat p(ac)$ for the forward flip and $s=1+\widehat p(ac)-\widehat p(bd)$ for the reverse. Each value belongs to $\{0,1\}$. The reference update and the value of $s$ give exactly the prescribed new degrees. In particular the two bounds on each reversed arrow hold, which is equivalent to legality of the chosen sign by the difference-inequality proof. Every diagonal admits such a flip at every triangulation. Hence the orders are linearly proper at every step, including the initial and terminal steps. The same extension works for all words. $\square$

The matrix of bounds $m$ is tight even after intersecting over all words. Transitivity of the coordinate order gives $m(e,f)\le m(e,z)+m(z,f)$. Thus each column $p(e)=m(e,f)$ passes all the bounds and attains equality against $f$. Its edge degrees are zero or one by the face comparison, hence it determines a class by the winding argument.

### Reconstruction and complexity

The support triangles give all triangular faces having three labelled sides. A triple of pairwise intersecting links in a tree meets at one node, which proves this recovery rule. An edge of the support outside these triples gives a face with two labels and one boundary side. For each diagonal label supply enough faces with that single label to bring its incidence count to two. Use the cyclic order of sides opposite to the arrow cycle on each face, filling a missing side in the unique position consistent with an arrow. The dual tree now specifies the gluing, with opposite directions on each glued side. Starting at any face, attaching each child replaces one boundary side by two. This produces a triangulated polygon with all vertices on its boundary. Equivalently, walk around the exterior in the resulting cyclic order and number its sides consecutively. Each child subtree contributes an interval of sides, whose endpoints are the endpoints of its attaching diagonal.

One can recognize the family during reconstruction by checking unit weights, directed support triangles, uniqueness of their arrows, exactly two faces per label after completion, and a tree as dual graph. These conditions suffice by the same gluing construction. Enumerating triples takes $O(n^3)$ operations. The gluing, integration and pair tests together take $O(n^2)$ operations. Fixing the first height at zero bounds all computed heights by $n-1$ in absolute value on a spanning tree. Disconnected unions of type A components can be treated componentwise.

## A common lift at an acyclic endpoint

**Proposition.** Suppose a prefix from a given order in the totally proper cyclic class has a nonempty set of lifts and ends at an acyclic matrix $A$. On each connected component use zero reference degrees at $A$. Write $D$ for the tight table of all prefix lifts in this gauge. The following are equivalent.

1. Every continuation admits some lift of the whole word ending in a linearly proper class.
2. $D_{ij}\ge -1$ for all pairs within components.
3. Some single prefix lift reaches a TLP order at $A$.

When (2) fails in a component of size $n$, a continuation of length at most $2(n-2)$ stalls all lifts. The same equivalences and length bound apply to the projected set of orders on any **connected** induced acyclic subquiver, testing legality and endpoint properness within the restriction.

**Proof.** Mutation preserves the component partition since it creates edges only inside components and is reversible. Thus lift sets factor over the components of the full quiver. For the restriction, project the prefix constraints to the specified vertices by taking their subtable, using shortest-path extension. The reference degrees there can be made zero because the signed sums on cycles of the acyclic restriction vanish. We can now work on one connected quiver in either version.

If $D_{ij}<-1$, every lift has $p_j-p_i\ge2$. Keep $i,j$ and take a shortest undirected path between them. It is induced. If a directed two-step portion exists, mutate its middle vertex and discard that vertex. This gives an induced path shorter by one, with the new shortcut degree the sum of the two old degrees. If no such portion exists, reverse an internal sink or source on the path first. On a path of length two this makes the two arrows still both incoming or both outgoing, but on any such two-edge path the absolute endpoint height difference is already at most one. On a longer alternating path the reversal creates a directed two-step portion at an adjacent internal vertex. A reversal preserves the signed degree sum along the whole path because both incident degrees change by the same rule $d\mapsto s-d$ or $d\mapsto1-s-d$. All these claims apply to every surviving lift by restriction, and the choices of letters use only the matrix. Thus the signed sum remains at least two until it contradicts the degree bound on a single edge or the bound on a two-edge path through a sink or source. This proves (1) implies (2) with the length estimate.

If (2) holds, add arcs of cost one in both directions between every two vertices of the component to impose spread at most one. Any cycle using new arcs consists of new arcs separated by old walks, possibly empty. Each old portion costs at least $-1$ by (2), so the cycle costs at least zero. The old system is feasible and the enlarged one therefore has an integral solution. It extends to a prefix lift whose heights on this component become binary after translation. The acyclic characterization gives (3). Conversely that lift has a strategy for every continuation. This gives (1). $\square$

## All ranks of type D

**Theorem.** For $n\ge4$, let the input be mutation equivalent to an orientation of the unit tree $D_n$ (a path with two extra leaves attached at one end). The following algorithm decides TLP in polynomial time. A passing order admits an online strategy. [Implementation](checks/p10_punctured.py)

### Model and degrees

Use the periodic numbering of a punctured polygon with $n$ boundary vertices. A peripheral arc $ab$ cuts off the interval polygon on $a,a+1,\ldots,b$, with $2\le b-a<n$. A radius $r_a$ has either of two tags. Use the following coordinates and period.

$$ ab=(a,b),\qquad r_a=(a,a+n),\qquad T(i,j)=(i+n,j+n). $$

The period preserves tags. Its orbits are the arc labels before labelling by input vertices. Take the coordinatewise order with distinct tags at identical coordinates incomparable. For each label choose the representative whose first coordinate lies in $[0,n-1]$. The two forms of a triangulation are as follows.

* With at least two distinct spokes, choose the vertices carrying them, all with the same tag. Between each two successive spokes $r_a,r_b$ in boundary order take $a<b<a+n$. Triangulate the interval polygon from $a$ to $b$, including its base $ab$ when $b-a>1$. Use the ordinary triangular faces of type A and one extra face $ab\to r_a\to r_b\to ab$, dropping any boundary side. With two spokes the two opposite arrows between them cancel.
* With a folded pair, take both tags at $a$. Triangulate the interval polygon from $a$ to $a+n$. Use the ordinary faces with the two radii in place of its base, so each arrow incident to the base occurs once for each radius. The other arrows occur once each.

There are $n$ labels in either case. On each face with cycle $x\to y\to z\to x$ listed as above or in the type A convention, the lifts satisfy

$$ x\le y\le z\le Tx. $$

Use heights $p(Tu)=p(u)+1$. The three arrow degrees in the displayed cycle are

$$ p(y)-p(x),\quad p(z)-p(y),\quad 1+p(x)-p(z). \tag{D1} $$

For a folded pair use either tag separately in this rule. For the numbered representatives define

$$ m(u,v)=\min\{s\in\mathbb Z:u\le T^s v\}. $$

Only $0,1,2$ need be tried. On every arrow $u\to v$, (D1) equals $m(u,v)+p(v)-p(u)$ in numbered representatives. Indeed, on the displayed lifts the first two costs are zero and the third one, since the sides are distinct and $x\le y\le z\le Tx$. Applying a separate translation to each side adjusts the costs by exactly the required height differences. The all-zero heights on the numbered representatives extend monotonically by the period rule, since they give the floor of the first coordinate divided by $n$.

### Flips

We check exchange matrices and degrees together. We allow arbitrary integer heights in the formal calculations. On reversing a flip, use the complementary sign, so the original height is restored.

1. Inside an interval polygon the quadrilateral calculation of type A applies. If the quadrilateral contains the folded base, each of its two copies receives the same incidence update with its own height. Both copies are on the same side of the mutating vertex, so no shortcut between them occurs. For $ac\mapsto bd$ in $a<b<c<d$ the height rule is $p(bd)=p(ac)+s$, where $s=0$ for plus and $1$ for minus. The reverse adds $s-1$.
2. For three consecutive distinct spokes $r_a,r_b,r_c$ with $a<b<c<a+n$, the flip at $r_b$ replaces it by $ac$. This is the reverse quadrilateral calculation with $d$ the puncture, writing $id=r_i$. Equally, flipping a sector base $ac$ introduces the spoke $r_b$ where $abc$ is the interval face on the base. In this case $ac\le r_b\le T(ac)$. With exactly three spokes, deleting the middle spoke cancels the two opposite arrows between the other two. Inserting it back creates the arrow $r_c\to r_{a+n}$ by the shortcut $r_c\to ac\to r_a$, of degree $1+p(r_a)-p(r_c)$ as required. The same computation covers a sector of boundary length one on the far side of the quadrilateral.
3. With just two spokes $y=r_a,x=r_b$ for $a<b<a+n$, put $A=ab$, $B=b(a+n)$. The local arrows after cancellation are

   $$ A\to y\to B\to x\to A. $$

   Omit any boundary side. The flip at $x$ gives the other tag $z$ at $a$, and the local arrows become $A\to y\to B$, $A\to z\to B$ and $B\to A$, exactly the folded face. The degrees on the four old arrows in order are $p(y)-p(A),p(B)-p(y),p(x)-p(B),1+p(A)-p(x)$. Thus $p(z)=p(x)+s-1$ gives both new incidences and the shortcut degree $1+p(A)-p(B)$. We have $x\le Tz\le Tx$. Conversely flipping either tag in the folded pair gives a spoke at the third vertex $b$ of the base face with the tag of the retained radius. The reverse height rule adds $s$.

These cases cover every label. They also show that both orientations of each flip preserve the heights of the other labels under every actual proper lift. Every case admits a choice of sign if the two old and new arc heights come from a monotone function with the period rule. Indeed the two exchanged lifts in the forward quadrilateral calculation satisfy $x\le y\le Tx$, and in case 3 we use $Tz$ for the new lift. Thus the increment specifying $s$ lies in $\{0,1\}$. All new incidences have degrees in $\{0,1\}$ by (D1), so the reversed incidence test proves legality whenever the old order has the totally proper windings.

Every triangulation can be brought to a folded pair by deleting spokes, keeping any specified spoke. Interval flips can then make the remaining triangulation a fan at the starting vertex of the interval. This gives a path of $n-2$ peripheral arcs with two leaves attached at the last arc, an orientation of $D_n$. Orientations of a tree are connected by sink and source reversals. Remove a leaf inductively, flipping it as needed before a reversal at its neighbor, then set its own edge at the end. This proves the polygon model in both directions. It also verifies that the degrees given by zero numbered heights are in the totally proper cyclic class. Start on the folded fan, where every cut assignment on the tree gives that cyclic class by the winding criterion. Use the globally monotone floor function and reverse the indicated flips. At each step the degree and flip calculations give an actual proper lift, hence the totally proper windings persist.

### Test and sufficiency

Solve $d(u\to v)=m(u,v)+p(v)-p(u)$ on all arrows. Inconsistency excludes TLP by the cyclic-class lemma. Test

$$ p(u)-p(v)\le m(u,v) \quad\text{for all ordered pairs of labels}. \tag{D2} $$

This is precisely monotonicity on all translates of the initial arcs. As in type A, extend by taking the maximum height of an initial lift below the point in question. The same existence and period arguments apply, including at the two copies of identical coordinates. The flip calculations now give a proper move at every requested label and a linearly proper class at every step. This proves sufficiency. The columns of $m$ again attain every bound by the triangle inequalities for $m$.

### Necessity

Track two fixed labels. Their heights on fixed lifts are constant through any word avoiding them. The following constructions exhibit the constraints by such words.

For two spokes at distinct vertices, remove all other spokes, keeping the two at $a<b<a+n$. At least one of the sector bases is a diagonal. The directed two-path $r_b\to ab\to r_a$ has degree sum $1+p(r_a)-p(r_b)$ when present, and $r_a\to b(a+n)\to r_b$ has sum $p(r_b)-p(r_a)$ when present. Either path at a linearly proper endpoint forces $0\le p(r_b)-p(r_a)\le1$, exactly (D2) on these lifts. For both tags at $a$, the two radii have a common neighbor with the same incidence direction. The two edge bounds give $|p(r_a^+)-p(r_a^-)|\le1$, as required.

For the remaining pairs we explain how to fold at a chosen $t$. Every retained peripheral arc must avoid $t$ in the open interval it cuts off, and a retained radius must be at $t$. If a spoke is present at $t$, keep it and remove the other spokes until folded. A flip removing a spoke preserves all old peripheral arcs. Otherwise, in the sector containing $t$ insert the two sides of the triangle joining $t$ to the ends of the sector base. These insertions avoid the retained arcs since $t$ is outside their open intervals. Flip the sector base to create the spoke at $t$. Starting from a fold elsewhere one uses the same triangle on the folded base, flipping one of its tags. We can then fold at $t$ as before. All required interval flips exist by the insertion argument of type A.

In the folded interval $[t,t+n]$, treat a specified radius as its base side. Any two specified sides of a triangle obey the type A comparisons by (D1). Thus two arcs with a shared end in the interval satisfy the unit interval bound in the direction of their coordinatewise order by inserting the third side. A strictly nested pair $ad,bc$ with $a<b<c<d$ satisfies $|p(ad)-p(bc)|\le1$ by inserting $ac$ and the other sides of the two faces used in type A. Both computations apply with the folded base included, since its two copies have the same incidence directions. These are exactly (D2) for those pairs in an interval of length $n$. In particular they treat a radius together with a peripheral arc by folding at the radius.

For two peripheral arcs, choose a common interval by folding at the beginning of a maximal one of them under containment. The two arcs have disjoint interiors or are nested because of the triangulation. It remains to treat disjoint intervals $ab,cd$ with $a<b\le c<d\le a+n$. In the fold at $a$ the common-end or disjoint comparison from type A gives $p(ab)\le p(cd)$. In the fold at $c$ the comparison for $cd,(a+n)(b+n)$ gives $p(cd)\le p(ab)+1$. This is (D2) in both directions. Thus every failed comparison forbids TLP. $\square$

### Reconstruction from the matrix

The following polynomial search recovers a model. Validate each candidate by its face rules. A triangulated sector with its base labelled, including a possible folded base with just one tag retained, is type A with the base bounding an added ear. Reconstruct it by the type A algorithm and require the chosen base to bound an ear. Delete that ear and start numbering at the beginning of the remaining interval. This recovers a sector of boundary length one more than its number of labels. When that number is one the two choices give identical arc coordinates.

* Try identical rows as a folded pair by omitting one and using the other as base.
* Try all pairs as the two spokes. For three spokes try every directed triangle. For at least four, try each arrow $i\to j$, delete the common neighbors of $i,j$, and seek a shortest directed path $j\leadsto i$. For an actual spoke arrow the common neighbors include the sector base if present and contain no other spoke. Each sector attaches only to consecutive spokes, and its two incidences there can only detour **backwards** across that spoke arrow. After the deletion the shortest return path follows the remaining spoke cycle. Indeed in the resulting path of spokes any detour across a sector traverses a link backwards, and the interior of a sector can be entered from the cycle only at its base.
* For each candidate cycle $r_a,r_b,\ldots$ the base between consecutive spokes is the unique exterior label $x$ with $r_b\to x\to r_a$, when present. Its component after deleting the spokes is the interval polygon for that sector. An absent base means length one. Reconstruct these components and concatenate the intervals in cyclic order, requiring that they use all labels once, give total length $n$ and reproduce the matrix.

There are $O(n^3)$ candidates. A single attempt uses $O(n^3)$ operations by the type A reconstruction, since the sector sizes sum to at most $n$. The arithmetic in the reconstruction and pair comparison uses $O(\log(n+1))$ bits per integer. This gives a bound of $O(n^6)$ elementary operations for unit matrices, with an initial scan of the input rejecting any larger weights for this family.

## The bounded-rank exceptional types

**Proposition.** Fix $r$. There is a constant bound depending only on $r$ on the length of a shortest TLP obstruction for a component of rank at most $r$ mutation equivalent to an acyclic matrix with positive semidefinite symmetrized Euler matrix. In particular, together with the two polygon algorithms this gives a polynomial test for all quivers mutation equivalent to orientations of unions of simply laced Dynkin diagrams.

**Proof.** Every labelled matrix reached from the acyclic matrix has a seed Gram matrix $U=C^TEC$ as in the acyclic proof. Thus $U+U^T$ is positive semidefinite with diagonal two. Each off-diagonal entry has magnitude at most two by the two-by-two principal minors. That magnitude is the magnitude of the corresponding exchange entry by triangularity. Since mutation is reversible, the bound applies to every word from the input.

Use the finite graph whose states consist of a labelled exchange matrix and the set of all presently reachable wiggle classes. Encode each order class by its comparisons on adjacent pairs. Start from the singleton given class, update the whole set under either legal sign at the requested index, and reject if a reachable state lacks a linearly proper member. This handles arbitrary lookahead by induction on word length. A shortest route to a rejecting state visits each state at most once. There are at most $5^q 2^{2^q}$ states for $q=\binom r2$. Each update can use enumeration of all permutations at this fixed rank.

For the Dynkin assertion one can take $r=8$. The only remaining connected diagrams after $A,D$ are $E_6,E_7,E_8$, whose three arms have lengths $1,2,l$ for $l=2,3,4$. The symmetrized Euler matrix is positive definite. Indeed the leading determinants of a path arm of length $j$ are $1,2,\ldots,j+1$ by the tridiagonal recurrence. Its elimination subtracts $j/(j+1)$ from the central diagonal, leaving $2-1/2-2/3-l/(l+1)>0$. Apply the finite graph algorithm to the small components and the polynomial tests above to the rest. $\square$

## All ranks of affine type A

**Theorem.** The following polynomial test decides TLP on the mutation classes of acyclic orientations of a cycle, allowing the double arrow as the two-vertex case. The test also decides existence of an online strategy. [Implementation](checks/p10_affine_a.py)

### The cyclic list and the test

Arrange some of the labels, called bridges, in a cyclic list. Each step between successive bridges has a direction and a positive integer length. Both directions around the list occur. A list of length two thus gives two parallel arrows. We refer to the two families of steps, one per direction, as the two boundaries. Read each boundary in its own direction and concatenate its steps to obtain a circle of $p$ unit intervals, where $p$ is the sum of their lengths. Each step $u\to v$ of length $l\ge2$ carries a triangulated sector on the interval $[a,a+l]$ of that boundary. Its $l-1$ labels are the base $A=(a,a+l)$ and the diagonals of the interval polygon. Call these the peripheral labels. The two boundary sizes add to $n$.

Use reference degree zero on the core arrows between bridges. A sector gives the triangle $A\to u\to v\to A$, using the existing core arrow, and degree one on $v\to A$ only. Inside the sector use the ordinary type A faces and degrees, including its base. Write $g$ for this reference, and $d$ for the cuts in the tested order. Solve for integral heights

$$ d(i\to j)=g_{ij}+h_j-h_i. $$

Accept precisely when the system is consistent and the following conditions hold.

1. The heights have spread at most one.
2. Every peripheral height is at most every bridge height.
3. On each boundary of size $p\ge4$, all its peripheral heights are equal.

### Changes of the list

For any ordinary face $a<b<c$ write its sides as $L=ab,A=ac,R=bc$. The degrees on $L\to A\to R\to L$ are

$$ h_A-h_L,\qquad h_R-h_A,\qquad 1+h_L-h_R. $$

Omit boundary edges. At a sector base the degrees on $A\to u\to v\to A$ are $h_u-h_A,h_v-h_u,1+h_A-h_v$. Here are all the moves, with $s=0$ for plus and $1$ for minus. They preserve heights off the exchanged label.

* Interior flips in the sectors have the type A rule. A forward flip $ac\mapsto bd$ in $a<b<c<d$ adds $s$ to the height, and the reverse adds $s-1$.
* Two successive steps in the same direction, $u\to x\to v$, merge at $x$. Their intervals $[a,b],[b,c]$ become $[a,c]$ with new base $A=ac$ of height $h_x+s-1$. Its base face has sides $ab,ac,bc$. Conversely flipping the base inserts the bridge $x$ with height $h_A+s$. These are the two directions of the type A quadrilateral calculation with the fourth corner an auxiliary vertex, the three sides to that corner being $u,x,v$. In a three-step list the other step is $u\to v$ and the shortcut reinforces it with the same degree. Splitting a step of a two-step list cancels just one copy.
* At a source bridge $x$ swap its two incident steps, keeping each interval with its sector. If $x\to v,x\to w$ carried bases $A,B$ respectively, the new steps $w\to x',v\to x'$ carry $A,B$ respectively. Set $h_{x'}=h_x+s$. Indeed $A\to x\to v$ cancels $v\to A$, while $A\to x\to w$ creates $A\to w$ of degree $h_w-h_A$. The reversed incidence $x'\to A$ has degree $1+h_A-h_{x'}$. The same computations apply to $B$ and still hold for $v=w$, since the double shortcut then reverses a single arrow. At a sink the inverse swap adds $s-1$ to the height. These formulas include steps of length one by omitting their bases.

Consequently a list with sectors splits to an ordinary acyclic cycle, and the model is closed under mutation. At zero heights all the reference degrees are in the totally proper cyclic class. Indeed start with zero heights on the split cycle, where this is a topological order, and undo the splits using minus at each merge. In this argument and below, an update giving all new degrees in $\{0,1\}$ makes the indicated sign legal by the reversed-incidence test. In particular the cyclic-class argument makes consistency necessary.

### Preparing comparisons

We give the details of what can be prescribed while keeping certain labels fixed. Swaps of steps in opposite directions implement adjacent exchanges of the two families. With a bridge fixed, read the list starting just after it. Any shuffle preserving the order within each family uses only adjacent exchanges away from that bridge, by moving successive desired steps to the front. Without a fixed bridge we may choose the cut in either cyclic family independently. Indeed, with the families in two blocks, moving one step all the way through the other block cyclically advances the cut in its own family. These operations preserve all peripheral labels.

Given protected peripheral arcs, we may expose their maximal intervals as step bases, subdividing all uncovered parts into single steps. Repeatedly split bases outside the protected set until the next split would remove a protected base. Conversely we can group consecutive steps of a single family by shuffling them together and merging in the order prescribed by any triangulation of the grouped interval. At least one step of the opposite family remains. Interior flips permit any specified compatible sides within such an interval, by diagonal insertion as in type A. These constructions also allow an interval of length the whole boundary, using a specified beginning and its translate as the two ends.

All lower-bound comparisons below are constraints on the initial values of the indicated pair. We can compose tests as follows. A finite sequence avoiding both labels and testing linear properness at a particular bridge $x$ may instead request $x$, then reverse the entire sequence including this last request. Every lift back to the original matrix has satisfied the test at $x$. When $x$ also differs from the two labels, both their heights have survived the test. Thus a second test can use either retained value, even if earlier choices were allowed to depend on the entire word. We may also insert an auxiliary label first, constrain its height by a face, and then use it in further tests. Every such implication uses a fixed word.

### Necessary bounds between families

The core alone is acyclic, so its heights have spread at most one by restriction. Expose a specified peripheral arc $A$ and hold a specified bridge $z$ fixed. By shuffling the steps, the steps in the direction of $A$ can form a block starting at $z$ in that direction. Merge the portion from $z$ through $A$, giving a base $D$ with the same right end as $A$. We have $h_A\ge h_D$ by the ordinary face rule, using a single merge of the preceding interval with $A$ if that interval is nonempty. The sector gives $h_z\le h_D+1$, so $h_z\le h_A+1$. Taking instead a block ending at $z$ and merging the portion from $A$ through $z$ gives $h_A\le h_D\le h_z$. Thus

$$ h_A\le h_z\le h_A+1. $$

Two peripheral arcs on opposite boundaries can be exposed and shuffled to share an incident bridge. The same unit inequalities at that bridge bound their difference by one.

### Necessary bounds within a boundary

**Disjoint interiors.** Two such intervals on one boundary have equal heights. To prove $h_A\le h_B$, read from $A$ to $B$ in the direction of the boundary. Expose both and arrange the intervening steps of this boundary consecutively. Merge the intervening interval onto the right of $A$, giving $A'$ with $h_A\le h_{A'}$. When the gap is empty use $A'=A$. At the bridge $x$ between the steps of $A'$ and $B$ the path $B\to x\to A'$ has degree sum $1+h_{A'}-h_B$. Requesting $x$ forces $h_{A'}\le h_B$. This test avoids $A,B$. Interchanging their roles proves equality.

**Nested intervals.** Suppose the boundary has size $p\ge4$. Use translates so the larger arc is $A=[0,L]$ and the smaller is $B=[u,b]$, with $0\le u<b\le L\le p$ and $b-u\ge2$. We prove $h_A\le h_B$. Reversing the boundary, all arrows and the order gives the other inequality. For the reflected model take heights $-h$ on peripheral arcs and $1-h$ on bridges. In ordinary faces the left and right sides exchange, and the sector cycle reverses, so the degrees on all reversed arrows are the old degrees. Thus this operation preserves TLP and reverses the desired peripheral comparison.

* If $b=L$, make $B$ the right side of the base face of $A$. This gives the comparison directly.
* If $L-b\ge2$, insert $C=[b,L]$ as the right side of that face with $B$ retained. Then $h_A\le h_C$. The disjoint test gives $h_C\le h_B$.
* Suppose $L-b=1$ and $L<p$. Form the larger interval $[0,L+1]$ and the two faces on $A$ with third vertices $b,L+1$, retaining $B$. Flip $A$ to $C=[b,L+1]$. This is the forward ordinary flip, so $h_A\le h_C$. Apply the disjoint test to $C,B$.
* Suppose $L-b=1$ and $L=p$. If $u\ge1$, insert $A'=[1,L]$ as right side of the base face. Then $h_A\le h_{A'}$ and the previous case applies to $A',B$. If $u=0$, insert $B'=[0,b-1]$ as left side of the base face inside $B$. Its length $p-2$ is at least two, and $h_{B'}\le h_B$. Now $L-(b-1)=2$, so the second case gives $h_A\le h_{B'}$.

This proves equality. For a boundary of size at most three, there are at most two peripheral labels, and if there are two they are adjacent in a single sector. Their heights differ by at most one by the ordinary face rule. All three stated conditions follow.

### Sufficiency

Translate so all heights belong to $\{0,1\}$. We show how to preserve the test under each requested move. If all peripheral heights are zero, keep them zero. In a sector split insert a bridge of height equal to the tail height of the step being split, which lies between its end heights. In a merge the new base can take height zero since $h_x+s-1=0$ with $s=1-h_x$. An interior flip can keep height zero. At a source bridge give the new sink the maximum of the old source and its two neighbors. At a sink use the minimum instead. These changes have the required increments. All core arrows remain weakly increasing and the displayed triangle degrees all belong to $\{0,1\}$.

If some peripheral height is one, all bridges have height one. Keep all bridge heights one, including at a split, using $s=1-h_A$ there. At each boundary of size at least four use its current common peripheral value for any new peripheral label, choosing zero when the boundary has none. The same rule works at a smaller boundary with constant peripheral heights. In a merge both values are available for the new base, since $h_x=1$. For a boundary of size three with unequal peripheral heights, both labels are in the same sector. A split removes the base. An interior flip there replaces the unique smaller arc. Give the replacement the base height. If the old smaller arc is the left side, its height is at most the base height and the flip adds $s$. If it is the right side, its height is at least the base height and the flip adds $s-1$. The update is possible in both cases. A swap at a source or sink keeps all heights fixed.

Each update respects the three conditions. The degree formulas give zero or one on every arrow, including the faces of any retained three-mark sector, where the original inequality on its single interior arrow persists. Thus the sign used is legal. Every requested label has such an update at every stage, which proves linear properness and supplies the online strategy. $\square$

### Algorithm from the matrix

For a double arrow try that pair as core. For a simple core enumerate all support triangles and, for each support edge, a shortest alternate undirected return path avoiding the common neighbors of its ends. This finds a true core of length at least four, because the sector at the tested edge attaches only through its base, and each other sector detours across just one existing core edge. Try both step directions by reading the input arrows around each cyclic candidate, requiring both directions to occur. The base at $u\to v$ must complete $v\to A\to u$ outside the candidate. In the double case assign two available bases in either order. Components outside the core must be exactly the sectors rooted at the identified bases. Reconstruct each by the type A ear procedure used in type D and check the whole matrix against the model. The length of a step equals one plus its peripheral label count. The height integration and the three conditions now take quadratic time. The entire search costs $O(n^6)$ operations on $O(\log(n+1))$-bit integers after the input scan, by the same candidate and sector bounds as in type D.

## All ranks of affine type D

**Theorem.** Let $n\ge5$. On the mutation class of an orientation of the tree $\widetilde D_{n-1}$, the following polynomial test decides TLP. Each accepted class has an online strategy. The tree here has a path on $n-4$ vertices with two extra leaves at each end, allowing both ends at one vertex. [Implementation](checks/p10_affine_d.py)

### Three forms

Use core labels, outer peripheral labels, and zero, one or two further labels called links. We specify three forms by sums of arrows. Cancel opposite arrows, retaining equal parallel arrows. The reference degree $g$ is zero except for the arrows marked below. Use $d(i\to j)=g_{ij}+h_j-h_i$.

A **step** $u\to v$ of positive integral length $l$ gives one core arrow $u\to v$ and carries a sector just as in affine A. For $l=1$ only that arrow occurs. For $l>1$ include the type A interval polygon with its base $A$ and the other $l-2$ diagonals as outer labels. Include the two arrows $v\to A\to u$, marking $v\to A$ with degree one. Use the ordinary type A reference in that polygon. A step may have a doubled endpoint, meaning two independent labels with identical incidences. In this case include the arrows to or from both labels, including all four arrows across a step with both ends doubled. Count the sector just once. Each model has at least one step. Summing their lengths gives $p=n-3$ by counting labels in the following list.

* **Two links.** Use a chain of steps $b_0\to\cdots\to b_v$, $v\ge1$. Add one arrow $b_0\to b_v$ and, for each link $z$, the path $b_v\to z\to b_0$. Mark every arrow entering a link. If $v=1$ we have a double arrow.
* **One link.** Use two disjoint chains of steps $a_0\to\cdots\to a_u$ and $b_0\to\cdots\to b_v$, allowing a chain consisting of a single vertex. Add the triangles

  $$ a_0\to b_v\to z\to a_0,\qquad b_0\to a_u\to z\to b_0. $$

  Mark the arrows entering the link $z$. When $u=0$ the two incidences between $z$ and $a_0$ cancel, and likewise for $v=0$.
* **Zero links.** Use a path of positions $V_0,\ldots,V_s$ called the spine, with $s\ge0$. Each consecutive pair is a step in either direction. At each end add a cap by one of the following rules. A positive cap at $V$ has a chain of steps $a_0\to\cdots\to a_u$, $u\ge1$, and a closing triangle

  $$ a_0\to V\to a_u\to a_0, $$

  marking only $a_u\to a_0$. This last arrow cancels the step arrow if $u=1$, leaving any sector incidences in force. An empty cap doubles the position $V$ in place of adding a chain. All other positions are single vertices. If $s=0$, the two caps share the position. At most one can then be empty, since there is a step. A doubled position duplicates both its incidences in the opposite cap's triangle, with just one copy of the closing arrow $a_u\to a_0$.

On the specified model, integrate the given degrees against $g$. Require consistency and the following three inequalities or equalities.

1. The spread of all heights is at most one.
2. Each link or outer height is at most each core height.
3. If $p\ge4$, all outer heights are equal.

### Mutation calculations

Write $e$ for the requested vertex and $e'$ for its replacement with the same label. Put $s_0=0$ at plus and $s_0=1$ at minus. We describe each height change by its addition to $h_e$. All other heights stay fixed. Opposite arrows canceled in the model have complementary formal degrees, including when a closing triangle cancels a step. The formulas below use the degree update from the difference-inequality proof. For an inverse move the addition is $s_0-1$ if the forward addition is $s_0$, and conversely. This follows by exchanging plus and minus and applying involutivity. Reflecting the model reverses the arrows and the chains. In the reflected model use heights $1-h$ on the core and $-h$ elsewhere. This preserves degrees on reversed arrows, so exchanging the signs gives the reflected calculations too.

**Steps.** Use the sector flips, merges of consecutive codirected steps and splits of bases from affine A, as well as source and sink swaps inside the spine. Interior here means the middle position of two steps on the same chain or inside the spine. The same calculations work for doubled neighbors, since each duplicate receives the same update. A merge down to one cap step cancels its arrow against the closing arrow. A split there creates the closing arrow by the shortcut through the former base. A merge down to one step in the two-link form reinforces the extra arrow, and a split cancels one copy. These are the possible coincidences on the two outside vertices of a merge. Thus a merge adds $s_0-1$, a split adds $s_0$, and a swap at a source adds $s_0$ with the inverse rule at a sink.

**Moving a cap step onto the spine.** In a positive cap write $x=a_0,y=a_1,t=a_u$, and let $V$ be the position of attachment. Mutation at $x$ puts the first step, with its sector, on the spine as $V\to x'$. The cap at the new end now starts at $y$. For $u=1$ this end is doubled with labels $x',t$. The addition is $s_0$.

For $u>1$, $t\to x\to V$ cancels $V\to t$, and $t\to x\to y$ supplies the new closing arrow of reference degree one. The incidences at $x$ reverse to $x'\to t$, $y\to x'$, $V\to x'$. A sector base $A$ on the step moves by $A\to x\to V$ supplying $A\to V$, $A\to x\to y$ canceling $y\to A$, and reversal giving $x'\to A$. For $u=1$ the initial arrows $x\to t$ and $t\to x$ already canceled. The arrow $V\to t$ persists, as does $t\to A$ if the sector exists. These are exactly the two duplicated incidences. The new arrows to or from $V$ in this calculation apply to each member if $V$ was doubled. Reflection gives transfer of the last step onto the spine, pointing toward $V$. The inverse transfers cover mutation of a spine end when the spine has a step, including either label at a doubled end.

**Moving a step between chains.** In the one-link form, $u\ge1$, mutation of $x=a_0$ moves the first step to the end of the other chain, as $b_v\to x'$, with addition $s_0$. Indeed the arrow $x\to b_v$ reverses, $z\to x\to a_1$ supplies $z\to a_1$, $x'\to z$ replaces $z\to x$, and $a_1\to x'$ is the new cross arrow. The shortcut $z\to x\to b_v$ cancels $b_v\to z$, or supplies $z\to b_v$ if $v=0$. When $u=1$ the new incidence with $a_1$ from $z$ cancels. The base of the step moves by the same two shortcuts as in a cap transfer with $V=b_v$. Interchange the chains or reflect to handle their other ends. With two links the first vertex $b_0$ moves to the end of its chain by the same calculation, one shortcut for each link. For one step the double arrow reverses and each link's shortcut of weight two reverses its single opposing arrow. This is rotation of the list of steps, still adding $s_0$ at the first vertex.

**Changing the number of links.** In the one-link form, mutating the vertex of a singleton chain gives a second link, adding $s_0-1$. The path $b_0\to a_0\to b_v$ supplies the extra arrow and the incidences reverse. In the zero-link form with just one spine position, mutate its label, or either label in case of doubling. This gives a link, adding $s_0-1$. With two positive caps the shortcuts from the two starts to the two ends cancel the closing arrows and give the two cross arrows. For a one-step cap this recreates its step arrow. With a doubled position, the other member becomes the singleton chain and its incidences stay in place. In each case an incoming arrow at the old position of degree $h_e-h_i$ reverses to degree $1-s_0-h_e+h_i=h_i-h_{e'}$, and an outgoing arrow of degree $h_j-h_e$ reverses to $s_0-h_j+h_e=1+h_{e'}-h_j$. The inverse moves cover all mutations at links.

These calculations give the exchange matrix in every case. The displayed height changes give precisely the incidence degrees, and shortcut degrees add since the height of the middle label cancels. They therefore hold on **every** actual proper lift. Conversely the changes of height produce legal signs whenever they put all the new degrees in $\{0,1\}$ and the starting degrees have the totally proper windings.

The list is closed under mutation and reduces to the affine D tree. First split all sectors and change links into core vertices. Move the cap steps onto the spine until both ends are doubled. There are $p\ge2$ unit steps, with $p-1=n-4$ single interior vertices. Conversely this form includes an orientation of the tree and hence generates all its orientations by sink and source reversals. For zero heights, all the reference degrees are in the totally proper cyclic class. To see it, reverse the reduction from the topological order on the tree, choosing each time the sign giving height increment zero. The calculations give legitimate proper moves, so the windings persist. In particular failure of integration excludes TLP.

### Necessity of the height test

All words in this argument depend only on the model and the selected labels. When the argument uses an inequality on a directed two-path at an intermediate stage, request its middle vertex there. Its legality forces the inequality. Reverse the testing word when necessary, as in affine A. In particular a comparison between two labels survives as a constraint on their original heights when all tested letters avoid both labels.

**Two core labels.** For either form with links the restriction to the core is connected and acyclic with every reference degree zero. Its chains are increasing in height. In the one-link form with a singleton chain the two cross arrows form a path from the start of the other chain through the singleton to its end. In the other cases all extra core arrows go from starts to ends. The acyclic theorem gives spread at most one.

With zero links, in a positive cap the heights along $a_0,\ldots,a_u$ are weakly increasing and

$$ h_{a_0}\le h_V\le h_{a_u}\le h_{a_0}+1 $$

for each member of $V$. For $u>1$ this follows from the chain and the closing triangle. For $u=1$ use linear properness on $a_0\to V\to a_1$. Thus a cap together with its position has spread at most one, also when the position is doubled. To compare any remaining pair, use an induced path of unmarked arrows in the core, in either traversal direction. A cap vertex can reach its position by going along the chain to the first end and then to the position, using the last end directly if the chosen vertex is that last end. This uses only one of the two ends. Join such portions by the spine, choosing one representative of each position visited. Two members at a doubled end with a spine neighbor are joined through one such neighbor. These paths are induced since each cap attaches only at its position and the only extra edge of a cap joins its two ends. On this restriction the signed degree sum between the specified vertices is their height difference. The acyclic theorem bounds it in absolute value by one.

**Links.** Every link $z$ satisfies $h_z\le h_i\le h_z+1$ for every core label $i$. Indeed its incidences give the lower bound at each chain start and the upper bound at each chain end. A singleton chain is covered by the path through it noted above. Two links therefore differ in height by at most one.

**Preparing the outer comparisons.** We can reach the two-link form while preserving all outer labels and all existing links. In the zero-link form absorb the spine steps successively into a cap using the inverse transfers, then create the first link. Transfer the steps of one chain onto the other until a singleton remains and turn it into the second link. These operations keep all sectors. The two-link form permits cyclic rotation of all steps in either direction. Thus we may expose outer arcs as bases, group consecutive steps into a single sector, and choose the place to cut the resulting circle of $p$ unit intervals. All these operations have the rules of a single boundary in the affine A argument, with the rotation taking the place of shuffling past the opposite family. For clarity, each transition preserves the intervals of the surviving outer arcs on that circle. This can also be seen by first passing to the two-link form and then naming the intervals in its chain order.

In particular expose a specified outer arc $A$ as a base. Its incident core labels have heights in $[h_A,h_A+1]$, as follows directly from their incidences. Thus, using the same core label for a link and $A$, their difference is at most one in absolute value. For $p\ge4$ the disjoint and nested comparisons of affine A apply verbatim within this two-link form. For disjoint intervals put the first, the intervening gap, and the second in that order in the chain by rotation. Merge the gap onto the first and request the common bridge. For nested intervals, all the prescribed interval polygons, including the full interval of length $p$, can be formed by merging consecutive steps. Each interior flip and both directions of the disjoint test are available. Consequently every pair of outer heights agrees. For $p\le3$ there are at most two outer labels and if there are two, they are adjacent in the same sector. This gives the required spread there.

**One core label and an outer arc.** Fix the core label $i$ and expose the outer arc $A$ as a base by splitting larger bases. In the two-link form rotate the chain to make $i$ first, by moving earlier labels to the end. This gives $h_i\le h_A+1$ since the chain is increasing. Rotating instead until $i$ is last gives $h_i\ge h_A$. Neither rotation mutates $i$. In the one-link form transfer the steps of the chain disjoint from $i$ onto the chain containing $i$, then create a second link, also preserving $i$.

With zero links and $i$ in a cap chain, absorb the spine into the opposite cap. Turn the shared position into a link and apply the previous argument. If $i$ belongs to a doubled position, absorb the spine from the other end and turn the other member of the pair into the link. The surviving $i$ is the singleton. If $i$ is a single spine position, absorb all steps from both ends toward $i$ until only that position remains. Both caps there are positive. Work in the cap containing $A$. Transfer first steps onto the spine until the step carrying $A$ has also been transferred. The resulting spine arrows point away from $i$ and give $h_i\le h_A+1$. Starting instead with last steps gives arrows toward $i$ and $h_A\le h_i$. The argument works when the last transfer creates a doubled position because both copies have the specified incidences. This proves all the necessary inequalities.

### Sufficiency of the height test

Normalize heights to zero and one. On the core, unmarked arrows go weakly up. A marked closing arrow goes weakly down. For a cap, this means that its chain is increasing and every member of the attaching position lies between the first and last chain heights. The assertion for one step follows from the path through the position. In this paragraph and below, increasing and decreasing permit equality. The same descriptions suffice to give legal degrees on the core. A sector base and a link have legal incidences automatically by condition 2.

If some outer or link height is one then every core height is one. Keep all core heights one, including at a split or a change from link to core. Choose zero for any new link. In a merge the departing core vertex has height one so either new outer value is available. Use the existing common outer height, or zero when there are no outer labels. For $p\le3$ use the small-boundary rule of affine A. In detail, the only unequal case consists of a length-three step with a base and one smaller arc. There is then only one step. A split removes the base, and an interior flip can replace the smaller arc with one of the base height because of the direction of its old inequality. All remaining moves keep these heights. This respects all three conditions and preserves legal degrees.

Now assume all links and outer labels have height zero. Keep them zero, including in a merge or creation of a link. Such moves add $s_0-1$ to a binary height and hence permit the choice zero. When a singleton chain becomes a link, the added core arrow is increasing by the old path through the singleton. When the shared spine position becomes a link, both new cross arrows are increasing through the old position, including the case of a surviving twin. A merge keeps increasing steps increasing. A split can insert a core value between the two end heights of the step, using the maximum tail height for a doubled tail. For a source swap in the spine give the new sink the maximum of the old source and the heights of both neighboring positions, taking all members. For a sink swap use the minimum. On changing a link to a core vertex the two cross arrows and the two increasing chains give

$$ \max(h_{a_0},h_{b_0})\le\min(h_{a_u},h_{b_v}). $$

Choose a value in this interval for the shared position. With a singleton chain the singleton height works. In the change from two links to one use any value between $h_{b_0}$ and $h_{b_v}$ for the newly created singleton. All these choices obey the increment rules.

For the remaining transfers, consider first moving $x=a_0$ onto the spine. If $u>1$, take

$$ h_{x'}=\max(h_{a_1},\max_{v\in V}h_v). $$

This lies between the old $h_x$ and $h_{a_u}$, as required by the increment and the new cap. For $u=1$ use $\max_{v\in V}h_v$, which is at most the other twin's height. Conversely, on moving that step back from the spine to the start of a cap take $h_x$ to be the minimum of $h_{a_1}$ and all $h_v$ for $v\in V$, where $a_1$ denotes the retained twin if applicable. This is at most $h_{x'}$, and all $h_v$ are at most the last cap height by the old inequalities. For a first step transferred between chains use $\max(h_{a_1},h_{b_v})$ for the new end. The unchanged cross arrow $b_0\to a_u$ already satisfies its inequality. In a two-link rotation use the old last height for the new end. The reflected choices for last-step transfers exchange minimum and maximum and reverse the increments. Equivalently apply the same inequalities to the reversed core with core values $1-h$ and auxiliary values zero, then complement the new core value. These choices preserve every core comparison.

The prescribed increments are therefore available in each case, and every new arrow degree is legal. The reversed incidences give a legal mutation sign. We have supplied a move at every index preserving the test, which gives linear properness at every stage and proves the theorem. $\square$

### Recovering the model in polynomial time

Use the symmetric matrix with diagonal two and entries $-|b_{ij}|(-1)^{g_{ij}}$ on arrows, extended symmetrically. The absolute values of its primitive kernel vector can be computed before knowing $g$. Set tree degrees to zero by changing the signs at vertices. Solve modulo two for the other degrees, using the prescribed windings on the chordless pieces of fundamental cycles. The pieces span because each fundamental cycle is their sum modulo two, so the tree gauge fixes the answer. For an actual model this computes the symmetric matrix up to diagonal sign conjugation. Its corank is one. Indeed the tree has kernel dimension one by elimination from its leaves. At any seed the symmetric companion of the seed order is congruent to this tree form by the unimodular c-matrix. Any two orders with the prescribed windings have degrees differing by a potential, so their symmetric companions are sign conjugate.

In the model the primitive vector has value zero at outer labels and links, one on the core except for the single spine positions, and two at those single positions. To check it, count a doubled position with total value two. Each base sees equal totals on the two ends of its step with opposite signs. Each link sees equal totals at the starts and ends. For a single spine position the neighboring positions and caps supply two units on each side. An individual member of a doubled position sees total two. At a positive cap endpoint the chain neighbor and the position supply three with one subtracted for the closing arrow, including the cancellation for a one-step cap. The other core vertices each see two units, counting parallel arrows. This verifies the kernel equation, and the vector contains a one.

Thus the nonzero coordinates specify the core. Every component off the core has one vertex incident to it. Try up to two singleton components as links. For each remaining component use the type A ear procedure with its attaching vertex as base. Its incidences specify the exact two ends of its step, including doubling. Require distinct steps for distinct sectors. To recover the core, the following searches suffice.

* With two links their incidences specify the two ends. Subtract the extra arrow and check for the one directed chain. With one link try all pairings of its starting and ending neighbors. When its incidence at a singleton chain canceled, try every remaining core label for that vertex. Subtract the two cross arrows and check for the indicated two chains, allowing length zero.
* With zero links take the coordinates two as single spine positions. Try up to two disjoint pairs of identical rows among coordinates one as the doubled positions. Check that the positions form a path, with doubled positions at ends, and the stated complete incidences across each step. For each positive cap use the arrows at its position to identify its initial and terminal labels, trying the possible pairings at a shared position. Subtract the closing arrows, including adding a step arrow back where it canceled, and check the remaining directed chains.

In each attempt require precisely the specified arrows, multiplicities, and sector attachments. This validates the model by its defining rules. There are at most $O(n^4)$ choices of the doubled positions, $O(n^2)$ choices of links, and polynomially many endpoint choices. The paths and sectors take polynomial time to check. The systems over the two-element field and the rational kernel calculation also have polynomial bit complexity by elimination with the usual determinant bound. [Implementation](checks/p10_affine_d.py)
